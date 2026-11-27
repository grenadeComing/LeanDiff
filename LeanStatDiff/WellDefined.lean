import Lean
import LeanStatDiff.Prover
import LeanStatDiff.Counterexample

namespace LeanStatDiff

open Lean Meta Elab Term

/-- Declarative domain-of-definition guard rule for totalized Lean/Mathlib partial operations. -/
structure DomainGuardRule where
  kind : String
  code : String := "custom"
  extractGuard? : Expr → MetaM (Option Expr)

private def defaultDomainGuardRules : Array DomainGuardRule := #[
  { kind := "Nat subtraction"
    code := "nat_sub"
    extractGuard? := fun e => do
      if e.isAppOfArity ``HSub.hSub 6 then
        let ty := e.getArg! 0
        if ty.isConstOf ``Nat || (← safeDefEq ty (mkConst ``Nat)) then
          let a := e.getArg! 4
          let b := e.getArg! 5
          if !a.hasLooseBVars && !b.hasLooseBVars then
            return some (← mkAppM ``LE.le #[b, a])
      return none },
  { kind := "division"
    code := "division"
    extractGuard? := fun e => do
      if e.isAppOfArity ``HDiv.hDiv 6 then
        let denomTy := e.getArg! 1
        let denom := e.getArg! 5
        if !denom.hasLooseBVars then
          let zero ← mkNumeral denomTy 0
          return some (← mkAppM ``Ne #[denom, zero])
      return none },
  { kind := "inverse"
    code := "inverse"
    extractGuard? := fun e => do
      if e.isAppOfArity ``Inv.inv 3 then
        let argTy := e.getArg! 0
        let arg := e.getArg! 2
        if !arg.hasLooseBVars then
          let u ← getDecLevel argTy
          let hasGroup ← withoutModifyingState (trySynthInstance (mkApp (mkConst ``Group [u]) argTy))
          match hasGroup with
          | .some _ => return none
          | _ =>
            let zero ← mkNumeral argTy 0
            return some (← mkAppM ``Ne #[arg, zero])
      return none },
  { kind := "Real.sqrt"
    code := "real_sqrt"
    extractGuard? := fun e => do
      if e.isAppOfArity ``Real.sqrt 1 then
        let arg := e.getArg! 0
        if !arg.hasLooseBVars then
          let zero ← mkNumeral (mkConst ``Real) 0
          return some (← mkAppM ``LE.le #[zero, arg])
      return none },
  { kind := "Real.log"
    code := "real_log"
    extractGuard? := fun e => do
      if e.isAppOfArity ``Real.log 1 then
        let arg := e.getArg! 0
        if !arg.hasLooseBVars then
          let zero ← mkNumeral (mkConst ``Real) 0
          return some (← mkAppM ``LT.lt #[zero, arg])
      return none },
  { kind := "Nat.choose"
    code := "nat_choose"
    extractGuard? := fun e => do
      if e.isAppOfArity ``Nat.choose 2 then
        let n := e.getArg! 0
        let k := e.getArg! 1
        if !n.hasLooseBVars && !k.hasLooseBVars then
          return some (← mkAppM ``LE.le #[k, n])
      return none }
]

initialize customDomainGuardRules : IO.Ref (Array DomainGuardRule) ← IO.mkRef #[]

/-- Register an additional declarative domain-guard obligation rule. -/
def registerDomainGuardRule (rule : DomainGuardRule) : IO Unit :=
  customDomainGuardRules.modify (·.push rule)

private structure RawHazard where
  opExpr     : Expr
  guardProp  : Expr
  pathConds  : Array Expr := #[]
  hasDepPath : Bool := false
  kind       : String
  code       : String

/-- Collect quantifier-free partial operations matching registered `DomainGuardRule`s, tracking `ite`/`dite` path conditions. -/
private partial def collectHazards (rules : Array DomainGuardRule) (e : Expr)
    (pathConds : Array Expr) (hasDepPath : Bool)
    (seenRef : IO.Ref (Array String)) (accRef : IO.Ref (Array RawHazard)) : MetaM Unit := do
  if (← accRef.get).size >= 4 then return
  if e.hasLooseBVars then return
  let addIfNew (opExpr guardProp : Expr) (kind code : String) : MetaM Unit := do
    if (← accRef.get).size >= 4 then return
    let mut pStrs : Array String := #[]
    for pc in pathConds do
      pStrs := pStrs.push s!"{← ppExpr pc}"
    if hasDepPath then
      pStrs := pStrs.push "<dep-path>"
    let pathKey := String.intercalate "∧" pStrs.toList
    let key := s!"{kind}:{pathKey}:{← ppExpr guardProp}"
    let seen ← seenRef.get
    if !seen.contains key then
      seenRef.set (seen.push key)
      accRef.modify (·.push { opExpr, guardProp, pathConds, hasDepPath, kind, code })

  tryCatchRuntimeEx
    (do
      for rule in rules do
        if (← accRef.get).size >= 4 then break
        if let some guardProp ← rule.extractGuard? e then
          addIfNew e guardProp rule.kind rule.code)
    (fun _ => pure ())

  if e.isAppOfArity ``ite 5 then
    let c := e.getArg! 1
    let thenBr := e.getArg! 3
    let elseBr := e.getArg! 4
    collectHazards rules c pathConds hasDepPath seenRef accRef
    if !c.hasLooseBVars then
      collectHazards rules thenBr (pathConds.push c) hasDepPath seenRef accRef
      collectHazards rules elseBr (pathConds.push (mkApp (Lean.mkConst ``Not) c)) hasDepPath seenRef accRef
    else
      collectHazards rules thenBr pathConds true seenRef accRef
      collectHazards rules elseBr pathConds true seenRef accRef
    return

  if e.isAppOfArity ``dite 5 then
    let c := e.getArg! 1
    let thenFn := e.getArg! 3
    let elseFn := e.getArg! 4
    collectHazards rules c pathConds hasDepPath seenRef accRef
    let visitDiteBranch (brFn condProp : Expr) : MetaM Unit := do
      let brBody? : Option Expr :=
        match brFn with
        | .lam _ _ b _ => if !b.hasLooseBVars then some b else none
        | _ => if !brFn.hasLooseBVars then some brFn else none
      if let some b := brBody? then
        if !condProp.hasLooseBVars then
          collectHazards rules b (pathConds.push condProp) hasDepPath seenRef accRef
        else
          collectHazards rules b pathConds true seenRef accRef
    visitDiteBranch thenFn c
    visitDiteBranch elseFn (mkApp (Lean.mkConst ``Not) c)
    return

  match e with
  | .app f a =>
    collectHazards rules f pathConds hasDepPath seenRef accRef
    collectHazards rules a pathConds hasDepPath seenRef accRef
  | .forallE _ d b _ =>
    collectHazards rules d pathConds hasDepPath seenRef accRef
    if !b.hasLooseBVars then
      collectHazards rules b pathConds hasDepPath seenRef accRef
  | .letE _ _ v b _ =>
    collectHazards rules v pathConds hasDepPath seenRef accRef
    collectHazards rules b pathConds hasDepPath seenRef accRef
  | .mdata _ b =>
    collectHazards rules b pathConds hasDepPath seenRef accRef
  | _ => pure ()

/--
Cedar `neverErrors` / PVS TCC-inspired advisory hazard detector for Lean totalized partial operations.
Checks whether `Pre ∧ Path` entails domain-of-definition guards via `.full` solver, and searches for
concrete violation witnesses satisfying `Pre ∧ Path ∧ ¬Guard` without rejecting valid Mathlib conventions.
Returns both legacy strings and structured `DomainHazardItem`s.
-/
def checkJunkValueHazardsStructured (binders : Array Expr) (preExpr : Expr) (fullBody : Expr) :
    TermElabM (Array String × Array DomainHazardItem) := do
  let extra ← customDomainGuardRules.get
  let rules := defaultDomainGuardRules ++ extra
  let seenRef ← IO.mkRef (#[] : Array String)
  let accRef ← IO.mkRef (#[] : Array RawHazard)
  collectHazards rules fullBody #[] false seenRef accRef
  let raw ← accRef.get
  if raw.isEmpty then
    return (#[], #[])

  let mut hazards : Array String := #[]
  let mut items : Array DomainHazardItem := #[]
  for h in raw do
    let opStr := toString (← ppExpr h.opExpr)
    let guardStr := toString (← ppExpr h.guardProp)
    let baseConjuncts : Array Expr :=
      (if preExpr.isConstOf ``True then #[] else #[preExpr]) ++ h.pathConds
    let effPre : Expr := mkAndArray baseConjuncts
    let guardGoal ← mkForallFVars binders (← mkArrow effPre h.guardProp)
    if (← tryProveGoalExpr guardGoal .full).isNone then
      let witOpt ←
        if h.hasDepPath then
          pure none
        else
          let negTarget := mkApp2 (Lean.mkConst ``And) effPre (mkApp (Lean.mkConst ``Not) h.guardProp)
          withConcreteWitnessSearch binders negTarget 0 (fun _ _ _ w => pure (some w))
      match witOpt with
      | some w =>
        hazards := hazards.push s!"[junk-hazard] {h.kind} `{opStr}` violates `{guardStr}` (witness: {w.label})"
        items := items.push {
          operationKind := h.code
          expression := opStr
          requiredCondition := guardStr
          status := "VIOLATED_ON_ASSUMPTIONS"
          witness := some w.assignments
          witnessLabel := some w.label
        }
      | none =>
        hazards := hazards.push s!"[junk-hazard] {h.kind} `{opStr}` has unverified domain obligation `{guardStr}`"
        items := items.push {
          operationKind := h.code
          expression := opStr
          requiredCondition := guardStr
          status := "UNPROVED_FROM_ASSUMPTIONS"
          witness := none
          witnessLabel := none
        }
  return (hazards, items)

/-- String-only compatibility wrapper over `checkJunkValueHazardsStructured`. -/
def checkJunkValueHazards (binders : Array Expr) (preExpr : Expr) (fullBody : Expr) :
    TermElabM (Array String) := do
  return (← checkJunkValueHazardsStructured binders preExpr fullBody).1

end LeanStatDiff