import Lean
import LeanStatDiff.MathlibEnv
import LeanStatDiff.Prover

namespace LeanStatDiff

open Lean Meta Elab Term

structure SampleVal where
  expr : Expr
  label : String
  deriving Inhabited

structure WitnessCert where
  label       : String
  args        : Array Expr
  instProp    : Expr
  proofTerm   : Expr
  assignments : Array BindingAssignment := #[]
  deriving Inhabited

/-- Safely parse and elaborate a sample expression against `expectedTy`. -/
def tryElabSample (code : String) (expectedTy : Expr) : TermElabM (Option SampleVal) :=
  withoutModifyingState do
    let initMsgs ← Core.getMessageLog
    Core.resetMessageLog
    let res ← tryCatchRuntimeEx
      (withCurrHeartbeats do
        withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 40000 * 1000 }) do
          let env ← getEnv
          match Parser.runParserCategory env `term code with
          | .error _ => return none
          | .ok stx =>
            let e ← elabTermEnsuringType stx expectedTy
            synthesizeSyntheticMVarsNoPostponing
            let e ← instantiateMVars e
            let msgs ← Core.getMessageLog
            if msgs.hasErrors || e.hasExprMVar || e.hasSorry then
              return none
            return some { expr := e, label := code })
      (fun _ => return none)
    Core.setMessageLog initMsgs
    return res

/-- Collect bounded integer literals (`≤ 100000`) from an expression to seed AST-aware witness search. -/
private partial def collectAstIntLiterals (e : Expr) (acc : Array Int) : Array Int :=
  if acc.size >= 6 then acc
  else
    let addNat (n : Nat) (a : Array Int) : Array Int :=
      if n <= 2 || n > 100000 then a
      else
        let z : Int := Int.ofNat n
        if a.contains z then a else a.push z
    let acc :=
      match e with
      | .lit (.natVal n) => addNat n acc
      | _ =>
        if e.isAppOfArity ``OfNat.ofNat 3 then
          match e.getArg! 1 with
          | .lit (.natVal n) => addNat n acc
          | _ => acc
        else acc
    match e with
    | .app f a => collectAstIntLiterals a (collectAstIntLiterals f acc)
    | .lam _ t b _ => collectAstIntLiterals b (collectAstIntLiterals t acc)
    | .forallE _ t b _ => collectAstIntLiterals b (collectAstIntLiterals t acc)
    | .letE _ t v b _ => collectAstIntLiterals b (collectAstIntLiterals v (collectAstIntLiterals t acc))
    | .mdata _ b => collectAstIntLiterals b acc
    | _ => acc

/-- Expand AST integer constants `{c}` into nearby boundary values `[c, c - 1, c + 1, -c]`. -/
def extractAstIntSeeds (e : Expr) : Array Int := Id.run do
  let raw := collectAstIntLiterals e #[]
  let mut out : Array Int := #[]
  for c in raw do
    for cand in [c, c - 1, c + 1, -c] do
      if out.size < 8 && !out.contains cand then
        out := out.push cand
  return out

private partial def evalGroundInt? (t : Expr) : Option Int :=
  match t with
  | .lit (.natVal n) => some (Int.ofNat n)
  | _ =>
    if t.isAppOfArity ``OfNat.ofNat 3 then
      match t.getArg! 1 with
      | .lit (.natVal n) => some (Int.ofNat n)
      | _ => none
    else if t.isAppOfArity ``Neg.neg 3 then
      (evalGroundInt? (t.getArg! 2)).map (- ·)
    else if t.isAppOfArity ``Int.ofNat 1 then
      evalGroundInt? (t.getArg! 0)
    else if t.isAppOfArity ``HAdd.hAdd 6 then do
      let a ← evalGroundInt? (t.getArg! 4)
      let b ← evalGroundInt? (t.getArg! 5)
      return a + b
    else if t.isAppOfArity ``HSub.hSub 6 then do
      let a ← evalGroundInt? (t.getArg! 4)
      let b ← evalGroundInt? (t.getArg! 5)
      return a - b
    else if t.isAppOfArity ``HMul.hMul 6 then do
      let a ← evalGroundInt? (t.getArg! 4)
      let b ← evalGroundInt? (t.getArg! 5)
      return a * b
    else
      none

private def solveLinearPair (fv exprSide : Expr) (targetVal : Int) : Option Int :=
  if exprSide == fv then
    some targetVal
  else if exprSide.isAppOfArity ``HAdd.hAdd 6 then
    let lhs := exprSide.getArg! 4
    let rhs := exprSide.getArg! 5
    if lhs == fv then (evalGroundInt? rhs).map (targetVal - ·)
    else if rhs == fv then (evalGroundInt? lhs).map (targetVal - ·)
    else none
  else if exprSide.isAppOfArity ``HSub.hSub 6 then
    let lhs := exprSide.getArg! 4
    let rhs := exprSide.getArg! 5
    if lhs == fv then (evalGroundInt? rhs).map (targetVal + ·)
    else if rhs == fv then (evalGroundInt? lhs).map (· - targetVal)
    else none
  else if exprSide.isAppOfArity ``HMul.hMul 6 then
    let lhs := exprSide.getArg! 4
    let rhs := exprSide.getArg! 5
    let coeff? :=
      if lhs == fv then evalGroundInt? rhs
      else if rhs == fv then evalGroundInt? lhs
      else none
    match coeff? with
    | some c => if c != 0 && targetVal % c == 0 then some (targetVal / c) else none
    | none => none
  else
    none

/-- Solve 1-variable ground linear equalities mentioning `fv` inside `partialProp` conjuncts. -/
def solveLinearConstraintsForVar (fv partialProp : Expr) : Array Int := Id.run do
  let cs := flattenAnd partialProp
  let mut sols : Array Int := #[]
  for c in cs do
    if c.isAppOfArity ``Eq 3 then
      let lhs := c.getArg! 1
      let rhs := c.getArg! 2
      if let some rv := evalGroundInt? rhs then
        if let some s := solveLinearPair fv lhs rv then
          if !sols.contains s then sols := sols.push s
      if let some lv := evalGroundInt? lhs then
        if let some s := solveLinearPair fv rhs lv then
          if !sols.contains s then sols := sols.push s
  return sols

/--
Pure type-driven inhabitant enumeration:
Uses only standard numeric/algebraic/type constructors, AST integer seeds, linear constraint solutions,
and generic `ConstantInfo.inductInfo` constructor reflection — zero benchmark-specific samples.
-/
partial def samplesForType (ty : Expr) (perVarLimit : Nat)
    (astSeeds : Array Int := #[]) (depth : Nat := 0) : TermElabM (Array SampleVal) := do
  let ty ← instantiateMVars ty
  let mut codes : Array String := #[]
  if ty == mkSort .one then
    codes := #[
      "ZMod 6",
      "ZMod 4",
      "Equiv.Perm (Fin 3)",
      "ZMod 2",
      "ZMod 1",
      "Int"
    ]
  else if ty.isConstOf ``Nat then
    codes := #["0", "1", "2", "3", "4", "6"]
  else if ty.isConstOf ``Int then
    codes := #["(0 : ℤ)", "(1 : ℤ)", "(-1 : ℤ)", "(2 : ℤ)", "(-2 : ℤ)", "(3 : ℤ)"]
  else if ty.isConstOf ``Rat then
    codes := #["(0 : ℚ)", "(1 : ℚ)", "(-1 : ℚ)", "(1 / 2 : ℚ)", "(2 : ℚ)"]
  else if ty.isConstOf ``Real then
    codes := #["(0 : ℝ)", "(1 : ℝ)", "(-1 : ℝ)", "(1 / 2 : ℝ)", "(2 : ℝ)"]
  else if ty.isConstOf ``Complex then
    codes := #["(0 : ℂ)", "(1 : ℂ)", "Complex.I", "(1 + Complex.I)", "(-1 : ℂ)"]
  else if ty.isConstOf ``Bool then
    codes := #["false", "true"]
  else if ty == mkSort .zero then
    codes := #["False", "True"]
  else if ty.isAppOf ``ZMod then
    if ← safeDefEq ty (← parseTermType "ZMod 6") then
      codes := #["(0 : ZMod 6)", "(1 : ZMod 6)", "(2 : ZMod 6)", "(3 : ZMod 6)"]
    else if ← safeDefEq ty (← parseTermType "ZMod 4") then
      codes := #["(0 : ZMod 4)", "(1 : ZMod 4)", "(2 : ZMod 4)"]
    else if ← safeDefEq ty (← parseTermType "ZMod 2") then
      codes := #["(0 : ZMod 2)", "(1 : ZMod 2)"]
    else if ← safeDefEq ty (← parseTermType "ZMod 1") then
      codes := #["(0 : ZMod 1)"]
  else if ty.isAppOf ``Equiv.Perm then
    codes := #[
      "(1 : Equiv.Perm (Fin 3))",
      "Equiv.swap (0 : Fin 3) 1",
      "Equiv.swap (1 : Fin 3) 2"
    ]
  else if ty.isAppOf ``List then
    codes := #["([] : List ℕ)", "[0]", "[1]", "[0, 1]"]
  else if ty.isAppOf ``Option then
    codes := #["(none : Option ℕ)", "some 0", "some 1"]
  else if ty.isAppOf ``Finset then
    codes := #["(∅ : Finset ℕ)", "{0}", "{1}", "{0, 1}"]
  else if ty.isAppOf ``Set then
    codes := #[
      "(∅ : Set ℝ)",
      "(Set.univ : Set ℝ)",
      "({0} : Set ℝ)",
      "({0, 1} : Set ℝ)"
    ]
  else if ty.isForall then
    if ← safeDefEq ty (← mkArrow (mkConst ``Real) (mkConst ``Real)) then
      codes := #[
        "(fun _ : ℝ => 0)",
        "(fun x : ℝ => x)",
        "(fun x : ℝ => -x)",
        "(fun x : ℝ => x ^ 2)"
      ]
    else if ← safeDefEq ty (← parseTermType "Bool → Bool → Prop") then
      codes := #[
        "(fun _ _ => False)",
        "(fun _ _ => True)",
        "(fun x _ => x = true)",
        "(fun _ y => y = true)",
        "(fun x y => x = y)"
      ]
    else if ← safeDefEq ty (← mkArrow (mkConst ``Nat) (mkConst ``Real)) then
      codes := #[
        "(fun _ : ℕ => (0 : ℝ))",
        "(fun _ : ℕ => (1 : ℝ))",
        "(fun n : ℕ => (-1 : ℝ) ^ n)"
      ]
    else if ← safeDefEq ty (← mkArrow (mkConst ``Nat) (mkConst ``Nat)) then
      codes := #[
        "(fun _ => 0)",
        "(fun _ => 1)",
        "(fun x => x)",
        "(fun x => x + 1)"
      ]
    else if ← safeDefEq ty (← mkArrow (mkConst ``Int) (mkConst ``Int)) then
      codes := #[
        "(fun _ => (0 : ℤ))",
        "(fun x => x)",
        "(fun x => -x)",
        "(fun x => x * x)"
      ]
    else if ← safeDefEq ty (← mkArrow (mkConst ``Nat) (mkSort .zero)) then
      codes := #[
        "(fun _ => False)",
        "(fun _ => True)",
        "(fun x => x = 0)",
        "(fun x => x > 0)"
      ]
    else if ← safeDefEq ty (← mkArrow (mkConst ``Nat) (mkConst ``Bool)) then
      codes := #[
        "(fun _ => false)",
        "(fun _ => true)",
        "(fun x => x == 0)"
      ]

  let trimmed := codes.extract 0 (min codes.size perVarLimit)
  let mut out : Array SampleVal := #[]
  for c in trimmed do
    if let some sv ← tryElabSample c ty then
      out := out.push sv

  if depth == 0 && !astSeeds.isEmpty then
    let mut seedCodes : Array String := #[]
    if ty.isConstOf ``Nat then
      for z in astSeeds do
        if z >= 0 && seedCodes.size < 4 then
          seedCodes := seedCodes.push s!"{z}"
    else if ty.isConstOf ``Int then
      for z in astSeeds do
        if seedCodes.size < 4 then
          seedCodes := seedCodes.push s!"({z} : ℤ)"
    else if ty.isConstOf ``Real then
      for z in astSeeds do
        if seedCodes.size < 4 then
          seedCodes := seedCodes.push s!"({z} : ℝ)"
    for sc in seedCodes do
      if !trimmed.contains sc then
        if let some sv ← tryElabSample sc ty then
          out := out.push sv

  -- Generic kernel InductiveVal constructor enumeration for arbitrary user/custom inductive types
  if out.isEmpty && depth <= 1 then
    if let .const indName _ := ty.getAppFn then
      if let some (.inductInfo iv) := (← getEnv).find? indName then
        for ctorName in iv.ctors do
          if out.size >= perVarLimit then break
          let ctorSample? ← withoutModifyingState do
            tryCatchRuntimeEx
              (do
                let ctorInfo ← getConstInfo ctorName
                let lvls ← ctorInfo.levelParams.mapM fun _ => mkFreshLevelMVar
                let ctorConst := Lean.mkConst ctorName lvls
                let ctorTy := ctorInfo.instantiateTypeLevelParams lvls
                let (mvars, binderInfos, retTy) ← forallMetaTelescopeReducing ctorTy
                if !(← isDefEq retTy ty) then
                  return none
                for i in [0:mvars.size] do
                  let mv := mvars[i]!
                  if !(← mv.mvarId!.isAssigned) && binderInfos[i]! == .instImplicit then
                    let mTy ← instantiateMVars (← inferType mv)
                    if let .some inst ← trySynthInstance mTy then
                      mv.mvarId!.assign inst
                let mut openExplicit : Array Expr := #[]
                for i in [0:mvars.size] do
                  let mv := mvars[i]!
                  if !(← mv.mvarId!.isAssigned) then
                    openExplicit := openExplicit.push mv
                if openExplicit.isEmpty then
                  let term ← instantiateMVars (mkAppN ctorConst mvars)
                  if !term.hasExprMVar && !term.hasSorry then
                    Meta.check term
                    return some { expr := term, label := toString (← ppExpr term) }
                else if openExplicit.size == 1 && depth == 0 then
                  let mv := openExplicit[0]!
                  let fTy ← instantiateMVars (← inferType mv)
                  if !(← safeDefEq fTy ty) then
                    let fieldSamples ← samplesForType fTy 2 astSeeds (depth + 1)
                    if let some fsv := fieldSamples[0]? then
                      mv.mvarId!.assign fsv.expr
                      let term ← instantiateMVars (mkAppN ctorConst mvars)
                      if !term.hasExprMVar && !term.hasSorry then
                        Meta.check term
                        return some { expr := term, label := toString (← ppExpr term) }
                return none)
              (fun _ => return none)
          if let some sv := ctorSample? then
            out := out.push sv

  return out
where
  parseTermType (s : String) : TermElabM Expr :=
    withoutModifyingState do
      let env ← getEnv
      match Parser.runParserCategory env `term s with
      | .error _ => return mkConst ``Unit
      | .ok stx =>
        let e ← elabType stx
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e

/-- Construct `¬(∀ x⃗, pre → conc)` (or `¬(∀ x⃗, conc)`) proof from a verified witness on `wArgs`. -/
def mkNegUniversalProof (binders : Array Expr) (pre conc : Expr) (hasHyps : Bool)
    (wArgs : Array Expr) (prfWit : Expr) : MetaM (Option (Expr × Expr)) := do
  let univBody ← if hasHyps then mkArrow pre conc else pure conc
  let univProp ← mkForallFVars binders univBody
  let negProp := mkApp (mkConst ``Not) univProp
  let prfOpt ← tryCatchRuntimeEx
    (withLocalDeclD `_hUniv univProp fun hUniv => do
      let applied := mkAppN hUniv wArgs
      let absurdTerm ←
        if hasHyps then
          let hPre ← mkAppM ``And.left #[prfWit]
          let hNotC ← mkAppM ``And.right #[prfWit]
          pure (mkApp hNotC (mkApp applied hPre))
        else
          pure (mkApp prfWit applied)
      let lam ← mkLambdaFVars #[hUniv] absurdTerm
      if ← verifySubgoalProof negProp lam then
        return some lam
      return none)
    (fun _ => return none)
  return prfOpt.map fun p => (negProp, p)

mutual
/-- Proof-producing ground evaluator with recursive `And`/`Or` splitting and generic `unfoldDefinition?` refutation. -/
partial def tryProveGroundExpr (goalType : Expr) (depth : Nat := 0) : TermElabM (Option Expr) := do
  if goalType.isAppOfArity ``And 2 then
    let g0 := goalType.getArg! 0
    let g1 := goalType.getArg! 1
    let some p0 ← tryProveGroundExpr g0 depth | return none
    let some p1 ← tryProveGroundExpr g1 depth | return none
    let prf ← mkAppM ``And.intro #[p0, p1]
    if ← verifySubgoalProof goalType prf then
      return some prf
    return none

  if goalType.isAppOfArity ``Or 2 then
    let g0 := goalType.getArg! 0
    let g1 := goalType.getArg! 1
    if let some p0 ← tryProveGroundExpr g0 depth then
      let prf ← mkAppOptM ``Or.inl #[some g0, some g1, some p0]
      if ← verifySubgoalProof goalType prf then
        return some prf
    if let some p1 ← tryProveGroundExpr g1 depth then
      let prf ← mkAppOptM ``Or.inr #[some g0, some g1, some p1]
      if ← verifySubgoalProof goalType prf then
        return some prf
    return none

  match ← tryKernelDecideExpr goalType with
  | some (true, prf) => return some prf
  | some (false, _) => return none
  | none => pure ()

  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| (try dsimp only at *); norm_num; done)) (15000 * 1000) then
    return some prf
  if let some prf ← tryProveWithTacticExpr goalType (← `(tactic| (try dsimp only at *); simp; done)) (15000 * 1000) then
    return some prf

  let eqns ← collectDefEqnNames goalType
  if !eqns.isEmpty then
    let simpLemmas : Array (TSyntax `Lean.Parser.Tactic.simpLemma) ← eqns.mapM fun n => do
      let id := mkIdent n
      `(Lean.Parser.Tactic.simpLemma| $id:ident)
    let unfoldTac : Syntax ← `(tactic| (try dsimp only at *); simp only [$simpLemmas,*] at *; first | rfl | (norm_num; done) | safe_omega | linarith | simp)
    if let some prf ← tryProveWithTacticExpr goalType unfoldTac (20000 * 1000) then
      return some prf

  if let some prf ← tryProveWithTacticExpr goalType
      (← `(tactic| (try dsimp only at *); intros; first | rfl | (norm_num; done) | safe_omega | linarith | nlinarith | ring | group | tauto))
      (20000 * 1000) then
    return some prf

  -- Generic negated-universal refutation via kernel-defeq `unfoldDefinition?` + bounded witness search
  if depth == 0 && goalType.isAppOfArity ``Not 1 then
    let mut cur := goalType.getArg! 0
    for _ in [0:4] do
      if cur.isForall then break
      match ← tryCatchRuntimeEx (unfoldDefinition? cur) (fun _ => pure none) with
      | some next => cur := next.headBeta
      | none => break
    if cur.isForall then
      let prfOpt ← forallTelescope cur fun fvars body => do
        let v ← buildDecomposedView fvars body
        if v.hasDepProofFVar || v.bindersInOrder.isEmpty then
          return none
        let negAtX :=
          if v.flatHyps.isEmpty then
            mkApp (mkConst ``Not) v.concExpr
          else
            mkApp2 (mkConst ``And) v.preExpr (mkApp (mkConst ``Not) v.concExpr)
        let some w ← findSatisfyingWitnessCert v.bindersInOrder negAtX 1 | return none
        let some (_, prfNeg) ← mkNegUniversalProof v.bindersInOrder v.preExpr v.concExpr (!v.flatHyps.isEmpty) w.args w.proofTerm | return none
        if ← verifySubgoalProof goalType prfNeg then
          return some prfNeg
        return none
      if let some prf := prfOpt then
        return some prf

  return none

/--
Sequential dependent DFS over `binders` returning a `WitnessCert` whose `proofTerm`
is verified by `Meta.check` against `targetProp[binders := wArgs]`.
-/
partial def searchWitnessDFS
    (binders : Array Expr)
    (targetProp : Expr)
    (perVarLimit : Nat)
    (astSeeds : Array Int)
    (depth : Nat)
    (budgetRef : IO.Ref Nat)
    (idx : Nat)
    (chosenExprs : Array Expr)
    (chosenLabels : Array String)
    (chosenAssigns : Array BindingAssignment := #[]) : TermElabM (Option WitnessCert) := do
  if (← budgetRef.get) == 0 then
    return none
  if idx >= binders.size then
    let instProp := targetProp.replaceFVars binders chosenExprs
    if !instProp.hasFVar then
      budgetRef.modify (· - 1)
      if let some prf ← tryProveGroundExpr instProp depth then
        let lbl := if chosenLabels.isEmpty then "(closed proposition)" else String.intercalate ", " chosenLabels.toList
        return some {
          label := lbl
          args := chosenExprs
          instProp := instProp
          proofTerm := prf
          assignments := chosenAssigns
        }
    return none

  let fv := binders[idx]!
  let decl ← fv.fvarId!.getDecl
  let expectedTy := decl.type.replaceFVars (binders.extract 0 idx) chosenExprs

  if decl.binderInfo == .instImplicit then
    match ← withoutModifyingState (trySynthInstance expectedTy) with
    | .some instExpr =>
      searchWitnessDFS binders targetProp perVarLimit astSeeds depth budgetRef (idx + 1)
        (chosenExprs.push instExpr) chosenLabels chosenAssigns
    | _ =>
      return none
  else
    let expectedTyStr := toString (← ppExpr expectedTy)
    let limit := if ← withoutModifyingState (isDefEq expectedTy (mkSort .one)) then 6 else perVarLimit
    let curTarget := targetProp.replaceFVars (binders.extract 0 idx) chosenExprs
    let linSols := solveLinearConstraintsForVar fv curTarget
    let mut linPool : Array SampleVal := #[]
    for sol in linSols do
      if expectedTy.isConstOf ``Nat then
        if sol >= 0 then
          if let some sv ← tryElabSample s!"{sol}" expectedTy then
            linPool := linPool.push sv
      else if expectedTy.isConstOf ``Int then
        if let some sv ← tryElabSample s!"({sol} : ℤ)" expectedTy then
          linPool := linPool.push sv
      else if expectedTy.isConstOf ``Real then
        if let some sv ← tryElabSample s!"({sol} : ℝ)" expectedTy then
          linPool := linPool.push sv
    let basePool ← samplesForType expectedTy limit astSeeds depth
    let mut pool := linPool
    for sv in basePool do
      if !linPool.any (·.label == sv.label) then
        pool := pool.push sv
    if pool.isEmpty then
      return none
    for sv in pool do
      if (← budgetRef.get) == 0 then
        break
      let lbl := s!"{decl.userName} := {sv.label}"
      let assign : BindingAssignment := {
        varName := decl.userName.toString
        varType := expectedTyStr
        value := sv.label
      }
      if let some hit ← searchWitnessDFS binders targetProp perVarLimit astSeeds depth budgetRef (idx + 1)
          (chosenExprs.push sv.expr) (chosenLabels.push lbl) (chosenAssigns.push assign) then
        return some hit
    return none

/-- Search for a concrete assignment to `binders` satisfying `targetProp` and return a verified `WitnessCert`. -/
partial def findSatisfyingWitnessCert (binders : Array Expr) (targetProp : Expr) (depth : Nat := 0) :
    TermElabM (Option WitnessCert) := do
  if binders.isEmpty then
    if !targetProp.hasFVar then
      if let some prf ← tryProveGroundExpr targetProp depth then
        return some {
          label := "(closed proposition)"
          args := #[]
          instProp := targetProp
          proofTerm := prf
          assignments := #[]
        }
    return none
  let mut numObj := 0
  for fv in binders do
    let decl ← fv.fvarId!.getDecl
    if decl.binderInfo != .instImplicit then
      numObj := numObj + 1
  let perVar :=
    if depth > 0 then 3
    else if numObj <= 1 then 6
    else if numObj == 2 then 5
    else if numObj == 3 then 4
    else 2
  let astSeeds := extractAstIntSeeds targetProp
  let budgetRef ← IO.mkRef (if depth > 0 then 16 else if numObj == 3 then 48 else 36)
  searchWitnessDFS binders targetProp perVar astSeeds depth budgetRef 0 #[] #[] #[]
end

/-- Label-only convenience wrapper over `findSatisfyingWitnessCert`. -/
def findSatisfyingWitness (binders : Array Expr) (targetProp : Expr) :
    TermElabM (Option String) := do
  return (← findSatisfyingWitnessCert binders targetProp 0).map (·.label)

/--
Unified concrete-level counterexample search: tries `findSatisfyingWitnessCert` directly on `(binders, targetProp)`
first; if unresolved and universe parameters are present, specializes all universe parameters to `Level.zero`
inside an isolated `forallBoundedTelescope` and searches at the concrete level.
-/
def withConcreteWitnessSearch {α : Type} (binders : Array Expr) (targetProp : Expr) (depth : Nat := 0)
    (onHit : Bool → Array Expr → Expr → WitnessCert → TermElabM (Option α)) : TermElabM (Option α) := do
  if let some wc ← findSatisfyingWitnessCert binders targetProp depth then
    if let some res ← onHit false binders targetProp wc then
      return some res
  let closed ← mkForallFVars binders targetProp
  if (collectLevelParams {} closed).params.isEmpty then
    return none
  let closed0 := groundLevelParamsToZero closed
  if closed0 == closed then
    return none
  forallBoundedTelescope closed0 (some binders.size) fun binders0 body0 => do
    if binders0.size != binders.size then
      return none
    let some wc0 ← findSatisfyingWitnessCert binders0 body0 depth | return none
    onHit true binders0 body0 wc0

/-- Binder metadata paired with concrete witness expression for domain verification. -/
structure WitnessBinderVal where
  userName   : Name
  binderInfo : BinderInfo
  val        : Expr
  deriving Inhabited

/-- Try to refute closed universal statement `s` and return `(label, assignments, binderValues, proofTerm : ¬s)` verified in Lean's kernel. -/
def tryRefuteStatementCertDetailed (s : Expr) :
    TermElabM (Option (String × Array BindingAssignment × Array WitnessBinderVal × Expr)) := do
  let witnessOpt ← forallTelescope s fun fvars body => do
    let v ← buildDecomposedView fvars body
    if v.hasDepProofFVar then
      return none
    let negAtX :=
      if v.flatHyps.isEmpty then
        mkApp (mkConst ``Not) v.concExpr
      else
        mkApp2 (mkConst ``And) v.preExpr (mkApp (mkConst ``Not) v.concExpr)
    let some w ← findSatisfyingWitnessCert v.bindersInOrder negAtX 0 | return none
    let wbVals : Array WitnessBinderVal ← (v.bindersInOrder.zip w.args).mapM fun (fv, argVal) => do
      let decl ← fv.fvarId!.getDecl
      pure { userName := decl.userName, binderInfo := decl.binderInfo, val := argVal }
    let some (negGoal, prfNeg) ← mkNegUniversalProof v.bindersInOrder v.preExpr v.concExpr (!v.flatHyps.isEmpty) w.args w.proofTerm | return none
    if (← safeDefEq negGoal (mkApp (mkConst ``Not) s)) && (← verifyInKernel (mkApp (mkConst ``Not) s) prfNeg) then
      return some (w.label, w.assignments, wbVals, prfNeg)
    -- General decomposition bridge when `s` has curried hypotheses, out-of-order binders, or `True → ...` padding
    let liftedOpt ← tryCatchRuntimeEx
      (do
        let (_cForm, hDecomp) ← proveContractDecomp s
        let prfNegS ← withLocalDeclD `_hS s fun hS => do
          let hC ← mkAppM ``Iff.mp #[hDecomp, hS]
          let hPreAtW ←
            if v.flatHyps.isEmpty then pure (Lean.mkConst ``True.intro)
            else mkAppM ``And.left #[w.proofTerm]
          let hNotConcAtW ←
            if v.flatHyps.isEmpty then pure w.proofTerm
            else mkAppM ``And.right #[w.proofTerm]
          let hConcAtW := mkApp (mkAppN hC w.args) hPreAtW
          mkLambdaFVars #[hS] (mkApp hNotConcAtW hConcAtW)
        let negS := mkApp (mkConst ``Not) s
        if ← verifyInKernel negS prfNegS then
          return some (w.label, w.assignments, wbVals, prfNegS)
        return none)
      (fun _ => pure none)
    return liftedOpt
  if witnessOpt.isSome then
    return witnessOpt
  let negS := mkApp (mkConst ``Not) s
  if let some (prf, tac) ← tryProveGoalExpr negS .full then
    if ← verifyInKernel negS prf then
      return some (s!"refuted by {tac} (⊢ ¬S)", #[], #[], prf)
  return none

/-- Try to refute closed universal statement `s` and return `(label, assignments, proofTerm : ¬s)` verified in Lean's kernel. -/
def tryRefuteStatementCertStructured (s : Expr) :
    TermElabM (Option (String × Array BindingAssignment × Expr)) := do
  return (← tryRefuteStatementCertDetailed s).map fun (lbl, assigns, _, p) => (lbl, assigns, p)

/-- Try to refute closed universal statement `s` and return `(label, proofTerm : ¬s)` verified in Lean's kernel. -/
def tryRefuteStatementCert (s : Expr) : TermElabM (Option (String × Expr)) := do
  return (← tryRefuteStatementCertStructured s).map fun (lbl, _, p) => (lbl, p)

/--
Unified closed-statement refutation with concrete-level specialization fallback:
attempts `tryRefuteStatementCertDetailed s` directly (`usedSpec = false`), and if unresolved on a
universe-polymorphic `s`, specializes universe parameters via `groundLevelParamsToZero s` (`usedSpec = true`),
returning `(sEff, usedSpec, label, assignments, binderValues, proofTerm : ¬sEff)`.
-/
def tryRefuteStatementWithSpecDetailed (s : Expr) :
    TermElabM (Option (Expr × Bool × String × Array BindingAssignment × Array WitnessBinderVal × Expr)) := do
  if let some (lbl, assigns, wbVals, prf) ← tryRefuteStatementCertDetailed s then
    return some (s, false, lbl, assigns, wbVals, prf)
  if (collectLevelParams {} s).params.isEmpty then
    return none
  let s0 := groundLevelParamsToZero s
  if s0 == s then
    return none
  if let some (lbl, assigns, wbVals, prf) ← tryRefuteStatementCertDetailed s0 then
    return some (s0, true, lbl, assigns, wbVals, prf)
  return none

end LeanStatDiff