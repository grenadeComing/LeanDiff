import Lean
import LeanStatDiff.MathlibEnv

namespace LeanStatDiff

open Lean Meta

structure ForwardRuleInfo where
  thm : Name
  retHead : Name
  score : Nat
  deriving Inhabited

initialize forwardMap1Cache : IO.Ref (Option (Std.HashMap Name (Array ForwardRuleInfo))) ← IO.mkRef none

private partial def exprSizeBounded (limit : Nat) : Expr → Nat
  | .app f a =>
    let s1 := exprSizeBounded limit f
    if s1 >= limit then limit else min limit (1 + s1 + exprSizeBounded (limit - s1) a)
  | .lam _ t b _ =>
    let s1 := exprSizeBounded limit t
    if s1 >= limit then limit else min limit (1 + s1 + exprSizeBounded (limit - s1) b)
  | .forallE _ t b _ =>
    let s1 := exprSizeBounded limit t
    if s1 >= limit then limit else min limit (1 + s1 + exprSizeBounded (limit - s1) b)
  | _ => 1

private def classifyForwardRule? (n : Name) (ty : Expr) : Option ForwardRuleInfo :=
  let rec go (expCount : Nat) : Expr → Option ForwardRuleInfo
    | .forallE _ _ b bi => go (if bi == .default then expCount + 1 else expCount) b
    | ret =>
      if expCount == 1 && !ret.isAppOf ``Iff then
        let rh := match ret.getAppFn with | .const c _ => c | _ => .anonymous
        let sz := exprSizeBounded 200 ret
        let base :=
          if rh == ``Or || rh == ``LT.lt || rh == ``LE.le then sz
          else if rh == ``Eq || rh == ``Ne || rh == ``Not then 100 + sz
          else 300 + sz
        some { thm := n, retHead := rh, score := base }
      else
        none
  go 0 ty

private def isDefEqBounded (a b : Expr) (hb : Nat := 2000 * 1000) : MetaM Bool :=
  withoutModifyingState do
    tryCatchRuntimeEx
      (withCurrHeartbeats do
        withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := hb }) do
          isDefEq a b)
      (fun _ => return false)

/--
Retrieve unary forward-projection theorem rules whose namespace prefix matches `head`,
ordered by goal-head match first and AST simplicity (`score`) second.
Caches all `env.constants.map₁` rules once per process and scans `env.constants.map₂` live.
-/
def getForwardRulesForHead (head : Name) (goalHead? : Option Name := none) : MetaM (Array Name) := do
  let env ← getEnv
  let map1 ← match ← forwardMap1Cache.get with
    | some m => pure m
    | none =>
      let mut m : Std.HashMap Name (Array ForwardRuleInfo) := {}
      for (n, ci) in env.constants.map₁ do
        if let .thmInfo tv := ci then
          if let .str parent _ := n then
            if !parent.isAnonymous && !n.isInternalDetail then
              if let some info := classifyForwardRule? n tv.type then
                m := m.insert parent ((m.getD parent #[]).push info)
      let mut sortedM : Std.HashMap Name (Array ForwardRuleInfo) := {}
      for (k, arr) in m do
        sortedM := sortedM.insert k (arr.qsort (fun a b => a.score < b.score))
      forwardMap1Cache.set (some sortedM)
      pure sortedM
  let base := map1.getD head #[]
  let extra := env.constants.map₂.foldl (init := (#[] : Array ForwardRuleInfo)) fun acc n ci =>
    match ci with
    | .thmInfo tv =>
      match n with
      | .str parent _ =>
        if parent == head && !n.isInternalDetail && !base.any (·.thm == n) then
          match classifyForwardRule? n tv.type with
          | some info => acc.push info
          | none => acc
        else acc
      | _ => acc
    | _ => acc
  let combined := if extra.isEmpty then base else (base ++ extra).qsort (fun a b => a.score < b.score)
  match goalHead? with
  | some gh =>
    let direct := combined.filter (·.retHead == gh) |>.map (·.thm)
    let rest := combined.filter (·.retHead != gh) |>.map (·.thm)
    return direct ++ rest
  | none =>
    return combined.map (·.thm)

private def isLogicalHead (head : Name) : Bool :=
  head == ``Eq || head == ``Ne || head == ``Not || head == ``And || head == ``Or ||
  head == ``Iff || head == ``Exists || head == ``True || head == ``False ||
  head == ``LT.lt || head == ``LE.le || head == ``GT.gt || head == ``GE.ge

/--
Automatically saturate local `Prop` hypotheses inside `mvarId` using unary forward projections
discovered from Lean's `Environment` (`map₁` cache + `map₂` live declarations), avoiding duplicate facts.
-/
def saturateForwardFacts (mvarId : MVarId) : MetaM MVarId := do
  let goalHead? ← mvarId.withContext do
    let gt ← instantiateMVars (← mvarId.getType)
    match gt.getAppFn with
    | .const c _ => return some c
    | _ => return none
  let origDecls ← mvarId.withContext do
    let mut ds : Array LocalDecl := #[]
    for decl in ← getLCtx do
      if !decl.isImplementationDetail then
        ds := ds.push decl
    pure ds
  let mut knownTypes : Array Expr ← mvarId.withContext do
    let mut ts : Array Expr := #[]
    for d in origDecls do
      let ty ← instantiateMVars d.type
      if ← tryCatchRuntimeEx (isProp ty) (fun _ => pure false) then
        ts := ts.push ty
    pure ts
  let mut curMVar := mvarId
  let mut addedTotal := 0
  for decl in origDecls do
    if addedTotal >= 24 then break
    let ty ← curMVar.withContext do instantiateMVars decl.type
    let isP ← curMVar.withContext do tryCatchRuntimeEx (isProp ty) (fun _ => pure false)
    if isP then
      if let .const head _ := ty.getAppFn then
        if isLogicalHead head then continue
        let rules ← getForwardRulesForHead head goalHead?
        let mut perDecl := 0
        for thm in rules do
          if perDecl >= 12 || addedTotal >= 24 then break
          let cand? ← curMVar.withContext do
            withoutModifyingState do
              tryCatchRuntimeEx
                (withCurrHeartbeats do
                  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 3000 * 1000 }) do
                    let prf ← mkAppM thm #[decl.toExpr]
                    let pTy ← instantiateMVars (← inferType prf)
                    if (← isProp pTy) && !pTy.hasExprMVar && !prf.hasExprMVar && !prf.hasSorry then
                      return some (prf, pTy)
                    return none)
                (fun _ => return none)
          if let some (prf, pTy) := cand? then
            let mut dup := false
            for k in knownTypes do
              if !dup then
                if ← curMVar.withContext (isDefEqBounded k pTy 2000000) then
                  dup := true
            if !dup then
              let (_, nextMVar) ← curMVar.note (Name.mkSimple s!"fwd_{addedTotal}") prf
              curMVar := nextMVar
              knownTypes := knownTypes.push pTy
              addedTotal := addedTotal + 1
              perDecl := perDecl + 1
  return curMVar

private def skipDefEqnConsts : Array Name := #[
  ``Nat, ``Int, ``Rat, ``Real, ``Complex, ``Bool, ``List, ``Option, ``Set, ``Finset,
  ``Subtype, ``Fact, ``True, ``False, ``And, ``Or, ``Not, ``Iff, ``Exists,
  ``Eq, ``Ne, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``Dvd.dvd,
  ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow, ``HMod.hMod,
  ``Neg.neg, ``Inv.inv, ``abs, ``Max.max, ``Min.min,
  ``OfNat.ofNat, ``Nat.cast, ``Int.cast, ``Rat.cast,
  ``Real.sqrt, ``Real.log, ``Real.exp,
  ``Finset.sum, ``Finset.prod, ``Finset.range, ``Finset.Icc, ``deriv,
  ``Set.Ici, ``Set.Iic, ``Set.Icc, ``Set.Ioo
]

private partial def collectCandidateDefs (env : Environment) (e : Expr)
    (seenRef : IO.Ref (Std.HashSet Name)) (accRef : IO.Ref (Array Name)) : MetaM Unit := do
  if (← accRef.get).size >= 8 then return
  match e with
  | .const c _ =>
    if !(← seenRef.get).contains c then
      seenRef.modify (·.insert c)
      if !c.isInternalDetail && !skipDefEqnConsts.contains c &&
         !env.isProjectionFn c && !isStructure env c then
        if !(← isInstance c) then
          if let some (.defnInfo _) := env.find? c then
            accRef.modify (·.push c)
  | .app f a =>
    collectCandidateDefs env f seenRef accRef
    collectCandidateDefs env a seenRef accRef
  | .lam _ t b _ =>
    collectCandidateDefs env t seenRef accRef
    collectCandidateDefs env b seenRef accRef
  | .forallE _ t b _ =>
    collectCandidateDefs env t seenRef accRef
    collectCandidateDefs env b seenRef accRef
  | .letE _ t v b _ =>
    collectCandidateDefs env t seenRef accRef
    collectCandidateDefs env v seenRef accRef
    collectCandidateDefs env b seenRef accRef
  | .mdata _ b =>
    collectCandidateDefs env b seenRef accRef
  | .proj _ _ s =>
    collectCandidateDefs env s seenRef accRef
  | _ => pure ()

/--
Collect equational / applied unfolding theorems for semantic definitions appearing in `e`
(`_apply` theorems for bundled `FunLike` maps such as `Complex.normSq_apply`, otherwise kernel `getEqnsFor?`
on `StrictMono`, `Set.InjOn`, or custom user `def`s), while skipping typeclass instances and structure projections.
-/
def collectDefEqnNames (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let seenRef ← IO.mkRef ({} : Std.HashSet Name)
  let defsRef ← IO.mkRef (#[] : Array Name)
  collectCandidateDefs env e seenRef defsRef
  let defs ← defsRef.get
  let mut eqns : Array Name := #[]
  for d in defs do
    if eqns.size >= 16 then break
    let applyThm := d.appendAfter "_apply"
    if let some (.thmInfo _) := env.find? applyThm then
      if !eqns.contains applyThm then
        eqns := eqns.push applyThm
    else
      let res? ← withoutModifyingState do
        tryCatchRuntimeEx
          (withCurrHeartbeats do
            withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 8000 * 1000 }) do
              getEqnsFor? d)
          (fun _ => return none)
      if let some ns := res? then
        for n in ns do
          if eqns.size < 16 && !eqns.contains n then
            eqns := eqns.push n
  return eqns

end LeanStatDiff
