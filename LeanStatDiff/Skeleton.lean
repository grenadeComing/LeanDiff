import Lean
import LeanStatDiff.Types
import LeanStatDiff.Prover

namespace LeanStatDiff

open Lean Meta Elab Tactic Term

/-- Canonicalize `>` to `<`, `≥` to `≤`, and `≠` to `¬(_ = _)` so equivalent atomic comparisons share relation heads. -/
private def canonicalizeComparisons (e : Expr) : MetaM Expr := do
  Core.transform e (post := fun sub => do
    if sub.isAppOfArity ``GT.gt 4 then
      let lvls := sub.getAppFn.constLevels!
      return .done (mkApp4 (mkConst ``LT.lt lvls) (sub.getArg! 0) (sub.getArg! 1) (sub.getArg! 3) (sub.getArg! 2))
    if sub.isAppOfArity ``GE.ge 4 then
      let lvls := sub.getAppFn.constLevels!
      return .done (mkApp4 (mkConst ``LE.le lvls) (sub.getArg! 0) (sub.getArg! 1) (sub.getArg! 3) (sub.getArg! 2))
    if sub.isAppOfArity ``Ne 3 then
      let lvls := sub.getAppFn.constLevels!
      return .done (mkApp (mkConst ``Not) (mkApp3 (mkConst ``Eq lvls) (sub.getArg! 0) (sub.getArg! 1) (sub.getArg! 2)))
    return .continue)

/-- Extract the 2-argument relation key `(head, relType)` from an atomic comparison if it has no loose bvars. -/
private def extractRelationHead? (sub : Expr) : MetaM (Option (Expr × Expr)) := do
  let relHead? : Option Expr :=
    if sub.isAppOfArity ``LT.lt 4 || sub.isAppOfArity ``LE.le 4 || sub.isAppOfArity ``Dvd.dvd 4 then
      some sub.appFn!.appFn!
    else if sub.isAppOfArity ``Eq 3 then
      some sub.appFn!.appFn!
    else
      none
  match relHead? with
  | none => return none
  | some h =>
    if h.hasLooseBVars || h.hasExprMVar then
      return none
    let ty ← inferType h
    if ty.hasLooseBVars || ty.hasExprMVar then
      return none
    return some (h, ty)

/-- Collect distinct relation heads across `e1` and `e2`. -/
private partial def collectRelationHeads (e : Expr) (accRef : IO.Ref (Array (Expr × Expr))) : MetaM Unit := do
  if (← accRef.get).size >= 6 then return
  if let some (h, ty) ← extractRelationHead? e then
    let cur ← accRef.get
    let mut found := false
    for (existing, _) in cur do
      if !found then
        if ← safeDefEq existing h then
          found := true
    if !found then
      accRef.modify (·.push (h, ty))
  match e with
  | .app f a =>
    collectRelationHeads f accRef
    collectRelationHeads a accRef
  | .lam _ t b _ =>
    collectRelationHeads t accRef
    collectRelationHeads b accRef
  | .forallE _ t b _ =>
    collectRelationHeads t accRef
    collectRelationHeads b accRef
  | .letE _ t v b _ =>
    collectRelationHeads t accRef
    collectRelationHeads v accRef
    collectRelationHeads b accRef
  | .mdata _ b =>
    collectRelationHeads b accRef
  | _ => pure ()

/-- Replace collected concrete relation heads with fresh uninterpreted `fvar`s `relVars`. -/
private def abstractRelations (e : Expr) (heads : Array Expr) (relVars : Array Expr) : MetaM Expr := do
  Core.transform e (post := fun sub => do
    if let some (h, _) ← extractRelationHead? sub then
      for i in [0:heads.size] do
        if ← safeDefEq h heads[i]! then
          let arg0 := sub.appFn!.appArg!
          let arg1 := sub.appArg!
          return .done (mkApp2 relVars[i]! arg0 arg1)
    return .continue)

/-- Allocate `relVars` for `heads[idx..]` recursively via `withLocalDeclD` and run `cont`. -/
private partial def withAbstractRelVars (heads : Array (Expr × Expr)) (idx : Nat)
    (acc : Array Expr) (cont : Array Expr → TermElabM α) : TermElabM α := do
  if idx >= heads.size then
    cont acc
  else
    let (_, ty) := heads[idx]!
    withLocalDeclD (Name.mkSimple s!"R_{idx}") ty fun rVar =>
      withAbstractRelVars heads (idx + 1) (acc.push rVar) cont

/--
Cedar `SymCC`-inspired uninterpreted predicate abstraction for first-order quantifier reasoning.
Abstracts concrete comparisons (`<`, `≤`, `=`, `∣`) into uninterpreted relation variables `Rᵢ`,
proves pure FOL equivalence or one-way implication over `R⃗`, instantiates `R⃗` back to concrete `heads`,
and returns `(verdict, certKind, concreteGoalOnS1S2, concretePrf)` verified in the synchronous kernel.
Note: Under classical logic, one-way skeleton implication proves only `IMPLIES_*_ONLY`, never strict subsumption.
-/
def checkFirstOrderSkeletonCert (s1 s2 : Expr) :
    TermElabM (Option (Verdict × String × Expr × Expr)) :=
  tryCatchRuntimeEx
    (withCurrHeartbeats do
      withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := 120000 * 1000 }) do
        let n1 ← canonicalizeComparisons s1
        let n2 ← canonicalizeComparisons s2
        let headsRef ← IO.mkRef (#[] : Array (Expr × Expr))
        collectRelationHeads n1 headsRef
        collectRelationHeads n2 headsRef
        let headPairs ← headsRef.get
        if headPairs.isEmpty then
          return none

        let pureLogicTac ← `(tactic| intros; first | tauto | aesop (config := { enableSimp := false }))
        let heads := headPairs.map (·.1)

        withAbstractRelVars headPairs 0 #[] fun relVars => do
          let s1Abs ← abstractRelations n1 heads relVars
          let s2Abs ← abstractRelations n2 heads relVars

          let s1TautGoal ← mkForallFVars relVars s1Abs
          let s2TautGoal ← mkForallFVars relVars s2Abs
          let s1Taut := (← tryProveWithTacticExpr s1TautGoal pureLogicTac (40000 * 1000)).isSome
          let s2Taut := (← tryProveWithTacticExpr s2TautGoal pureLogicTac (40000 * 1000)).isSome
          if s1Taut && s2Taut then
            return none

          let imp12Goal ← mkForallFVars relVars (← mkArrow s1Abs s2Abs)
          let imp21Goal ← mkForallFVars relVars (← mkArrow s2Abs s1Abs)
          let prf12? ← tryProveWithTacticExpr imp12Goal pureLogicTac (45000 * 1000)
          let prf21? ← tryProveWithTacticExpr imp21Goal pureLogicTac (45000 * 1000)

          match prf12?, prf21? with
          | some prf12, some prf21 =>
            let iffAbsGoal ← mkForallFVars relVars (mkApp2 (mkConst ``Iff) s1Abs s2Abs)
            let iffGoal := mkApp2 (mkConst ``Iff) s1 s2
            if let some prfIff ← tryProveWithTacticExpr iffAbsGoal pureLogicTac (45000 * 1000) then
              let p := mkAppN prfIff heads
              if ← verifyInKernel iffGoal p then
                return some (Verdict.equivalent, "skeleton_fol_equiv", iffGoal, p)
            let p12 := mkAppN prf12 heads
            let p21 := mkAppN prf21 heads
            let combPrf ← mkAppM ``Iff.intro #[p12, p21]
            if ← verifyInKernel iffGoal combPrf then
              return some (Verdict.equivalent, "skeleton_fol_equiv", iffGoal, combPrf)
            return none
          | some prf12, none =>
            if !s2Taut then
              let impGoal ← mkArrow s1 s2
              let p := mkAppN prf12 heads
              if ← verifyInKernel impGoal p then
                return some (Verdict.impliesLeftOnly, "skeleton_fol_imp", impGoal, p)
            return none
          | none, some prf21 =>
            if !s1Taut then
              let impGoal ← mkArrow s2 s1
              let p := mkAppN prf21 heads
              if ← verifyInKernel impGoal p then
                return some (Verdict.impliesRightOnly, "skeleton_fol_imp", impGoal, p)
            return none
          | none, none =>
            return none)
    (fun _ => return none)

/-- Legacy verdict-only wrapper over `checkFirstOrderSkeletonCert`. -/
def checkFirstOrderSkeleton (s1 s2 : Expr) : TermElabM (Option Verdict) := do
  return (← checkFirstOrderSkeletonCert s1 s2).map (·.1)

end LeanStatDiff