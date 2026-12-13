import Lean
import LeanStatDiff.Types
import LeanStatDiff.Cert
import LeanStatDiff.Canonicalize
import LeanStatDiff.Decompose
import LeanStatDiff.Prover
import LeanStatDiff.Counterexample
import LeanStatDiff.Reconstruct

namespace LeanStatDiff

open Lean Meta Elab Tactic Term

/-! ## Zero-`sorry` Verified CIC Residual Rewrite Combinators -/

theorem res_or_elim_left (A B : Prop) (hNotA : ¬A) : (A ∨ B) ↔ B :=
  ⟨fun h => h.elim (fun hA => absurd hA hNotA) id, Or.inr⟩

theorem res_or_elim_right (A B : Prop) (hNotB : ¬B) : (A ∨ B) ↔ A :=
  ⟨fun h => h.elim id (fun hB => absurd hB hNotB), Or.inl⟩

theorem res_true_and_iff (Q : Prop) : (True ∧ Q) ↔ Q :=
  ⟨And.right, fun h => ⟨True.intro, h⟩⟩

theorem res_and_true_iff (P : Prop) : (P ∧ True) ↔ P :=
  ⟨And.left, fun h => ⟨h, True.intro⟩⟩

theorem res_true_imp_iff (Q : Prop) : (True → Q) ↔ Q :=
  ⟨fun h => h True.intro, fun h _ => h⟩

theorem res_true_iff_eqv (Q : Prop) : (True ↔ Q) ↔ Q :=
  ⟨fun h => h.mp True.intro, fun h => ⟨fun _ => h, fun _ => True.intro⟩⟩

theorem res_iff_true_eqv (P : Prop) : (P ↔ True) ↔ P :=
  ⟨fun h => h.mpr True.intro, fun h => ⟨fun _ => True.intro, fun _ => h⟩⟩

theorem res_true_iff_of_true (A : Prop) (h : A) : A ↔ True :=
  ⟨fun _ => True.intro, fun _ => h⟩

theorem res_imp_of_true_ante (C R : Prop) (hC : C) : (C → R) ↔ R :=
  ⟨fun h => h hC, fun h _ => h⟩

theorem res_imp_true_iff (P : Prop) : (P → True) ↔ True :=
  ⟨fun _ => True.intro, fun _ _ => True.intro⟩

theorem res_cancel_shared_and (C₁ C₂ D₁ D₂ : Prop) (hC : C₁ ↔ C₂) :
    ((C₁ ∧ D₁) ↔ (C₂ ∧ D₂)) ↔ (C₁ → (D₁ ↔ D₂)) := by
  constructor
  · intro h h1
    constructor
    · intro d1; exact (h.mp ⟨h1, d1⟩).2
    · intro d2; exact (h.mpr ⟨hC.mp h1, d2⟩).2
  · intro h
    constructor
    · rintro ⟨h1, d1⟩; exact ⟨hC.mp h1, (h h1).mp d1⟩
    · rintro ⟨h2, d2⟩; exact ⟨hC.mpr h2, (h (hC.mpr h2)).mpr d2⟩

theorem res_imp_congr_under_pre (P₁ P₂ Q₁ Q₂ : Prop) (hP : P₁ ↔ P₂) :
    ((P₁ → Q₁) ↔ (P₂ → Q₂)) ↔ (P₁ → (Q₁ ↔ Q₂)) := by
  constructor
  · intro h p1
    constructor
    · intro q1; exact (h.mp (fun _ => q1)) (hP.mp p1)
    · intro q2; exact (h.mpr (fun _ => q2)) p1
  · intro h
    constructor
    · intro h1 p2; exact (h (hP.mpr p2)).mp (h1 (hP.mpr p2))
    · intro h2 p1; exact (h p1).mpr (h2 (hP.mp p1))

theorem res_forall_congr {α : Sort u} (P Q : α → Prop) (h : ∀ x, P x ↔ Q x) :
    (∀ x, P x) ↔ (∀ x, Q x) :=
  ⟨fun hP x => (h x).mp (hP x), fun hQ x => (h x).mpr (hQ x)⟩

theorem res_forall_true {α : Sort u} : (∀ _ : α, True) ↔ True :=
  ⟨fun _ => True.intro, fun _ _ => True.intro⟩

theorem res_drop_unused_forall (α : Sort u) [Nonempty α] (P : Prop) : (∀ _ : α, P) ↔ P :=
  ⟨fun h => Nonempty.elim ‹Nonempty α› h, fun h _ => h⟩

theorem res_drop_inhabited_guard (α : Sort u) (Q : α → Prop) (P : Prop) (w : α) (hw : Q w) :
    (∀ x : α, Q x → P) ↔ P :=
  ⟨fun h => h w hw, fun h _ _ => h⟩

theorem res_contract_to_imp_iff (P₁ P₂ Q₁ Q₂ : Prop) (hP : P₁ ↔ P₂) (hQ : Q₁ ↔ Q₂) :
    (P₁ → Q₁) ↔ (P₂ → Q₂) :=
  ⟨fun h p2 => hQ.mp (h (hP.mpr p2)), fun h p1 => hQ.mpr (h (hP.mp p1))⟩

theorem res_congr_eq_to_iff {α : Sort u} (F : α → Prop) {a b : α} (h : a = b) :
    F a ↔ F b :=
  h ▸ Iff.rfl

theorem res_not_congr {A B : Prop} (h : A ↔ B) : (¬A) ↔ (¬B) :=
  not_congr h

theorem res_exists_congr {α : Sort u} (P Q : α → Prop) (h : ∀ x, P x ↔ Q x) :
    (∃ x, P x) ↔ (∃ x, Q x) :=
  exists_congr h

theorem res_and_congr {A₁ A₂ B₁ B₂ : Prop} (hA : A₁ ↔ A₂) (hB : B₁ ↔ B₂) :
    (A₁ ∧ B₁) ↔ (A₂ ∧ B₂) :=
  and_congr hA hB

theorem res_or_congr {A₁ A₂ B₁ B₂ : Prop} (hA : A₁ ↔ A₂) (hB : B₁ ↔ B₂) :
    (A₁ ∨ B₁) ↔ (A₂ ∨ B₂) :=
  or_congr hA hB

theorem res_iff_of_right_imp (S₁ S₂ R : Prop) (h21 : S₂ → S₁) (h12 : R → (S₁ → S₂)) :
    R → (S₁ ↔ S₂) :=
  fun hR => ⟨h12 hR, h21⟩

theorem res_iff_of_left_imp (S₁ S₂ R : Prop) (h12 : S₁ → S₂) (h21 : R → (S₂ → S₁)) :
    R → (S₁ ↔ S₂) :=
  fun hR => ⟨h12, h21 hR⟩

theorem res_imp_iff_refl_true (P₁ P₂ Q₁ Q₂ : Prop) (hPre : P₂ → P₁) (hConc : Q₁ ↔ Q₂) :
    (P₁ → Q₁) → (P₂ → Q₂) :=
  fun h p2 => hConc.mp (h (hPre p2))

theorem res_drop_imp_guard (P R : Prop) : R → (P → R) :=
  fun hR _ => hR

/-! ## Explicit Finite Rule Table (`docs/RESIDUAL_SPEC.md` §3) -/

inductive RuleProgress where
  | traversal
  | elimination
  deriving Repr, BEq, DecidableEq, Inhabited

inductive RuleId where
  | rForallCongr
  | rExistsCongr
  | rAndCongr
  | rOrCongr
  | rNotCongr
  | rUnitNorm
  | rPruneRefutedDisjunct
  | rCancelEquivComponent
  | rCancelSharedConjunct
  | rFactorSharedPremise
  | rDropProvableGuard
  | rDropUnusedNonemptyBinder
  | rDropWitnessedGuardBinder
  | rPeelImpCongr
  | rPeelForall
  | rPeelExists
  | rPeelAnd
  | rPeelOr
  | rPeelNot
  | rSelectAlignmentBranch
  | rOneWayCompletion
  | rDropSharedPremiseGuard
  | rPeelPredCongr
  | rPeelTermCongr
  deriving Repr, BEq, DecidableEq, Inhabited

def RuleId.toCode : RuleId → String
  | .rForallCongr               => "R_FORALL_CONGR"
  | .rExistsCongr               => "R_EXISTS_CONGR"
  | .rAndCongr                  => "R_AND_CONGR"
  | .rOrCongr                   => "R_OR_CONGR"
  | .rNotCongr                  => "R_NOT_CONGR"
  | .rUnitNorm                  => "R_UNIT_NORM"
  | .rPruneRefutedDisjunct      => "R_PRUNE_REFUTED_DISJUNCT"
  | .rCancelEquivComponent      => "R_CANCEL_EQUIV_COMPONENT"
  | .rCancelSharedConjunct      => "R_CANCEL_SHARED_CONJUNCT"
  | .rFactorSharedPremise       => "R_FACTOR_SHARED_PREMISE"
  | .rDropProvableGuard         => "R_DROP_PROVABLE_GUARD"
  | .rDropUnusedNonemptyBinder  => "R_DROP_UNUSED_NONEMPTY_BINDER"
  | .rDropWitnessedGuardBinder  => "R_DROP_WITNESSED_GUARD_BINDER"
  | .rPeelImpCongr              => "R_PEEL_IMP_CONGR"
  | .rPeelForall                => "R_PEEL_FORALL"
  | .rPeelExists                => "R_PEEL_EXISTS"
  | .rPeelAnd                   => "R_PEEL_AND"
  | .rPeelOr                    => "R_PEEL_OR"
  | .rPeelNot                   => "R_PEEL_NOT"
  | .rSelectAlignmentBranch     => "R_SELECT_ALIGNMENT_BRANCH"
  | .rOneWayCompletion          => "R_ONE_WAY_COMPLETION"
  | .rDropSharedPremiseGuard    => "R_DROP_SHARED_PREMISE_GUARD"
  | .rPeelPredCongr             => "R_PEEL_PRED_CONGR"
  | .rPeelTermCongr             => "R_PEEL_TERM_CONGR"

/-- 1-to-1 specification table mapping each `RuleId` to `(exactness, progress, lemmaName)`. -/
def RuleId.spec : RuleId → (ResidualExactness × RuleProgress × Name)
  | .rForallCongr               => (.exact, .traversal,   ``res_forall_congr)
  | .rExistsCongr               => (.exact, .traversal,   ``res_exists_congr)
  | .rAndCongr                  => (.exact, .traversal,   ``res_and_congr)
  | .rOrCongr                   => (.exact, .traversal,   ``res_or_congr)
  | .rNotCongr                  => (.exact, .traversal,   ``res_not_congr)
  | .rUnitNorm                  => (.exact, .traversal,   ``res_true_imp_iff)
  | .rPruneRefutedDisjunct      => (.exact, .elimination, ``res_or_elim_left)
  | .rCancelEquivComponent      => (.exact, .elimination, ``res_true_iff_of_true)
  | .rCancelSharedConjunct      => (.exact, .elimination, ``res_cancel_shared_and)
  | .rFactorSharedPremise       => (.exact, .elimination, ``res_imp_congr_under_pre)
  | .rDropProvableGuard         => (.exact, .elimination, ``res_imp_of_true_ante)
  | .rDropUnusedNonemptyBinder  => (.exact, .elimination, ``res_drop_unused_forall)
  | .rDropWitnessedGuardBinder  => (.exact, .elimination, ``res_drop_inhabited_guard)
  | .rPeelImpCongr              => (.lossy, .traversal,   ``res_contract_to_imp_iff)
  | .rPeelForall                => (.lossy, .traversal,   ``res_forall_congr)
  | .rPeelExists                => (.lossy, .traversal,   ``res_exists_congr)
  | .rPeelAnd                   => (.lossy, .traversal,   ``res_and_congr)
  | .rPeelOr                    => (.lossy, .traversal,   ``res_or_congr)
  | .rPeelNot                   => (.lossy, .traversal,   ``res_not_congr)
  | .rSelectAlignmentBranch     => (.lossy, .traversal,   ``Or.inl)
  | .rOneWayCompletion          => (.lossy, .elimination, ``res_iff_of_right_imp)
  | .rDropSharedPremiseGuard    => (.lossy, .elimination, ``res_drop_imp_guard)
  | .rPeelPredCongr             => (.lossy, .elimination, ``res_congr_eq_to_iff)
  | .rPeelTermCongr             => (.lossy, .elimination, ``congrArg)

private def allRulesList : List RuleId := [
  .rForallCongr, .rExistsCongr, .rAndCongr, .rOrCongr, .rNotCongr, .rUnitNorm,
  .rPruneRefutedDisjunct, .rCancelEquivComponent, .rCancelSharedConjunct,
  .rFactorSharedPremise, .rDropProvableGuard, .rDropUnusedNonemptyBinder, .rDropWitnessedGuardBinder,
  .rPeelImpCongr, .rPeelForall, .rPeelExists, .rPeelAnd, .rPeelOr, .rPeelNot,
  .rSelectAlignmentBranch, .rOneWayCompletion, .rDropSharedPremiseGuard, .rPeelPredCongr, .rPeelTermCongr
]

private def ruleByCode? (code : String) : Option RuleId :=
  allRulesList.find? (fun r => r.toCode == code)

private def hasEliminationRule (trace : Array RuleId) : Bool :=
  trace.any fun r => r.spec.2.1 == .elimination

private def allExactRules (trace : Array RuleId) : Bool :=
  trace.all fun r => r.spec.1 == .exact

private def checkResidualExactnessInvariant (rr : ResidualReduction) : Bool := Id.run do
  if rr.status != .reduced then
    return rr.exactness.isNone && rr.compactLossyStmt.isNone
  let parsed := rr.opsApplied.filterMap ruleByCode?
  if parsed.size != rr.opsApplied.size || parsed.isEmpty then
    return false
  if !hasEliminationRule parsed || !rr.sufficiencyCert.isSome then
    return false
  let derivedExact := rr.alignmentComplete && allExactRules parsed
  let exactOk :=
    (rr.exactness == some .exact) == derivedExact &&
    (rr.exactness == some .lossy) == !derivedExact &&
    rr.exactTargetCert.isSome == derivedExact
  if !exactOk then
    return false
  if rr.compactLossyStmt.isSome then
    if rr.exactness != some .exact || !rr.compactLossyCert.isSome || !rr.compactLossyAstNodes.isSome then
      return false
    let cParsed := rr.compactLossyOps.filterMap ruleByCode?
    if cParsed.size != rr.compactLossyOps.size || cParsed.isEmpty then
      return false
    if !hasEliminationRule cParsed || (rr.alignmentComplete && allExactRules cParsed) then
      return false
  let refStatusOk :=
    match rr.refuteStatus with
    | none => !rr.refuted && !rr.exactRefuteCert.isSome
    | some "REFUTED_IN_DOMAIN" => rr.refuted && rr.exactness == some .exact && rr.exactRefuteCert.isSome
    | some "REFUTED_OFF_DOMAIN" => !rr.refuted && rr.exactness == some .exact && rr.exactRefuteCert.isSome
    | some _ => false
  return refStatusOk

private def traceToCodes (trace : Array RuleId) : Array String := Id.run do
  let mut out : Array String := #[]
  for r in trace do
    let c := r.toCode
    if !out.contains c then
      out := out.push c
  return out

/-! ## AST Size Metric, Smart Constructors, & General Helpers -/

/-- Structural AST node count for the strict size reduction gate (`docs/RESIDUAL_SPEC.md` §1). -/
partial def resAstSize : Expr → Nat
  | .app f a        => 1 + resAstSize f + resAstSize a
  | .lam _ d b _    => 1 + resAstSize d + resAstSize b
  | .forallE _ d b _ => 1 + resAstSize d + resAstSize b
  | .letE _ t v b _ => 1 + resAstSize t + resAstSize v + resAstSize b
  | .mdata _ b      => resAstSize b
  | .proj _ _ s     => 1 + resAstSize s
  | _               => 1

private def mkIffExpr (a b : Expr) : Expr :=
  mkApp2 (Lean.mkConst ``Iff) a b

private def mkAndExpr (a b : Expr) : Expr :=
  mkApp2 (Lean.mkConst ``And) a b

private def mkOrExpr (a b : Expr) : Expr :=
  mkApp2 (Lean.mkConst ``Or) a b

/-- Unit-normal implication constructor preventing `True → Q` or `P → True` wrappers. -/
private def mkImpSmart (ante body : Expr) : MetaM Expr := do
  if ante.isConstOf ``True then return body
  if body.isConstOf ``True then return Lean.mkConst ``True
  mkArrow ante body

private def mkEqWithType (_ty lhs rhs : Expr) : MetaM Expr :=
  mkEq lhs rhs

/-- Run `act` in an isolated backtrackable state catching both Lean errors and runtime/heartbeat exceptions. -/
private def safeTry {α : Type} (act : TermElabM (Option α)) : TermElabM (Option α) :=
  withoutModifyingState do
    try
      tryCatchRuntimeEx act (fun _ => pure none)
    catch _ =>
      pure none

private def safeTryBool (act : TermElabM Bool) : TermElabM Bool :=
  withoutModifyingState do
    try
      tryCatchRuntimeEx act (fun _ => pure false)
    catch _ =>
      pure false

private def tryProveLocalGoal (goal : Expr) (_allowExact : Bool := false) :
    TermElabM (Option Expr) := do
  if ← withoutModifyingState (isDefEq goal (Lean.mkConst ``True)) then
    return some (Lean.mkConst ``True.intro)
  if let some p ← tryProveWithTacticExpr goal
      (← `(tactic| intros; first | rfl | exact Iff.rfl | tauto | safe_omega | (constructor <;> (intro h; first | exact h | exact h.symm | tauto | safe_omega))))
      (8000 * 1000) then
    return some p
  return none

private def tryProveIff (lhs rhs : Expr) (allowExact : Bool := false) : TermElabM (Option Expr) := do
  if ← safeDefEq lhs rhs then
    return some (mkApp (Lean.mkConst ``Iff.refl) lhs)
  tryProveLocalGoal (mkIffExpr lhs rhs) allowExact

/-- Collect minimal ordered prefix-closed subset of `binders` referenced by `targets`. -/
private def collectNeededBinders (binders : Array Expr) (targets : Array Expr) : MetaM (Array Expr) := do
  let mut needed : Std.HashSet FVarId := {}
  for fv in binders do
    if targets.any (·.containsFVar fv.fvarId!) then
      needed := needed.insert fv.fvarId!
  let mut idx := binders.size
  while idx > 0 do
    idx := idx - 1
    let fv := binders[idx]!
    if needed.contains fv.fvarId! then
      let ty ← instantiateMVars (← inferType fv)
      for j in [0:idx] do
        let dep := binders[j]!
        if ty.containsFVar dep.fvarId! then
          needed := needed.insert dep.fvarId!
  return binders.filter fun fv => needed.contains fv.fvarId!

/-- Restrict `LocalContext` and `LocalInstances` to `binders` and their transitive dependencies (excludes `hypVars`). -/
private def withBindersOnlyLCtx {α : Type} (binders : Array Expr) (act : TermElabM α) :
    TermElabM α := do
  let lctx ← getLCtx
  let mut needed : Std.HashSet FVarId := {}
  for fv in binders do
    needed := needed.insert fv.fvarId!
  let decls := lctx.foldl (init := #[]) fun acc d => acc.push d
  let mut i := decls.size
  while i > 0 do
    i := i - 1
    let d := decls[i]!
    if needed.contains d.fvarId then
      for j in [0:i] do
        let prev := decls[j]!
        if d.type.containsFVar prev.fvarId then
          needed := needed.insert prev.fvarId
        if let some v := d.value? then
          if v.containsFVar prev.fvarId then
            needed := needed.insert prev.fvarId
  let mut cleanLCtx : LocalContext := {}
  for d in decls do
    if needed.contains d.fvarId then
      cleanLCtx := cleanLCtx.addDecl d
  let cleanInsts := (← getLocalInstances).filter fun li => needed.contains li.fvar.fvarId!
  withLCtx cleanLCtx cleanInsts act

/-- Collect leading non-dependent propositional premises (`none` if none or if any proof term is depended upon). -/
private def collectLeadingNonDepPropPremises (e : Expr) : TermElabM (Option (Array Expr × Expr)) := do
  let mut cur := e
  let mut atoms : Array Expr := #[]
  let mut sawPropArrow := false
  while cur.isForall do
    let dom := cur.bindingDomain!
    if !(← safeTryBool (isProp dom)) then
      break
    if cur.bindingBody!.hasLooseBVars then
      return none
    sawPropArrow := true
    atoms := atoms ++ flattenAnd dom
    cur := cur.bindingBody!
  if !sawPropArrow then
    return none
  if atoms.isEmpty then
    atoms := #[Lean.mkConst ``True]
  return some (atoms, cur)

/--
If `rExpr` is a quantified biconditional `∀ binders, LHS ↔ RHS`, export standalone Lean theorem declarations
`(theorem res_lhs : ∀ binders, LHS := sorry, theorem res_rhs : ∀ binders, RHS := sorry)` for external `BEq+`.
-/
private def extractBeqTheoremPair? (rExpr : Expr) : MetaM (Option (String × String)) := do
  forallTelescope rExpr fun fvars body => do
    if !body.isAppOfArity ``Iff 2 then
      return none
    let lhsFull ← mkForallFVars fvars (body.getArg! 0)
    let rhsFull ← mkForallFVars fvars (body.getArg! 1)
    let lhsStr := toString (← ppExpr lhsFull)
    let rhsStr := toString (← ppExpr rhsFull)
    return some (s!"theorem res_lhs : {lhsStr} := sorry", s!"theorem res_rhs : {rhsStr} := sorry")

/-! ## Exact Alignment-Level Residual Simplification -/

private def proveAndRearrange (orig reordered : Expr) : TermElabM (Option Expr) := do
  tryProveWithTacticExpr (mkIffExpr orig reordered) (← `(tactic| tauto)) (8000 * 1000)

/-- Match atomic conjuncts of `p` and `q` in current `LocalContext` and cancel matched prefix via `res_cancel_shared_and`. -/
private def cancelSharedConjunctsLocal (p q : Expr) :
    TermElabM (Option (Expr × Expr × Array RuleId)) := do
  let cs1 := flattenAnd p
  let cs2 := flattenAnd q
  if cs1.size <= 1 && cs2.size <= 1 then
    return none
  let mut used2 := Array.replicate cs2.size false
  let mut matched1 : Array Expr := #[]
  let mut matched2 : Array Expr := #[]
  let mut matchedPrfs : Array Expr := #[]
  let mut rem1 : Array Expr := #[]
  for a1 in cs1 do
    let mut hit? : Option (Nat × Expr) := none
    for j in [0:cs2.size] do
      if !used2[j]! && hit?.isNone then
        if let some prf ← tryProveIff a1 cs2[j]! false then
          hit? := some (j, prf)
    match hit? with
    | some (j, prf) =>
      used2 := used2.set! j true
      matched1 := matched1.push a1
      matched2 := matched2.push cs2[j]!
      matchedPrfs := matchedPrfs.push prf
    | none =>
      rem1 := rem1.push a1
  if matched1.isEmpty then
    return none
  let mut rem2 : Array Expr := #[]
  for j in [0:cs2.size] do
    if !used2[j]! then
      rem2 := rem2.push cs2[j]!
  if rem1.isEmpty && rem2.isEmpty then
    return none
  safeTry do
    let shared1 := mkAndArray matched1
    let shared2 := mkAndArray matched2
    let rest1 := mkAndArray rem1
    let rest2 := mkAndArray rem2
    let tgt1 := mkAndExpr shared1 rest1
    let tgt2 := mkAndExpr shared2 rest2
    let some hSplit1 ← proveAndRearrange p tgt1 | return none
    let some hSplit2 ← proveAndRearrange q tgt2 | return none
    let k := matchedPrfs.size
    let mut hShared := matchedPrfs[k - 1]!
    let mut idx := k - 1
    while idx > 0 do
      idx := idx - 1
      hShared ← mkAppM ``res_and_congr #[matchedPrfs[idx]!, hShared]
    let hRearr ← mkAppM ``iff_congr #[hSplit1, hSplit2]
    let hCancel ← mkAppM ``res_cancel_shared_and #[shared1, shared2, rest1, rest2, hShared]
    let rawRest := mkIffExpr rest1 rest2
    let mut innerRest := rawRest
    let mut totalIff ← mkIffTrans hRearr hCancel
    let mut ops : Array RuleId :=
      if matched1.any (fun e => !e.isConstOf ``True) then #[.rCancelSharedConjunct]
      else #[.rUnitNorm]
    if rem1.isEmpty then
      let hU ← mkAppM ``res_true_iff_eqv #[rest2]
      let hLift ← mkAppM ``res_contract_to_imp_iff #[shared1, shared1, rawRest, rest2, mkApp (Lean.mkConst ``Iff.refl) shared1, hU]
      totalIff ← mkIffTrans totalIff hLift
      innerRest := rest2
      ops := ops.push .rUnitNorm
    else if rem2.isEmpty then
      let hU ← mkAppM ``res_iff_true_eqv #[rest1]
      let hLift ← mkAppM ``res_contract_to_imp_iff #[shared1, shared1, rawRest, rest1, mkApp (Lean.mkConst ``Iff.refl) shared1, hU]
      totalIff ← mkIffTrans totalIff hLift
      innerRest := rest1
      ops := ops.push .rUnitNorm
    let mut outProp ← mkImpSmart shared1 innerRest
    if shared1.isConstOf ``True then
      let hUnit ← mkAppM ``res_true_imp_iff #[innerRest]
      totalIff ← mkIffTrans totalIff hUnit
      ops := ops.push .rUnitNorm
    else if let some hSharedTrue ← tryProveLocalGoal shared1 false then
      let hDrop ← mkAppM ``res_imp_of_true_ante #[shared1, innerRest, hSharedTrue]
      totalIff ← mkIffTrans totalIff hDrop
      outProp := innerRest
      ops := ops.push .rDropProvableGuard
    let origSize := resAstSize (mkIffExpr p q)
    let newSize := resAstSize outProp
    if newSize < origSize && (← verifySubgoalProof (mkIffExpr (mkIffExpr p q) outProp) totalIff) then
      return some (outProp, totalIff, ops)
    return none

/-- Shared exact binder-peeling step (collapse `True`, drop unused `[Nonempty α]`, or drop witnessed guard). -/
private def peelSingleBinderExact (x innerOrig innerSim innerIff : Expr) (ops : Array RuleId) :
    TermElabM (Expr × Expr × Expr × Array RuleId) := do
  let origPred ← mkLambdaFVars #[x] innerOrig
  let simPred ← mkLambdaFVars #[x] innerSim
  let innerIffLam ← mkLambdaFVars #[x] innerIff
  let origClosed ← mkForallFVars #[x] innerOrig
  let simClosed ← mkForallFVars #[x] innerSim
  let liftStep ← mkAppM ``res_forall_congr #[origPred, simPred, innerIffLam]
  if innerSim.isConstOf ``True then
    let xTy ← instantiateMVars (← inferType x)
    let dropStep ← mkAppOptM ``res_forall_true #[some xTy]
    let total ← mkIffTrans liftStep dropStep
    return (origClosed, Lean.mkConst ``True, total, ops.push .rUnitNorm)
  if !innerSim.containsFVar x.fvarId! then
    let xTy ← instantiateMVars (← inferType x)
    if let .some nonemp ← withoutModifyingState (trySynthInstance (← mkAppM ``Nonempty #[xTy])) then
      let dropStep ← mkAppOptM ``res_drop_unused_forall #[some xTy, some nonemp, some innerSim]
      let total ← mkIffTrans liftStep dropStep
      return (origClosed, innerSim, total, ops.push .rDropUnusedNonemptyBinder)
  if innerSim.isForall && !innerSim.bindingBody!.hasLooseBVars then
    let guard := innerSim.bindingDomain!
    let body := innerSim.bindingBody!
    if (← safeTryBool (isProp guard)) && !body.containsFVar x.fvarId! then
      if let some w ← safeTry (findSatisfyingWitnessCert #[x] guard 1) then
        if let [w0] := w.args.toList then
          let dropGuard? ← safeTry do
            let xTy ← instantiateMVars (← inferType x)
            let qPred ← mkLambdaFVars #[x] guard
            let step ← mkAppOptM ``res_drop_inhabited_guard #[some xTy, some qPred, some body, some w0, some w.proofTerm]
            let tot ← mkIffTrans liftStep step
            if ← verifySubgoalProof (mkIffExpr origClosed body) tot then
              return some tot
            return none
          if let some tot := dropGuard? then
            return (origClosed, body, tot, ops.push .rDropWitnessedGuardBinder)
  return (origClosed, simClosed, liftStep, ops.push .rForallCongr)

/-- Recursively simplify `(∀ binders[idx..], p ↔ q)` -> `(orig, sim, prf : orig ↔ sim, ops)` preserving exactness. -/
private partial def peelAndSimplifyForallExact (binders : Array Expr) (idx : Nat) (p q : Expr) :
    TermElabM (Expr × Expr × Expr × Array RuleId) := do
  if _h : idx >= binders.size then
    let origBody := mkIffExpr p q
    if let some prfTrue ← tryProveIff p q false then
      let prfEqv ← mkAppM ``res_true_iff_of_true #[origBody, prfTrue]
      let rule : RuleId := if p.isConstOf ``True && q.isConstOf ``True then .rUnitNorm else .rCancelEquivComponent
      return (origBody, Lean.mkConst ``True, prfEqv, #[rule])
    if let some (simBody, simIff, ops) ← cancelSharedConjunctsLocal p q then
      return (origBody, simBody, simIff, ops)
    return (origBody, origBody, mkApp (Lean.mkConst ``Iff.refl) origBody, #[])
  else
    let x := binders[idx]!
    let (innerOrig, innerSim, innerIff, ops) ← peelAndSimplifyForallExact binders (idx + 1) p q
    peelSingleBinderExact x innerOrig innerSim innerIff ops

private def simplifyUniversallyQuantifiedIff (binders : Array Expr) (p q : Expr) :
    TermElabM (Expr × Expr × Array RuleId) := do
  let fullGoal ← mkForallFVars binders (mkIffExpr p q)
  if let some prfTrue ← tryProveLocalGoal fullGoal false then
    let prfEqv ← mkAppM ``res_true_iff_of_true #[fullGoal, prfTrue]
    let rule : RuleId := if p.isConstOf ``True && q.isConstOf ``True then .rUnitNorm else .rCancelEquivComponent
    return (Lean.mkConst ``True, prfEqv, #[rule])
  let (origClosed, simClosed, prfIff, ops) ← peelAndSimplifyForallExact binders 0 p q
  if ← safeDefEq origClosed fullGoal then
    return (simClosed, prfIff, ops)
  return (fullGoal, mkApp (Lean.mkConst ``Iff.refl) fullGoal, #[])

/-- Construct proof of `c1Form ↔ c2Form` from `(preIff : ∀ xs, pre1 ↔ pre2)` and `(concIff : ∀ xs, conc1 ↔ conc2)`. -/
private def buildContractBranchToCanonIff (cand : AlignedCandidate) (branchExpr : Expr) :
    TermElabM (Option Expr) := do
  safeTry do
    withLocalDeclD `_hBr branchExpr fun hBr => do
      let hPreAll ← mkAppM ``And.left #[hBr]
      let hConcAll ← mkAppM ``And.right #[hBr]
      let hPreAtX := mkAppN hPreAll cand.sharedBinders
      let hConcAtX := mkAppN hConcAll cand.sharedBinders
      let mp ← withLocalDeclD `_hc1 cand.c1Form fun hc1 => do
        withLocalDeclD `_hp2 cand.pre2 fun hp2 => do
          let hp1 ← mkAppM ``Iff.mpr #[hPreAtX, hp2]
          let c1Res := mkAppN hc1 (cand.sharedBinders.push hp1)
          let c2Res ← mkAppM ``Iff.mp #[hConcAtX, c1Res]
          mkLambdaFVars (#[hc1] ++ cand.sharedBinders ++ #[hp2]) c2Res
      let mpr ← withLocalDeclD `_hc2 cand.c2Form fun hc2 => do
        withLocalDeclD `_hp1 cand.pre1 fun hp1 => do
          let hp2 ← mkAppM ``Iff.mp #[hPreAtX, hp1]
          let c2Res := mkAppN hc2 (cand.sharedBinders.push hp2)
          let c1Res ← mkAppM ``Iff.mpr #[hConcAtX, c2Res]
          mkLambdaFVars (#[hc2] ++ cand.sharedBinders ++ #[hp1]) c1Res
      let iffPrf ← mkAppM ``Iff.intro #[mp, mpr]
      return some (← mkLambdaFVars #[hBr] iffPrf)

/-- Construct proof of `Branch → (s1Raw ↔ s2Raw)`. -/
private def buildBranchToRawIff (_s1Raw _s2Raw h1Canon h2Canon : Expr) (cand : AlignedCandidate)
    (branchExpr : Expr) : TermElabM (Option Expr) := do
  let (some h1Decomp, some h2Decomp) := (cand.s1IffC1?, cand.s2IffC2?) | return none
  let some brToCanon ← buildContractBranchToCanonIff cand branchExpr | return none
  safeTry do
    let s1ToC1 ← mkIffTrans h1Canon h1Decomp
    let s2ToC2 ← mkIffTrans h2Canon h2Decomp
    withLocalDeclD `_hBr branchExpr fun hBr => do
      let c1ToC2 := mkApp brToCanon hBr
      let tailIff ← mkIffTrans c1ToC2 (← mkIffSymm s2ToC2)
      let rawPrf ← mkIffTrans s1ToC1 tailIff
      return some (← mkLambdaFVars #[hBr] rawPrf)

/-- Build right-nested disjunction `Or_i B_i` and proof `(Or_i B_i) → goal` from `(B_i, p_i : B_i → goal)`. -/
private partial def mkOrElimArray (items : Array (Expr × Expr)) (goal : Expr) : MetaM (Expr × Expr) := do
  if h : items.size = 1 then
    return items[0]
  else
    let (b0, p0) := items[0]!
    let (bRest, pRest) ← mkOrElimArray (items.extract 1 items.size) goal
    let disj := mkOrExpr b0 bRest
    let prf ← withLocalDeclD `_hOr disj fun hOr => do
      let elim ← mkAppOptM ``Or.elim #[some b0, some bRest, some goal, some hOr, some p0, some pRest]
      mkLambdaFVars #[hOr] elim
    return (disj, prf)

/-!
### Domain-Validity Discipline for `Target_con` Refutations

`Target_con` (ACE Def 2.1) factors aligned equivalence into separate universally quantified assumption
and conclusion biconditionals `(∀ x, Pre₁ x ↔ Pre₂ x) ∧ (∀ x, Conc₁ x ↔ Conc₂ x)`.
1. **Conclusion-component refutations (`rConc` / `concIff`)**: Because the conclusion conjunct is
   unconditionally quantified, a witness `x₀` satisfying `¬(Conc₁ x₀ ↔ Conc₂ x₀)` certifies `⊢ ¬Target_con`,
   yet if `¬(Pre₁ x₀ ∧ Pre₂ x₀)` then `Preᵢ x₀ → Concᵢ x₀` holds vacuously at `x₀`, so `x₀` does NOT
   witness `¬(S₁ ↔ S₂)`. We therefore verify whether the **existing** witness satisfies `Pre₁ ∧ Pre₂`
   (without re-searching): if it does, `refuted := true` (`REFUTED_IN_DOMAIN`); otherwise `refuted := false`
   (`REFUTED_OFF_DOMAIN`), while retaining `exactRefuteCert` (`⊢ ¬Target_con`) and `refuteWitness`.
2. **Assumption-component refutations (`rPre` / `preIff`) — EXPLICIT EXEMPTION**: A witness refuting
   `Pre₁ ↔ Pre₂` satisfies `(Pre₁ ∧ ¬Pre₂) ∨ (¬Pre₁ ∧ Pre₂)`, on which `Pre₁ ∧ Pre₂` is necessarily
   false by definition. Assumption refutations are therefore explicitly exempt from the `Pre₁ ∧ Pre₂`
   domain check and always count as valid in-domain contract refutations.
-/

private structure ExactBranchData where
  rawBranch        : Expr
  rawToTarget      : Expr  -- `rawBranch → rawIff`
  rBranch          : Expr
  brEqv            : Expr  -- `rawBranch ↔ rBranch`
  ops              : Array RuleId
  refutePrf?       : Option Expr := none  -- `¬rawBranch` if refuted
  pruneReason?     : Option String := none
  cand?            : Option AlignedCandidate := none
  hasPreComponent  : Bool := false
  hasConcComponent : Bool := false
  rPreExpr?        : Option Expr := none
  rConcExpr?       : Option Expr := none
  rawPreExpr?      : Option Expr := none
  rawConcExpr?     : Option Expr := none
  hPreEqv?         : Option Expr := none  -- `rawPre ↔ rPre`
  hConcEqv?        : Option Expr := none  -- `rawConc ↔ rConc`
  deriving Inhabited

private def verifyWitnessSatisfiesBindersPre (sharedBinders : Array Expr) (preConj : Expr)
    (wbVals : Array WitnessBinderVal) : TermElabM Bool :=
  safeTryBool do
    let neededBinders ← collectNeededBinders sharedBinders #[preConj]
    let mut neededSet : Std.HashSet FVarId := {}
    for fv in neededBinders do
      neededSet := neededSet.insert fv.fvarId!
    if !neededBinders.isEmpty && wbVals.isEmpty then
      return false
    let mut usedWb := Array.replicate wbVals.size false
    let mut substFrom : Array Expr := #[]
    let mut substTo : Array Expr := #[]
    for fv in sharedBinders do
      if neededSet.contains fv.fvarId! then
        let decl ← fv.fvarId!.getDecl
        let expectedTy := decl.type.replaceFVars substFrom substTo
        if decl.binderInfo == .instImplicit then
          let mut matchedInst? : Option Expr := none
          for j in [0:wbVals.size] do
            if !usedWb[j]! && matchedInst?.isNone && wbVals[j]!.binderInfo == .instImplicit then
              let wTy ← inferType wbVals[j]!.val
              if ← safeDefEq wTy expectedTy then
                usedWb := usedWb.set! j true
                matchedInst? := some wbVals[j]!.val
          match matchedInst? with
          | some instVal =>
            substFrom := substFrom.push fv
            substTo := substTo.push instVal
          | none =>
            match ← withoutModifyingState (trySynthInstance expectedTy) with
            | .some instVal =>
              substFrom := substFrom.push fv
              substTo := substTo.push instVal
            | _ => return false
        else
          let mut matchedVal? : Option Expr := none
          -- Pass 1: exact `userName` + non-instImplicit + defEq instantiated type
          for j in [0:wbVals.size] do
            if !usedWb[j]! && matchedVal?.isNone && wbVals[j]!.binderInfo != .instImplicit &&
               wbVals[j]!.userName == decl.userName then
              let wTy ← inferType wbVals[j]!.val
              if ← safeDefEq wTy expectedTy then
                usedWb := usedWb.set! j true
                matchedVal? := some wbVals[j]!.val
          -- Pass 2 fallback: erased macro scopes on `userName` + non-instImplicit + defEq type
          if matchedVal?.isNone then
            for j in [0:wbVals.size] do
              if !usedWb[j]! && matchedVal?.isNone && wbVals[j]!.binderInfo != .instImplicit &&
                 wbVals[j]!.userName.eraseMacroScopes == decl.userName.eraseMacroScopes then
                let wTy ← inferType wbVals[j]!.val
                if ← safeDefEq wTy expectedTy then
                  usedWb := usedWb.set! j true
                  matchedVal? := some wbVals[j]!.val
          match matchedVal? with
          | some v =>
            substFrom := substFrom.push fv
            substTo := substTo.push v
          | none => return false
    let preInst := preConj.replaceFVars substFrom substTo
    if preInst.hasFVar || preInst.hasLooseBVars then
      return false
    withLCtx {} {} do
      if let some (prf, _) ← tryProveGoalExpr preInst .full then
        return ← verifyInKernel preInst prf
      return false

private def verifyWitnessSatisfiesBindersPreDetailed (sharedBinders : Array Expr) (preConj : Expr)
    (wbVals : Array WitnessBinderVal) : TermElabM (Bool × String) := do
  let res? ← safeTry do
    let neededBinders ← collectNeededBinders sharedBinders #[preConj]
    let mut neededSet : Std.HashSet FVarId := {}
    for fv in neededBinders do
      neededSet := neededSet.insert fv.fvarId!
    if !neededBinders.isEmpty && wbVals.isEmpty then
      return some (false, "no_assignment")
    let mut usedWb := Array.replicate wbVals.size false
    let mut substFrom : Array Expr := #[]
    let mut substTo : Array Expr := #[]
    for fv in sharedBinders do
      if neededSet.contains fv.fvarId! then
        let decl ← fv.fvarId!.getDecl
        let expectedTy := decl.type.replaceFVars substFrom substTo
        if decl.binderInfo == .instImplicit then
          let mut matchedInst? : Option Expr := none
          for j in [0:wbVals.size] do
            if !usedWb[j]! && matchedInst?.isNone && wbVals[j]!.binderInfo == .instImplicit then
              let wTy ← inferType wbVals[j]!.val
              if ← safeDefEq wTy expectedTy then
                usedWb := usedWb.set! j true
                matchedInst? := some wbVals[j]!.val
          match matchedInst? with
          | some instVal =>
            substFrom := substFrom.push fv
            substTo := substTo.push instVal
          | none =>
            match ← withoutModifyingState (trySynthInstance expectedTy) with
            | .some instVal =>
              substFrom := substFrom.push fv
              substTo := substTo.push instVal
            | _ => return some (false, "incomplete_assignment")
        else
          let mut matchedVal? : Option Expr := none
          for j in [0:wbVals.size] do
            if !usedWb[j]! && matchedVal?.isNone && wbVals[j]!.binderInfo != .instImplicit &&
               wbVals[j]!.userName == decl.userName then
              let wTy ← inferType wbVals[j]!.val
              if ← safeDefEq wTy expectedTy then
                usedWb := usedWb.set! j true
                matchedVal? := some wbVals[j]!.val
          if matchedVal?.isNone then
            for j in [0:wbVals.size] do
              if !usedWb[j]! && matchedVal?.isNone && wbVals[j]!.binderInfo != .instImplicit &&
                 wbVals[j]!.userName.eraseMacroScopes == decl.userName.eraseMacroScopes then
                let wTy ← inferType wbVals[j]!.val
                if ← safeDefEq wTy expectedTy then
                  usedWb := usedWb.set! j true
                  matchedVal? := some wbVals[j]!.val
          match matchedVal? with
          | some v =>
            substFrom := substFrom.push fv
            substTo := substTo.push v
          | none => return some (false, "incomplete_assignment")
    let preInst := preConj.replaceFVars substFrom substTo
    if preInst.hasFVar || preInst.hasLooseBVars then
      return some (false, "incomplete_assignment")
    withLCtx {} {} do
      if let some (prf, _) ← tryProveGoalExpr preInst .full then
        if ← verifyInKernel preInst prf then
          return some (true, "verified_shared")
      let negPre := mkApp (Lean.mkConst ``Not) preInst
      if let some (negPrf, _) ← tryProveGoalExpr negPre .full then
        if ← verifyInKernel negPre negPrf then
          return some (false, "proved_outside")
      return some (false, "unproved")
  return res?.getD (false, "unproved")

private def verifyWitnessSatisfiesCandPreDetailed (cand : AlignedCandidate) (wbVals : Array WitnessBinderVal) :
    TermElabM (Bool × String) := do
  if cand.pre1.isConstOf ``True && cand.pre2.isConstOf ``True then
    return (true, "verified_shared")
  let preConj := mkAndExpr cand.pre1 cand.pre2
  let (ok1, tag1) ← verifyWitnessSatisfiesBindersPreDetailed cand.sharedBinders preConj wbVals
  if ok1 then
    return (true, tag1)
  let fallback? ← safeTry do
    let closedPre ← mkForallFVars cand.sharedBinders preConj
    if (collectLevelParams {} closedPre).params.isEmpty then
      return none
    let closedPre0 := groundLevelParamsToZero closedPre
    if closedPre0 == closedPre then
      return none
    forallBoundedTelescope closedPre0 (some cand.sharedBinders.size) fun binders0 preConj0 => do
      if binders0.size != cand.sharedBinders.size then
        return none
      return some (← verifyWitnessSatisfiesBindersPreDetailed binders0 preConj0 wbVals)
  match fallback? with
  | some (ok2, tag2) => if ok2 then return (true, tag2) else return (false, tag2)
  | none => return (false, tag1)

/-- Verify that concrete witness binder values `wbVals` make `cand.pre1 ∧ cand.pre2` kernel-provable (no re-search). -/
private def verifyWitnessSatisfiesCandPre (cand : AlignedCandidate) (wbVals : Array WitnessBinderVal) :
    TermElabM Bool :=
  safeTryBool do
    if cand.pre1.isConstOf ``True && cand.pre2.isConstOf ``True then
      return true
    let preConj := mkAndExpr cand.pre1 cand.pre2
    if ← verifyWitnessSatisfiesBindersPre cand.sharedBinders preConj wbVals then
      return true
    let closedPre ← mkForallFVars cand.sharedBinders preConj
    if (collectLevelParams {} closedPre).params.isEmpty then
      return false
    let closedPre0 := groundLevelParamsToZero closedPre
    if closedPre0 == closedPre then
      return false
    forallBoundedTelescope closedPre0 (some cand.sharedBinders.size) fun binders0 preConj0 => do
      if binders0.size != cand.sharedBinders.size then
        return false
      verifyWitnessSatisfiesBindersPre binders0 preConj0 wbVals

private partial def assemblePrunedOr (items : Array ExactBranchData) (allSurvivors : Array ExactBranchData) :
    MetaM (Expr × Expr × Expr) := do
  if _h : items.size = 1 then
    let b := items[0]!
    return (b.rawBranch, b.rBranch, b.brEqv)
  let head := items[0]!
  let tail := items.extract 1 items.size
  let headAlive := head.refutePrf?.isNone
  let tailHasAlive := tail.any (·.refutePrf?.isNone)
  if !headAlive && tailHasAlive then
    let negH := head.refutePrf?.get!
    let (origTail, simTail, tailEqv) ← assemblePrunedOr tail allSurvivors
    let step1 ← mkAppM ``res_or_elim_left #[head.rawBranch, origTail, negH]
    let total ← mkIffTrans step1 tailEqv
    return (mkOrExpr head.rawBranch origTail, simTail, total)
  else if headAlive && !tailHasAlive then
    let rec buildNegTail (sub : Array ExactBranchData) : MetaM (Option (Expr × Expr)) := do
      if sub.size == 1 then
        let it := sub[0]!
        return it.refutePrf?.map fun p => (it.rawBranch, p)
      let it0 := sub[0]!
      let some p0 := it0.refutePrf? | return none
      let some (tRest, pRest) ← buildNegTail (sub.extract 1 sub.size) | return none
      let disj := mkOrExpr it0.rawBranch tRest
      let pDisj ← withLocalDeclD `_hDead disj fun hDead => do
        let term ← mkAppOptM ``Or.elim #[some it0.rawBranch, some tRest, some (Lean.mkConst ``False), some hDead, some p0, some pRest]
        mkLambdaFVars #[hDead] term
      return some (disj, pDisj)
    let origTail :=
      if tail.size == 1 then tail[0]!.rawBranch
      else (tail.extract 0 (tail.size - 1)).foldr (fun x acc => mkOrExpr x.rawBranch acc) tail[tail.size - 1]!.rawBranch
    if let some (disjBuilt, pNegTail) ← buildNegTail tail then
      if ← safeDefEq disjBuilt origTail then
        let step1 ← mkAppM ``res_or_elim_right #[head.rawBranch, origTail, pNegTail]
        let total ← mkIffTrans step1 head.brEqv
        return (mkOrExpr head.rawBranch origTail, head.rBranch, total)
    let (origT, simT, tEqv) ← assemblePrunedOr tail allSurvivors
    let total ← mkAppM ``res_or_congr #[head.brEqv, tEqv]
    return (mkOrExpr head.rawBranch origT, mkOrExpr head.rBranch simT, total)
  else
    let (origTail, simTail, tailEqv) ← assemblePrunedOr tail allSurvivors
    let total ← mkAppM ``res_or_congr #[head.brEqv, tailEqv]
    return (mkOrExpr head.rawBranch origTail, mkOrExpr head.rBranch simTail, total)

private structure ExactBranchRefute where
  rawBranch   : Expr
  prfNegRaw   : Expr
  usedSpec    : Bool
  inDomain    : Bool
  domainTag   : String
  wLbl        : String
  wAssigns    : Array BindingAssignment
  wbVals      : Array WitnessBinderVal
  source      : String
  usedRawFb   : Bool := false

/-- Lift `prfNegSub` (of type `¬rPre` or `¬rConc`) through `hSubEqv : rawSub ↔ rSub` to `¬(rawPre ∧ rawConc)`. -/
private def liftReducedCompNegToRawBranch (rawBranch hSubEqv prfNegSub : Expr) (isLeft : Bool) (usedSpec : Bool) :
    TermElabM (Option Expr) :=
  safeTry do
    let rawBrEff := if usedSpec then groundLevelParamsToZero rawBranch else rawBranch
    let hSubEff := if usedSpec then groundLevelParamsToZero hSubEqv else hSubEqv
    withLocalDeclD `_hBr rawBrEff fun hBr => do
      let hProj ← mkAppM (if isLeft then ``And.left else ``And.right) #[hBr]
      let hSub ← mkAppM ``Iff.mp #[hSubEff, hProj]
      mkLambdaFVars #[hBr] (mkApp prfNegSub hSub)

/-- Lift `prfNegRawSub` (of type `¬rawPre` or `¬rawConc`) directly to `¬(rawPre ∧ rawConc)`. -/
private def liftRawCompNegToRawBranch (rawBranch prfNegRawSub : Expr) (isLeft : Bool) (usedSpec : Bool) :
    TermElabM (Option Expr) :=
  safeTry do
    let rawBrEff := if usedSpec then groundLevelParamsToZero rawBranch else rawBranch
    withLocalDeclD `_hBr rawBrEff fun hBr => do
      let hProj ← mkAppM (if isLeft then ``And.left else ``And.right) #[hBr]
      mkLambdaFVars #[hBr] (mkApp prfNegRawSub hProj)

/-- Assemble `⊢ ¬targetExpr` from per-branch `¬rawBranch` proofs via `Or.elim` and verify in Lean kernel. -/
private def assembleNegTargetConCert (branchRefutes : Array ExactBranchRefute) (targetExpr : Expr)
    (certKind : String) : TermElabM (Option KernelCert) :=
  safeTry do
    if branchRefutes.isEmpty then return none
    let anySpec := branchRefutes.any (·.usedSpec)
    let items := branchRefutes.map fun br =>
      let bExpr := if anySpec then groundLevelParamsToZero br.rawBranch else br.rawBranch
      let bPrf := if anySpec && !br.usedSpec then groundLevelParamsToZero br.prfNegRaw else br.prfNegRaw
      (bExpr, bPrf)
    let (builtTarget, prfNegTarget) ← mkOrElimArray items (Lean.mkConst ``False)
    let expectedTarget := if anySpec then groundLevelParamsToZero targetExpr else targetExpr
    if !(← safeDefEq builtTarget expectedTarget) then
      return none
    let negGoal := mkApp (Lean.mkConst ``Not) expectedTarget
    mkKernelCert certKind negGoal prfNegTarget

/-- Lift single-survivor reduced component refutation directly via `exactPrf : rExpr ↔ targetExpr`. -/
private def liftSingleSurvivorReducedRefutation (rExpr targetExpr exactPrf prfNegComp : Expr)
    (hasPre hasConc isLeft usedSpec : Bool) : TermElabM (Option KernelCert) :=
  safeTry do
    let targetEff := if usedSpec then groundLevelParamsToZero targetExpr else targetExpr
    let exactPrfEff := if usedSpec then groundLevelParamsToZero exactPrf else exactPrf
    let negTargetGoal := mkApp (Lean.mkConst ``Not) targetEff
    let negTargetPrf ← withLocalDeclD `_hT targetEff fun hT => do
      let hR ← mkAppM ``Iff.mpr #[exactPrfEff, hT]
      let hSub ←
        if hasPre && hasConc then
          mkAppM (if isLeft then ``And.left else ``And.right) #[hR]
        else
          pure hR
      mkLambdaFVars #[hT] (mkApp prfNegComp hSub)
    let _ := rExpr
    mkKernelCert "residual_refuted_exact_target" negTargetGoal negTargetPrf

/-- Try to refute one surviving contract branch `b` recursively (reduced pre → raw pre fallback → reduced conc → raw conc fallback → P0 definitional reconstruction → P1 domain-constrained re-search),
    enforcing strict domain validity (`pre1 ∧ pre2`) on conclusion refutations. -/
private def refuteContractBranchRecursive (b : ExactBranchData) (idx : Nat)
    (enablePass2 : Bool) (enableRawFallback : Bool)
    (enableDefReconstruct : Bool := false) (enableDomainResearch : Bool := false) :
    TermElabM (Option ExactBranchRefute) := do
  if let some prf := b.refutePrf? then
    let prReason := b.pruneReason?.getD "pruned_in_domain"
    let dTag := if prReason == "pruned_premise" then "premise_separation" else "verified_shared"
    return some {
      rawBranch := b.rawBranch, prfNegRaw := prf, usedSpec := false,
      inDomain := true, domainTag := dTag, wLbl := s!"m{idx}:{prReason}", wAssigns := #[], wbVals := #[],
      source := prReason, usedRawFb := false
    }

  -- 1. Reduced premise component `rPre` (premise separation is always in-domain)
  if b.hasPreComponent then
    if let (some rPre, some hPreEqv) := (b.rPreExpr?, b.hPreEqv?) then
      if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRPre) ←
          tryRefuteStatementWithSpecDetailed rPre (enablePass2 := enablePass2) then
        if let some prfNegRaw ← liftReducedCompNegToRawBranch b.rawBranch hPreEqv prfNegRPre true usedSpec then
          return some {
            rawBranch := b.rawBranch, prfNegRaw, usedSpec, inDomain := true,
            domainTag := "premise_separation",
            wLbl, wAssigns, wbVals, source := "residual_pre", usedRawFb := false
          }

  -- 2. Original premise component fallback `rawPre` (only if reduced premise changed it)
  if enableRawFallback && b.hasPreComponent then
    if let some rawPre := b.rawPreExpr? then
      let differs := match b.rPreExpr? with | some rp => rp != rawPre | none => true
      if differs then
        if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRawPre) ←
            tryRefuteStatementWithSpecDetailed rawPre (enablePass2 := enablePass2) then
          if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch prfNegRawPre true usedSpec then
            return some {
              rawBranch := b.rawBranch, prfNegRaw, usedSpec, inDomain := true,
              domainTag := "premise_separation",
              wLbl, wAssigns, wbVals, source := "raw_pre_fallback", usedRawFb := true
            }

  let mut bestOffDomain? : Option ExactBranchRefute := none

  -- 3. Reduced conclusion component `rConc` (requires `pre1 ∧ pre2` for in-domain)
  if b.hasConcComponent then
    if let (some rConc, some hConcEqv) := (b.rConcExpr?, b.hConcEqv?) then
      if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRConc) ←
          tryRefuteStatementWithSpecDetailed rConc (enablePass2 := enablePass2) then
        if let some prfNegRaw ← liftReducedCompNegToRawBranch b.rawBranch hConcEqv prfNegRConc false usedSpec then
          let (okDom, domTag) ← match b.cand? with
            | some c => verifyWitnessSatisfiesCandPreDetailed c wbVals
            | none => pure (false, "unproved")
          let recRes : ExactBranchRefute := {
            rawBranch := b.rawBranch, prfNegRaw, usedSpec, inDomain := okDom,
            domainTag := domTag,
            wLbl, wAssigns, wbVals, source := "residual_conc", usedRawFb := false
          }
          if okDom then
            return some recRes
          else
            bestOffDomain? := some recRes

  -- 4. Original conclusion component fallback `rawConc` (only if reduced conclusion changed it)
  if enableRawFallback && b.hasConcComponent then
    if let some rawConc := b.rawConcExpr? then
      let differs := match b.rConcExpr? with | some rc => rc != rawConc | none => true
      if differs then
        if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRawConc) ←
            tryRefuteStatementWithSpecDetailed rawConc (enablePass2 := enablePass2) then
          if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch prfNegRawConc false usedSpec then
            let (okDom, domTag) ← match b.cand? with
              | some c => verifyWitnessSatisfiesCandPreDetailed c wbVals
              | none => pure (false, "unproved")
            let recRes : ExactBranchRefute := {
              rawBranch := b.rawBranch, prfNegRaw, usedSpec, inDomain := okDom,
              domainTag := domTag,
              wLbl, wAssigns, wbVals, source := "raw_conc_fallback", usedRawFb := true
            }
            if okDom then
              return some recRes
            else if bestOffDomain?.isNone then
              bestOffDomain? := some recRes

  -- 5. P0: Definitional witness reconstruction (no new non-definitional search)
  if enableDefReconstruct && b.hasConcComponent then
    if let (some cand, some rawConc) := (b.cand?, b.rawConcExpr?) then
      let seedWb := match bestOffDomain? with | some off => off.wbVals | none => #[]
      if let some rr ← tryReconstructConclusionWithDefs cand rawConc seedWb then
        if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch rr.prfNegComp false rr.usedSpec then
          return some {
            rawBranch := b.rawBranch, prfNegRaw, usedSpec := rr.usedSpec, inDomain := true,
            domainTag := rr.domainTag, wLbl := rr.wLbl, wAssigns := rr.wAssigns,
            wbVals := rr.wbVals, source := rr.source, usedRawFb := true
          }

  -- 6. P1: Domain-constrained re-search (P1a definitional premise, P1b shared-domain conclusion `G_π`)
  if enableDomainResearch then
    if b.hasPreComponent then
      if let (some cand, some rawPre) := (b.cand?, b.rawPreExpr?) then
        if let some rr ← tryDomainResearchPremise cand rawPre enablePass2 then
          if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch rr.prfNegComp true rr.usedSpec then
            return some {
              rawBranch := b.rawBranch, prfNegRaw, usedSpec := rr.usedSpec, inDomain := true,
              domainTag := rr.domainTag, wLbl := rr.wLbl, wAssigns := rr.wAssigns,
              wbVals := rr.wbVals, source := rr.source, usedRawFb := true
            }
    if b.hasConcComponent then
      if let (some cand, some rawConc) := (b.cand?, b.rawConcExpr?) then
        if let some rr ← tryDomainResearchConclusion cand rawConc enablePass2 (requireDefs := bestOffDomain?.isNone) then
          if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch rr.prfNegComp false rr.usedSpec then
            return some {
              rawBranch := b.rawBranch, prfNegRaw, usedSpec := rr.usedSpec, inDomain := true,
              domainTag := rr.domainTag, wLbl := rr.wLbl, wAssigns := rr.wAssigns,
              wbVals := rr.wbVals, source := rr.source, usedRawFb := true
            }

  return bestOffDomain?

/-- Recursive contract-residual refuter with exact `R ↔ T` lifting (single-survivor) and
    multi-matching `Or.elim` disjunction refutation plus optional original-component fallback,
    P0 definitional reconstruction, and P1 domain-constrained re-search. -/
private def certifyExactContractRefutationRecursive
    (cleanDatas : Array ExactBranchData) (rExpr targetExpr exactPrf : Expr)
    (enablePass2 : Bool) (enableRawFallback : Bool)
    (enableDefReconstruct : Bool := false) (enableDomainResearch : Bool := false) :
    TermElabM (Bool × Option String × Option String × Option String × Option String × Array BindingAssignment × Bool × Option KernelCert × Array String) := do
  let survivors := cleanDatas.filter (·.refutePrf?.isNone)
  if survivors.isEmpty then
    return (false, none, none, none, none, #[], false, none, #[])

  -- Fast path: single surviving branch (most common: `rPre`, `rConc`, or `rPre ∧ rConc`).
  -- Reduced components lift directly through `exactPrf : rExpr ↔ targetExpr`; raw fallbacks lift via `cleanDatas`.
  if survivors.size == 1 then
    let mut survIdx : Nat := 0
    let mut prunedDetails : Array String := #[]
    for idx in [0:cleanDatas.size] do
      let bd := cleanDatas[idx]!
      if bd.refutePrf?.isSome then
        let prReason := bd.pruneReason?.getD "pruned_in_domain"
        let dTag := if prReason == "pruned_premise" then "premise_separation" else "verified_shared"
        prunedDetails := prunedDetails.push s!"m{idx}:{prReason}({dTag})"
      else
        survIdx := idx
    let b := survivors[0]!
    let mut bestOff? : Option (String × String × String × Array BindingAssignment × Array WitnessBinderVal × KernelCert × Array String) := none

    -- 1. Reduced premise `rPre` via `R ↔ T`
    if b.hasPreComponent then
      if let some rPre := b.rPreExpr? then
        if let some (_, usedSpec, wLbl, wAssigns, _wbVals, prfNegRPre) ←
            tryRefuteStatementWithSpecDetailed rPre (enablePass2 := enablePass2) then
          if let some kc ← liftSingleSurvivorReducedRefutation rExpr targetExpr exactPrf prfNegRPre
              b.hasPreComponent b.hasConcComponent true usedSpec then
            if let some srcs := extractPass2SourcesFromLabel wLbl then
              recordPass2CertVerified srcs
            let dets := prunedDetails.push s!"m{survIdx}:residual_pre(premise_separation):{wLbl}"
            return (true, some "REFUTED_IN_DOMAIN", some "residual_pre", some "premise_separation",
              some wLbl, wAssigns, !wAssigns.isEmpty, some kc, dets)
          else if (extractPass2SourcesFromLabel wLbl).isSome then
            recordPass2CertLiftFailure

    -- 2. Original premise fallback `rawPre`
    if enableRawFallback && b.hasPreComponent then
      if let some rawPre := b.rawPreExpr? then
        let differs := match b.rPreExpr? with | some rp => rp != rawPre | none => true
        if differs then
          if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRawPre) ←
              tryRefuteStatementWithSpecDetailed rawPre (enablePass2 := enablePass2) then
            if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch prfNegRawPre true usedSpec then
              let mut allBr : Array ExactBranchRefute := #[]
              for idx in [0:cleanDatas.size] do
                let bd := cleanDatas[idx]!
                if let some dp := bd.refutePrf? then
                  let prReason := bd.pruneReason?.getD "pruned_in_domain"
                  let dTag := if prReason == "pruned_premise" then "premise_separation" else "verified_shared"
                  allBr := allBr.push {
                    rawBranch := bd.rawBranch, prfNegRaw := dp, usedSpec := false,
                    inDomain := true, domainTag := dTag, wLbl := s!"m{idx}:{prReason}", wAssigns := #[], wbVals := #[],
                    source := prReason, usedRawFb := false
                  }
                else
                  allBr := allBr.push {
                    rawBranch := bd.rawBranch, prfNegRaw, usedSpec, inDomain := true,
                    domainTag := "premise_separation",
                    wLbl, wAssigns, wbVals, source := "raw_pre_fallback", usedRawFb := true
                  }
              if let some kc ← assembleNegTargetConCert allBr targetExpr "residual_refuted_raw_fallback" then
                if let some srcs := extractPass2SourcesFromLabel wLbl then
                  recordPass2CertVerified srcs
                let dets := prunedDetails.push s!"m{survIdx}:raw_pre_fallback(premise_separation):{wLbl}"
                return (true, some "REFUTED_IN_DOMAIN", some "raw_pre_fallback", some "premise_separation",
                  some wLbl, wAssigns, !wAssigns.isEmpty, some kc, dets)

    -- 3. Reduced conclusion `rConc` via `R ↔ T` (strict domain check!)
    if b.hasConcComponent then
      if let some rConc := b.rConcExpr? then
        if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRConc) ←
            tryRefuteStatementWithSpecDetailed rConc (enablePass2 := enablePass2) then
          if let some kc ← liftSingleSurvivorReducedRefutation rExpr targetExpr exactPrf prfNegRConc
              b.hasPreComponent b.hasConcComponent false usedSpec then
            let (okDom, domTag) ← match b.cand? with
              | some c => verifyWitnessSatisfiesCandPreDetailed c wbVals
              | none => pure (false, "unproved")
            if let some srcs := extractPass2SourcesFromLabel wLbl then
              recordPass2CertVerified srcs
            let dets := prunedDetails.push s!"m{survIdx}:residual_conc({domTag}):{wLbl}"
            if okDom then
              return (true, some "REFUTED_IN_DOMAIN", some "residual_conc", some domTag,
                some wLbl, wAssigns, !wAssigns.isEmpty, some kc, dets)
            else
              bestOff? := some ("residual_conc", domTag, wLbl, wAssigns, wbVals, kc, dets)
          else if (extractPass2SourcesFromLabel wLbl).isSome then
            recordPass2CertLiftFailure

    -- 4. Original conclusion fallback `rawConc` (strict domain check!)
    if enableRawFallback && b.hasConcComponent then
      if let some rawConc := b.rawConcExpr? then
        let differs := match b.rConcExpr? with | some rc => rc != rawConc | none => true
        if differs then
          if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegRawConc) ←
              tryRefuteStatementWithSpecDetailed rawConc (enablePass2 := enablePass2) then
            if let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch prfNegRawConc false usedSpec then
              let mut allBr : Array ExactBranchRefute := #[]
              for idx in [0:cleanDatas.size] do
                let bd := cleanDatas[idx]!
                if let some dp := bd.refutePrf? then
                  let prReason := bd.pruneReason?.getD "pruned_in_domain"
                  let dTag := if prReason == "pruned_premise" then "premise_separation" else "verified_shared"
                  allBr := allBr.push {
                    rawBranch := bd.rawBranch, prfNegRaw := dp, usedSpec := false,
                    inDomain := true, domainTag := dTag, wLbl := s!"m{idx}:{prReason}", wAssigns := #[], wbVals := #[],
                    source := prReason, usedRawFb := false
                  }
                else
                  allBr := allBr.push {
                    rawBranch := bd.rawBranch, prfNegRaw, usedSpec, inDomain := false,
                    domainTag := "unproved",
                    wLbl, wAssigns, wbVals, source := "raw_conc_fallback", usedRawFb := true
                  }
              if let some kc ← assembleNegTargetConCert allBr targetExpr "residual_refuted_raw_fallback" then
                let (okDom, domTag) ← match b.cand? with
                  | some c => verifyWitnessSatisfiesCandPreDetailed c wbVals
                  | none => pure (false, "unproved")
                if let some srcs := extractPass2SourcesFromLabel wLbl then
                  recordPass2CertVerified srcs
                let dets := prunedDetails.push s!"m{survIdx}:raw_conc_fallback({domTag}):{wLbl}"
                if okDom then
                  return (true, some "REFUTED_IN_DOMAIN", some "raw_conc_fallback", some domTag,
                    some wLbl, wAssigns, !wAssigns.isEmpty, some kc, dets)
                else if bestOff?.isNone then
                  bestOff? := some ("raw_conc_fallback", domTag, wLbl, wAssigns, wbVals, kc, dets)

    let liftReconstructedSingle (rr : ReconstructedRefutation) (certKind : String) :
        TermElabM (Option (Bool × Option String × Option String × Option String × Option String × Array BindingAssignment × Bool × Option KernelCert × Array String)) := do
      let some prfNegRaw ← liftRawCompNegToRawBranch b.rawBranch rr.prfNegComp rr.isPremise rr.usedSpec
        | return none
      let mut allBr : Array ExactBranchRefute := #[]
      for idx in [0:cleanDatas.size] do
        let bd := cleanDatas[idx]!
        if let some dp := bd.refutePrf? then
          let prReason := bd.pruneReason?.getD "pruned_in_domain"
          let dTag := if prReason == "pruned_premise" then "premise_separation" else "verified_shared"
          allBr := allBr.push {
            rawBranch := bd.rawBranch, prfNegRaw := dp, usedSpec := false,
            inDomain := true, domainTag := dTag, wLbl := s!"m{idx}:{prReason}", wAssigns := #[], wbVals := #[],
            source := prReason, usedRawFb := false
          }
        else
          allBr := allBr.push {
            rawBranch := bd.rawBranch, prfNegRaw, usedSpec := rr.usedSpec, inDomain := true,
            domainTag := rr.domainTag, wLbl := rr.wLbl, wAssigns := rr.wAssigns,
            wbVals := rr.wbVals, source := rr.source, usedRawFb := true
          }
      let some kc ← assembleNegTargetConCert allBr targetExpr certKind | return none
      let dets := prunedDetails.push s!"m{survIdx}:{rr.source}({rr.domainTag}):{rr.wLbl}"
      return some (true, some "REFUTED_IN_DOMAIN", some rr.source, some rr.domainTag,
        some rr.wLbl, rr.wAssigns, !rr.wAssigns.isEmpty, some kc, dets)

    -- 5. P0: Definitional witness reconstruction (no new non-definitional search)
    if enableDefReconstruct && b.hasConcComponent then
      if let (some cand, some rawConc) := (b.cand?, b.rawConcExpr?) then
        let seedWb := match bestOff? with | some (_, _, _, _, wb, _, _) => wb | none => #[]
        if let some rr ← tryReconstructConclusionWithDefs cand rawConc seedWb then
          if let some lifted ← liftReconstructedSingle rr "residual_refuted_reconstructed" then
            return lifted

    -- 6. P1: Domain-constrained re-search (P1a definitional premise, P1b shared-domain conclusion `G_π`)
    if enableDomainResearch then
      if b.hasPreComponent then
        if let (some cand, some rawPre) := (b.cand?, b.rawPreExpr?) then
          if let some rr ← tryDomainResearchPremise cand rawPre enablePass2 then
            if let some lifted ← liftReconstructedSingle rr "residual_refuted_domain_research" then
              return lifted
      if b.hasConcComponent then
        if let (some cand, some rawConc) := (b.cand?, b.rawConcExpr?) then
          if let some rr ← tryDomainResearchConclusion cand rawConc enablePass2 (requireDefs := bestOff?.isNone) then
            if let some lifted ← liftReconstructedSingle rr "residual_refuted_domain_research" then
              return lifted

    match bestOff? with
    | some (src, domTag, wLbl, wAssigns, _wbVals, kc, details) =>
      return (false, some "REFUTED_OFF_DOMAIN", some src, some domTag, some wLbl, wAssigns, !wAssigns.isEmpty, some kc, details)
    | none =>
      return (false, none, none, none, none, #[], false, none, prunedDetails.push s!"m{survIdx}:open")

  -- Multi-survivor disjunction path: every branch must be refuted; in-domain iff EVERY branch is in-domain.
  let mut allRefutes : Array ExactBranchRefute := #[]
  let mut details : Array String := #[]
  let mut allSolved := true
  for idx in [0:cleanDatas.size] do
    let bd := cleanDatas[idx]!
    match ← refuteContractBranchRecursive bd idx enablePass2 enableRawFallback enableDefReconstruct enableDomainResearch with
    | some br =>
      allRefutes := allRefutes.push br
      details := details.push s!"m{idx}:{br.source}({br.domainTag}):{br.wLbl}"
    | none =>
      details := details.push s!"m{idx}:open"
      allSolved := false
      break

  if !allSolved || allRefutes.size != cleanDatas.size then
    return (false, none, none, none, none, #[], false, none, details)

  let usedAnyRawFb := allRefutes.any (·.usedRawFb)
  let certKind := if usedAnyRawFb then "residual_refuted_raw_fallback" else "residual_refuted_exact_target"
  let some kc ← assembleNegTargetConCert allRefutes targetExpr certKind
    | return (false, none, none, none, none, #[], false, none, details)
  let allInDomain := allRefutes.all (·.inDomain)
  let allBrWitnessed := allRefutes.all fun br => !br.wAssigns.isEmpty || br.source.startsWith "pruned_"
  let mut allAssigns : Array BindingAssignment := #[]
  for br in allRefutes do
    allAssigns := allAssigns ++ br.wAssigns
    if let some srcs := extractPass2SourcesFromLabel br.wLbl then
      recordPass2CertVerified srcs
  let refStatus := if allInDomain then "REFUTED_IN_DOMAIN" else "REFUTED_OFF_DOMAIN"
  let domSummary := if allInDomain then "multi_branch_verified" else "multi_branch_unverified"
  let refSource := if usedAnyRawFb then "residual_disj_raw_fallback" else "residual_disj"
  let refWit := String.intercalate " ; " details.toList
  return (allInDomain, some refStatus, some refSource, some domSummary, some refWit, allAssigns, allBrWitnessed, some kc, details)

/-- Try symmetric refutation of `EXACT` `rExpr` (`⊢ ¬R`) and certify `⊢ ¬Target` via `exactPrf : R ↔ Target`. -/
private def certifyExactRefutation (rExpr targetExpr exactPrf : Expr) (enablePass2 : Bool := false) :
    TermElabM (Bool × Option String × Array BindingAssignment × Array WitnessBinderVal × Option KernelCert) := do
  let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegR) ← tryRefuteStatementWithSpecDetailed rExpr (enablePass2 := enablePass2)
    | return (false, none, #[], #[], none)
  let targetEff := if usedSpec then groundLevelParamsToZero targetExpr else targetExpr
  let exactPrfEff := if usedSpec then groundLevelParamsToZero exactPrf else exactPrf
  let negTargetGoal := mkApp (Lean.mkConst ``Not) targetEff
  let refCert? ← safeTry do
    let negTargetPrf ← withLocalDeclD `_hT targetEff fun hT => do
      let hR ← mkAppM ``Iff.mpr #[exactPrfEff, hT]
      mkLambdaFVars #[hT] (mkApp prfNegR hR)
    mkKernelCert "residual_refuted_exact_target" negTargetGoal negTargetPrf
  match refCert? with
  | some rc =>
    if let some srcs := extractPass2SourcesFromLabel wLbl then
      recordPass2CertVerified srcs
    return (true, some wLbl, wAssigns, wbVals, some rc)
  | none =>
    if (extractPass2SourcesFromLabel wLbl).isSome then
      recordPass2CertLiftFailure
    return (false, none, #[], #[], none)

/-- Check whether a certified refutation of a `Target_con` residual counts as in-domain (premise refutations exempt). -/
private def isContractRefutationInDomain (cleanDatas : Array ExactBranchData) (wbVals : Array WitnessBinderVal) :
    TermElabM Bool := do
  let survivors := cleanDatas.filter (·.refutePrf?.isNone)
  if survivors.isEmpty then
    return false
  if survivors.size == 1 then
    let b := survivors[0]!
    if b.hasPreComponent && !b.hasConcComponent then
      -- Premise-only refutation (`rPre`): explicitly exempt from `pre1 ∧ pre2` check.
      return true
    if b.hasPreComponent && b.hasConcComponent then
      let preRefuted ←
        match b.rPreExpr? with
        | some rp => pure (← tryRefuteStatementWithSpecDetailed rp).isSome
        | none => pure false
      if preRefuted then
        return true
    match b.cand? with
    | some c => return ← verifyWitnessSatisfiesCandPre c wbVals
    | none => return false
  else
    -- Disjunction of surviving alignment branches: requires every branch to have an in-domain refutation.
    for b in survivors do
      let preOk ←
        if b.hasPreComponent then
          match b.rPreExpr? with
          | some rp => pure (← tryRefuteStatementWithSpecDetailed rp).isSome
          | none => pure false
        else pure false
      if !preOk then
        if !b.hasConcComponent then
          return false
        let concOk ←
          match b.cand?, b.rConcExpr? with
          | some c, some rcExpr =>
            match ← tryRefuteStatementWithSpecDetailed rcExpr with
            | some (_, _, _, _, bWb, _) => verifyWitnessSatisfiesCandPre c bWb
            | none => pure false
          | _, _ => pure false
        if !concOk then
          return false
    return true

/-- Shared finalizer for `buildExactContractResidual` and `buildExactLogicalResidual`. -/
private def finalizeExactResidual (targetKind : ResidualTargetKind) (s1Raw s2Raw : Expr)
    (cleanDatas : Array ExactBranchData) (targetExpr targetToRaw rExpr targetIffR : Expr)
    (sizeCap rawSz : Nat) (exactCertKind suffCertKind : String) :
    TermElabM (Option (ResidualReduction × Expr × Expr)) := do
  let mut ops : Array RuleId := #[]
  let deadCount := cleanDatas.filter (·.refutePrf?.isSome) |>.size
  if deadCount > 0 then
    ops := ops.push .rPruneRefutedDisjunct
  for b in cleanDatas do
    if b.refutePrf?.isNone then
      ops := ops ++ b.ops

  let rSize := resAstSize rExpr
  if !hasEliminationRule ops || !allExactRules ops || rExpr.isConstOf ``True || rSize >= sizeCap then
    return none

  let rawIff := mkIffExpr s1Raw s2Raw
  let exactGoal := mkIffExpr rExpr targetExpr
  let exactPrf ← mkIffSymm targetIffR
  let some exactCert ← mkKernelCert exactCertKind exactGoal exactPrf | return none
  let suffGoal ← mkArrow rExpr rawIff
  let suffPrf ← withLocalDeclD `_hR rExpr fun hR => do
    let hT ← mkAppM ``Iff.mp #[exactPrf, hR]
    mkLambdaFVars #[hR] (mkApp targetToRaw hT)
  let some suffCert ← mkKernelCert suffCertKind suffGoal suffPrf | return none
  let enablePass2Res ← pass2EntryEnabled "LEANDIFF_PASS2_RESIDUAL" true
  let enableRecRes ← pass2EntryEnabled "LEANDIFF_RESIDUAL_RECURSIVE" true
  let enableRawFb ← pass2EntryEnabled "LEANDIFF_RESIDUAL_RAW_FALLBACK" true
  let enableDefRec ← pass2EntryEnabled "LEANDIFF_DEF_RECONSTRUCT" true
  let enableDomRes ← pass2EntryEnabled "LEANDIFF_DOMAIN_RESEARCH" true
  let (isRefuted, refStatus?, refSource?, domCheck?, refWit?, refAssigns, allBrWit, exactRefCert?, refDetails) ←
    if targetKind == .contract && enableRecRes then
      certifyExactContractRefutationRecursive cleanDatas rExpr targetExpr exactPrf enablePass2Res enableRawFb enableDefRec enableDomRes
    else
      let (hasExactRef, rWit?, rAssigns, wbVals, rCert?) ←
        certifyExactRefutation rExpr targetExpr exactPrf enablePass2Res
      if hasExactRef && rCert?.isSome then
        if targetKind == .contract then
          if ← isContractRefutationInDomain cleanDatas wbVals then
            pure (true, some "REFUTED_IN_DOMAIN", some "residual_monolithic", some "verified_shared", rWit?, rAssigns, !rAssigns.isEmpty, rCert?, #[s!"residual_monolithic:{rWit?.getD ""}"])
          else
            pure (false, some "REFUTED_OFF_DOMAIN", some "residual_monolithic", some "unproved", rWit?, rAssigns, !rAssigns.isEmpty, rCert?, #[s!"residual_monolithic(off_domain):{rWit?.getD ""}"])
        else
          pure (true, some "REFUTED_IN_DOMAIN", some "residual_monolithic", some "verified_shared", rWit?, rAssigns, !rAssigns.isEmpty, rCert?, #[s!"residual_monolithic:{rWit?.getD ""}"])
      else
        pure (false, none, none, none, none, #[], false, none, #[])
  let beqPair? ← extractBeqTheoremPair? rExpr
  let rr : ResidualReduction := {
    status := .reduced
    targetKind := some targetKind
    exactness := some .exact
    residualStmt := some (toString (← ppExpr rExpr))
    rawAstNodes := rawSz
    residualAstNodes := some rSize
    alignmentComplete := true
    opsApplied := traceToCodes ops
    sufficiencyCert := some suffCert
    exactTargetCert := some exactCert
    refuted := isRefuted
    refuteStatus := refStatus?
    refuteSource := refSource?
    domainCheck := domCheck?
    refuteDetails := refDetails
    allBranchesWitnessed := allBrWit
    refuteWitness := refWit?
    refuteAssignments := refAssigns
    exactRefuteCert := exactRefCert?
    beqLhsStmt := beqPair?.map (·.1)
    beqRhsStmt := beqPair?.map (·.2)
  }
  return some (rr, rExpr, suffPrf)

/-- Try building an `EXACT` residual against `Target_con` (ACE Def 2.1). -/
private def buildExactContractResidual (s1Raw s2Raw h1Canon h2Canon : Expr)
    (cands : Array AlignedCandidate) (allComplete : Bool) (sizeCap rawSz : Nat) :
    TermElabM (Option (ResidualReduction × Expr × Expr)) := do
  if !allComplete || cands.isEmpty then
    return none
  if !cands.all (fun c => c.tcRel == .equivalent && c.s1IffC1?.isSome && c.s2IffC2?.isSome) then
    return none

  let rawIff := mkIffExpr s1Raw s2Raw
  let mut branchDatas : Array ExactBranchData := #[]

  for cand in cands do
    let preIff ← mkForallFVars cand.sharedBinders (mkIffExpr cand.pre1 cand.pre2)
    let concIff ← mkForallFVars cand.sharedBinders (mkIffExpr cand.conc1 cand.conc2)
    let rawBr := mkAndExpr preIff concIff
    let some rawToTarget ← buildBranchToRawIff s1Raw s2Raw h1Canon h2Canon cand rawBr | return none

    let mut refutePrf? : Option Expr := none
    let mut pruneReason? : Option String := none
    if cands.size > 1 && cands.size <= 8 then
      -- Premise-component (`preIff`) refutation is explicitly exempt from `pre1 ∧ pre2` verification
      -- because any witness separating `Pre₁ ↔ Pre₂` falsifies `Pre₁ ∧ Pre₂`.
      if let some (_, negPre) ← tryRefuteStatementCert preIff then
        let prfNegBr ← withLocalDeclD `_hBr rawBr fun hBr => do
          let hL ← mkAppM ``And.left #[hBr]
          mkLambdaFVars #[hBr] (mkApp negPre hL)
        if ← verifySubgoalProof (mkApp (Lean.mkConst ``Not) rawBr) prfNegBr then
          refutePrf? := some prfNegBr
          pruneReason? := some "pruned_premise"
      if refutePrf?.isNone then
        -- Conclusion-component (`concIff`) pruning requires the existing witness to satisfy `cand.pre1 ∧ cand.pre2`.
        if let some (_, _, concWbVals, negConc) ← tryRefuteStatementCertDetailed concIff then
          if ← verifyWitnessSatisfiesCandPre cand concWbVals then
            let prfNegBr ← withLocalDeclD `_hBr rawBr fun hBr => do
              let hR ← mkAppM ``And.right #[hBr]
              mkLambdaFVars #[hBr] (mkApp negConc hR)
            if ← verifySubgoalProof (mkApp (Lean.mkConst ``Not) rawBr) prfNegBr then
              refutePrf? := some prfNegBr
              pruneReason? := some "pruned_conclusion_in_domain"

    let (rPre, hPreEqv, opsPre) ← withBindersOnlyLCtx cand.sharedBinders
      (simplifyUniversallyQuantifiedIff cand.sharedBinders cand.pre1 cand.pre2)
    let (rConc, hConcEqv, opsConc) ← withBindersOnlyLCtx cand.sharedBinders
      (simplifyUniversallyQuantifiedIff cand.sharedBinders cand.conc1 cand.conc2)
    let (rBr, brEqv, opsBr) ← do
      let hComb ← mkAppM ``res_and_congr #[hPreEqv, hConcEqv]
      if rPre.isConstOf ``True && rConc.isConstOf ``True then
        let hDrop ← mkAppM ``res_true_and_iff #[Lean.mkConst ``True]
        pure (Lean.mkConst ``True, ← mkIffTrans hComb hDrop, (opsPre ++ opsConc).push .rUnitNorm)
      else if rPre.isConstOf ``True then
        let hDrop ← mkAppM ``res_true_and_iff #[rConc]
        pure (rConc, ← mkIffTrans hComb hDrop, (opsPre ++ opsConc).push .rUnitNorm)
      else if rConc.isConstOf ``True then
        let hDrop ← mkAppM ``res_and_true_iff #[rPre]
        pure (rPre, ← mkIffTrans hComb hDrop, (opsPre ++ opsConc).push .rUnitNorm)
      else
        pure (mkAndExpr rPre rConc, hComb, (opsPre ++ opsConc).push .rAndCongr)
    branchDatas := branchDatas.push {
      rawBranch := rawBr, rawToTarget := rawToTarget, rBranch := rBr,
      brEqv := brEqv, ops := opsBr, refutePrf? := refutePrf?, pruneReason? := pruneReason?,
      cand? := some cand,
      hasPreComponent := !rPre.isConstOf ``True,
      hasConcComponent := !rConc.isConstOf ``True,
      rPreExpr? := some rPre,
      rConcExpr? := some rConc,
      rawPreExpr? := some preIff,
      rawConcExpr? := some concIff,
      hPreEqv? := some hPreEqv,
      hConcEqv? := some hConcEqv
    }

  let anyAlive := branchDatas.any (·.refutePrf?.isNone)
  let cleanDatas :=
    if anyAlive then branchDatas
    else branchDatas.map fun b => { b with refutePrf? := none }

  let orPairs := cleanDatas.map fun b => (b.rawBranch, b.rawToTarget)
  let (targetCon, targetToRaw) ← mkOrElimArray orPairs rawIff
  let (assembledTarget, rExpr, targetIffR) ← assemblePrunedOr cleanDatas cleanDatas
  if !(← safeDefEq assembledTarget targetCon) then
    return none

  finalizeExactResidual .contract s1Raw s2Raw cleanDatas targetCon targetToRaw rExpr targetIffR sizeCap rawSz
    "residual_exact_contract" "residual_suff_exact_contract"

/-- Try building an `EXACT` residual against `Target_log` (pointwise equivalence disjunction). -/
private def buildExactLogicalResidual (s1Raw s2Raw h1Canon h2Canon : Expr)
    (cands : Array AlignedCandidate) (allComplete : Bool) (sizeCap rawSz : Nat) :
    TermElabM (Option (ResidualReduction × Expr × Expr)) := do
  if !allComplete || cands.isEmpty then
    return none
  if !cands.all (fun c => c.tcRel == .equivalent && c.s1IffC1?.isSome && c.s2IffC2?.isSome) then
    return none

  let rawIff := mkIffExpr s1Raw s2Raw
  let mut branchDatas : Array ExactBranchData := #[]

  for cand in cands do
    let s1ToC1 ← mkIffTrans h1Canon cand.s1IffC1?.get!
    let s2ToC2 ← mkIffTrans h2Canon cand.s2IffC2?.get!
    let imp1 ← mkArrow cand.pre1 cand.conc1
    let imp2 ← mkArrow cand.pre2 cand.conc2
    let rawBr ← mkForallFVars cand.sharedBinders (mkIffExpr imp1 imp2)

    let rawToTarget? ← safeTry
      (withLocalDeclD `_hLogBr rawBr fun hBr => do
        let mp ← withLocalDeclD `_hc1 cand.c1Form fun hc1 => do
          let brAtX := mkAppN hBr cand.sharedBinders
          let c1AtX := mkAppN hc1 cand.sharedBinders
          let res2 ← mkAppM ``Iff.mp #[brAtX, c1AtX]
          mkLambdaFVars (#[hc1] ++ cand.sharedBinders) res2
        let mpr ← withLocalDeclD `_hc2 cand.c2Form fun hc2 => do
          let brAtX := mkAppN hBr cand.sharedBinders
          let c2AtX := mkAppN hc2 cand.sharedBinders
          let res1 ← mkAppM ``Iff.mpr #[brAtX, c2AtX]
          mkLambdaFVars (#[hc2] ++ cand.sharedBinders) res1
        let cIff ← mkAppM ``Iff.intro #[mp, mpr]
        let tailIff ← mkIffTrans cIff (← mkIffSymm s2ToC2)
        let rawPrf ← mkIffTrans s1ToC1 tailIff
        return some (← mkLambdaFVars #[hBr] rawPrf))
    let some rawToTarget := rawToTarget? | return none

    let mut refutePrf? : Option Expr := none
    if cands.size > 1 && cands.size <= 8 then
      if let some (_, negBr) ← tryRefuteStatementCert rawBr then
        if ← verifySubgoalProof (mkApp (Lean.mkConst ``Not) rawBr) negBr then
          refutePrf? := some negBr

    let preIffGoal ← mkForallFVars cand.sharedBinders (mkIffExpr cand.pre1 cand.pre2)
    let hPreAll? ← tryProveLocalGoal preIffGoal false
    let (rBr, brEqv, opsBr) ← withBindersOnlyLCtx cand.sharedBinders do
      match hPreAll? with
      | some hPreAll =>
        let preBothTrue := cand.pre1.isConstOf ``True && cand.pre2.isConstOf ``True
        let factorRule : RuleId := if preBothTrue then .rUnitNorm else .rFactorSharedPremise
        let rec simpLog (idx : Nat) : TermElabM (Expr × Expr × Expr × Array RuleId) := do
          if _h : idx >= cand.sharedBinders.size then
            let origB := mkIffExpr imp1 imp2
            let hPreX := mkAppN hPreAll cand.sharedBinders
            let underPre ← mkAppM ``res_imp_congr_under_pre #[cand.pre1, cand.pre2, cand.conc1, cand.conc2, hPreX]
            let concIff := mkIffExpr cand.conc1 cand.conc2
            let factoredGoal ← mkArrow cand.pre1 concIff
            let (innerSimConc, innerIffInPre, cOps) ← withLocalDeclD `_hp1 cand.pre1 fun _ => do
              if let some prfTrue ← tryProveIff cand.conc1 cand.conc2 false then
                let eqvT ← mkAppM ``res_true_iff_of_true #[concIff, prfTrue]
                let cRule : RuleId := if cand.conc1.isConstOf ``True && cand.conc2.isConstOf ``True then .rUnitNorm else .rCancelEquivComponent
                return (Lean.mkConst ``True, eqvT, #[cRule])
              match ← cancelSharedConjunctsLocal cand.conc1 cand.conc2 with
              | some (sc, si, ops) => return (sc, si, ops)
              | none => return (concIff, mkApp (Lean.mkConst ``Iff.refl) concIff, #[])
            let simpUnderPre ← mkArrow cand.pre1 innerSimConc
            let liftIff? ← safeTry do
              let mp ← withLocalDeclD `_hf factoredGoal fun hf =>
                withLocalDeclD `_hp1 cand.pre1 fun hp1 => do
                  let r1 ← mkAppM ``Iff.mp #[innerIffInPre, mkApp hf hp1]
                  mkLambdaFVars #[hf, hp1] r1
              let mpr ← withLocalDeclD `_hs simpUnderPre fun hs =>
                withLocalDeclD `_hp1 cand.pre1 fun hp1 => do
                  let r1 ← mkAppM ``Iff.mpr #[innerIffInPre, mkApp hs hp1]
                  mkLambdaFVars #[hs, hp1] r1
              let impEqv ← mkAppM ``Iff.intro #[mp, mpr]
              let mut total ← mkIffTrans underPre impEqv
              let mut finalOut := simpUnderPre
              let mut allOps := #[factorRule] ++ cOps
              if innerSimConc.isConstOf ``True then
                let dropImp ← mkAppM ``res_imp_true_iff #[cand.pre1]
                total ← mkIffTrans total dropImp
                finalOut := Lean.mkConst ``True
                allOps := allOps.push .rUnitNorm
              else if cand.pre1.isConstOf ``True then
                let dropTrueImp ← mkAppM ``res_true_imp_iff #[innerSimConc]
                total ← mkIffTrans total dropTrueImp
                finalOut := innerSimConc
                allOps := allOps.push .rUnitNorm
              if ← verifySubgoalProof (mkIffExpr origB finalOut) total then
                return some (finalOut, total, allOps)
              return none
            if let some (su, tot, allOps) := liftIff? then
              return (origB, su, tot, allOps)
            if cand.pre1.isConstOf ``True then
              let dropTrueImp ← mkAppM ``res_true_imp_iff #[concIff]
              let tot ← mkIffTrans underPre dropTrueImp
              return (origB, concIff, tot, #[.rUnitNorm])
            return (origB, factoredGoal, underPre, #[factorRule])
          else
            let x := cand.sharedBinders[idx]!
            let (origTail, simTail, tailIff, ops) ← simpLog (idx + 1)
            peelSingleBinderExact x origTail simTail tailIff ops
        let (origBrBuilt, simBr, brIff, ops) ← simpLog 0
        if ← safeDefEq origBrBuilt rawBr then
          pure (simBr, brIff, ops)
        else
          pure (rawBr, mkApp (Lean.mkConst ``Iff.refl) rawBr, #[])
      | none =>
        simplifyUniversallyQuantifiedIff cand.sharedBinders imp1 imp2

    branchDatas := branchDatas.push {
      rawBranch := rawBr, rawToTarget := rawToTarget, rBranch := rBr,
      brEqv := brEqv, ops := opsBr, refutePrf? := refutePrf?
    }

  let anyAlive := branchDatas.any (·.refutePrf?.isNone)
  let cleanDatas :=
    if anyAlive then branchDatas
    else branchDatas.map fun b => { b with refutePrf? := none }

  let orPairs := cleanDatas.map fun b => (b.rawBranch, b.rawToTarget)
  let (targetLog, targetToRaw) ← mkOrElimArray orPairs rawIff
  let (assembledTarget, rExpr, targetIffR) ← assemblePrunedOr cleanDatas cleanDatas
  if !(← safeDefEq assembledTarget targetLog) then
    return none

  finalizeExactResidual .logical s1Raw s2Raw cleanDatas targetLog targetToRaw rExpr targetIffR sizeCap rawSz
    "residual_exact_logical" "residual_suff_exact_logical"

/-- Try building an `EXACT` residual against `Target_con` (ACE Def 2.1) or `Target_log`. -/
private def buildExactResidual (s1Raw s2Raw h1Canon h2Canon : Expr)
    (cands : Array AlignedCandidate) (allComplete : Bool) (sizeCap rawSz : Nat) :
    TermElabM (Option (ResidualReduction × Expr × Expr)) := do
  let con? ← buildExactContractResidual s1Raw s2Raw h1Canon h2Canon cands allComplete sizeCap rawSz
  let log? ← buildExactLogicalResidual s1Raw s2Raw h1Canon h2Canon cands allComplete sizeCap rawSz
  match con?, log? with
  | some c, some l =>
    if c.1.refuted && !l.1.refuted then return some c
    if l.1.refuted && !c.1.refuted then return some l
    let cSz := c.1.residualAstNodes.getD rawSz
    let lSz := l.1.residualAstNodes.getD rawSz
    if cSz <= lSz then return some c else return some l
  | some c, none => return some c
  | none, some l => return some l
  | none, none => return none

/-! ## Lossy Structural Congruence Peeling & One-Way Completion -/

mutual
/--
Peel shared single-differing-argument outer application spines on term equality `t1 = t2`,
returning `(subProp, prf : subProp → t1 = t2, trace)`. NEVER splits multi-arg non-injective ops.
-/
private partial def peelTermEq (t1 t2 : Expr) (depth : Nat := 0) :
    TermElabM (Expr × Expr × Array RuleId) := do
  if ← safeDefEq t1 t2 then
    let prf ← withLocalDeclD `_hT (Lean.mkConst ``True) fun hT => do
      mkLambdaFVars #[hT] (← mkEqRefl t1)
    return (Lean.mkConst ``True, prf, #[])
  let fallback : TermElabM (Expr × Expr × Array RuleId) := do
    let eqG ← mkEqWithType (← inferType t1) t1 t2
    let idPrf ← withLocalDeclD `_hEq eqG fun h => mkLambdaFVars #[h] h
    return (eqG, idPrf, #[])
  if depth >= 6 then
    return ← fallback
  let fn1 := t1.getAppFn
  let fn2 := t2.getAppFn
  let args1 := t1.getAppArgs
  let args2 := t2.getAppArgs
  if args1.isEmpty || args1.size != args2.size then
    return ← fallback
  if !(← safeDefEq fn1 fn2) then
    return ← fallback
  let mut diffIdxs : Array Nat := #[]
  for i in [0:args1.size] do
    if !(← safeDefEq args1[i]! args2[i]!) then
      diffIdxs := diffIdxs.push i
  if diffIdxs.size != 1 then
    return ← fallback
  let diffIdx := diffIdxs[0]!
  let a1 := args1[diffIdx]!
  let a2 := args2[diffIdx]!
  let a1Ty ← instantiateMVars (← inferType a1)
  let a2Ty ← instantiateMVars (← inferType a2)
  if a1Ty.isSort || (← isProp a1Ty) || !(← safeDefEq a1Ty a2Ty) then
    return ← fallback
  let ctxFn? ← safeTry
    (withLocalDeclD `_z a1Ty fun z => do
      let appZ := mkAppN fn1 (args1.set! diffIdx z)
      Meta.check appZ
      let appA1 := mkAppN fn1 (args1.set! diffIdx a1)
      let appA2 := mkAppN fn2 (args2.set! diffIdx a2)
      if !(← safeDefEq appA1 t1) || !(← safeDefEq appA2 t2) then
        return none
      return some (← mkLambdaFVars #[z] appZ))
  let some ctxFn := ctxFn? | return ← fallback
  let (sub, subPrf, ops) ← peelTermEq a1 a2 (depth + 1)
  let eqG ← mkEqWithType (← inferType t1) t1 t2
  let lifted? ← safeTry
    (withLocalDeclD `_hSub sub fun hSub => do
      let aEqPrf := mkApp subPrf hSub
      let cPrf ← mkAppM ``congrArg #[ctxFn, aEqPrf]
      let lam ← mkLambdaFVars #[hSub] cPrf
      if ← verifySubgoalProof (← mkArrow sub eqG) lam then
        return some lam
      return none)
  match lifted? with
  | some lp => return (sub, lp, ops.push .rPeelTermCongr)
  | none => return ← fallback

/--
Peel logical connectives (`¬`, `∧`, `∨`, `→`, `∀`, `∃`) and shared predicate applications
`F a ↔ F b` into `(subProp, prf : subProp → (p ↔ q), trace)`.
-/
private partial def peelPropIff (p q : Expr) (depth : Nat := 0) :
    TermElabM (Expr × Expr × Array RuleId) := do
  if ← safeDefEq p q then
    let isBothTrue := p.isConstOf ``True && q.isConstOf ``True
    let ops : Array RuleId :=
      if isBothTrue then #[.rUnitNorm]
      else if depth > 0 then #[.rCancelEquivComponent]
      else #[]
    return (Lean.mkConst ``True, ← withLocalDeclD `_hT (Lean.mkConst ``True) fun hT =>
      mkLambdaFVars #[hT] (mkApp (Lean.mkConst ``Iff.refl) p), ops)
  let iffPQ := mkIffExpr p q
  let fallback : TermElabM (Expr × Expr × Array RuleId) := do
    let idPrf ← withLocalDeclD `_hIff iffPQ fun h => mkLambdaFVars #[h] h
    return (iffPQ, idPrf, #[])
  if depth >= 8 then
    return ← fallback
  if !(p.isAppOfArity ``And 2) && !(p.isAppOfArity ``Or 2) && !p.isForall then
    if let some prf ← tryProveIff p q false then
      if ← verifySubgoalProof iffPQ prf then
        let lam ← withLocalDeclD `_hT (Lean.mkConst ``True) fun hT => mkLambdaFVars #[hT] prf
        let rule : RuleId := if p.isConstOf ``True && q.isConstOf ``True then .rUnitNorm else .rCancelEquivComponent
        return (Lean.mkConst ``True, lam, #[rule])
  if p.isAppOfArity ``Not 1 && q.isAppOfArity ``Not 1 then
    let (sub, prf, ops) ← peelPropIff (p.getArg! 0) (q.getArg! 0) (depth + 1)
    let resPrf ← withLocalDeclD `_hSub sub fun hSub => do
      mkLambdaFVars #[hSub] (← mkAppM ``res_not_congr #[mkApp prf hSub])
    return (sub, resPrf, ops.push .rPeelNot)
  let combineBinary (isAnd : Bool) (p1 p2 q1 q2 : Expr) : TermElabM (Expr × Expr × Array RuleId) := do
    let (subA, prfA, opsA) ← peelPropIff p1 q1 (depth + 1)
    let (subB, prfB, opsB) ← peelPropIff p2 q2 (depth + 1)
    let congrConst := if isAnd then ``res_and_congr else ``res_or_congr
    let opTag : RuleId := if isAnd then .rPeelAnd else .rPeelOr
    if subA.isConstOf ``True && subB.isConstOf ``True then
      let prf ← withLocalDeclD `_hT (Lean.mkConst ``True) fun hT => do
        let c ← mkAppM congrConst #[mkApp prfA hT, mkApp prfB hT]
        mkLambdaFVars #[hT] c
      return (Lean.mkConst ``True, prf, opsA ++ opsB ++ #[opTag])
    else if subA.isConstOf ``True then
      let prf ← withLocalDeclD `_hSub subB fun hSub => do
        let c ← mkAppM congrConst #[mkApp prfA (Lean.mkConst ``True.intro), mkApp prfB hSub]
        mkLambdaFVars #[hSub] c
      return (subB, prf, opsA ++ opsB ++ #[opTag, .rUnitNorm])
    else if subB.isConstOf ``True then
      let prf ← withLocalDeclD `_hSub subA fun hSub => do
        let c ← mkAppM congrConst #[mkApp prfA hSub, mkApp prfB (Lean.mkConst ``True.intro)]
        mkLambdaFVars #[hSub] c
      return (subA, prf, opsA ++ opsB ++ #[opTag, .rUnitNorm])
    else
      let sub := mkAndExpr subA subB
      let prf ← withLocalDeclD `_hSub sub fun hSub => do
        let h1 ← mkAppM ``And.left #[hSub]
        let h2 ← mkAppM ``And.right #[hSub]
        let c ← mkAppM congrConst #[mkApp prfA h1, mkApp prfB h2]
        mkLambdaFVars #[hSub] c
      return (sub, prf, opsA ++ opsB ++ #[opTag])
  if p.isAppOfArity ``And 2 && q.isAppOfArity ``And 2 then
    return ← combineBinary true (p.getArg! 0) (p.getArg! 1) (q.getArg! 0) (q.getArg! 1)
  if p.isAppOfArity ``Or 2 && q.isAppOfArity ``Or 2 then
    return ← combineBinary false (p.getArg! 0) (p.getArg! 1) (q.getArg! 0) (q.getArg! 1)
  if p.isAppOfArity ``Exists 2 && q.isAppOfArity ``Exists 2 then
    let dom1 := p.getArg! 0
    let dom2 := q.getArg! 0
    if ← safeDefEq dom1 dom2 then
      let pLam := p.getArg! 1
      let qLam := q.getArg! 1
      let innerRes ← withLocalDeclD `_ex dom1 fun x => do
        let b1 := (mkApp pLam x).headBeta
        let b2 := (mkApp qLam x).headBeta
        let (subB, prfB, ops) ← peelPropIff b1 b2 (depth + 1)
        let usesX := subB.containsFVar x.fvarId!
        let lamPrf ← mkLambdaFVars #[x] prfB
        let pPred ← mkLambdaFVars #[x] b1
        let qPred ← mkLambdaFVars #[x] b2
        let subClosed ← if usesX then mkForallFVars #[x] subB else pure subB
        return (subClosed, usesX, lamPrf, pPred, qPred, ops)
      let (sub, usesX, lamPrf, pPred, qPred, ops) := innerRes
      let prf ← withLocalDeclD `_hSub sub fun hSub => do
        let hPoint ← withLocalDeclD `_ex dom1 fun y => do
          let argSub := if usesX then mkApp hSub y else hSub
          mkLambdaFVars #[y] (mkApp2 lamPrf y argSub)
        let exPrf ← mkAppM ``res_exists_congr #[pPred, qPred, hPoint]
        mkLambdaFVars #[hSub] exPrf
      if ← verifySubgoalProof (← mkArrow sub iffPQ) prf then
        return (sub, prf, ops.push .rPeelExists)
  if p.isForall && q.isForall then
    let pDom := p.bindingDomain!
    let qDom := q.bindingDomain!
    let isP ← safeTryBool (isProp pDom)
    let isQ ← safeTryBool (isProp qDom)
    if isP && isQ then
      match ← collectLeadingNonDepPropPremises p, ← collectLeadingNonDepPropPremises q with
      | some (atomsP, concP), some (atomsQ, concQ) =>
        let preP := mkAndArray atomsP
        let preQ := mkAndArray atomsQ
        let arrowP ← mkArrow preP concP
        let arrowQ ← mkArrow preQ concQ
        let hUncP? ← if ← safeDefEq p arrowP then pure (some (mkApp (Lean.mkConst ``Iff.refl) p)) else proveAndRearrange p arrowP
        let hUncQ? ← if ← safeDefEq q arrowQ then pure (some (mkApp (Lean.mkConst ``Iff.refl) q)) else proveAndRearrange q arrowQ
        if let (some hUncP, some hUncQ) := (hUncP?, hUncQ?) then
          let (subConc, prfConc, opsConc) ← peelPropIff concP concQ (depth + 1)
          let (subPre, prfPre, opsPre) ← do
            if let some hPreEqv ← tryProveIff preP preQ false then
              let prfPre ← withLocalDeclD `_hT (Lean.mkConst ``True) fun hT => mkLambdaFVars #[hT] hPreEqv
              let rule : RuleId := if preP.isConstOf ``True && preQ.isConstOf ``True then .rUnitNorm else .rCancelEquivComponent
              pure (Lean.mkConst ``True, prfPre, #[rule])
            else if atomsP.size == 1 && atomsQ.size == 1 then
              peelPropIff preP preQ (depth + 1)
            else
              -- Unordered proved-equivalence matching; unmatched remainder stays as whole conjunction (no positional pairing).
              let mut usedQ := Array.replicate atomsQ.size false
              let mut matched1 : Array Expr := #[]
              let mut matched2 : Array Expr := #[]
              let mut matchedPrfs : Array Expr := #[]
              let mut rem1 : Array Expr := #[]
              for a1 in atomsP do
                let mut hit? : Option (Nat × Expr) := none
                for j in [0:atomsQ.size] do
                  if !usedQ[j]! && hit?.isNone then
                    if let some prf ← tryProveIff a1 atomsQ[j]! false then
                      hit? := some (j, prf)
                match hit? with
                | some (j, prf) =>
                  usedQ := usedQ.set! j true
                  matched1 := matched1.push a1
                  matched2 := matched2.push atomsQ[j]!
                  matchedPrfs := matchedPrfs.push prf
                | none =>
                  rem1 := rem1.push a1
              let mut rem2 : Array Expr := #[]
              for j in [0:atomsQ.size] do
                if !usedQ[j]! then
                  rem2 := rem2.push atomsQ[j]!
              if matched1.isEmpty then
                let wholeIff := mkIffExpr preP preQ
                let idPrf ← withLocalDeclD `_hW wholeIff fun hW => mkLambdaFVars #[hW] hW
                pure (wholeIff, idPrf, #[])
              else
                let built? ← safeTry do
                  let shared1 := mkAndArray matched1
                  let shared2 := mkAndArray matched2
                  let rest1 := mkAndArray rem1
                  let rest2 := mkAndArray rem2
                  let tgt1 := if rem1.isEmpty then shared1 else mkAndExpr shared1 rest1
                  let tgt2 := if rem2.isEmpty then shared2 else mkAndExpr shared2 rest2
                  let some hSplit1 ← proveAndRearrange preP tgt1 | return none
                  let some hSplit2 ← proveAndRearrange preQ tgt2 | return none
                  let k := matchedPrfs.size
                  let mut hShared := matchedPrfs[k - 1]!
                  let mut idx := k - 1
                  while idx > 0 do
                    idx := idx - 1
                    hShared ← mkAppM ``res_and_congr #[matchedPrfs[idx]!, hShared]
                  let preSubOps : Array RuleId :=
                    if matched1.any (fun e => !e.isConstOf ``True) then #[.rCancelSharedConjunct]
                    else #[.rUnitNorm]
                  if rem1.isEmpty && rem2.isEmpty then
                    let hEqv ← mkIffTrans hSplit1 (← mkIffTrans hShared (← mkIffSymm hSplit2))
                    let pUnit ← withLocalDeclD `_hT (Lean.mkConst ``True) fun hT => mkLambdaFVars #[hT] hEqv
                    return some (Lean.mkConst ``True, pUnit, preSubOps)
                  else
                    let restIff := mkIffExpr rest1 rest2
                    let (subP, normOps) ←
                      if rem1.isEmpty then pure (rest2, preSubOps.push .rUnitNorm)
                      else if rem2.isEmpty then pure (rest1, preSubOps.push .rUnitNorm)
                      else pure (restIff, preSubOps)
                    let liftPrf ← withLocalDeclD `_hSubP subP fun hSubP => do
                      let hRestIff ←
                        if rem1.isEmpty then mkAppM ``Iff.mpr #[← mkAppM ``res_true_iff_eqv #[rest2], hSubP]
                        else if rem2.isEmpty then mkAppM ``Iff.mpr #[← mkAppM ``res_iff_true_eqv #[rest1], hSubP]
                        else pure hSubP
                      let hPair ←
                        if rem1.isEmpty then
                          let hT2 ← mkAppM ``Iff.mp #[hRestIff, Lean.mkConst ``True.intro]
                          withLocalDeclD `_hs1 shared1 fun hs1 => do
                            mkAppM ``Iff.intro #[
                              ← mkLambdaFVars #[hs1] (← mkAppM ``And.intro #[← mkAppM ``Iff.mp #[hShared, hs1], hT2]),
                              ← withLocalDeclD `_hsr (mkAndExpr shared2 rest2) fun hsr => do
                                mkLambdaFVars #[hsr] (← mkAppM ``Iff.mpr #[hShared, ← mkAppM ``And.left #[hsr]])
                            ]
                        else if rem2.isEmpty then
                          let hT1 ← mkAppM ``Iff.mpr #[hRestIff, Lean.mkConst ``True.intro]
                          withLocalDeclD `_hsr (mkAndExpr shared1 rest1) fun hsr => do
                            mkAppM ``Iff.intro #[
                              ← mkLambdaFVars #[hsr] (← mkAppM ``Iff.mp #[hShared, ← mkAppM ``And.left #[hsr]]),
                              ← withLocalDeclD `_hs2 shared2 fun hs2 => do
                                mkLambdaFVars #[hs2] (← mkAppM ``And.intro #[← mkAppM ``Iff.mpr #[hShared, hs2], hT1])
                            ]
                        else
                          mkAppM ``res_and_congr #[hShared, hRestIff]
                      let hPreIff ← mkIffTrans hSplit1 (← mkIffTrans hPair (← mkIffSymm hSplit2))
                      mkLambdaFVars #[hSubP] hPreIff
                    return some (subP, liftPrf, normOps)
                match built? with
                | some res => pure res
                | none =>
                  let wholeIff := mkIffExpr preP preQ
                  let idPrf ← withLocalDeclD `_hW wholeIff fun hW => mkLambdaFVars #[hW] hW
                  pure (wholeIff, idPrf, #[])
          let (subAll, prfImpRaw, allOps) ←
            if subPre.isConstOf ``True && subConc.isConstOf ``True then
              let p0 ← withLocalDeclD `_hT (Lean.mkConst ``True) fun hT => do
                let c ← mkAppM ``res_contract_to_imp_iff #[preP, preQ, concP, concQ, mkApp prfPre hT, mkApp prfConc hT]
                let lifted ← mkIffTrans hUncP (← mkIffTrans c (← mkIffSymm hUncQ))
                mkLambdaFVars #[hT] lifted
              pure (Lean.mkConst ``True, p0, opsPre ++ opsConc ++ #[.rPeelImpCongr])
            else if subPre.isConstOf ``True then
              let p0 ← withLocalDeclD `_hSub subConc fun hSub => do
                let c ← mkAppM ``res_contract_to_imp_iff #[preP, preQ, concP, concQ, mkApp prfPre (Lean.mkConst ``True.intro), mkApp prfConc hSub]
                let lifted ← mkIffTrans hUncP (← mkIffTrans c (← mkIffSymm hUncQ))
                mkLambdaFVars #[hSub] lifted
              pure (subConc, p0, opsPre ++ opsConc ++ #[.rPeelImpCongr, .rUnitNorm])
            else if subConc.isConstOf ``True then
              let p0 ← withLocalDeclD `_hSub subPre fun hSub => do
                let c ← mkAppM ``res_contract_to_imp_iff #[preP, preQ, concP, concQ, mkApp prfPre hSub, mkApp prfConc (Lean.mkConst ``True.intro)]
                let lifted ← mkIffTrans hUncP (← mkIffTrans c (← mkIffSymm hUncQ))
                mkLambdaFVars #[hSub] lifted
              pure (subPre, p0, opsPre ++ opsConc ++ #[.rPeelImpCongr, .rUnitNorm])
            else
              let comb := mkAndExpr subPre subConc
              let p0 ← withLocalDeclD `_hSub comb fun hSub => do
                let h1 ← mkAppM ``And.left #[hSub]
                let h2 ← mkAppM ``And.right #[hSub]
                let c ← mkAppM ``res_contract_to_imp_iff #[preP, preQ, concP, concQ, mkApp prfPre h1, mkApp prfConc h2]
                let lifted ← mkIffTrans hUncP (← mkIffTrans c (← mkIffSymm hUncQ))
                mkLambdaFVars #[hSub] lifted
              pure (comb, p0, opsPre ++ opsConc ++ #[.rPeelImpCongr])
          if ← verifySubgoalProof (← mkArrow subAll iffPQ) prfImpRaw then
            return (subAll, prfImpRaw, allOps)
      | _, _ => return ← fallback
    if !isP && !isQ then
      if ← safeDefEq pDom qDom then
        let innerRes ← withLocalDecl p.bindingName! p.bindingInfo! pDom fun x => do
          let b1 := p.bindingBody!.instantiate1 x
          let b2 := q.bindingBody!.instantiate1 x
          let (subB, prfB, ops) ← peelPropIff b1 b2 (depth + 1)
          let usesX := subB.containsFVar x.fvarId!
          let lamPrf ← mkLambdaFVars #[x] prfB
          let pPred ← mkLambdaFVars #[x] b1
          let qPred ← mkLambdaFVars #[x] b2
          let subClosed ← if usesX then mkForallFVars #[x] subB else pure subB
          return (subClosed, usesX, lamPrf, pPred, qPred, ops)
        let (sub, usesX, lamPrf, pPred, qPred, ops) := innerRes
        let prf ← withLocalDeclD `_hSub sub fun hSub => do
          let hPoint ← withLocalDecl p.bindingName! p.bindingInfo! pDom fun y => do
            let argSub := if usesX then mkApp hSub y else hSub
            mkLambdaFVars #[y] (mkApp2 lamPrf y argSub)
          let faPrf ← mkAppM ``res_forall_congr #[pPred, qPred, hPoint]
          mkLambdaFVars #[hSub] faPrf
        if ← verifySubgoalProof (← mkArrow sub iffPQ) prf then
          return (sub, prf, ops.push .rPeelForall)
  let fnP := p.getAppFn
  let fnQ := q.getAppFn
  let argsP := p.getAppArgs
  let argsQ := q.getAppArgs
  if !argsP.isEmpty && argsP.size == argsQ.size && (← safeDefEq fnP fnQ) then
    let mut diffIdxs : Array Nat := #[]
    for i in [0:argsP.size] do
      if !(← safeDefEq argsP[i]! argsQ[i]!) then
        diffIdxs := diffIdxs.push i
    if diffIdxs.size == 1 then
      let diffIdx := diffIdxs[0]!
      let a1 := argsP[diffIdx]!
      let a2 := argsQ[diffIdx]!
      let a1Ty ← instantiateMVars (← inferType a1)
      let a2Ty ← instantiateMVars (← inferType a2)
      if !a1Ty.isSort && !(← isProp a1Ty) && (← safeDefEq a1Ty a2Ty) then
        let ctxFn? ← safeTry
          (withLocalDeclD `_z a1Ty fun z => do
            let appZ := mkAppN fnP (argsP.set! diffIdx z)
            Meta.check appZ
            let app1 := mkAppN fnP (argsP.set! diffIdx a1)
            let app2 := mkAppN fnQ (argsQ.set! diffIdx a2)
            if !(← safeDefEq app1 p) || !(← safeDefEq app2 q) then
              return none
            return some (← mkLambdaFVars #[z] appZ))
        if let some ctxFn := ctxFn? then
          let (sub, subEqPrf, ops) ← peelTermEq a1 a2 (depth + 1)
          let lifted? ← safeTry
            (withLocalDeclD `_hSub sub fun hSub => do
              let aEq := mkApp subEqPrf hSub
              let iffPrf ← mkAppM ``res_congr_eq_to_iff #[ctxFn, aEq]
              let lam ← mkLambdaFVars #[hSub] iffPrf
              if ← verifySubgoalProof (← mkArrow sub iffPQ) lam then
                return some lam
              return none)
          if let some lp := lifted? then
            return (sub, lp, ops.push .rPeelPredCongr)
  return ← fallback
end

private def evaluateLossyCandidate (s1Raw s2Raw rExpr suffPrf : Expr) (ops : Array RuleId)
    (targetKind : ResidualTargetKind) (allComplete : Bool) (sizeCap rawSz : Nat)
    (certKind : String := "residual_suff_lossy") :
    TermElabM (Option (ResidualReduction × Expr × Expr)) := do
  let rSize := resAstSize rExpr
  if !hasEliminationRule ops || rExpr.isConstOf ``True || rSize >= sizeCap then
    return none
  let rawIff := mkIffExpr s1Raw s2Raw
  let suffGoal ← mkArrow rExpr rawIff
  let some suffCert ← mkKernelCert certKind suffGoal suffPrf | return none
  -- Anti-False-Reduction Guard (`docs/RESIDUAL_SPEC.md` §4): never emit a refutable LOSSY residual.
  if (← tryRefuteStatementWithSpecDetailed rExpr).isSome then
    return none
  let beqPair? ← extractBeqTheoremPair? rExpr
  let rr : ResidualReduction := {
    status := .reduced
    targetKind := some targetKind
    exactness := some .lossy
    residualStmt := some (toString (← ppExpr rExpr))
    rawAstNodes := rawSz
    residualAstNodes := some rSize
    alignmentComplete := allComplete
    opsApplied := traceToCodes ops
    sufficiencyCert := some suffCert
    exactTargetCert := none
    beqLhsStmt := beqPair?.map (·.1)
    beqRhsStmt := beqPair?.map (·.2)
  }
  return some (rr, rExpr, suffPrf)

/-- Try `LOSSY` reductions via one-way completion, aligned conclusion/premise peeling, and direct peeling. -/
private def buildLossyResidual (s1Raw s2Raw s1Canon s2Canon h1Canon h2Canon : Expr)
    (cands : Array AlignedCandidate) (allComplete : Bool)
    (closedImp? : Option (Bool × Expr)) (sizeCap rawSz : Nat) :
    TermElabM (Option (ResidualReduction × Expr × Expr)) := do
  let mut best? : Option (ResidualReduction × Expr × Expr) := none
  let consider (candOpt : Option (ResidualReduction × Expr × Expr))
      (cur? : Option (ResidualReduction × Expr × Expr)) : Option (ResidualReduction × Expr × Expr) :=
    match candOpt, cur? with
    | none, cur => cur
    | some c, none => some c
    | some c, some p =>
      let cSz := c.1.residualAstNodes.getD rawSz
      let pSz := p.1.residualAstNodes.getD rawSz
      if cSz < pSz then some c else some p

  let eqCands := cands.filter fun c => c.tcRel == .equivalent && c.s1IffC1?.isSome && c.s2IffC2?.isSome
  let mut ordered : Array AlignedCandidate := #[]
  for c in eqCands do
    if c.isNameMatched && c.isIdentityOrder then ordered := ordered.push c
  for c in eqCands do
    if c.isNameMatched && !c.isIdentityOrder then ordered := ordered.push c
  for c in eqCands do
    if !c.isNameMatched && c.isIdentityOrder then ordered := ordered.push c
  for c in eqCands do
    if !c.isNameMatched && !c.isIdentityOrder then ordered := ordered.push c
  let topCands := ordered.extract 0 (min ordered.size 2)
  let selectedMultiple := cands.size > 1 || !allComplete

  for cand in topCands do
    let s1ToC1 ← mkIffTrans h1Canon cand.s1IffC1?.get!
    let s2ToC2 ← mkIffTrans h2Canon cand.s2IffC2?.get!
    -- 1. One-way completion when Layer 1 already certified `s1 → s2` or `s2 → s1`.
    if let some (is12, hClosed) := closedImp? then
      let preNeededFrom := if is12 then cand.pre1 else cand.pre2
      let preTarget := if is12 then cand.pre2 else cand.pre1
      let concFrom := if is12 then cand.conc2 else cand.conc1
      let concTo := if is12 then cand.conc1 else cand.conc2
      let preAtoms := flattenAnd preTarget
      let mut provedPreAtomMap : Array (Option Expr) := #[]
      let mut missingPreAtoms : Array Expr := #[]
      for atom in preAtoms do
        let g ← mkForallFVars cand.sharedBinders (← mkArrow preNeededFrom atom)
        let allowFull := preAtoms.size <= 3
        if let some prf ← tryProveLocalGoal g allowFull then
          provedPreAtomMap := provedPreAtomMap.push (some prf)
        else
          provedPreAtomMap := provedPreAtomMap.push none
          missingPreAtoms := missingPreAtoms.push atom

      let (subConc, prfConc, opsConc) ← withBindersOnlyLCtx cand.sharedBinders (peelPropIff concFrom concTo)
      let buildOneWayGeneral (useConcGuard : Bool) : TermElabM (Option (ResidualReduction × Expr × Expr)) := do
        let missingConj := mkAndArray missingPreAtoms
        let preIsTrue := preNeededFrom.isConstOf ``True
        let keepConcGuard := useConcGuard && !preIsTrue
        let rPrePart? ← do
          if missingPreAtoms.isEmpty then pure none
          else
            let preBody ← mkImpSmart preNeededFrom missingConj
            let preBinders ← collectNeededBinders cand.sharedBinders #[preBody]
            pure (some (← mkForallFVars preBinders preBody, preBinders))
        let rConcPart? ← do
          if subConc.isConstOf ``True then pure none
          else
            let concBody ← if keepConcGuard then mkImpSmart preNeededFrom subConc else pure subConc
            let concBinders ← collectNeededBinders cand.sharedBinders #[concBody]
            pure (some (← mkForallFVars concBinders concBody, concBinders))
        let rExpr : Expr ←
          match rPrePart?, rConcPart? with
          | none, none => pure (Lean.mkConst ``True)
          | some (pE, _), none => pure pE
          | none, some (cE, _) => pure cE
          | some (pE, _), some (cE, _) => pure (mkAndExpr pE cE)
        let suffPrf? ← safeTry
          (withLocalDeclD `_hR rExpr fun hR => do
            let (hPreR?, hConcR?) ←
              match rPrePart?, rConcPart? with
              | none, none => pure (none, none)
              | some _, none => pure (some hR, none)
              | none, some _ => pure (none, some hR)
              | some _, some _ =>
                pure (some (← mkAppM ``And.left #[hR]), some (← mkAppM ``And.right #[hR]))
            let impMissing ←
              if !is12 then
                withLocalDeclD `_hc1 cand.c1Form fun hc1 => do
                  withLocalDeclD `_hp2 cand.pre2 fun hp2 => do
                    let missAtomsPrfs ←
                      match rPrePart?, hPreR? with
                      | some (_, preBinders), some hPreR =>
                        let rawVal :=
                          if preIsTrue then mkAppN hPreR preBinders
                          else mkApp (mkAppN hPreR preBinders) hp2
                        splitAndProofs missingConj rawVal
                      | _, _ => pure #[]
                    let mut prePrfs : Array Expr := #[]
                    let mut mIdx := 0
                    for slot? in provedPreAtomMap do
                      match slot? with
                      | some p => prePrfs := prePrfs.push (mkApp (mkAppN p cand.sharedBinders) hp2)
                      | none =>
                        prePrfs := prePrfs.push missAtomsPrfs[mIdx]!
                        mIdx := mIdx + 1
                    let idxRef ← IO.mkRef 0
                    let pre1Prf ← reassembleAndProof cand.pre1 prePrfs idxRef
                    let c1Res := mkAppN hc1 (cand.sharedBinders.push pre1Prf)
                    let subVal :=
                      match rConcPart?, hConcR? with
                      | some (_, concBinders), some hConcR =>
                        let atX := mkAppN hConcR concBinders
                        if keepConcGuard then mkApp atX hp2 else atX
                      | _, _ => Lean.mkConst ``True.intro
                    let hIff := mkApp prfConc subVal
                    let c2Res ← mkAppM ``Iff.mp #[hIff, c1Res]
                    mkLambdaFVars (#[hc1] ++ cand.sharedBinders ++ #[hp2]) c2Res
              else
                withLocalDeclD `_hc2 cand.c2Form fun hc2 => do
                  withLocalDeclD `_hp1 cand.pre1 fun hp1 => do
                    let missAtomsPrfs ←
                      match rPrePart?, hPreR? with
                      | some (_, preBinders), some hPreR =>
                        let rawVal :=
                          if preIsTrue then mkAppN hPreR preBinders
                          else mkApp (mkAppN hPreR preBinders) hp1
                        splitAndProofs missingConj rawVal
                      | _, _ => pure #[]
                    let mut prePrfs : Array Expr := #[]
                    let mut mIdx := 0
                    for slot? in provedPreAtomMap do
                      match slot? with
                      | some p => prePrfs := prePrfs.push (mkApp (mkAppN p cand.sharedBinders) hp1)
                      | none =>
                        prePrfs := prePrfs.push missAtomsPrfs[mIdx]!
                        mIdx := mIdx + 1
                    let idxRef ← IO.mkRef 0
                    let pre2Prf ← reassembleAndProof cand.pre2 prePrfs idxRef
                    let c2Res := mkAppN hc2 (cand.sharedBinders.push pre2Prf)
                    let subVal :=
                      match rConcPart?, hConcR? with
                      | some (_, concBinders), some hConcR =>
                        let atX := mkAppN hConcR concBinders
                        if keepConcGuard then mkApp atX hp1 else atX
                      | _, _ => Lean.mkConst ``True.intro
                    let hIff := mkApp prfConc subVal
                    let c1Res ← mkAppM ``Iff.mp #[hIff, c2Res]
                    mkLambdaFVars (#[hc2] ++ cand.sharedBinders ++ #[hp1]) c1Res
            let liftedCanonIff ←
              if !is12 then
                withLocalDeclD `_hs1 s1Raw fun hs1 => do
                  let hc1 ← mkAppM ``Iff.mp #[s1ToC1, hs1]
                  let hc2 := mkApp impMissing hc1
                  let hs2 ← mkAppM ``Iff.mpr #[s2ToC2, hc2]
                  let h12Raw ← mkLambdaFVars #[hs1] hs2
                  mkAppM ``Iff.intro #[h12Raw, hClosed]
              else
                withLocalDeclD `_hs2 s2Raw fun hs2 => do
                  let hc2 ← mkAppM ``Iff.mp #[s2ToC2, hs2]
                  let hc1 := mkApp impMissing hc2
                  let hs1 ← mkAppM ``Iff.mpr #[s1ToC1, hc1]
                  let h21Raw ← mkLambdaFVars #[hs2] hs1
                  mkAppM ``Iff.intro #[hClosed, h21Raw]
            return some (← mkLambdaFVars #[hR] liftedCanonIff))
        match suffPrf? with
        | none => return none
        | some suffPrf =>
          let mut ops := opsConc.push .rOneWayCompletion
          if preIsTrue then
            ops := ops.push .rUnitNorm
          if selectedMultiple then
            ops := ops.push .rSelectAlignmentBranch
          evaluateLossyCandidate s1Raw s2Raw rExpr suffPrf ops .closedIff allComplete sizeCap rawSz "residual_suff_lossy_oneway"

      let ow1? ← buildOneWayGeneral false
      best? := consider ow1? best?
      if ow1?.isNone then
        best? := consider (← buildOneWayGeneral true) best?

    -- 2. Symmetric aligned peeling when `∀ xs, pre1 ↔ pre2` is proved.
    let preIffGoal ← mkForallFVars cand.sharedBinders (mkIffExpr cand.pre1 cand.pre2)
    if let some hPreAll ← withBindersOnlyLCtx cand.sharedBinders (tryProveLocalGoal preIffGoal false) then
      let (subConc, prfConc, opsConc) ← withBindersOnlyLCtx cand.sharedBinders (peelPropIff cand.conc1 cand.conc2)
      let preBothTrue := cand.pre1.isConstOf ``True && cand.pre2.isConstOf ``True
      let buildSymWithSub (useGuard : Bool) : TermElabM (Option (ResidualReduction × Expr × Expr)) := do
        let keepGuard := useGuard && !cand.pre1.isConstOf ``True
        let droppedGuard := !keepGuard && !preBothTrue
        let coreBody ←
          if keepGuard then mkImpSmart cand.pre1 subConc
          else pure subConc
        let usedBinders ←
          if droppedGuard then collectNeededBinders cand.sharedBinders #[coreBody]
          else pure cand.sharedBinders
        let rExpr ←
          if subConc.isConstOf ``True then pure (Lean.mkConst ``True)
          else mkForallFVars usedBinders coreBody
        let suffPrf? ← safeTry
          (withLocalDeclD `_hR rExpr fun hR => do
            let rAtX :=
              if subConc.isConstOf ``True then Lean.mkConst ``True.intro
              else mkAppN hR usedBinders
            let hPreAtX := mkAppN hPreAll cand.sharedBinders
            let mp ← withLocalDeclD `_hc1 cand.c1Form fun hc1 => do
              withLocalDeclD `_hp2 cand.pre2 fun hp2 => do
                let hp1 ← mkAppM ``Iff.mpr #[hPreAtX, hp2]
                let c1Res := mkAppN hc1 (cand.sharedBinders.push hp1)
                let subVal := if keepGuard then mkApp rAtX hp1 else rAtX
                let hConcIff := mkApp prfConc subVal
                let c2Res ← mkAppM ``Iff.mp #[hConcIff, c1Res]
                mkLambdaFVars (#[hc1] ++ cand.sharedBinders ++ #[hp2]) c2Res
            let mpr ← withLocalDeclD `_hc2 cand.c2Form fun hc2 => do
              withLocalDeclD `_hp1 cand.pre1 fun hp1 => do
                let hp2 ← mkAppM ``Iff.mp #[hPreAtX, hp1]
                let c2Res := mkAppN hc2 (cand.sharedBinders.push hp2)
                let subVal := if keepGuard then mkApp rAtX hp1 else rAtX
                let hConcIff := mkApp prfConc subVal
                let c1Res ← mkAppM ``Iff.mpr #[hConcIff, c2Res]
                mkLambdaFVars (#[hc2] ++ cand.sharedBinders ++ #[hp1]) c1Res
            let cIff ← mkAppM ``Iff.intro #[mp, mpr]
            let tailIff ← mkIffTrans cIff (← mkIffSymm s2ToC2)
            let rawPrf ← mkIffTrans s1ToC1 tailIff
            return some (← mkLambdaFVars #[hR] rawPrf))
        match suffPrf? with
        | none => return none
        | some suffPrf =>
          let mut ops := opsConc
          if droppedGuard then
            ops := ops.push .rDropSharedPremiseGuard
          else if !preBothTrue then
            ops := ops.push .rFactorSharedPremise
          else
            ops := ops.push .rUnitNorm
          if selectedMultiple then
            ops := ops.push .rSelectAlignmentBranch
          if allComplete && allExactRules ops then
            return none
          evaluateLossyCandidate s1Raw s2Raw rExpr suffPrf ops .logical allComplete sizeCap rawSz "residual_suff_lossy_aligned"

      best? := consider (← buildSymWithSub false) best?
      if best?.isNone then
        best? := consider (← buildSymWithSub true) best?

  -- 3. Direct peeling on canonical and raw pairs
  for (p, q, liftP1, liftP2) in #[(s1Canon, s2Canon, h1Canon, h2Canon), (s1Raw, s2Raw, mkApp (Lean.mkConst ``Iff.refl) s1Raw, mkApp (Lean.mkConst ``Iff.refl) s2Raw)] do
    let (rExpr, subToIff, ops) ← withLCtx {} {} (peelPropIff p q)
    if !(← safeDefEq rExpr (mkIffExpr p q)) then
      let suffPrf? ← safeTry
        (withLocalDeclD `_hR rExpr fun hR => do
          let pqIff := mkApp subToIff hR
          let tailIff ← mkIffTrans pqIff (← mkIffSymm liftP2)
          let rawPrf ← mkIffTrans liftP1 tailIff
          return some (← mkLambdaFVars #[hR] rawPrf))
      if let some suffPrf := suffPrf? then
        best? := consider (← evaluateLossyCandidate s1Raw s2Raw rExpr suffPrf ops .closedIff allComplete sizeCap rawSz "residual_suff_lossy_direct") best?

  return best?

/-! ## Top-Level Non-Intrusive Entrypoint -/

private def computeBranchSizeCap (s1Raw s2Raw : Expr) (cands : Array AlignedCandidate) : MetaM Nat := do
  let rawSz := resAstSize (mkIffExpr s1Raw s2Raw)
  let mut cap := rawSz
  for c in cands do
    let preIff ← mkForallFVars c.sharedBinders (mkIffExpr c.pre1 c.pre2)
    let concIff ← mkForallFVars c.sharedBinders (mkIffExpr c.conc1 c.conc2)
    let conBranch := mkAndExpr preIff concIff
    let logBranch ← mkForallFVars c.sharedBinders (mkIffExpr (← mkArrow c.pre1 c.conc1) (← mkArrow c.pre2 c.conc2))
    cap := min cap (min (resAstSize conBranch) (resAstSize logBranch))
  return cap

private def isClosedOpenVerdict : Verdict → Bool
  | .unknown | .impliesLeftOnly | .impliesRightOnly => true
  | _ => false

/--
Compute `ResidualReduction` strictly post-decision without altering Layer 1 or Layer 2.
When `status == .reduced`, also returns `some (rExpr, suffPrf)` for direct kernel-verified
downstream prover composition (`mkApp suffPrf prfR : s1Raw ↔ s2Raw`).
-/
def computeResidualReduction (s1Raw s2Raw s1Canon s2Canon h1Canon h2Canon : Expr)
    (baseRes : DiffResult) (closedImp? : Option (Bool × Expr) := none)
    (levelAlignComplete : Bool := true) :
    TermElabM (ResidualReduction × Option (Expr × Expr)) :=
  withCurrHeartbeats do
    withTheReader Core.Context (fun ctx =>
      { ctx with maxHeartbeats := if ctx.maxHeartbeats == 0 then 0 else max ctx.maxHeartbeats (10000000 * 1000) }) do
  let s1Raw ← instantiateMVars s1Raw
  let s2Raw ← instantiateMVars s2Raw
  let rawSz := resAstSize (mkIffExpr s1Raw s2Raw)

  if baseRes.verdict == .equivalent then
    return ({
      status := .trivialTrue
      residualStmt := some "True"
      rawAstNodes := rawSz
      residualAstNodes := some 1
      alignmentComplete := true
    }, none)

  if !isClosedOpenVerdict baseRes.verdict then
    return ({
      status := .notApplicable
      rawAstNodes := rawSz
      alignmentComplete := true
    }, none)

  let fallback : ResidualReduction := {
    status := .unreduced
    rawAstNodes := rawSz
    alignmentComplete := false
  }

  let res? ← safeTry
    (do
      withAlignedCandidates s1Canon s2Canon fun _ _ cands allComplete => do
        let effComplete := allComplete && levelAlignComplete
        let sizeCap ← computeBranchSizeCap s1Raw s2Raw cands
        let exact? ← buildExactResidual s1Raw s2Raw h1Canon h2Canon cands effComplete sizeCap rawSz
        let lossy? ← buildLossyResidual s1Raw s2Raw s1Canon s2Canon h1Canon h2Canon cands effComplete closedImp? sizeCap rawSz
        match exact?, lossy? with
        | some (exRes, exExpr, exPrf), some (loRes, _loExpr, _loPrf) =>
          let exSz := exRes.residualAstNodes.getD rawSz
          let loSz := loRes.residualAstNodes.getD rawSz
          let merged :=
            if !exRes.refuted && loSz < exSz then
              { exRes with
                compactLossyStmt     := loRes.residualStmt
                compactLossyAstNodes := loRes.residualAstNodes
                compactLossyOps      := loRes.opsApplied
                compactLossyCert     := loRes.sufficiencyCert }
            else
              exRes
          return some (merged, some (exExpr, exPrf))
        | some (exRes, exExpr, exPrf), none =>
          return some (exRes, some (exExpr, exPrf))
        | none, some (loRes, loExpr, loPrf) =>
          return some (loRes, some (loExpr, loPrf))
        | none, none =>
          return some ({ fallback with alignmentComplete := effComplete }, none))

  let (rr, pair?) :=
    match res? with
    | some p => p
    | none => (fallback, none)
  if !checkResidualExactnessInvariant rr then
    throwError "Residual exactness rule-table invariant violated: {reprStr rr}"
  return (rr, pair?)

/--
Built-in kernel-lifted downstream tactic prover used in `--eval-downstream`
for Control (`s1Raw ↔ s2Raw`) vs Treatment (`Residual R`, lifted via `sufficiencyCert`).
Returns `(tacticName, proofTerm)` ONLY when `verifyInKernel goalType proofTerm` succeeds.
-/
partial def runDownstreamBaselineProver (goalType : Expr) (depth : Nat := 0) :
    TermElabM (Option (String × Expr)) :=
  safeTry do
    warmupExactSearch
    let attempts : Array (String × TacticM Unit × Nat) ← pure #[
      ("intros; rfl", evalTactic (← `(tactic| intros; rfl)), 8000 * 1000),
      ("intros; tauto", evalTactic (← `(tactic| intros; tauto)), 10000 * 1000),
      ("intros; omega", evalTactic (← `(tactic| intros; safe_omega)), 12000 * 1000),
      ("intros; ring", evalTactic (← `(tactic| intros; ring)), 12000 * 1000),
      ("intros; linarith", evalTactic (← `(tactic| intros; linarith)), 12000 * 1000),
      ("intros; norm_num", evalTactic (← `(tactic| intros; norm_num; done)), 12000 * 1000),
      ("intros; simp", evalTactic (← `(tactic| intros; simp; done)), 15000 * 1000),
      ("intros; simp_all", evalTactic (← `(tactic| intros; simp_all)), 15000 * 1000),
      ("intros; aesop", evalTactic (← `(tactic| intros; aesop)), 15000 * 1000),
      ("constructor <;> auto", evalTactic (← `(tactic| intros; constructor <;> (intro h; first | exact h | exact h.symm | tauto | safe_omega | ring | linarith | simp_all | aesop))), 15000 * 1000),
      ("exact?", do evalTactic (← `(tactic| repeat intro)); destructLogicalHypsMeta; evalTactic (← `(tactic| exact?)), exactSearchFixedHeartbeats)
    ]
    for (label, act, hb) in attempts do
      if let some prf ← tryProveWithActionExpr goalType act hb then
        if ← verifyInKernel goalType prf then
          return some (label, prf)
    if depth == 0 && goalType.isAppOfArity ``And 2 then
      let g1 := goalType.getArg! 0
      let g2 := goalType.getArg! 1
      if let some (t1, p1) ← runDownstreamBaselineProver g1 1 then
        if let some (t2, p2) ← runDownstreamBaselineProver g2 1 then
          let prf ← mkAndIntro p1 p2
          if ← verifyInKernel goalType prf then
            return some (s!"and({t1}, {t2})", prf)
    return none

/-- Result record for one Experiment B arm (`direct`, `split`, or `residual`) on `Target_con`. -/
structure ExpBArmResult where
  arm                 : String
  status              : String := "OK"
  numMatchings        : Nat := 0
  alignmentComplete   : Bool := false
  rawIffAstNodes      : Nat := 0
  targetAstNodes      : Nat := 0
  residualAstNodes?   : Option Nat := none
  provedNegT          : Bool := false
  inDomain            : Bool := false
  hasConcreteWitness  : Bool := false
  allBranchesWitnessed: Bool := false
  refuteStatus?       : Option String := none
  refuteSource?       : Option String := none
  domainCheck?        : Option String := none
  refuteWitness?      : Option String := none
  certKind?           : Option String := none
  certTheorem?        : Option String := none
  targetStmt?         : Option String := none
  residualStmt?       : Option String := none
  residualOps         : Array String := #[]
  branchDetails       : Array String := #[]
  setupMs             : Nat := 0
  armMs               : Nat := 0
  error?              : Option String := none
  deriving Inhabited

instance : ToJson ExpBArmResult where
  toJson r := Json.mkObj [
    ("arm", toJson r.arm),
    ("status", toJson r.status),
    ("num_matchings", toJson r.numMatchings),
    ("alignment_complete", toJson r.alignmentComplete),
    ("raw_iff_ast_nodes", toJson r.rawIffAstNodes),
    ("target_ast_nodes", toJson r.targetAstNodes),
    ("residual_ast_nodes", toJson r.residualAstNodes?),
    ("proved_neg_T", toJson r.provedNegT),
    ("in_domain", toJson r.inDomain),
    ("has_concrete_witness", toJson r.hasConcreteWitness),
    ("all_branches_witnessed", toJson r.allBranchesWitnessed),
    ("refute_status", toJson r.refuteStatus?),
    ("refute_source", toJson r.refuteSource?),
    ("domain_check", toJson r.domainCheck?),
    ("refute_witness", toJson r.refuteWitness?),
    ("cert_kind", toJson r.certKind?),
    ("cert_theorem", toJson r.certTheorem?),
    ("target_stmt", toJson r.targetStmt?),
    ("residual_stmt", toJson r.residualStmt?),
    ("residual_ops", toJson r.residualOps),
    ("branch_details", toJson r.branchDetails),
    ("setup_ms", toJson r.setupMs),
    ("arm_ms", toJson r.armMs),
    ("error", toJson r.error?)
  ]

private structure ExpBSplitBranch where
  rawBranch          : Expr
  prfNegBr           : Expr
  usedSpec           : Bool
  inDomain           : Bool
  hasConcreteWitness : Bool
  detail             : String

/--
Evaluate one isolated Experiment B arm (`"direct"`, `"split"`, or `"residual"`) on the exact same
aligned `Target_con` target (`⋁_π ((∀x, Pre₁ ↔ Pre₂) ∧ (∀x, Conc₁ ↔ Conc₂))`) constructed by
`buildExactContractResidual`, returning kernel-checked `¬Target_con` status and exact wall-clock ms.
-/
def evalExpBContractArm (s1 s2 : Expr) (arm : String) (sampleId : String := "") : TermElabM ExpBArmResult :=
  withCurrHeartbeats do
    withTheReader Core.Context (fun ctx =>
      { ctx with maxHeartbeats := if ctx.maxHeartbeats == 0 then 0 else max ctx.maxHeartbeats (10000000 * 1000) }) do
  let tSetup0 ← IO.monoMsNow
  let s1 ← instantiateMVars s1
  let s2 ← instantiateMVars s2
  let s1RawOrig ← generalizeUniverseMVars s1
  let s2RawOrig ← generalizeUniverseMVars s2
  let (s1Raw0, s2Raw0) := alignEntrypointUniverseParams s1RawOrig s2RawOrig
  let (c1, p1) ← canonicalizeStmtWithProof s1Raw0
  let (c2, p2) ← canonicalizeStmtWithProof s2Raw0
  let (bijs, substTrunc) ← discoverBinderLevelSubstsWithStatus c1 c2 false
  let lvlComp := !substTrunc
  let (s1Raw, s1Canon, h1Canon, s2Raw, s2Canon, h2Canon) :=
    match bijs[0]? with
    | some (_, c2Ren, .exactOrBijective) =>
      if c2Ren != c2 then
        match instantiateRawAndCanon s2Raw0 c2 p2 c2Ren with
        | some (s2RR, h2CR) => (s1Raw0, c1, p1, s2RR, c2Ren, h2CR)
        | none => (s1Raw0, c1, p1, s2Raw0, c2, p2)
      else
        (s1Raw0, c1, p1, s2Raw0, c2, p2)
    | _ => (s1Raw0, c1, p1, s2Raw0, c2, p2)
  let rawIff := mkIffExpr s1Raw s2Raw
  let rawSz := resAstSize rawIff

  let res? ← safeTry
    (withAlignedCandidates s1Canon s2Canon fun _ _ cands allComplete => do
      let effComplete := allComplete && lvlComp
      if !effComplete || cands.isEmpty then
        let tSetup1 ← IO.monoMsNow
        return some ({
          arm, status := "NO_COMPLETE_ALIGNMENT", numMatchings := cands.size,
          alignmentComplete := effComplete, rawIffAstNodes := rawSz,
          setupMs := tSetup1 - tSetup0
        } : ExpBArmResult)
      if !cands.all (fun c => c.tcRel == .equivalent && c.s1IffC1?.isSome && c.s2IffC2?.isSome) then
        let tSetup1 ← IO.monoMsNow
        return some ({
          arm, status := "INELIGIBLE_CANDIDATES", numMatchings := cands.size,
          alignmentComplete := effComplete, rawIffAstNodes := rawSz,
          setupMs := tSetup1 - tSetup0
        } : ExpBArmResult)

      let mut rawBranches : Array (AlignedCandidate × Expr × Expr × Expr × Expr) := #[]
      for cand in cands do
        let preIff ← mkForallFVars cand.sharedBinders (mkIffExpr cand.pre1 cand.pre2)
        let concIff ← mkForallFVars cand.sharedBinders (mkIffExpr cand.conc1 cand.conc2)
        let rawBr := mkAndExpr preIff concIff
        let some rawToTarget ← buildBranchToRawIff s1Raw s2Raw h1Canon h2Canon cand rawBr | do
          let tSetup1 ← IO.monoMsNow
          return some ({
            arm, status := "BRANCH_LIFT_FAILED", numMatchings := cands.size,
            alignmentComplete := effComplete, rawIffAstNodes := rawSz,
            setupMs := tSetup1 - tSetup0
          } : ExpBArmResult)
        rawBranches := rawBranches.push (cand, preIff, concIff, rawBr, rawToTarget)

      let orPairs := rawBranches.map fun (_, _, _, rawBr, rawToTarget) => (rawBr, rawToTarget)
      let (targetCon, _targetToRaw) ← mkOrElimArray orPairs rawIff
      let targetSz := resAstSize targetCon
      let targetPp := toString (← ppExpr targetCon)
      let sizeCap ← computeBranchSizeCap s1Raw s2Raw cands
      let tSetup1 ← IO.monoMsNow
      let setupMs := tSetup1 - tSetup0
      let enablePass2 ← pass2EntryEnabled "LEANDIFF_PASS2_RESIDUAL" true

      if arm == "direct" then
        IO.println s!"@@ARM_START {sampleId} direct"
        (← IO.getStdout).flush
        let t0 ← IO.monoMsNow
        let mut provedNegT := false
        let mut inDomain := false
        let mut hasConcreteWitness := false
        let mut refuteStatus? : Option String := none
        let mut refuteWitness? : Option String := none
        let mut certKind? : Option String := none
        let mut certTheorem? : Option String := none
        if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegT) ← tryRefuteStatementWithSpecDetailed targetCon (enablePass2 := enablePass2) then
          let targetEff := if usedSpec then groundLevelParamsToZero targetCon else targetCon
          let negGoal := mkApp (Lean.mkConst ``Not) targetEff
          if let some kc ← mkKernelCert "exp_b_direct_neg_target" negGoal prfNegT then
            provedNegT := true
            hasConcreteWitness := !wAssigns.isEmpty
            refuteWitness? := some wLbl
            certKind? := some kc.certKind
            certTheorem? := some kc.theoremType
            let rawDatas : Array ExactBranchData := rawBranches.map fun (cand, preIff, concIff, rawBr, rawToTarget) => {
              rawBranch := rawBr, rawToTarget := rawToTarget, rBranch := rawBr,
              brEqv := mkApp (Lean.mkConst ``Iff.refl) rawBr, ops := #[],
              refutePrf? := none, cand? := some cand,
              hasPreComponent := true, hasConcComponent := true,
              rPreExpr? := some preIff, rConcExpr? := some concIff
            }
            inDomain ← isContractRefutationInDomain rawDatas wbVals
            refuteStatus? := some (if inDomain then "REFUTED_IN_DOMAIN" else "REFUTED_OFF_DOMAIN")
        let t1 ← IO.monoMsNow
        return some ({
          arm, status := "OK", numMatchings := cands.size, alignmentComplete := effComplete,
          rawIffAstNodes := rawSz, targetAstNodes := targetSz,
          provedNegT, inDomain, hasConcreteWitness, refuteStatus?, refuteWitness?, certKind?, certTheorem?,
          targetStmt? := some targetPp, setupMs, armMs := t1 - t0
        } : ExpBArmResult)

      else if arm == "split" then
        IO.println s!"@@ARM_START {sampleId} split"
        (← IO.getStdout).flush
        let t0 ← IO.monoMsNow
        let mut solvedBranches : Array ExpBSplitBranch := #[]
        let mut details : Array String := #[]
        let mut allSolved := true
        for idx in [0:rawBranches.size] do
          let (cand, preIff, concIff, rawBr, _) := rawBranches[idx]!
          let mut brSolved? : Option ExpBSplitBranch := none
          if let some (_, usedSpec, wLbl, wAssigns, _wbVals, prfNegPre) ← tryRefuteStatementWithSpecDetailed preIff (enablePass2 := enablePass2) then
            let rawBrEff := if usedSpec then groundLevelParamsToZero rawBr else rawBr
            let prfNegBr ← withLocalDeclD `_hBr rawBrEff fun hBr => do
              let hL ← mkAppM ``And.left #[hBr]
              mkLambdaFVars #[hBr] (mkApp prfNegPre hL)
            brSolved? := some {
              rawBranch := rawBr, prfNegBr, usedSpec, inDomain := true,
              hasConcreteWitness := !wAssigns.isEmpty,
              detail := s!"m{idx}:premise:{wLbl}"
            }
          else if let some (_, usedSpec, wLbl, wAssigns, wbVals, prfNegConc) ← tryRefuteStatementWithSpecDetailed concIff (enablePass2 := enablePass2) then
            let rawBrEff := if usedSpec then groundLevelParamsToZero rawBr else rawBr
            let prfNegBr ← withLocalDeclD `_hBr rawBrEff fun hBr => do
              let hR ← mkAppM ``And.right #[hBr]
              mkLambdaFVars #[hBr] (mkApp prfNegConc hR)
            let okDom ← verifyWitnessSatisfiesCandPre cand wbVals
            let domTag := if okDom then "in_domain" else "off_domain"
            brSolved? := some {
              rawBranch := rawBr, prfNegBr, usedSpec, inDomain := okDom,
              hasConcreteWitness := !wAssigns.isEmpty,
              detail := s!"m{idx}:conclusion({domTag}):{wLbl}"
            }
          match brSolved? with
          | some sb =>
            solvedBranches := solvedBranches.push sb
            details := details.push sb.detail
          | none =>
            details := details.push s!"m{idx}:open"
            allSolved := false
            break

        let mut provedNegT := false
        let mut inDomain := false
        let mut hasConcreteWitness := false
        let mut refuteStatus? : Option String := none
        let mut refuteWitness? : Option String := none
        let mut certKind? : Option String := none
        let mut certTheorem? : Option String := none
        if allSolved && solvedBranches.size == rawBranches.size then
          let anySpec := solvedBranches.any (·.usedSpec)
          let items := solvedBranches.map fun sb =>
            let bExpr := if anySpec then groundLevelParamsToZero sb.rawBranch else sb.rawBranch
            let bPrf := if anySpec && !sb.usedSpec then groundLevelParamsToZero sb.prfNegBr else sb.prfNegBr
            (bExpr, bPrf)
          let (builtTarget, prfNegTarget) ← mkOrElimArray items (Lean.mkConst ``False)
          let expectedTarget := if anySpec then groundLevelParamsToZero targetCon else targetCon
          if ← safeDefEq builtTarget expectedTarget then
            let negGoal := mkApp (Lean.mkConst ``Not) expectedTarget
            if let some kc ← mkKernelCert "exp_b_split_neg_target" negGoal prfNegTarget then
              provedNegT := true
              inDomain := solvedBranches.all (·.inDomain)
              hasConcreteWitness := solvedBranches.all (·.hasConcreteWitness)
              refuteStatus? := some (if inDomain then "REFUTED_IN_DOMAIN" else "REFUTED_OFF_DOMAIN")
              refuteWitness? := some (String.intercalate " ; " details.toList)
              certKind? := some kc.certKind
              certTheorem? := some kc.theoremType
        let t1 ← IO.monoMsNow
        return some ({
          arm, status := "OK", numMatchings := cands.size, alignmentComplete := effComplete,
          rawIffAstNodes := rawSz, targetAstNodes := targetSz,
          provedNegT, inDomain, hasConcreteWitness, refuteStatus?, refuteWitness?, certKind?, certTheorem?,
          targetStmt? := some targetPp, branchDetails := details, setupMs, armMs := t1 - t0
        } : ExpBArmResult)

      else if arm == "residual" then
        IO.println s!"@@ARM_START {sampleId} residual"
        (← IO.getStdout).flush
        let t0 ← IO.monoMsNow
        let exact? ← buildExactContractResidual s1Raw s2Raw h1Canon h2Canon cands effComplete sizeCap rawSz
        let t1 ← IO.monoMsNow
        match exact? with
        | some (rr, _rExpr, _suffPrf) =>
          let provedNegT := rr.exactRefuteCert.isSome
          let inDomain := rr.refuted
          let hasConcreteWitness := provedNegT && !rr.refuteAssignments.isEmpty
          return some ({
            arm, status := "OK", numMatchings := cands.size, alignmentComplete := effComplete,
            rawIffAstNodes := rawSz, targetAstNodes := targetSz,
            residualAstNodes? := rr.residualAstNodes,
            provedNegT, inDomain, hasConcreteWitness,
            allBranchesWitnessed := rr.allBranchesWitnessed,
            refuteStatus? := rr.refuteStatus,
            refuteSource? := rr.refuteSource,
            domainCheck? := rr.domainCheck,
            refuteWitness? := rr.refuteWitness,
            certKind? := rr.exactRefuteCert.map (·.certKind),
            certTheorem? := rr.exactRefuteCert.map (·.theoremType),
            targetStmt? := some targetPp,
            residualStmt? := rr.residualStmt,
            residualOps := rr.opsApplied,
            branchDetails := rr.refuteDetails,
            setupMs, armMs := t1 - t0
          } : ExpBArmResult)
        | none =>
          return some ({
            arm, status := "NO_EXACT_RESIDUAL", numMatchings := cands.size, alignmentComplete := effComplete,
            rawIffAstNodes := rawSz, targetAstNodes := targetSz,
            targetStmt? := some targetPp, setupMs, armMs := t1 - t0
          } : ExpBArmResult)
      else
        return some ({
          arm, status := "UNKNOWN_ARM", error? := some s!"Unknown arm: {arm}", setupMs
        } : ExpBArmResult))

  match res? with
  | some r => return r
  | none =>
    let t1 ← IO.monoMsNow
    return {
      arm, status := "SETUP_FAILED", rawIffAstNodes := rawSz, setupMs := t1 - tSetup0
    }

end LeanStatDiff
