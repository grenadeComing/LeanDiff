import LeanStatDiff.Residual.DesignLemmas
import Lean
import LeanStatDiff.Types
import LeanStatDiff.Cert
import LeanStatDiff.Canonicalize
import LeanStatDiff.Decompose
import LeanStatDiff.Prover
import LeanStatDiff.Counterexample
import LeanStatDiff.Reconstruct
import LeanStatDiff.Residual.Evidence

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

theorem res_keep_converse {A B : Prop} (h : A → B) : (A ↔ B) ↔ (B → A) :=
  ⟨Iff.mpr, fun g => ⟨h,g⟩⟩

theorem res_keep_forward {A B : Prop} (h : B → A) : (A ↔ B) ↔ (A → B) :=
  ⟨Iff.mp, fun g => ⟨g,h⟩⟩

theorem res_keep_under {G A B : Prop} (h : G → A → B) :
    (G → (A ↔ B)) ↔ (G → B → A) :=
  ⟨fun p g => (p g).mpr, fun q g => ⟨h g,q g⟩⟩

theorem res_keep_under_rev {G A B : Prop} (h : G → B → A) :
    (G → (A ↔ B)) ↔ (G → A → B) :=
  ⟨fun p g => (p g).mp, fun q g => ⟨q g,h g⟩⟩

theorem res_project_forward {A B C D U V : Prop} (a : A ↔ C ∧ U)
    (b : B ↔ D ∧ V) (h : A → B) : C → U → V :=
  fun c u => (b.mp (h (a.mpr ⟨c,u⟩))).2

theorem res_project_backward {A B C D U V : Prop} (a : A ↔ C ∧ U)
    (b : B ↔ D ∧ V) (cd : C ↔ D) (h : B → A) : C → V → U :=
  fun c v => (a.mp (h (b.mpr ⟨cd.mp c,v⟩))).2

structure GenerationStats where
  closed : Array String := #[]
  oneWay : Array String := #[]
  negative : Array String := #[]
  searchedNeg : Array String := #[]
  iffHits : Array String := #[]
  checkedPoints : Array String := #[]
  exactFired : Array String := #[]
  exactRejected : Array String := #[]
  exactMs : Nat := 0
  refuteCalls : Nat := 0
  simplifyCalls : Nat := 0
  searchMs : Nat := 0
  deriving Inhabited, ToJson

inductive DomainMode where
  | raw | basic | full
  deriving Inhabited, BEq, Repr

def readDomainMode : IO (Option DomainMode) := do
  match (← IO.getEnv "LEANDIFF_TARGET").getD "B" with
  | "A" => return none
  | "B" => return some .full
  | "B_RAW" => return some .raw
  | "B_BASIC" => return some .basic
  | _ => throw (IO.userError "Unrecognized LEANDIFF_TARGET")

/-- Reuse available separation proofs for an additional ¬A on an eligible B target.
    A certified ¬B still implies ¬A when this optional diagnostic is off. -/
def readAuditA : IO Bool := pass2EntryEnabled "LEANDIFF_AUDIT_A" true

structure GenerationOptions where
  domain : Option DomainMode := none
  auditA : Bool := true
  generateOnly : Bool := false
  traceId? : Option String := none
  evidence : Array CandidateEvidence := #[]
  oneWay : Bool := false
  rules : Array String := #[]
  stats : Option (IO.Ref GenerationStats) := none
  deriving Inhabited

def readExactRules : IO (Array String) := do
  let raw := (← IO.getEnv "LEANDIFF_EXACT_RULES").getD "G2,G3,G4,EQ,SHARED"
  return (raw.splitOn ",").toArray.filter (!·.isEmpty)

def GenerationOptions.record (cfg : GenerationOptions) (f : GenerationStats → GenerationStats) : IO Unit :=
  if let some ref := cfg.stats then ref.modify f else pure ()

/-- Already verified negation of the complete branch, possibly at level zero. -/
structure BranchSeparation where
  proof : Expr
  fact : DirectionProof
  deriving Inhabited

/-! ## Explicit Finite Rule Table (`docs/RESIDUAL_SPEC.md` §3) -/

inductive RuleProgress where
  | traversal
  | elimination
  deriving Repr, BEq, DecidableEq, Inhabited

inductive RuleId where
  | rKeepDirection
  | rUnderGuard
  | rSharedIff
  | rEqualityTest
  | rScalar
  | rDefinition
  | rUnitIff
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
  | .rKeepDirection => "E_KEEP_DIRECTION"
  | .rUnderGuard => "G5"
  | .rSharedIff => "E_SHARED_IFF"
  | .rEqualityTest => "E_EQ_TEST"
  | .rScalar => "G4"
  | .rDefinition => "G3_DROP"
  | .rUnitIff => "G2"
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
  | .rKeepDirection => (.exact, .elimination, ``res_keep_under)
  | .rUnderGuard => (.exact, .elimination, ``Exact.knownLeft)
  | .rSharedIff => (.exact, .elimination, ``Exact.sharedIff)
  | .rEqualityTest => (.exact, .elimination, ``Exact.eqTest)
  | .rScalar => (.exact, .elimination, ``Exact.project)
  | .rDefinition => (.exact, .elimination, ``Exact.project)
  | .rUnitIff => (.exact, .elimination, ``Exact.negLeft)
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
  .rKeepDirection,
  .rUnitIff,
  .rDefinition,
  .rScalar,
  .rEqualityTest,
  .rSharedIff,
  .rUnderGuard,
  .rForallCongr, .rExistsCongr, .rAndCongr, .rOrCongr, .rNotCongr, .rUnitNorm,
  .rPruneRefutedDisjunct, .rCancelEquivComponent, .rCancelSharedConjunct,
  .rFactorSharedPremise, .rDropProvableGuard, .rDropUnusedNonemptyBinder, .rDropWitnessedGuardBinder,
  .rPeelImpCongr, .rPeelForall, .rPeelExists, .rPeelAnd, .rPeelOr, .rPeelNot,
  .rSelectAlignmentBranch, .rOneWayCompletion, .rDropSharedPremiseGuard, .rPeelPredCongr, .rPeelTermCongr
]

private def ruleByCode? (code : String) : Option RuleId :=
  allRulesList.find? (fun r => r.toCode == code)

def hasEliminationRule (trace : Array RuleId) : Bool :=
  trace.any fun r => r.spec.2.1 == .elimination

def allExactRules (trace : Array RuleId) : Bool :=
  trace.all fun r => r.spec.1 == .exact

def checkResidualExactnessInvariant (rr : ResidualReduction) : Bool := Id.run do
  let domain := rr.targetKind == some .domain
  if !domain && rr.status != .reduced then
    return rr.exactness.isNone && rr.compactLossyStmt.isNone
  let parsed := rr.opsApplied.filterMap ruleByCode?
  if domain then
    let some d := rr.domainReport | return false
    if rr.residualAstNodes != some d.residualNodes || d.oneGuardNodes == 0 ||
        (rr.status == .reduced) != (d.residualNodes < d.oneGuardNodes) ||
        (rr.status == .splitOnly) != (d.layout == "split_only") ||
        rr.exactness != some .exact || !rr.alignmentComplete ||
        (rr.negative.refutedTarget && !rr.negative.inDomain) then return false
  if parsed.size != rr.opsApplied.size || (parsed.isEmpty && !domain) then
    return false
  if (!domain && !hasEliminationRule parsed && rr.exactProveCert.isNone) || !rr.sufficiencyCert.isSome then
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
    | some "REFUTED_OFF_DOMAIN" | some "REFUTED_DOMAIN_UNVERIFIED" => !rr.refuted && rr.exactness == some .exact && rr.exactRefuteCert.isSome
    | some _ => false
  return refStatusOk && rr.negative.refutedTarget == rr.exactRefuteCert.isSome &&
    rr.negative.refutedTarget == rr.negative.inDomainSepStatus.isSome &&
    !(rr.exactProveCert.isSome && rr.negative.refutedTarget)

def traceToCodes (trace : Array RuleId) : Array String := Id.run do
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

def mkIffExpr (a b : Expr) : Expr :=
  mkApp2 (Lean.mkConst ``Iff) a b

def mkAndExpr (a b : Expr) : Expr :=
  mkApp2 (Lean.mkConst ``And) a b

def mkOrExpr (a b : Expr) : Expr :=
  mkApp2 (Lean.mkConst ``Or) a b

/-- An eliminated variable cannot justify its own elimination. Reject references
    to later local declarations too, including instances depending on that variable. -/
def closesOverPrefix (x : Expr) (terms : Array Expr) : MetaM Bool := do
  if terms.any fun e => e.hasLooseBVars || e.hasMVar || e.containsFVar x.fvarId! then return false
  let cutoff := (← x.fvarId!.getDecl).index
  for d in (← getLCtx) do
    if d.index > cutoff && terms.any (·.containsFVar d.fvarId) then return false
  return true

/-- Unit-normal implication constructor preventing `True → Q` or `P → True` wrappers. -/
def mkImpSmart (ante body : Expr) : MetaM Expr := do
  if ante.isConstOf ``True then return body
  if body.isConstOf ``True then return Lean.mkConst ``True
  mkArrow ante body

def mkEqWithType (_ty lhs rhs : Expr) : MetaM Expr :=
  mkEq lhs rhs

/-- Run `act` in an isolated backtrackable state catching both Lean errors and runtime/heartbeat exceptions. -/
def safeTry {α : Type} (act : TermElabM (Option α)) : TermElabM (Option α) :=
  withoutModifyingState do
    try
      tryCatchRuntimeEx act (fun _ => pure none)
    catch _ =>
      pure none

def safeTryBool (act : TermElabM Bool) : TermElabM Bool :=
  withoutModifyingState do
    try
      tryCatchRuntimeEx act (fun _ => pure false)
    catch _ =>
      pure false

def tryProveLocalGoal (goal : Expr) (_allowExact : Bool := false) :
    TermElabM (Option Expr) := do
  if ← withoutModifyingState (isDefEq goal (Lean.mkConst ``True)) then
    return some (Lean.mkConst ``True.intro)
  if let some p ← tryProveWithTacticExpr goal
      (← `(tactic| intros; first | rfl | exact Iff.rfl | tauto | safe_omega | (constructor <;> (intro h; first | exact h | exact h.symm | tauto | safe_omega))))
      (8000 * 1000) then
    return some p
  return none

def tryProveIff (lhs rhs : Expr) (allowExact : Bool := false) : TermElabM (Option Expr) := do
  if ← safeDefEq lhs rhs then
    return some (mkApp (Lean.mkConst ``Iff.refl) lhs)
  tryProveLocalGoal (mkIffExpr lhs rhs) allowExact

/-- Collect minimal ordered prefix-closed subset of `binders` referenced by `targets`. -/
def collectNeededBinders (binders : Array Expr) (targets : Array Expr) : MetaM (Array Expr) := do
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

/-- Build right-nested disjunction `Or_i B_i` and proof `(Or_i B_i) → goal` from `(B_i, p_i : B_i → goal)`. -/
partial def mkOrElimArray (items : Array (Expr × Expr)) (goal : Expr) : MetaM (Expr × Expr) := do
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
A pointwise conclusion difference refutes the unguarded component. To certify
shared-domain separation at that point we also need both premises. Failure to
prove their conjunction does not prove its negation. Conversely a premise
difference is already a separation, and cannot satisfy the joint premises.
Neither kind of separation alone refutes the closed statement biconditional.
For multiple alignments, the negative certificate must cover every disjunct.
-/

structure ExactBranchData where
  guard?           : Option Expr := none
  seed?            : Option WitnessPoint := none
  rawBranch        : Expr
  rawToTarget      : Expr  -- `rawBranch → rawIff`
  rBranch          : Expr
  brEqv            : Expr  -- `rawBranch ↔ rBranch`
  ops              : Array RuleId
  refutePrf?       : Option Expr := none  -- `¬rawBranch` if refuted
  pruneReason?     : Option String := none
  pruneAssignments : Array BindingAssignment := #[]
  pruneComplete    : Bool := false
  saved?           : Option BranchSeparation := none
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

end LeanStatDiff
