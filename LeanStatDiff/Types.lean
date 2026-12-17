import Lean

namespace LeanStatDiff

open Lean

/--
Layer 1 closed-proposition verdict between raw statements `S₁` (left) and `S₂` (right).
Every non-`unknown` verdict is strictly bound to an exact closed theorem template over `(s1Raw, s2Raw)`.
-/
inductive Verdict where
  | equivalent          -- Literal `S₁ ↔ S₂` certified in synchronous C++ kernel
  | leftTrueRightFalse  -- Literal `S₁ ∧ ¬S₂` certified (proved inequivalent)
  | rightTrueLeftFalse  -- Literal `¬S₁ ∧ S₂` certified (proved inequivalent)
  | bothDirections      -- Both implication templates, possibly with distinct premise specializations.
  | bothTrue            -- Literal A ∧ B certified.
  | bothFalsified       -- Literal `¬S₁ ∧ ¬S₂` certified (both false)
  | leftFalsified       -- Literal `¬S₁` certified (`S₂` status open)
  | rightFalsified      -- Literal `¬S₂` certified (`S₁` status open)
  | vacuousLeft         -- `(S₁ ↔ ∀ x⃗, Pre₁ → Conc₁) ∧ (∀ x⃗, ¬Pre₁)` certified (`Pre₁ ≠ True`)
  | vacuousRight        -- `(S₂ ↔ ∀ x⃗, Pre₂ → Conc₂) ∧ (∀ x⃗, ¬Pre₂)` certified (`Pre₂ ≠ True`)
  | vacuousBoth         -- Both statements satisfy the vacuous precondition template
  | impliesLeftOnly     -- Literal `S₁ → S₂` certified (converse unresolved)
  | impliesRightOnly    -- Literal `S₂ → S₁` certified (converse unresolved)
  | unknown             -- Could not certify any closed-proposition template
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Verdict

def toCode : Verdict → String
  | .equivalent         => "EQUIVALENT"
  | .leftTrueRightFalse => "LEFT_TRUE_RIGHT_FALSE"
  | .rightTrueLeftFalse => "RIGHT_TRUE_LEFT_FALSE"
  | .bothDirections     => "BOTH_DIRECTIONS_PROVED"
  | .bothTrue           => "BOTH_TRUE"
  | .bothFalsified      => "BOTH_FALSIFIED"
  | .leftFalsified      => "LEFT_FALSIFIED"
  | .rightFalsified     => "RIGHT_FALSIFIED"
  | .vacuousLeft        => "VACUOUS_LEFT"
  | .vacuousRight       => "VACUOUS_RIGHT"
  | .vacuousBoth        => "VACUOUS_BOTH"
  | .impliesLeftOnly    => "IMPLIES_LEFT_ONLY"
  | .impliesRightOnly   => "IMPLIES_RIGHT_ONLY"
  | .unknown            => "UNKNOWN"

instance : ToString Verdict where
  toString := toCode

instance : ToJson Verdict where
  toJson v := Json.str v.toCode

end Verdict

/--
Layer 2 Cedar-style intensional contract-component relation on aligned `(Binders, Pre, Conc)`.
Preserves non-collapsing domain/conclusion/bound refinements without distorting Layer 1 closed-prop verdicts.
-/
inductive ContractRelation where
  | alignedEquivalent
  | leftBroaderDomain
  | rightBroaderDomain
  | leftSharperConclusion
  | rightSharperConclusion
  | leftTighterSubjectBound
  | rightTighterSubjectBound
  | disjointConclusions
  | separatedComponents
  | none
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ContractRelation

def toCode : ContractRelation → String
  | .alignedEquivalent       => "ALIGNED_EQUIVALENT"
  | .leftBroaderDomain       => "LEFT_BROADER_DOMAIN"
  | .rightBroaderDomain      => "RIGHT_BROADER_DOMAIN"
  | .leftSharperConclusion   => "LEFT_SHARPER_CONCLUSION"
  | .rightSharperConclusion  => "RIGHT_SHARPER_CONCLUSION"
  | .leftTighterSubjectBound => "LEFT_TIGHTER_SUBJECT_BOUND"
  | .rightTighterSubjectBound => "RIGHT_TIGHTER_SUBJECT_BOUND"
  | .disjointConclusions     => "DISJOINT_CONCLUSIONS"
  | .separatedComponents     => "SEPARATED_COMPONENTS"
  | .none                    => "NONE"

def isSeparation : ContractRelation → Bool
  | .none | .alignedEquivalent | .leftTighterSubjectBound | .rightTighterSubjectBound => false
  | _ => true

def isSubjectTightening : ContractRelation → Bool
  | .leftTighterSubjectBound | .rightTighterSubjectBound => true
  | _ => false

instance : ToString ContractRelation where
  toString := toCode

instance : ToJson ContractRelation where
  toJson c := Json.str c.toCode

end ContractRelation

/-- Structured variable assignment in a counterexample, separation witness, or hazard witness. -/
structure BindingAssignment where
  varName : String
  varType : String
  value   : String
  deriving Repr, BEq, Inhabited

instance : ToJson BindingAssignment where
  toJson a := Json.mkObj [
    ("var", toJson a.varName),
    ("type", toJson a.varType),
    ("value", toJson a.value)
  ]

structure UnresolvedAssignment where
  queryId : Nat
  assignments : Array BindingAssignment
  sources : Array String
  deriving Repr, BEq, Inhabited, ToJson

/-- Per-sample diagnostic counters for Pass-2 generic witness search. -/
structure Pass2Diag where
  queriesStarted      : Nat := 0
  queriesSkippedNoNew : Nat := 0
  queriesWitnessHit   : Nat := 0
  leafSent            : Nat := 0
  leafProved          : Nat := 0
  leafDisproved       : Nat := 0
  leafUnresolved      : Nat := 0
  unresolvedAssignments : Array UnresolvedAssignment := #[]
  unresolvedGoals : Array (Nat × String) := #[]
  certVerified        : Nat := 0
  certLiftFailed      : Nat := 0
  leafProvedSources   : Array String := #[]
  certVerifiedSources : Array String := #[]
  deriving Repr, BEq, Inhabited

instance : ToJson Pass2Diag where
  toJson d := Json.mkObj [
    ("queries_started", toJson d.queriesStarted),
    ("queries_skipped_no_new", toJson d.queriesSkippedNoNew),
    ("queries_witness_hit", toJson d.queriesWitnessHit),
    ("leaf_sent", toJson d.leafSent),
    ("leaf_proved", toJson d.leafProved),
    ("leaf_disproved", toJson d.leafDisproved),
    ("leaf_unresolved", toJson d.leafUnresolved),
    ("unresolved_assignments", toJson d.unresolvedAssignments),
    ("unresolved_goals", toJson d.unresolvedGoals),
    ("cert_verified", toJson d.certVerified),
    ("cert_lift_failed", toJson d.certLiftFailed),
    ("leaf_proved_sources", toJson d.leafProvedSources),
    ("cert_verified_sources", toJson d.certVerifiedSources)
  ]

/-- Real Lean C++ kernel certificate (`Lean.addDeclCore`) attached to a certified claim. -/
structure KernelCert where
  certKind     : String
  theoremType  : String
  proofSummary : String
  axioms       : Array String := #[]
  levelParams  : Array String := #[]
  theoremExpr  : Option Expr := none
  proofExpr    : Option Expr := none
  deriving Repr, BEq, Inhabited

instance : ToJson KernelCert where
  toJson c := Json.mkObj [
    ("certKind", toJson c.certKind),
    ("theoremType", toJson c.theoremType),
    ("proofSummary", toJson c.proofSummary),
    ("axioms", toJson c.axioms),
    ("levelParams", toJson c.levelParams),
    ("kernelVerified", Json.bool true)
  ]

/-- Structured domain-guard hazard for a partial/totalized Lean operation. -/
structure DomainHazardItem where
  operationKind     : String
  expression        : String
  requiredCondition : String
  status            : String  -- "VIOLATED_ON_ASSUMPTIONS" | "UNPROVED_FROM_ASSUMPTIONS"
  witness           : Option (Array BindingAssignment) := none
  witnessLabel      : Option String := none
  deriving Repr, BEq, Inhabited

instance : ToJson DomainHazardItem where
  toJson h := Json.mkObj [
    ("operationKind", toJson h.operationKind),
    ("expression", toJson h.expression),
    ("requiredCondition", toJson h.requiredCondition),
    ("status", toJson h.status),
    ("witness", toJson h.witness),
    ("witnessLabel", toJson h.witnessLabel)
  ]

/-- Directional component separation witness paired with its kernel certificate. -/
structure SeparationWitness where
  target         : String  -- "ASSUMPTIONS" | "CONCLUSIONS_ON_SHARED" | "CONCLUSIONS_UNCONDITIONAL" | "ABSTRACT_SUBJECT_BOUND"
  assignment     : Array BindingAssignment
  label          : String
  holdsIn        : String  -- "A" | "B"
  failsIn        : String  -- "A" | "B"
  certificate    : KernelCert
  abstractedTerm : Option String := none
  deriving Repr, BEq, Inhabited

instance : ToJson SeparationWitness where
  toJson w :=
    let base := [
      ("target", toJson w.target),
      ("assignment", toJson w.assignment),
      ("label", toJson w.label),
      ("holdsIn", toJson w.holdsIn),
      ("failsIn", toJson w.failsIn),
      ("certificate", toJson w.certificate)
    ]
    let full := match w.abstractedTerm with
      | some t => base ++ [("abstractedTerm", toJson t)]
      | none => base
    Json.mkObj full

/-- Coarse truth/satisfiability status of an individual statement. -/
inductive StmtTruthStatus where
  | provedTrue (byTactic : String)
  | refutedFalse (witness : String)
  | contingentOrOpen
  deriving Repr, BEq, Inhabited

namespace StmtTruthStatus

def toSummary : StmtTruthStatus → String
  | .provedTrue tac => s!"proved_true({tac})"
  | .refutedFalse w => s!"refuted_false({w})"
  | .contingentOrOpen => "open_or_contingent"

instance : ToJson StmtTruthStatus where
  toJson
    | .provedTrue tac => Json.mkObj [("status", "proved_true"), ("tactic", Json.str tac)]
    | .refutedFalse w => Json.mkObj [("status", "refuted_false"), ("witness", Json.str w)]
    | .contingentOrOpen => Json.mkObj [("status", "open_or_contingent")]

end StmtTruthStatus

/-- Cedar-style per-statement sanity report (including `neverErrors` junk-value hazard checks). -/
structure SanityReport where
  numBinders : Nat
  numHypotheses : Nat
  isVacuous : Bool
  isAntiValidOnDomain : Bool   -- Pre(x) is satisfiable, yet ∀ x, Pre(x) → ¬Conc(x)
  hasRedundantHyp : Bool       -- Non-empty Pre(x), yet ∀ x, Conc(x) already holds unconditionally
  truthStatus : StmtTruthStatus
  junkHazards : Array String := #[]
  domainHazards : Array DomainHazardItem := #[]
  counterexample : Option (Array BindingAssignment) := none
  truthCert : Option KernelCert := none
  vacuousTruthCert : Option KernelCert := none
  normalizationFallback : Bool := false
  redundantCert : Option KernelCert := none
  deriving Repr, Inhabited

instance : ToJson SanityReport where
  toJson r := Json.mkObj [
    ("numBinders", toJson r.numBinders),
    ("numHypotheses", toJson r.numHypotheses),
    ("isVacuous", toJson r.isVacuous),
    ("isAntiValidOnDomain", toJson r.isAntiValidOnDomain),
    ("hasRedundantHyp", toJson r.hasRedundantHyp),
    ("truthStatus", toJson r.truthStatus),
    ("junkHazards", toJson r.junkHazards),
    ("domainHazards", toJson r.domainHazards),
    ("counterexample", toJson r.counterexample),
    ("truthCert", toJson r.truthCert),
    ("normalization_fallback", toJson r.normalizationFallback),
    ("redundantCert", toJson r.redundantCert)
  ]

namespace SanityReport

def prettyPrint (r : SanityReport) (stmt : String) : String := Id.run do
  let mut lines : Array String := #[]
  lines := lines.push s!"Statement   : {stmt}"
  lines := lines.push s!"Truth       : {r.truthStatus.toSummary}"
  lines := lines.push s!"Sanity      : binders={r.numBinders}, hyps={r.numHypotheses}, vacuous={r.isVacuous}, antiValid={r.isAntiValidOnDomain}, redundantHyp={r.hasRedundantHyp}"
  if r.junkHazards.isEmpty then
    lines := lines.push "JunkHazards : none (neverErrors verified or no partial ops)"
  else
    lines := lines.push s!"JunkHazards : {String.intercalate "; " r.junkHazards.toList}"
  return String.intercalate "\n" lines.toList

end SanityReport

/-- Point-wise comparison of aligned `(Binders, Preconditions, Conclusion)`. -/
structure ComponentDiff where
  alignmentNote : String
  domainRelation : String            -- "equivalent" | "left_broader" | "right_broader" | "incomparable" | "unknown"
  domainWitness : Option String      -- Witness separating Pre₁ and Pre₂
  conclusionOnSharedDomain : String  -- "equivalent" | "left_sharper" | "right_sharper" | "incomparable" | "unknown"
  conclusionUnconditional : String   -- "equivalent" | "left_sharper" | "right_sharper" | "incomparable" | "unknown"
  conclusionWitness : Option String  -- Witness separating Conc₁ and Conc₂
  disjointOnSharedDomain : Bool := false
  variableMap : Array (String × String × String) := #[]
  aAssumptionsImplyB : String := "UNPROVED"
  bAssumptionsImplyA : String := "UNPROVED"
  aConclusionImpliesBOnShared : String := "UNPROVED"
  bConclusionImpliesAOnShared : String := "UNPROVED"
  aConclusionImpliesBUnconditional : String := "UNPROVED"
  bConclusionImpliesAUnconditional : String := "UNPROVED"
  separationWitnesses : Array SeparationWitness := #[]
  abstractSubjectWitness : Option SeparationWitness := none
  deriving Repr, Inhabited

namespace ComponentDiff

private def mapImpliesPair (posName negName aImp bImp : String) : String :=
  if aImp == "PROVED" && bImp == "PROVED" then "SAME"
  else if bImp == "PROVED" && aImp == "DISPROVED" then negName
  else if aImp == "PROVED" && bImp == "DISPROVED" then posName
  else if aImp == "DISPROVED" && bImp == "DISPROVED" then "INCOMPARABLE"
  else if aImp == "DISPROVED" || bImp == "DISPROVED" then "ONE_WAY_DISPROVED"
  else "UNKNOWN"

/-- Disjoint 6-way `OutputV1` assumption relation (`SAME` / `A_BROADER` / `B_BROADER` / `INCOMPARABLE` / `ONE_WAY_DISPROVED` / `UNKNOWN`). -/
def assumptionsRelationV1 (c : ComponentDiff) : String :=
  mapImpliesPair "B_BROADER" "A_BROADER" c.aAssumptionsImplyB c.bAssumptionsImplyA

/-- Disjoint 7-way `OutputV1` conclusion relation on shared assumptions (`Pre_A ∧ Pre_B`). -/
def conclusionsRelationOnSharedV1 (c : ComponentDiff) : String :=
  if c.disjointOnSharedDomain then "MUTUALLY_EXCLUSIVE"
  else mapImpliesPair "A_STRONGER" "B_STRONGER" c.aConclusionImpliesBOnShared c.bConclusionImpliesAOnShared

/-- Disjoint 6-way `OutputV1` unconditional conclusion relation (`Conc_A ↔ Conc_B`). -/
def conclusionsRelationUnconditionalV1 (c : ComponentDiff) : String :=
  mapImpliesPair "A_STRONGER" "B_STRONGER" c.aConclusionImpliesBUnconditional c.bConclusionImpliesAUnconditional

end ComponentDiff

instance : ToJson ComponentDiff where
  toJson c := Json.mkObj [
    ("alignmentNote", toJson c.alignmentNote),
    ("domainRelation", toJson c.domainRelation),
    ("domainWitness", toJson c.domainWitness),
    ("conclusionOnSharedDomain", toJson c.conclusionOnSharedDomain),
    ("conclusionUnconditional", toJson c.conclusionUnconditional),
    ("conclusionWitness", toJson c.conclusionWitness),
    ("disjointOnSharedDomain", toJson c.disjointOnSharedDomain),
    ("variableMap", toJson (c.variableMap.map fun (a, b, t) => Json.mkObj [("var_a", toJson a), ("var_b", toJson b), ("type", toJson t)])),
    ("aAssumptionsImplyB", toJson c.aAssumptionsImplyB),
    ("bAssumptionsImplyA", toJson c.bAssumptionsImplyA),
    ("aConclusionImpliesBOnShared", toJson c.aConclusionImpliesBOnShared),
    ("bConclusionImpliesAOnShared", toJson c.bConclusionImpliesAOnShared),
    ("aConclusionImpliesBUnconditional", toJson c.aConclusionImpliesBUnconditional),
    ("bConclusionImpliesAUnconditional", toJson c.bConclusionImpliesAUnconditional),
    ("separationWitnesses", toJson c.separationWitnesses),
    ("abstractSubjectWitness", toJson c.abstractSubjectWitness),
    ("assumptionsRelationV1", toJson c.assumptionsRelationV1),
    ("conclusionsRelationOnSharedV1", toJson c.conclusionsRelationOnSharedV1),
    ("conclusionsRelationUnconditionalV1", toJson c.conclusionsRelationUnconditionalV1)
  ]

/-- Classify an `EQUIVALENT` kernel certificate kind into the 4-tier `OutputV1` provenance hierarchy. -/
def classifyEquivalenceTier (certKind : String) : String :=
  match certKind with
  | "definitional_iff" => "DEFINITIONAL"
  | "structural_iso_equiv" => "STRUCTURAL_ISOMORPHISM"
  | "contract_equiv" | "aligned_iff" | "contrapositive_equiv" | "pointwise_equiv" =>
    "ALIGNED_COMPONENT_SEARCH"
  | _ => "CLOSED_LOGIC_ONLY"

/-- `OutputV1` overall relation projection separating genuine equivalence from truth-value collapse. -/
structure OverallRelationV1 where
  status          : String
  equivalenceTier : Option String := none
  advisoryWarning : Option String := none
  aImpliesB       : String
  bImpliesA       : String
  certificate     : Option KernelCert := none
  deriving Repr, BEq, Inhabited

instance : ToJson OverallRelationV1 where
  toJson o := Json.mkObj [
    ("status", toJson o.status),
    ("equivalenceTier", toJson o.equivalenceTier),
    ("advisoryWarning", toJson o.advisoryWarning),
    ("aImpliesB", toJson o.aImpliesB),
    ("bImpliesA", toJson o.bImpliesA),
    ("certificate", toJson o.certificate)
  ]

/-- Reduction lifecycle status for `Residual R`. -/
inductive ResidualStatus where
  | trivialTrue    -- Layer 1 already certified `EQUIVALENT` (`R = True`)
  | notApplicable  -- Layer 1 is falsified or vacuous
  | reduced        -- Open verdict with strictly smaller kernel-certified `R`
  | splitOnly      -- exact domain contract, decomposed but no global compression
  | unreduced      -- Open verdict with no strictly smaller certified reduction found
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ResidualStatus

def toCode : ResidualStatus → String
  | .trivialTrue   => "TRIVIAL_TRUE"
  | .notApplicable => "NOT_APPLICABLE"
  | .reduced       => "REDUCED"
  | .splitOnly     => "SPLIT_ONLY"
  | .unreduced     => "UNREDUCED"

instance : ToString ResidualStatus where
  toString := toCode

instance : ToJson ResidualStatus where
  toJson s := Json.str s.toCode

end ResidualStatus

/-- Formal target relative to which `EXACT` equivalence `R ↔ Target` is defined. -/
inductive ResidualTargetKind where
  | domain     -- symmetric guarded conclusion, premise alignment required
  | contract   -- Target_con (ACE Def 2.1 unconditional disjunction)
  | logical    -- Target_log (pointwise logical equivalence under alignments)
  | closedIff  -- Raw closed biconditional `s1Raw ↔ s2Raw`
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ResidualTargetKind

def toCode : ResidualTargetKind → String
  | .domain    => "DOMAIN"
  | .contract  => "CONTRACT"
  | .logical   => "LOGICAL"
  | .closedIff => "CLOSED_IFF"

instance : ToString ResidualTargetKind where
  toString := toCode

instance : ToJson ResidualTargetKind where
  toJson k := Json.str k.toCode

end ResidualTargetKind

/-- Exactness classification backed by whether `⊢ R ↔ Target` is kernel-certified. -/
inductive ResidualExactness where
  | exact  -- Both `⊢ R → (s1Raw ↔ s2Raw)` and `⊢ R ↔ Target` kernel-certified
  | lossy  -- Only sufficient bridge `⊢ R → (s1Raw ↔ s2Raw)` kernel-certified
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ResidualExactness

def toCode : ResidualExactness → String
  | .exact => "EXACT"
  | .lossy => "LOSSY"

instance : ToString ResidualExactness where
  toString := toCode

instance : ToJson ResidualExactness where
  toJson x := Json.str x.toCode

end ResidualExactness

/-- Evidence for the domain of a negative result, separate from refutability itself. -/
inductive SeparationStatus where
  | premise | sharedConclusion | disjunctive | unverified | offDomain
  deriving Repr, BEq, Inhabited

def SeparationStatus.certified : SeparationStatus → Bool
  | .premise | .sharedConclusion | .disjunctive => true
  | _ => false

def SeparationStatus.toCode : SeparationStatus → String
  | .premise => "CERTIFIED_PREMISE_SEP"
  | .sharedConclusion => "CERTIFIED_SHARED_CONC_SEP"
  | .disjunctive => "CERTIFIED_IN_DOMAIN_DISJUNCTIVE"
  | .unverified => "ONLY_NEG_A_DOMAIN_UNVERIFIED"
  | .offDomain => "VERIFIED_OFF_DOMAIN"

instance : ToJson SeparationStatus where
  toJson s := toJson s.toCode

/-- Negative evidence and search accounting are independent. An unsuccessful fallback is a try.
    A proof of separation need not supply a closed, printable assignment. -/
structure NegativeTrace where
  refutedTarget : Bool := false
  inDomainSepStatus : Option SeparationStatus := none
  concreteWitness? : Option (Array BindingAssignment) := none
  universeSpecialized : Bool := false
  triedRawFallback : Bool := false
  winningPath : Array String := #[]
  liftKind : Option String := none
  deriving Repr, Inhabited

def NegativeTrace.inDomain (a : NegativeTrace) : Bool :=
  a.refutedTarget && a.inDomainSepStatus.any (·.certified)

def NegativeTrace.pairs (r : NegativeTrace) : List (String × Json) := [
  ("refutedTarget", toJson r.refutedTarget), ("inDomainSepStatus", toJson r.inDomainSepStatus),
  ("concreteWitness", toJson r.concreteWitness?), ("universeSpecialized", toJson r.universeSpecialized),
  ("triedRawFallback", toJson r.triedRawFallback), ("winningPath", toJson r.winningPath),
  ("liftKind", toJson r.liftKind)]

instance : ToJson NegativeTrace where
  toJson r := Json.mkObj r.pairs

/-- Certified residual formula paired with kernel certificates. -/
structure DomainReport where
  profile : String
  layout : String
  aNodes : Nat
  bNodes : Nat
  oneGuardNodes : Nat
  eNodes : Nat
  logicalNodes : Nat
  residualNodes : Nat
  rOverB : Float
  rOverA : Float
  rOverE : Float
  guards : Array String
  components : Array (Array Nat)
  a : String
  b : String
  logical : String
  closedIff : String
  deriving Inhabited, Repr, ToJson

structure ResidualReduction where
  domainReport : Option DomainReport := none
  layerCerts : Array KernelCert := #[]
  status               : ResidualStatus
  targetKind           : Option ResidualTargetKind := none
  exactness            : Option ResidualExactness := none
  residualStmt         : Option String := none
  rawAstNodes          : Nat := 0
  residualAstNodes     : Option Nat := none
  alignmentComplete    : Bool := false
  opsApplied           : Array String := #[]
  sufficiencyCert      : Option KernelCert := none
  exactTargetCert      : Option KernelCert := none
  negative             : NegativeTrace := {}
  exactProveCert       : Option KernelCert := none
  refuteStatus         : Option String := none
  refuteSource         : Option String := none  -- "residual_monolithic" | "residual_pre" | "residual_conc" | "raw_pre_fallback" | "raw_conc_fallback" | "residual_disj"
  domainCheck          : Option String := none  -- "premise_separation" | "verified_shared" | "proved_outside" | "incomplete_assignment" | "unproved" | "no_assignment" | "multi_branch_verified" | "multi_branch_unverified"
  refuteDetails        : Array String := #[]
  allBranchesWitnessed : Bool := false
  refuteWitness        : Option String := none
  refuteAssignments    : Array BindingAssignment := #[]
  exactRefuteCert      : Option KernelCert := none
  beqLhsStmt           : Option String := none
  beqRhsStmt           : Option String := none
  compactLossyStmt     : Option String := none
  compactLossyAstNodes : Option Nat := none
  compactLossyOps      : Array String := #[]
  compactLossyCert     : Option KernelCert := none
  deriving Repr, Inhabited

/-- Compatibility projection used by earlier consumers, never a substitute for a ¬Target proof. -/
def ResidualReduction.refuted (r : ResidualReduction) := r.negative.inDomain

instance : ToJson ResidualReduction where
  toJson r := Json.mkObj <| r.negative.pairs ++ [
    ("exactProveCert", toJson r.exactProveCert),
    ("domainReport", toJson r.domainReport), ("layerCerts", toJson r.layerCerts),
    ("status", toJson r.status),
    ("targetKind", toJson r.targetKind),
    ("exactness", toJson r.exactness),
    ("residualStmt", toJson r.residualStmt),
    ("rawAstNodes", toJson r.rawAstNodes),
    ("residualAstNodes", toJson r.residualAstNodes),
    ("alignmentComplete", toJson r.alignmentComplete),
    ("opsApplied", toJson r.opsApplied),
    ("sufficiencyCert", toJson r.sufficiencyCert),
    ("exactTargetCert", toJson r.exactTargetCert),
    ("refuted", toJson r.refuted),
    ("refuteStatus", toJson r.refuteStatus),
    ("refuteSource", toJson r.refuteSource),
    ("domainCheck", toJson r.domainCheck),
    ("refuteDetails", toJson r.refuteDetails),
    ("allBranchesWitnessed", toJson r.allBranchesWitnessed),
    ("refuteWitness", toJson r.refuteWitness),
    ("refuteAssignments", toJson r.refuteAssignments),
    ("exactRefuteCert", toJson r.exactRefuteCert),
    ("beqLhsStmt", toJson r.beqLhsStmt),
    ("beqRhsStmt", toJson r.beqRhsStmt),
    ("compactLossyStmt", toJson r.compactLossyStmt),
    ("compactLossyAstNodes", toJson r.compactLossyAstNodes),
    ("compactLossyOps", toJson r.compactLossyOps),
    ("compactLossyCert", toJson r.compactLossyCert)
  ]

/-- Pretty-printed metadata for a single binder quantified at the top level of a statement. -/
structure ElaboratedBinderInfo where
  name : String
  type : String
  kind : String -- "explicit" | "implicit" | "strict_implicit" | "inst_implicit" | "aux_decl"
  isProp : Bool := false
  isAutoBound : Option Bool := none
  deriving Repr, Inhabited

instance : ToJson ElaboratedBinderInfo where
  toJson b := Json.mkObj [
    ("name", toJson b.name),
    ("type", toJson b.type),
    ("kind", toJson b.kind),
    ("is_prop", toJson b.isProp),
    ("is_auto_bound", toJson b.isAutoBound)
  ]

/-- Unused non-Prop/non-instance variable found at top level or inside a binder scope in conclusion/hypotheses. -/
structure UnusedVarInfo where
  name : String
  type : String
  scope : String -- "top_level" | "forall" | "exists" | "exists_unique" | "fun"
  kind : String
  deriving Repr, Inhabited

instance : ToJson UnusedVarInfo where
  toJson u := Json.mkObj [
    ("name", toJson u.name),
    ("type", toJson u.type),
    ("scope", toJson u.scope),
    ("kind", toJson u.kind)
  ]

/-- Single-statement Lean elaboration facts ("Lean 实际解析结果"). Purely observational; never alters verdicts/certs. -/
structure StmtElaborationInfo where
  binders : Array ElaboratedBinderInfo := #[]
  autoBoundVars : Option (Array String) := none
  unusedVars : Array UnusedVarInfo := #[]
  hypotheses : Array String := #[]
  conclusion : String := ""
  fullStmt : String := ""
  fullStmtRoundtrip : Option Bool := none
  deriving Repr, Inhabited

instance : ToJson StmtElaborationInfo where
  toJson s := Json.mkObj [
    ("binders", toJson s.binders),
    ("auto_bound_vars", toJson s.autoBoundVars),
    ("unused_vars", toJson s.unusedVars),
    ("hypotheses", toJson s.hypotheses),
    ("conclusion", toJson s.conclusion),
    ("full_stmt", toJson s.fullStmt),
    ("full_stmt_roundtrip", toJson s.fullStmtRoundtrip)
  ]

inductive SideTruthStatus where
  | unresolved | provedTrue | refutedFalse | vacuousTrue
  deriving Repr, BEq, Inhabited

def SideTruthStatus.toCode : SideTruthStatus → String
  | .unresolved => "OPEN"
  | .provedTrue => "PROVED_TRUE"
  | .refutedFalse => "REFUTED_FALSE"
  | .vacuousTrue => "VACUOUS_TRUE"

instance : ToJson SideTruthStatus := ⟨fun s => toJson s.toCode⟩
instance : ToString SideTruthStatus := ⟨SideTruthStatus.toCode⟩

inductive TruthSource where
  | standalone | vacuity | wholeStatement | derivedFromImplication
  deriving Repr, BEq, Inhabited

def TruthSource.toCode : TruthSource → String
  | .standalone => "standalone"
  | .vacuity => "vacuity"
  | .wholeStatement => "whole_statement"
  | .derivedFromImplication => "derived_from_implication"

instance : ToJson TruthSource := ⟨fun s => toJson s.toCode⟩

/-- Layer 1 (Statement Truth): per-statement independent truth/refutation/vacuity preserved without overwriting. -/
structure SideTruthInfo where
  source      : Option TruthSource := none
  certificate : Option KernelCert := none
  vacuityCertificate : Option KernelCert := none
  specialized : Bool := false
  normalizationFallback : Bool := false
  status      : SideTruthStatus
  hasCert     : Bool := false
  certKind    : Option String := none
  certTheorem : Option String := none
  tactic      : Option String := none
  witness     : Option String := none
  assignments : Array BindingAssignment := #[]
  isVacuous   : Bool := false
  deriving Repr, BEq, Inhabited

instance : ToJson SideTruthInfo where
  toJson s := Json.mkObj [
    ("source", toJson s.source),
    ("certificate", toJson s.certificate),
    ("vacuity_certificate", toJson s.vacuityCertificate),
    ("universe_specialized", toJson s.specialized),
    ("normalization_fallback", toJson s.normalizationFallback),
    ("status", toJson s.status),
    ("has_cert", toJson s.hasCert),
    ("cert_kind", toJson s.certKind),
    ("cert_theorem", toJson s.certTheorem),
    ("tactic", toJson s.tactic),
    ("witness", toJson s.witness),
    ("assignments", toJson s.assignments),
    ("is_vacuous", toJson s.isVacuous)
  ]

/-- Layer 1 container pairing independent single-statement truth reports for S₁ (left) and S₂ (right). -/
structure StatementTruthLayer where
  left  : SideTruthInfo
  right : SideTruthInfo
  deriving Repr, BEq, Inhabited

instance : ToJson StatementTruthLayer where
  toJson l := Json.mkObj [
    ("left", toJson l.left),
    ("right", toJson l.right)
  ]

/--
Layer 2 (Logical Relation): closed-proposition relation between S₁ and S₂, preserving directly proved
implications and equivalences alongside single-side or dual-side falsification/vacuity.
-/
structure LogicalRelationLayer where
  status                  : String
  equivalenceTier         : Option String := none
  advisoryWarning         : Option String := none
  aImpliesB               : String := "UNPROVED"
  bImpliesA               : String := "UNPROVED"
  aImpliesBByTruth        : Bool := false
  bImpliesAByTruth        : Bool := false
  aImpliesBProvedDirectly : Bool := false
  bImpliesAProvedDirectly : Bool := false
  aImpliesBCert           : Option KernelCert := none
  bImpliesACert           : Option KernelCert := none
  equivProvedDirectly     : Bool := false
  equivCertKind           : Option String := none
  equivCert               : Option KernelCert := none
  certificate             : Option KernelCert := none
  deriving Repr, BEq, Inhabited

instance : ToJson LogicalRelationLayer where
  toJson l := Json.mkObj [
    ("status", toJson l.status),
    ("equivalence_tier", toJson l.equivalenceTier),
    ("advisory_warning", toJson l.advisoryWarning),
    ("a_implies_b", toJson l.aImpliesB),
    ("b_implies_a", toJson l.bImpliesA),
    ("a_implies_b_by_truth", toJson l.aImpliesBByTruth),
    ("b_implies_a_by_truth", toJson l.bImpliesAByTruth),
    ("a_implies_b_proved_directly", toJson l.aImpliesBProvedDirectly),
    ("b_implies_a_proved_directly", toJson l.bImpliesAProvedDirectly),
    ("has_a_implies_b_cert", toJson l.aImpliesBCert.isSome),
    ("a_implies_b_cert", toJson l.aImpliesBCert),
    ("has_b_implies_a_cert", toJson l.bImpliesACert.isSome),
    ("b_implies_a_cert", toJson l.bImpliesACert),
    ("equiv_proved_directly", toJson l.equivProvedDirectly),
    ("equiv_cert_kind", toJson l.equivCertKind),
    ("has_equiv_cert", toJson l.equivCert.isSome),
    ("equiv_cert", toJson l.equivCert),
    ("has_certificate", toJson l.certificate.isSome),
    ("certificate", toJson l.certificate)
  ]

/-- Evidence is scoped to one binder correspondence, even when another
correspondence or a whole-statement theorem determines the summary. -/
structure AlignmentEvidence where
  mapping : String
  components : ComponentDiff
  relation : ContractRelation
  relationCert : Option KernelCert
  refutation : Option KernelCert
  deriving Repr, Inhabited

instance : ToJson AlignmentEvidence where
  toJson e := Json.mkObj [
    ("mapping", toJson e.mapping), ("components", toJson e.components),
    ("relation", toJson e.relation), ("relation_cert", toJson e.relationCert),
    ("refutation_cert", toJson e.refutation)]

/-- The telescope actually supplied to the alignment search. Names are rendered in the
same local context as their types so references to premise proofs remain identifiable. -/
structure ObservedBinder where
  name : String
  type : String
  proofDependencies : Array String := #[]
  deriving Repr, Inhabited

instance : ToJson ObservedBinder where
  toJson b := Json.mkObj [("name", toJson b.name), ("type", toJson b.type),
    ("depends_on_premise_proofs", toJson b.proofDependencies)]

structure ObservedStatement where
  variables : Array ObservedBinder
  instances : Array ObservedBinder
  premises : Array ObservedBinder
  conclusion : String
  conclusionProofDependencies : Array String
  deriving Repr, Inhabited

instance : ToJson ObservedStatement where
  toJson s := Json.mkObj [("variables", toJson s.variables), ("instances", toJson s.instances),
    ("premises", toJson s.premises), ("conclusion", toJson s.conclusion),
    ("conclusion_depends_on_premise_proofs", toJson s.conclusionProofDependencies)]

inductive AlignmentObservationReason where
  | objectCountMismatch | premiseProofDependency | noTypeCompatibleMapping
  | searchBudgetExhausted | alignmentNotAttempted
  deriving Repr, BEq, Inhabited

def AlignmentObservationReason.toCode : AlignmentObservationReason → String
  | .objectCountMismatch => "object_variable_count_mismatch"
  | .premiseProofDependency => "premise_proof_dependency"
  | .noTypeCompatibleMapping => "no_type_compatible_mapping"
  | .searchBudgetExhausted => "search_budget_exhausted"
  | .alignmentNotAttempted => "alignment_not_attempted"

structure StructuralObservation where
  left : ObservedStatement
  right : ObservedStatement
  reason : AlignmentObservationReason
  enumerationExhausted : Option Bool
  deriving Repr, Inhabited

instance : ToJson StructuralObservation where
  toJson o := Json.mkObj [("left", toJson o.left), ("right", toJson o.right),
    ("reason", toJson o.reason.toCode), ("enumeration_exhausted", toJson o.enumerationExhausted)]

private def ObservedStatement.columns (s : ObservedStatement) : Array (String × String) := Id.run do
  let describe := fun (b : ObservedBinder) =>
    let dep := if b.proofDependencies.isEmpty then "" else
      " (depends on premise proof " ++ String.intercalate ", " b.proofDependencies.toList ++ ")"
    s!"{b.name} : {b.type}{dep}"
  let items := fun (xs : Array ObservedBinder) =>
    if xs.isEmpty then "none" else String.intercalate ", " (xs.map describe).toList
  let dep := if s.conclusionProofDependencies.isEmpty then "" else
    " (depends on premise proof " ++ String.intercalate ", " s.conclusionProofDependencies.toList ++ ")"
  return #[("Variables", items s.variables), ("Instances", items s.instances),
    ("Premises", items s.premises), ("Conclusion", s.conclusion ++ dep)]

def StructuralObservation.display (o : StructuralObservation) : Array String := Id.run do
  let reason := match o.reason with
    | .objectCountMismatch => s!"Different numbers of object variables (A: {o.left.variables.size}, B: {o.right.variables.size})."
    | .premiseProofDependency => "A variable type or a conclusion depends on a premise proof."
    | .noTypeCompatibleMapping => "No type-compatible matching was found in the complete enumeration."
    | .searchBudgetExhausted => "No matching was found within the search budget."
    | .alignmentNotAttempted => "Whole-statement analysis returned before matching began."
  let mut lines := #["Structural observation (statements used for alignment)", "  " ++ reason]
  for ((label, a), (_, b)) in o.left.columns.zip o.right.columns do
    lines := lines.push s!"  {label}  A  {a}"
    lines := lines.push s!"        B  {b}"
  return lines

/-- Layer 3 (Structural Diff): alignment, component relations, separation witnesses, and residual reduction. -/
structure StructuralDiffLayer where
  observation : Option StructuralObservation := none
  leftDecompositionVerified : Bool := false
  rightDecompositionVerified : Bool := false
  correspondences       : Array AlignmentEvidence := #[]
  aligned               : Bool := false
  alignmentNote         : Option String := none
  alignmentsChecked     : Nat := 0
  allAlignmentsComplete : Bool := true
  allAlignmentsRefuted  : Bool := false
  contractRel           : ContractRelation := .none
  hasContractCert       : Bool := false
  contractCertKind      : Option String := none
  componentDiff         : Option ComponentDiff := none
  residual              : Option ResidualReduction := none
  deriving Repr, Inhabited

instance : ToJson StructuralDiffLayer where
  toJson s := Json.mkObj [
    ("observation", toJson s.observation),
    ("left_decomposition_kernel_checked", toJson s.leftDecompositionVerified),
    ("right_decomposition_kernel_checked", toJson s.rightDecompositionVerified),
    ("correspondences", toJson s.correspondences),
    ("aligned", toJson s.aligned),
    ("alignment_note", toJson s.alignmentNote),
    ("alignments_checked", toJson s.alignmentsChecked),
    ("all_alignments_complete", toJson s.allAlignmentsComplete),
    ("all_alignments_refuted", toJson s.allAlignmentsRefuted),
    ("contract_rel", toJson s.contractRel),
    ("has_contract_cert", toJson s.hasContractCert),
    ("contract_cert_kind", toJson s.contractCertKind),
    ("component_diff", toJson s.componentDiff),
    ("residual", toJson s.residual)
  ]

/-- Full result of comparing two Lean statements. -/
structure DiffResult where
  pass2Diag : Option Pass2Diag := none
  universeMismatchInferences : Nat := 0
  leftStmt : String
  rightStmt : String
  verdict : Verdict
  method : String
  explanation : String
  witnesses : Array String
  leftSanity : SanityReport
  rightSanity : SanityReport
  componentDiff : Option ComponentDiff
  elapsedMs : Nat
  contractRelation : Option String := none
  kernelCert : Option KernelCert := none
  contractRel : ContractRelation := .none
  contractCert : Option KernelCert := none
  alignment : Option String := none
  allAlignmentsRefuted : Bool := false
  alignmentsChecked : Nat := 0
  allAlignmentsComplete : Bool := true
  residual : Option ResidualReduction := none
  overallRelationV1 : Option OverallRelationV1 := none
  statementTruth : Option StatementTruthLayer := none
  logicalRelation : Option LogicalRelationLayer := none
  structuralDiff : Option StructuralDiffLayer := none
  s1Proved : Bool := false
  s2Proved : Bool := false
  anySideProved : Bool := false
  levelSpecializedEquiv : Bool := false
  levelSpecializedEquivCert : Option KernelCert := none
  leftElaborated : Option StmtElaborationInfo := none
  rightElaborated : Option StmtElaborationInfo := none
  deriving Repr, Inhabited

instance : ToJson DiffResult where
  toJson r := Json.mkObj [
    ("schema_version", toJson (2 : Nat)),
    ("pass2_diag", toJson r.pass2Diag),
    ("universe_mismatch_inferences", toJson r.universeMismatchInferences),
    ("leftStmt", toJson r.leftStmt),
    ("rightStmt", toJson r.rightStmt),
    ("verdict", toJson r.verdict),
    ("method", toJson r.method),
    ("explanation", toJson r.explanation),
    ("witnesses", toJson r.witnesses),
    ("leftSanity", toJson r.leftSanity),
    ("rightSanity", toJson r.rightSanity),
    ("componentDiff", toJson r.componentDiff),
    ("elapsedMs", toJson r.elapsedMs),
    ("contractRelation", toJson r.contractRelation),
    ("kernelCert", toJson r.kernelCert),
    ("contractRel", toJson r.contractRel),
    ("contractCert", toJson r.contractCert),
    ("alignment", toJson r.alignment),
    ("allAlignmentsRefuted", toJson r.allAlignmentsRefuted),
    ("alignmentsChecked", toJson r.alignmentsChecked),
    ("allAlignmentsComplete", toJson r.allAlignmentsComplete),
    ("residual", toJson r.residual),
    ("overallRelationV1", toJson r.overallRelationV1),
    ("statementTruth", toJson r.statementTruth),
    ("logicalRelation", toJson r.logicalRelation),
    ("structuralDiff", toJson r.structuralDiff),
    ("s1Proved", toJson r.s1Proved),
    ("s2Proved", toJson r.s2Proved),
    ("anySideProved", toJson r.anySideProved),
    ("levelSpecializedEquiv", toJson r.levelSpecializedEquiv),
    ("levelSpecializedEquivCert", toJson r.levelSpecializedEquivCert),
    ("leftElaborated", toJson r.leftElaborated),
    ("rightElaborated", toJson r.rightElaborated)
  ]

namespace DiffResult

def prettyPrint (r : DiffResult) : String := Id.run do
  let mut lines : Array String := #[]
  lines := lines.push s!"Verdict     : {r.verdict} (via {r.method}, {r.elapsedMs} ms)"
  lines := lines.push s!"Left  (S₁)  : {r.leftStmt}"
  lines := lines.push s!"Right (S₂)  : {r.rightStmt}"
  lines := lines.push s!"Explanation : {r.explanation}"
  if let some o := r.structuralDiff.bind (·.observation) then
    lines := lines ++ o.display
  else if let some al := r.alignment then
    lines := lines.push s!"Alignment   : {al}"
  if let some s := r.statementTruth then
    for (name, side) in #[("A", s.left), ("B", s.right)] do
      let provenance := (side.source.map (·.toCode)).getD "unknown"
      lines := lines.push s!"Truth {name}     : {side.status} ({provenance})"
  lines := lines.push s!"Sanity S₁   : truth={r.leftSanity.truthStatus.toSummary}, vacuous={r.leftSanity.isVacuous}, redundantHyp={r.leftSanity.hasRedundantHyp}"
  lines := lines.push s!"Sanity S₂   : truth={r.rightSanity.truthStatus.toSummary}, vacuous={r.rightSanity.isVacuous}, redundantHyp={r.rightSanity.hasRedundantHyp}"
  if !r.leftSanity.junkHazards.isEmpty then
    lines := lines.push s!"Hazards S₁  : {String.intercalate "; " r.leftSanity.junkHazards.toList}"
  if !r.rightSanity.junkHazards.isEmpty then
    lines := lines.push s!"Hazards S₂  : {String.intercalate "; " r.rightSanity.junkHazards.toList}"
  if let some cr := r.contractRelation then
    lines := lines.push s!"Contract    : {cr}"
  if r.contractRel != .none then
    lines := lines.push s!"ContractRel : {r.contractRel}"
  if let some kc := r.kernelCert then
    lines := lines.push s!"CertKind    : {kc.certKind}"
    lines := lines.push s!"CertTheorem : {kc.theoremType}"
    lines := lines.push s!"CertStatus  : {kc.proofSummary}"
  if let some ov := r.overallRelationV1 then
    lines := lines.push s!"OverallRel  : {ov.status} (A→B={ov.aImpliesB}, B→A={ov.bImpliesA})"
    if let some oc := ov.certificate then
      lines := lines.push s!"OverallCert : [{oc.certKind}] {oc.theoremType}"
  if let some cc := r.contractCert then
    lines := lines.push s!"ContractCert: [{cc.certKind}] {cc.theoremType}"
  if let some comp := r.componentDiff then
    lines := lines.push s!"Components  : [{comp.alignmentNote}] domain={comp.domainRelation}, conc(shared)={comp.conclusionOnSharedDomain}, conc(raw)={comp.conclusionUnconditional}, disjoint={comp.disjointOnSharedDomain}"
  if let some res := r.residual then
    if res.status == .reduced || res.domainReport.isSome then
      let exStr := res.exactness.map (·.toCode) |>.getD "?"
      let tkStr := res.targetKind.map (·.toCode) |>.getD "?"
      let stmtStr := res.residualStmt.getD "?"
      let astStr := res.residualAstNodes.map toString |>.getD "?"
      lines := lines.push s!"Residual    : [{exStr}/{tkStr}] {stmtStr} (ast: {astStr}/{res.rawAstNodes})"
      if let some sc := res.sufficiencyCert then
        lines := lines.push s!"ResidualCert: [{sc.certKind}] {sc.theoremType}"
      if res.refuted then
        lines := lines.push s!"ResidualRef : REFUTED ({res.refuteWitness.getD "?"})"
      else if res.negative.refutedTarget then
        lines := lines.push s!"ResidualNote: {res.negative.inDomainSepStatus.map (·.toCode)} ({res.refuteWitness.getD "?"})"
      if let some rc := res.exactRefuteCert then
        lines := lines.push s!"RefuteCert  : [{rc.certKind}] {rc.theoremType}"
      if let (some cs, some ca) := (res.compactLossyStmt, res.compactLossyAstNodes) then
        lines := lines.push s!"CompactLossy: {cs} (ast: {ca}/{res.rawAstNodes})"
    else
      lines := lines.push s!"Residual    : {res.status} (rawAst={res.rawAstNodes})"
  if !r.witnesses.isEmpty then
    lines := lines.push s!"Witnesses   : {String.intercalate "; " r.witnesses.toList}"
  if r.levelSpecializedEquiv then
    lines := lines.push s!"LevelSpecEq : true"
    if let some lc := r.levelSpecializedEquivCert then
      lines := lines.push s!"LevelSpecCrt: [{lc.certKind}] {lc.theoremType}"
  if r.anySideProved then
    lines := lines.push s!"IndepProved : s1={r.s1Proved}, s2={r.s2Proved} (anySideProved=true)"
  return String.intercalate "\n" lines.toList

end DiffResult

end LeanStatDiff
