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

/-- Real Lean C++ kernel certificate (`Lean.addDeclCore`) attached to a certified claim. -/
structure KernelCert where
  certKind     : String
  theoremType  : String
  proofSummary : String
  axioms       : Array String := #[]
  levelParams  : Array String := #[]
  theoremExpr  : Option Expr := none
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
  | unreduced      -- Open verdict with no strictly smaller certified reduction found
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ResidualStatus

def toCode : ResidualStatus → String
  | .trivialTrue   => "TRIVIAL_TRUE"
  | .notApplicable => "NOT_APPLICABLE"
  | .reduced       => "REDUCED"
  | .unreduced     => "UNREDUCED"

instance : ToString ResidualStatus where
  toString := toCode

instance : ToJson ResidualStatus where
  toJson s := Json.str s.toCode

end ResidualStatus

/-- Formal target relative to which `EXACT` equivalence `R ↔ Target` is defined. -/
inductive ResidualTargetKind where
  | contract   -- Target_con (ACE Def 2.1 unconditional disjunction)
  | logical    -- Target_log (pointwise logical equivalence under alignments)
  | closedIff  -- Raw closed biconditional `s1Raw ↔ s2Raw`
  deriving Repr, BEq, DecidableEq, Inhabited

namespace ResidualTargetKind

def toCode : ResidualTargetKind → String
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

/-- Certified minimal residual formula `R` paired with kernel certificates. -/
structure ResidualReduction where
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
  refuted              : Bool := false
  refuteStatus         : Option String := none  -- "REFUTED_IN_DOMAIN" | "REFUTED_OFF_DOMAIN"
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

instance : ToJson ResidualReduction where
  toJson r := Json.mkObj [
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

/-- Full result of comparing two Lean statements. -/
structure DiffResult where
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
  if let some al := r.alignment then
    lines := lines.push s!"Alignment   : {al}"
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
    if res.status == .reduced then
      let exStr := res.exactness.map (·.toCode) |>.getD "?"
      let tkStr := res.targetKind.map (·.toCode) |>.getD "?"
      let stmtStr := res.residualStmt.getD "?"
      let astStr := res.residualAstNodes.map toString |>.getD "?"
      lines := lines.push s!"Residual    : [{exStr}/{tkStr}] {stmtStr} (ast: {astStr}/{res.rawAstNodes})"
      if let some sc := res.sufficiencyCert then
        lines := lines.push s!"ResidualCert: [{sc.certKind}] {sc.theoremType}"
      if res.refuted then
        lines := lines.push s!"ResidualRef : REFUTED ({res.refuteWitness.getD "?"})"
      else if res.refuteStatus == some "REFUTED_OFF_DOMAIN" then
        lines := lines.push s!"ResidualNote: OFF-DOMAIN contract refutation ({res.refuteWitness.getD "?"}) violates shared precondition; excluded from hard refutation"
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
