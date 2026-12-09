import Lean
import LeanStatDiff

open Lean Meta Elab Term Command LeanStatDiff

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def elabUserDecl (src : String) : TermElabM Unit := do
  let env ← getEnv
  let inputCtx := Parser.mkInputContext src "<runtime-user-decl>"
  let parserState : Parser.ModuleParserState := {}
  let pmctx : Parser.ParserModuleContext := { env := env, options := {} }
  let (cmdStx, _, _) := Parser.parseCommand inputCtx pmctx parserState MessageLog.empty
  let cmdCtx : Command.Context := {
    fileName := "<runtime-user-decl>"
    fileMap := FileMap.ofString src
    snap? := none
    cancelTk? := none
  }
  let cmdState : Command.State := Command.mkState env {} {}
  let (_, finalState) ← ((Command.elabCommandTopLevel cmdStx).run cmdCtx).run cmdState
  if finalState.messages.hasErrors then
    let mut errs := ""
    for m in finalState.messages.toList do
      if m.severity == .error then errs := errs ++ (← m.toString) ++ "\n"
    throwError "elabUserDecl failed:\n{errs}"
  setEnv finalState.env

unsafe def runTestElab (act : TermElabM α) : IO α := do
  Lean.initSearchPath (← Lean.findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `LeanStatDiff.MathlibEnv }, { module := `LeanStatDiff.Residual }, { module := `Lean }] {} 0 (loadExts := true)
  let coreCtx : Core.Context := {
    fileName := "<stat-diff-test>"
    fileMap := FileMap.ofString ""
    maxHeartbeats := 0
  }
  let coreState : Core.State := { env }
  let (res, _, _) ← (act.run' {} {}).toIO coreCtx coreState
  return res

initialize failedChecks : IO.Ref Nat ← IO.mkRef 0

def assertCond (label : String) (cond : Bool) (detail : String := "") : IO Unit := do
  if cond then
    IO.println s!"  [PASS] {label}"
  else
    failedChecks.modify (· + 1)
    IO.eprintln s!"[FAIL] {label} — {detail}"

/-- Enumerate even inconsistent certificate masks. The document supplies the expected
answer. The implementation under test has no dependency on the table parser. -/
private def testWholeVerdictTable : IO Unit := do
  let table := include_str "docs/VERDICT_PRIORITY.tsv"
  let mut rules : Array (String × String × List String × String) := #[]
  let names := #["vac_both", "vac_left", "vac_right", "pair", "iff", "left_neg", "right_neg", "ab", "ba", "both_dir"]
  for line in (table.trimAscii.toString.splitOn "\n").drop 1 do
    let [left, right, bits, expected] := line.splitOn "\t" | throw <| IO.userError s!"Malformed verdict rule: {line}"
    let required := if bits == "-" then [] else bits.splitOn ","
    if !required.all names.contains then throw <| IO.userError s!"Unknown certificate in {line}"
    rules := rules.push (left, right, required, expected)
  let states := #[SideTruthStatus.unresolved, .refutedFalse, .provedTrue, .vacuousTrue]
  let mut count := 0
  for mask in [0:1024] do
    let bit := fun (i : Nat) => mask.testBit i
    let present := (names.zipIdx.filter fun (_, i) => bit i).map (·.1)
    let e : VerdictEvidence := ⟨bit 0, bit 1, bit 2, bit 3, bit 4, bit 5, bit 6, bit 7, bit 8, bit 9⟩
    for l in states do
      for r in states do
        let some (_, _, _, expected) := rules.find? (fun (left, right, required, _) =>
            (left == "*" || left == l.toCode) && (right == "*" || right == r.toCode) && required.all present.contains)
          | throw <| IO.userError "Missing verdict rule"
        let actual := (selectWholeVerdict l r e).toCode
        if actual != expected then throw <| IO.userError s!"mask={mask} left={l} right={r} expected={expected} got={actual}"
        count := count + 1
  assertCond "pure verdict matches all 16384 documented combinations" (count == 16384)

private def testStructuralObservations : TermElabM Unit := do
  let left := "∀ (n m : Nat), n = m"
  let right := "∀ b : Bool, b = false"
  let unequal ← compareStmtStrings left right
  let some layer := unequal.structuralDiff | throwError "missing structural layer"
  let some o := layer.observation | throwError "missing object-count observation"
  assertCond "unaligned object counts retain the two individual telescopes" (
    o.reason == .objectCountMismatch && o.enumerationExhausted == some true &&
    o.left.variables.map (·.name) == #["n", "m"] && o.right.variables.size == 1 &&
    o.right.variables[0]!.type == "Bool" && !o.left.conclusion.isEmpty &&
    unequal.prettyPrint.contains "Structural observation" && layer.leftDecompositionVerified && layer.rightDecompositionVerified)
  let incompatible ← compareStmtStrings "∀ n : Nat, n = 0" right
  assertCond "exhausted search distinguishes incompatible types from empty alignment coverage"
    (incompatible.structuralDiff.any fun d => !d.allAlignmentsComplete &&
      d.observation.any fun x => x.reason == .noTypeCompatibleMapping && x.enumerationExhausted == some true)
  let dependent ← compareStmtStrings
    "∀ (P : Prop) (F : P → Type) (h : P) (x : F h), True"
    "∀ (Q : Prop) (F : Q → Type) (h : Q) (x : Nat), True"
  assertCond "proof-dependent variable names its premise and a fallback split stays unchecked"
    (dependent.structuralDiff.any fun d => !d.leftDecompositionVerified && d.observation.any fun x =>
      x.reason == .premiseProofDependency && x.left.variables.any (fun b => b.name == "x" && b.proofDependencies.contains "h") &&
      x.left.premises.any (fun h => h.name == "h" && h.type == "P"))
  let limited ← compareStmtStrings
    "∀ {α : Type*} [Add α] (a b c d e : α), True"
    "∀ {β : Type*} [Mul β] (a b c d e : β), False"
  assertCond "truncated universe search does not report an exhaustive incompatibility"
    (limited.structuralDiff.any fun d => d.observation.any fun x =>
      x.reason == .searchBudgetExhausted && x.enumerationExhausted == some false)
  let same ← compareStmtStrings left left
  assertCond "already aligned pairs omit the failure section"
    (same.structuralDiff.any (fun d => d.aligned && d.observation.isNone) && !same.prettyPrint.contains "Structural observation")
  let early ← compareStmtStrings "False → True" "False"
  assertCond "vacuity short circuit never claims a failed mapping"
    (early.structuralDiff.any fun d => d.observation.any fun x =>
      x.reason == .alignmentNotAttempted && x.enumerationExhausted == none)

private def testSecondPass : TermElabM Unit := do
  let check (formula source : String) : TermElabM Unit := do
    let goal ← parsePropString formula
    let hit ← forallTelescope goal fun xs body => findSatisfyingWitnessPass2Cert xs body
    assertCond s!"second-pass source {source}"
      (hit.any fun w => w.fromPass2 && w.pass2Sources.contains source)
  check "∀ α : Type, True" "type_unit"
  check "∀ (α : Type) [IsEmpty α], True" "type_empty"
  check "∀ (α : Type) [Nontrivial α] [Semiring α] [Algebra ℂ α], True" "ast_type"
  check "∀ n : Nat, n = 2 ^ 10" "equality_premise"
  check "∀ n : Nat, 2 ^ 10 = n" "equality_premise"
  let q ← parsePropString "∀ n : Nat, n = 0"
  let onlyOld ← forallTelescope q fun xs body => findSatisfyingWitnessPass2Cert xs body
  assertCond "second pass skips a required value already in the frozen pool" onlyOld.isNone
  let funEq ← parsePropString "∀ f : Nat → Nat, f = Nat.factorial"
  let ref ← IO.mkRef ({} : Pass2Diag)
  let factorialHit ← withPass2Diagnostics ref <| forallTelescope funEq fun xs body =>
    findSatisfyingWitnessPass2Cert xs body
  let d ← ref.get
  let selected := match factorialHit with
    | some w => w.assignments
    | none => (d.unresolvedAssignments[0]?.map (fun (u : UnresolvedAssignment) => u.assignments)).getD #[]
  assertCond "function equality submits exactly its required value and accounts for its outcome"
    (d.leafSent == 1 && d.leafProved + d.leafUnresolved == 1 &&
     selected.any (fun a => a.value == "Nat.factorial") && d.unresolvedAssignments.size == d.leafUnresolved)
  assertCond "English implication provenance enum"
    (toJson TruthSource.derivedFromImplication == Json.str "derived_from_implication")

private def testEvidenceAggregation : TermElabM Unit := do
  let checkPair (name a b : String) (expected : Verdict) (ls rs : SideTruthStatus)
      (check : LogicalRelationLayer → StructuralDiffLayer → Bool) : TermElabM Unit := do
    let result ← compareStmtStrings a b
    let ok := match result.statementTruth, result.logicalRelation, result.structuralDiff with
      | some s, some l, some d => s.left.status == ls && s.right.status == rs && check l d
      | _, _, _ => false
    assertCond name (ok && result.verdict == expected && result.kernelCert.isSome)
      (result.prettyPrint ++ toString (toJson result.statementTruth))
  checkPair "v2 renamed binders" "∀ n : Nat, n = n" "∀ m : Nat, m = m"
    .equivalent .provedTrue .provedTrue
    (fun l d => l.equivCert.isSome && l.aImpliesBByTruth && l.bImpliesAByTruth && d.aligned)
  checkPair "v2 double false with a direct equivalence" "∀ n : Nat, n = 0" "∀ m : Nat, m = 0"
    .bothFalsified .refutedFalse .refutedFalse
    (fun l d => l.equivProvedDirectly && l.equivCert.isSome && !d.allAlignmentsRefuted)
  checkPair "v2 two counterexamples on different types" "∀ n : Nat, n = 0" "∀ b : Bool, b = true"
    .bothFalsified .refutedFalse .refutedFalse
    (fun l d => l.aImpliesBByTruth && l.bImpliesAByTruth && !d.allAlignmentsRefuted)
  checkPair "v2 opposite truth" "True" "False" .leftTrueRightFalse .provedTrue .refutedFalse
    (fun l d => l.status == "INEQUIVALENT" && l.aImpliesB == "DISPROVED" && d.residual.isSome)
  elabUserDecl "opaque V2Unresolved : Prop"
  checkPair "v2 single vacuity" "False → True" "V2Unresolved" .vacuousLeft .vacuousTrue .unresolved
    (fun l d => l.status == "VACUOUS_LEFT" && l.bImpliesAByTruth && !d.allAlignmentsRefuted)
  elabUserDecl "opaque V2Other : Prop"
  checkPair "v2 one certified direction" "V2Unresolved ∧ V2Other" "V2Unresolved"
    .impliesLeftOnly .unresolved .unresolved
    (fun l d => l.aImpliesBProvedDirectly && l.bImpliesA == "UNPROVED" && d.residual.isSome)
  let different ← compareStmtStrings "∀ n : Nat, n > 0 → n + 1 > 0" "∀ n : Nat, n + 1 > 0"
  let okDiff := match different.statementTruth, different.logicalRelation, different.structuralDiff with
    | some s, some l, some d =>
      s.left.status == .provedTrue && s.right.status == .provedTrue &&
      l.aImpliesBByTruth && l.bImpliesAByTruth && d.aligned &&
      d.componentDiff.any (fun c => c.domainRelation != "equivalent") &&
      different.verdict == (if l.equivProvedDirectly then .equivalent else .bothTrue)
    | _, _, _ => false
  assertCond "v2 both true with different domains" okDiff different.prettyPrint

  -- Supply just the certified premises. The target-side sanity report stays open.
  let emptySide : SanityReport := {
    numBinders := 0, numHypotheses := 0, isVacuous := false
    isAntiValidOnDomain := false, hasRedundantHyp := false, truthStatus := .contingentOrOpen }
  for t in #[true, false] do
    let atom : Expr := if t then Lean.mkConst ``True else Lean.mkConst ``False
    let idp ← withLocalDeclD `x atom fun x => mkLambdaFVars #[x] x
    let some imp ← mkKernelCert "direct" (← mkArrow atom atom) idp | throwError "identity proof failed"
    let sideGoal := if t then atom else mkApp (mkConst ``Not) atom
    let sideProof : Expr := if t then Lean.mkConst ``True.intro else idp
    let some cert ← mkKernelCert "standalone" sideGoal sideProof | throwError "side proof failed"
    let status := if t then StmtTruthStatus.provedTrue "given" else StmtTruthStatus.refutedFalse "given"
    let known := { emptySide with truthCert := some cert, truthStatus := status }
    for reverse in #[false, true] do
      let knownLeft := t != reverse
      let direction := if reverse then Verdict.impliesRightOnly else .impliesLeftOnly
      let r ← summarizeWholeFacts atom atom (if knownLeft then known else emptySide)
        (if knownLeft then emptySide else known) #[⟨direction, imp, none, none⟩]
      let inferred := if knownLeft then r.truth.right else r.truth.left
      assertCond "v2 checked propagation in either direction"
        (inferred.source == some .derivedFromImplication && inferred.witness.isNone && inferred.assignments.isEmpty &&
         inferred.certificate.isSome && r.certificate.isSome && r.universeMismatchInferences == 0 && r.verdict == (if t then .bothTrue else .bothFalsified))

  -- The two implications below specialize their premises independently.
  let u := Level.param `uV2
  let v := Level.param `vV2
  let family (level : Level) := Expr.forallE `α (mkSort (.succ level)) (Lean.mkConst ``True) .default
  let ax := family u
  let bx := family v
  let atZero := family .zero
  let mkDirection (target : Expr) (tag : Verdict) : MetaM WholeFinding := do
    let g ← mkArrow atZero target
    let p ← withLocalDeclD `h atZero fun h =>
      withLocalDeclD `α target.bindingDomain! fun x => mkLambdaFVars #[h, x] (Lean.mkConst ``True.intro)
    let some c ← verifyVerdictCert ax bx tag "scoped_imp" g p | throwError "direction not certified"
    return ⟨tag, c, none, none⟩
  let f ← mkDirection bx .impliesLeftOnly
  let b ← mkDirection ax .impliesRightOnly
  let sf ← summarizeWholeFacts ax bx emptySide emptySide #[f, b]
  let sr ← summarizeWholeFacts ax bx emptySide emptySide #[b, f]
  assertCond "v2 scoped directions survive reordering without a full-scope Iff"
    (sf.universeMismatchInferences == 1 && sr.universeMismatchInferences == 1 &&
     sf.verdict == .bothDirections && sf.iffCert.isNone && sf.certificate.isSome &&
     sf.forward.isSome && sf.backward.isSome && sf.verdict == sr.verdict &&
     toJson sf.certificate == toJson sr.certificate && toJson sf.truth == toJson sr.truth)

unsafe def main : IO UInt32 := do
  IO.println "=== Running lean-stat-diff v2.1 Two-Layer Sync-Kernel & Axiom-Whitelist Test Suite ==="
  testWholeVerdictTable
  runTestElab do
    testSecondPass
    testStructuralObservations
    testEvidenceAggregation
    -- 1. First-order existential-universal refutation + kernelCert
    let r1 ← compareStmtStrings "∀ x : Nat, ∃ y : Nat, y > x" "∃ y : Nat, ∀ x : Nat, y > x"
    assertCond "1. Quantifier order (∃y ∀x falsified + kernelCert)"
      ((r1.verdict == .rightFalsified || r1.verdict == .leftTrueRightFalse) && r1.kernelCert.isSome)
      s!"got {r1.verdict} ({r1.method}), cert={r1.kernelCert.isSome}"

    -- 2. General binary relation quantifier swap -> Layer 1 BOTH_FALSIFIED (G := False), Layer 2 separatedComponents
    let r2 ← compareStmtStrings
      "∀ (R : Bool → Bool → Prop) (G : Prop), (∀ x : Bool, ∃ y : Bool, R x y) → G"
      "∀ (R : Bool → Bool → Prop) (G : Prop), (∀ y : Bool, ∃ x : Bool, R x y) → G"
    assertCond "2. General binary relation swap (BOTH_FALSIFIED + Layer 2 separatedComponents)"
      (r2.verdict == .bothFalsified && r2.kernelCert.isSome &&
       r2.contractRel == .separatedComponents && r2.contractCert.isSome && !r2.witnesses.isEmpty)
      s!"got {r2.verdict}, crel={r2.contractRel}, ccert={r2.contractCert.isSome}, witnesses={r2.witnesses}"

    -- 3. Typeclass hierarchy falsification in S3 + kernelCert
    let r3 ← compareStmtStrings
      "∀ {G : Type*} [CommGroup G] (a b : G), (a * b) ^ 2 = a ^ 2 * b ^ 2"
      "∀ {G : Type*} [Group G] (a b : G), (a * b) ^ 2 = a ^ 2 * b ^ 2"
    assertCond "3. [CommGroup G] vs [Group G] falsified in S3 + kernelCert"
      ((r3.verdict == .rightFalsified || r3.verdict == .leftTrueRightFalse) &&
       !r3.witnesses.isEmpty && r3.kernelCert.isSome)
      s!"got {r3.verdict}, witnesses={r3.witnesses}, cert={r3.kernelCert.isSome}"

    -- 4. Integral domain vs Field one-way implication (no unproven strictness claim on closed Props)
    let r4 ← compareStmtStrings
      "∀ {R : Type*} [CommRing R] [IsDomain R] (a b : R), a * b = 0 → a = 0 ∨ b = 0"
      "∀ {R : Type*} [Field R] (a b : R), a * b = 0 → a = 0 ∨ b = 0"
    assertCond "4. [CommRing R] [IsDomain R] → [Field R] literal one-way imp + kernelCert"
      (r4.verdict == .bothTrue && r4.kernelCert.isSome &&
       r4.logicalRelation.any (fun l => l.aImpliesBCert.isSome && l.bImpliesAByTruth))
      s!"got {r4.verdict} ({r4.explanation}), cert={r4.kernelCert.isSome}"

    -- 5. Dynamic getEqnsFor? on Complex.normSq vs re^2 + im^2 equivalence
    let r5 ← compareStmtStrings
      "∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = 1 → z ≠ 0"
      "∀ w : ℂ, Complex.normSq w = 1 → ¬(w = 0)"
    assertCond "5. Complex.normSq dynamic eqns equivalence + kernelCert"
      (r5.verdict == .equivalent && r5.kernelCert.isSome)
      s!"got {r5.verdict} ({r5.explanation}), cert={r5.kernelCert.isSome}"

    -- 6. Anti-collapse relevance guard: true polynomial vs false polynomial mutation -> LEFT_TRUE_RIGHT_FALSE
    let r6 ← compareStmtStrings
      "∀ x : ℤ, (x + 1) ^ 2 = x ^ 2 + 2 * x + 1"
      "∀ x : ℤ, (x + 1) ^ 2 = x ^ 2 + 1"
    assertCond "6. Anti-collapse relevance guard (LEFT_TRUE_RIGHT_FALSE + kernelCert)"
      (r6.verdict == .leftTrueRightFalse && r6.kernelCert.isSome)
      s!"got {r6.verdict} ({r6.method}: {r6.explanation}), cert={r6.kernelCert.isSome}"

    -- 7. StrictMono -> Injective vs Monotone -> Injective
    let r7 ← compareStmtStrings
      "∀ (f : ℝ → ℝ), StrictMono f → Function.Injective f"
      "∀ (f : ℝ → ℝ), Monotone f → Function.Injective f"
    assertCond "7. StrictMono vs Monotone injectivity falsification + kernelCert"
      ((r7.verdict == .rightFalsified || r7.verdict == .leftTrueRightFalse) &&
       !r7.witnesses.isEmpty && r7.kernelCert.isSome)
      s!"got {r7.verdict} ({r7.method}: {r7.explanation}), cert={r7.kernelCert.isSome}"

    -- 8. EUF common-subject abstraction: Layer 1 IMPLIES_LEFT_ONLY, Layer 2 leftTighterSubjectBound
    --    (abstract subject witness lives in `abstractSubjectWitness`, NOT original `witnesses` or `allAlignmentsRefuted`)
    let r8 ← compareStmtStrings
      "∀ x : ℝ, x > 0 → Real.exp x ≥ 1 + x + x ^ 2 / 2"
      "∀ x : ℝ, x > 0 → Real.exp x ≥ 1 + x"
    let r8AbsOk := match r8.componentDiff.bind (·.abstractSubjectWitness) with
      | some aw => aw.target == "ABSTRACT_SUBJECT_BOUND" && aw.abstractedTerm.isSome
      | none => false
    assertCond "8. EUF common-subject abstraction (Layer 1 imp + Layer 2 tighter bound)"
      (r8.verdict == .impliesLeftOnly && r8.contractRel == .leftTighterSubjectBound &&
       r8.contractCert.isSome && r8.witnesses.isEmpty && !r8.allAlignmentsRefuted &&
       r8AbsOk && r8.kernelCert.isSome)
      s!"got {r8.verdict}, crel={r8.contractRel}, witnesses={r8.witnesses}, allRef={r8.allAlignmentsRefuted}, absOk={r8AbsOk}, cert={r8.kernelCert.isSome}"

    -- 9. Vacuous even prime > 2 via kernel getEqnsFor? on Even + forward saturation
    let r9 ← compareStmtStrings
      "∀ p : ℕ, Nat.Prime p ∧ Even p → p = 2"
      "∀ p : ℕ, Nat.Prime p ∧ p > 2 ∧ Even p → p = 4"
    assertCond "9. Vacuous Nat.Prime p ∧ p > 2 ∧ Even p + kernelCert"
      (r9.verdict == .vacuousRight && r9.kernelCert.isSome)
      s!"got {r9.verdict} ({r9.explanation}), cert={r9.kernelCert.isSome}"

    -- 10. Cedar `verifyDisjoint`: opposite parity claims on shared valid domain
    let r10 ← compareStmtStrings
      "∀ a b : Nat, a % 2 = 0 ∧ b % 2 = 1 → (a + b) % 2 = 1"
      "∀ a b : Nat, a % 2 = 0 ∧ b % 2 = 1 → (a + b) % 2 = 0"
    let isDisj := match r10.componentDiff with | some cd => cd.disjointOnSharedDomain | none => false
    assertCond "10. verifyDisjoint on opposite parity conclusions (Layer 1 + Layer 2)"
      (r10.verdict == .leftTrueRightFalse && r10.contractRel == .disjointConclusions &&
       isDisj && r10.kernelCert.isSome && r10.contractCert.isSome)
      s!"got {r10.verdict}, crel={r10.contractRel}, disjoint={isDisj}, cert={r10.kernelCert.isSome}"

    -- 11. Declarative domain-guard hazard on unguarded Real division
    let eDiv ← parsePropString "∀ x y : ℝ, x / y = 0 → x = 0"
    let sanDiv ← analyzeSanity eDiv
    assertCond "11. Declarative domain hazard on unguarded ℝ division"
      (!sanDiv.junkHazards.isEmpty)
      s!"hazards={sanDiv.junkHazards}"

    -- 12. Declarative domain-guard hazard on unguarded Nat subtraction
    let eSub ← parsePropString "∀ a b : Nat, a - b = 0 → a = b"
    let sanSub ← analyzeSanity eSub
    assertCond "12. Declarative domain hazard on unguarded Nat subtraction"
      (!sanSub.junkHazards.isEmpty)
      s!"hazards={sanSub.junkHazards}"

    -- 13. Proof-producing CIC Subtype telescope uncurrying (`{r // P r}` ↔ `(r : α) (hr : P r)`)
    let r13 ← compareStmtStrings
      "∀ (x : {r : ℝ // 0 < r}), 0 < x.1 ^ 2"
      "∀ (r : ℝ), 0 < r → 0 < r ^ 2"
    assertCond "13. Proof-producing CIC Subtype uncurrying + kernelCert"
      (r13.verdict == .equivalent && r13.kernelCert.isSome)
      s!"got {r13.verdict} ({r13.method}: {r13.explanation}), cert={r13.kernelCert.isSome}"

    -- 14. [Fact P] unwrapping + GE/LE canonicalization + kernelCert
    let r14 ← compareStmtStrings
      "∀ (p : ℕ) [Fact (Nat.Prime p)], 2 ≤ p"
      "∀ (p : ℕ), Nat.Prime p → p ≥ 2"
    assertCond "14. [Fact P] unwrapping + >=/<= canonicalization + kernelCert"
      (r14.verdict == .equivalent && r14.kernelCert.isSome)
      s!"got {r14.verdict} ({r14.method}: {r14.explanation}), cert={r14.kernelCert.isSome}"

    -- 15. Prop-valued typeclass promotion (`[IsDomain R]` vs explicit `(h : IsDomain R)`)
    let r15 ← compareStmtStrings
      "∀ {R : Type*} [CommRing R] [IsDomain R] (a b : R), a * b = 0 → a = 0 ∨ b = 0"
      "∀ {R : Type*} [CommRing R] (h : IsDomain R) (a b : R), a * b = 0 → a = 0 ∨ b = 0"
    assertCond "15. Prop-typeclass promotion equivalence + kernelCert"
      (r15.verdict == .equivalent && r15.kernelCert.isSome)
      s!"got {r15.verdict} ({r15.method}: {r15.explanation}), cert={r15.kernelCert.isSome}"

    -- 16. Dynamic kernel `getEqnsFor?` unfolding on unseen runtime-elaborated user `def`
    elabUserDecl "def MyCustomRel (a b : ℤ) : Prop := a + b = 0"
    let r16 ← compareStmtStrings
      "∀ x y : ℤ, MyCustomRel x y → 2 * x + 2 * y = 0"
      "∀ x y : ℤ, y = -x → 2 * x + 2 * y = 0"
    assertCond "16. Dynamic `getEqnsFor?` unfolding on custom `def` + kernelCert"
      (r16.verdict == .equivalent && r16.kernelCert.isSome)
      s!"got {r16.verdict} ({r16.method}: {r16.explanation}), cert={r16.kernelCert.isSome}"

    -- 17. AST linear-constraint witness synthesis (`x + y = 1000`) -> Layer 1 imp + Layer 2 leftBroaderDomain
    let r17 ← compareStmtStrings
      "∀ x y : Int, x + y = 1000 → 2 * x + 2 * y = 2000"
      "∀ x y : Int, x = 500 ∧ y = 500 → 2 * x + 2 * y = 2000"
    assertCond "17. AST linear-constraint witness synthesis + Layer 2 leftBroaderDomain"
      (r17.verdict == .bothTrue &&
       r17.statementTruth.any (fun s => s.left.status == .provedTrue && s.right.status == .provedTrue) &&
       r17.logicalRelation.any (fun l => l.aImpliesBCert.isSome && l.bImpliesAByTruth) &&
       r17.contractRel == .leftBroaderDomain &&
       r17.contractCert.isSome && !r17.witnesses.isEmpty && r17.kernelCert.isSome)
      s!"got {r17.verdict}, crel={r17.contractRel}, witnesses={r17.witnesses}, cert={r17.kernelCert.isSome}"

    -- 18. Generic `InductiveVal` counterexample + strict `UNKNOWN` has `kernelCert.isNone`
    elabUserDecl "inductive CustomColor where | red | yellow | green deriving DecidableEq"
    let r18 ← compareStmtStrings
      "∀ c : CustomColor, c ≠ CustomColor.red → c = CustomColor.green"
      "∀ c : CustomColor, c ≠ CustomColor.red → c = CustomColor.green ∨ c = CustomColor.yellow"
    let rUnknown ← compareStmtStrings
      "∀ (f : ℝ → ℝ), Continuous f → Differentiable ℝ f"
      "∀ (f : ℝ → ℝ), StrictMono f → Continuous f"
    assertCond "18. Generic InductiveVal cert + UNKNOWN has no fake cert"
      ((r18.verdict == .rightTrueLeftFalse || r18.verdict == .leftFalsified) &&
       !r18.witnesses.isEmpty && r18.kernelCert.isSome &&
       (rUnknown.verdict == .unknown && rUnknown.kernelCert.isNone && rUnknown.contractCert.isNone))
      s!"got r18={r18.verdict} (cert18={r18.kernelCert.isSome}), rUnknown={rUnknown.verdict} (certU={rUnknown.kernelCert.isSome})"

    -- 19. Transitive `sorryAx` & vacuous `Exists.casesOn` anti-self-citation guard
    elabUserDecl "theorem BogusSorryThm1 {f : ℝ → ℝ} (hf : Continuous f) : ∃ x : ℝ, f x = 42 := sorry"
    elabUserDecl "theorem BogusSorryThm2 {f : ℝ → ℝ} (hf : Continuous f) : ∃ x : ℝ, f x = 99 := sorry"
    let envSorry ← getEnv
    let tySorry1 := (envSorry.find? `BogusSorryThm1).get!.type.instantiateLevelParams
      ((envSorry.find? `BogusSorryThm1).get!.levelParams)
      ((envSorry.find? `BogusSorryThm1).get!.levelParams.map fun _ => Level.zero)
    let tySorry2 := (envSorry.find? `BogusSorryThm2).get!.type.instantiateLevelParams
      ((envSorry.find? `BogusSorryThm2).get!.levelParams)
      ((envSorry.find? `BogusSorryThm2).get!.levelParams.map fun _ => Level.zero)
    let r19 ← compareExprs tySorry1 tySorry2 none none
    assertCond "19. Transitive sorryAx & vacuous Exists.casesOn blocked (`UNKNOWN`, no fake cert)"
      (r19.verdict == .unknown && r19.kernelCert.isNone)
      s!"got {r19.verdict} ({r19.method}), cert={r19.kernelCert.isSome}"

    -- 20. `Elab.async = true` synchronous kernel guard: `True.intro` proving `False` MUST be rejected
    let asyncBad ← withOptions (Elab.async.set · true) do
      verifyInKernel (mkConst ``False) (mkConst ``True.intro)
    assertCond "20. Synchronous addDeclCore rejects bogus proof even when Elab.async = true"
      (!asyncBad)
      s!"asyncBad returned {asyncBad}"

    -- 21. Two-hop transitive `sorryAx` blocked by `Lean.collectAxioms` 3-axiom whitelist
    elabUserDecl "theorem Hop1Sorry : 1 = 2 := sorry"
    elabUserDecl "theorem Hop2Wrapper : 1 = 2 := Hop1Sorry"
    let envHop ← getEnv
    let hopGoal := (envHop.find? `Hop2Wrapper).get!.type
    let hopOk ← verifyInKernel hopGoal (mkConst `Hop2Wrapper)
    assertCond "21. Two-hop transitive sorryAx rejected by 3-axiom whitelist"
      (!hopOk)
      s!"hopOk returned {hopOk}"

    -- 22. `[Fintype G]` vs `[Finite G]` MUST NOT falsely claim strict domain separation
    let r22 ← compareStmtStrings
      "∀ {G : Type*} [Group G] [Fintype G], ∃ (m : ℕ), m > 0 ∧ ∀ (a : G), a ^ m = 1"
      "∀ {G : Type*} [Group G] [Finite G], ∃ (m : ℕ), m > 0 ∧ ∀ (a : G), a ^ m = 1"
    assertCond "22. [Fintype G] vs [Finite G] emits no false strict separation"
      (r22.contractRel == .none && r22.contractCert.isNone &&
       (r22.verdict == .equivalent || r22.verdict == .impliesRightOnly) && r22.kernelCert.isSome)
      s!"got {r22.verdict}, crel={r22.contractRel}, ccert={r22.contractCert.isSome}, cert={r22.kernelCert.isSome}"

    -- 23. `valid_1964` identity order: permuted `(n, p) ↔ (p, n)` MUST NOT cause false SEPARATED_COMPONENTS
    let r23 ← compareStmtStrings
      "∀ (p : ℕ), Prime p → ∀ (n : ℕ), n > 0 → Irreducible (Polynomial.X ^ n - (p : Polynomial ℚ))"
      "∀ {p n : ℕ}, Nat.Prime p → 0 < n → Irreducible (Polynomial.X ^ n - Polynomial.C (p : ℚ))"
    assertCond "23. Permuted alignment never causes false Layer-2 separation (valid_1964 identity order)"
      (r23.contractRel == .none && r23.contractCert.isNone && r23.witnesses.isEmpty &&
       r23.alignment.isSome && r23.verdict == .impliesRightOnly && r23.kernelCert.isSome)
      s!"got {r23.verdict}, crel={r23.contractRel}, align={r23.alignment}, wits={r23.witnesses}"

    -- 24. `valid_1964` reversed binder declaration `{n p : ℕ}`: positional mismatch ALSO must not falsely separate
    let r24 ← compareStmtStrings
      "∀ (p : ℕ), Prime p → ∀ (n : ℕ), n > 0 → Irreducible (Polynomial.X ^ n - (p : Polynomial ℚ))"
      "∀ {n p : ℕ}, Nat.Prime p → 0 < n → Irreducible (Polynomial.X ^ n - Polynomial.C (p : ℚ))"
    assertCond "24. Reversed binders require all-alignment refutation for separation (valid_1964 swapped)"
      (r24.contractRel == .none && r24.contractCert.isNone && r24.witnesses.isEmpty &&
       r24.alignment.isSome && r24.verdict == .impliesRightOnly && r24.kernelCert.isSome)
      s!"got {r24.verdict}, crel={r24.contractRel}, align={r24.alignment}, wits={r24.witnesses}"

    -- 25. Anti-valid existential integer theorem (`valid_1390` pattern) upgraded to certified Layer-1 falsification
    let r25 ← compareStmtStrings
      "∀ n : ℕ, n = n"
      "∀ n : ℕ, ∃ i j : ℤ, i ^ 2 + j ^ 2 = (n : ℤ) ∧ i ^ 2 + (j + 1) ^ 2 = (n : ℤ) + 1 ∧ (i + 1) ^ 2 + j ^ 2 = (n : ℤ) + 2"
    assertCond "25. Anti-valid domain theorem upgrades to Layer-1 falsification with witness"
      ((r25.verdict == .rightFalsified || r25.verdict == .leftTrueRightFalse) && r25.kernelCert.isSome)
      s!"got {r25.verdict}, cert={r25.kernelCert.isSome}, wits={r25.witnesses}"

    -- 26. Contradictory opaque domains on identical conclusions MUST NOT falsely emit witness-free DISJOINT_CONCLUSIONS
    elabUserDecl "opaque OpaquePred : ℝ → Prop"
    let r26 ← compareStmtStrings
      "∀ x : ℝ, OpaquePred x → x = x"
      "∀ x : ℝ, ¬OpaquePred x → x = x"
    assertCond "26. Contradictory opaque domains emit no witness-free SEPARATED_COMPONENTS"
      (r26.contractRel == .none && r26.contractCert.isNone)
      s!"got {r26.verdict}, crel={r26.contractRel}, ccert={r26.contractCert.isSome}"

    -- 27. EXACT + CONTRACT residual with dual certificates (`⊢ R ↔ Target` and `⊢ R → (S₁ ↔ S₂)`)
    elabUserDecl "opaque GuardP : ℕ → Prop"
    elabUserDecl "opaque OpaqueP : ℕ → Prop"
    elabUserDecl "opaque OpaqueQ : ℕ → Prop"
    let r27 ← compareStmtStrings
      "∀ n : ℕ, n > 0 → (GuardP n ∧ OpaqueP n)"
      "∀ m : ℕ, 0 < m → (OpaqueQ m ∧ GuardP m)"
    let ok27 :=
      r27.verdict == .unknown &&
      match r27.residual with
      | some res =>
        res.status == .reduced &&
        res.exactness == some .exact &&
        (res.targetKind == some .contract || res.targetKind == some .logical) &&
        res.sufficiencyCert.isSome &&
        res.exactTargetCert.isSome
      | none => false
    assertCond "27. EXACT residual certifies both `R ↔ Target` and `R → (S₁ ↔ S₂)`"
      ok27
      s!"got verdict={r27.verdict}, residual={repr r27.residual}"

    -- 28. Downstream matched-budget amplification on `valid_1964` and `valid_1327`
    let s1_1964 ← parsePropString "∀ (p : ℕ), Prime p → ∀ (n : ℕ), n > 0 → Irreducible (Polynomial.X ^ n - (p : Polynomial ℚ))"
    let s2_1964 ← parsePropString "∀ {p n : ℕ}, Nat.Prime p → 0 < n → Irreducible (Polynomial.X ^ n - Polynomial.C (p : ℚ))"
    let (r28a, pair28a?) ← compareExprsWithResidualProof s1_1964 s2_1964 none none
    let rawGoal1964 := mkApp2 (Lean.mkConst ``Iff) s1_1964 s2_1964
    let ctrl1964? ← runDownstreamBaselineProver rawGoal1964
    let mut treat1964Ok := false
    if let some (rExprA, suffPrfA) := pair28a? then
      if let some (_, prfRA) ← runDownstreamBaselineProver rExprA then
        treat1964Ok ← verifyInKernel rawGoal1964 (mkApp suffPrfA prfRA)
    assertCond "28a. valid_1964 preserves L1/L2, emits non-trivial REDUCED R, and lifts downstream proof of R to `s1Raw ↔ s2Raw`"
      (r28a.verdict == .impliesRightOnly && r28a.contractRel == .none &&
       (r28a.residual.map (·.status) == some .reduced) &&
       (r28a.residual.bind (·.residualStmt) != some "True") &&
       (r28a.residual.bind (·.sufficiencyCert)).isSome &&
       ctrl1964?.isNone && treat1964Ok)
      s!"verdict={r28a.verdict}, crel={r28a.contractRel}, ctrl={ctrl1964?.map (·.1)}, treatOk={treat1964Ok}, res={repr r28a.residual}"

    let s1_1327 ← parsePropString "Irreducible (12 + 6 * Polynomial.X + Polynomial.X ^ 3 : Polynomial ℚ)"
    let s2_1327 ← parsePropString "Irreducible (Polynomial.X ^ 3 + 6 * Polynomial.X + 12 : Polynomial ℚ)"
    let (r28b, pair28b?) ← compareExprsWithResidualProof s1_1327 s2_1327 none none
    let rawGoal1327 := mkApp2 (Lean.mkConst ``Iff) s1_1327 s2_1327
    let mut treat1327Ok := false
    if let some (rExprB, suffPrfB) := pair28b? then
      if let some (_, prfRB) ← runDownstreamBaselineProver rExprB then
        treat1327Ok ← verifyInKernel rawGoal1327 (mkApp suffPrfB prfRB)
    assertCond "28b. valid_1327 peels `Irreducible` via non-trivial LOSSY congruence and Treatment closes `s1Raw ↔ s2Raw`"
      (r28b.verdict == .unknown && r28b.contractRel == .none &&
       (r28b.residual.map (·.status) == some .reduced) &&
       (r28b.residual.bind (·.exactness) == some .lossy) &&
       (r28b.residual.bind (·.residualStmt) != some "True") &&
       (r28b.residual.bind (·.sufficiencyCert)).isSome &&
       treat1327Ok)
      s!"verdict={r28b.verdict}, treatOk={treat1327Ok}, res={repr r28b.residual}"

    -- 29. Anti-false-reduction guard blocks refutable lossy congruence (`∀ x : ℝ, x ^ 2 = |x|`)
    let r29 ← compareStmtStrings
      "∀ x : ℝ, x ^ 2 ≥ 0"
      "∀ x : ℝ, |x| ≥ 0"
    let r29Stmt := r29.residual.bind (·.residualStmt) |>.getD ""
    let ok29 := r29.residual.bind (·.exactness) != some .lossy && !(r29Stmt.contains '=')
    assertCond "29. Anti-false-reduction guard blocks refutable `x ^ 2 = |x|` lossy congruence"
      ok29
      s!"got status={repr (r29.residual.map (·.status))}, exact={repr (r29.residual.bind (·.exactness))}, stmt={r29Stmt}"

    -- 30. Closed verdicts produce `TRIVIAL_TRUE` on EQUIVALENT and `NOT_APPLICABLE` on falsified/vacuous
    let r30Eq ← compareStmtStrings "∀ n : ℕ, n + 0 = n" "∀ m : ℕ, 0 + m = m"
    let r30Vac ← compareStmtStrings "∀ x : ℝ, x < 0 → x > 0 → x = 0" "∀ x : ℝ, x = 0"
    assertCond "30. Closed verdicts emit TRIVIAL_TRUE (equiv) and NOT_APPLICABLE (falsified/vacuous)"
      ((r30Eq.residual.map (·.status) == some .trivialTrue) &&
       (r25.residual.map (·.status) == some .notApplicable) &&
       (r30Vac.residual.map (·.status) == some .notApplicable))
      s!"eq={repr r30Eq.residual}, fals={repr r25.residual}, vac={repr r30Vac.residual}"

    -- 31. Pure traversal (no ELIMINATION rule) MUST stay `UNREDUCED`
    let r31a ← compareStmtStrings
      "∀ n : ℕ, (OpaqueP n → OpaqueQ n)"
      "∀ m : ℕ, (OpaqueQ m → OpaqueP m)"
    assertCond "31. Pure traversal rewrites without ELIMINATION rules stay UNREDUCED"
      (r31a.verdict == .unknown && (r31a.residual.map (·.status) == some .unreduced))
      s!"verdict={r31a.verdict}, res={repr r31a.residual}"

    -- 32. Vacuous `True ↔ True` premise padding cancellation (`R_UNIT_NORM` only) MUST stay `UNREDUCED`
    let r32a ← compareStmtStrings "∀ n : ℕ, OpaqueP n" "∀ m : ℕ, OpaqueQ m"
    let r32b ← compareStmtStrings "∀ p n : ℕ, OpaqueP n" "∀ q m : ℕ, OpaqueQ m"
    assertCond "32. Canceling empty-premise True ↔ True padding alone does not trigger REDUCED"
      ((r32a.residual.map (·.status) == some .unreduced) &&
       (r32b.residual.map (·.status) == some .unreduced))
      s!"r32a={repr r32a.residual}, r32b={repr r32b.residual}"

    -- 33. Decomp-bridged universal refutation handles `True → ...` and blocks `valid_0440` / `valid_1703` pseudo-reductions
    let sTrueImp1 ← parsePropString "∀ {G : Type} [Group G] (x g : G), True → x * g = g * x"
    let sTrueImp2 ← parsePropString "∀ {G : Type} [Group G] (x : G), True → x ≠ 1"
    let ref1? ← tryRefuteStatementCert sTrueImp1
    let ref2? ← tryRefuteStatementCert sTrueImp2
    let ref1Ok ← match ref1? with | some (_, p) => verifyInKernel (mkApp (Lean.mkConst ``Not) sTrueImp1) p | none => pure false
    let ref2Ok ← match ref2? with | some (_, p) => verifyInKernel (mkApp (Lean.mkConst ``Not) sTrueImp2) p | none => pure false
    let r33a ← compareStmtStrings
      "∀ {G : Type} [Group G] (x g : G), orderOf x = orderOf (g⁻¹ * x * g)"
      "∀ {G : Type} [Group G] {x g : G}, x * g = g * x → orderOf x = orderOf (g⁻¹ * x * g)"
    let r33b ← compareStmtStrings
      "∀ {G : Type} [Group G] (x g : G), orderOf x = orderOf (g⁻¹ * x * g)"
      "∀ {G : Type} [Group G] {x g : G}, x ≠ 1 → orderOf (g⁻¹ * x * g) = orderOf x"
    assertCond "33. Decomp-bridged refutation proves ¬(True → ...) and blocks valid_0440 / valid_1703 refutable LOSSY residuals"
      (ref1Ok && ref2Ok &&
       (r33a.residual.bind (·.exactness) != some .lossy) &&
       (r33b.residual.bind (·.exactness) != some .lossy))
      s!"ref1Ok={ref1Ok}, ref2Ok={ref2Ok}, r33a={repr r33a.residual}, r33b={repr r33b.residual}"

    -- 34. Refuting an `EXACT` residual with opaque guard certifies `⊢ ¬Target_con` while marking `REFUTED_OFF_DOMAIN`
    let r34 ← compareStmtStrings
      "∀ n : ℕ, GuardP n → (n ≥ 0 ∧ Even n)"
      "∀ m : ℕ, GuardP m → (m ≥ 0 ∧ m % 4 = 0)"
    let ok34 :=
      (r34.verdict == .unknown || r34.verdict == .impliesRightOnly) &&
      match r34.residual with
      | some res =>
        res.status == .reduced &&
        res.exactness == some .exact &&
        res.targetKind == some .contract &&
        res.exactTargetCert.isSome &&
        !res.refuted &&
        res.refuteStatus == some "REFUTED_OFF_DOMAIN" &&
        res.exactRefuteCert.isSome &&
        res.beqLhsStmt.isSome &&
        res.beqRhsStmt.isSome
      | none => false
    assertCond "34. Opaque-guard EXACT residual certifies `⊢ ¬Target_con` as REFUTED_OFF_DOMAIN (`refuted=false`) and exports BEq+ pair"
      ok34
      s!"verdict={r34.verdict}, res={repr r34.residual}"

    -- 35. Whole-premise unordered matching & dependent-proof guard (no positional premise pairing)
    elabUserDecl "opaque OpaqueC : ℕ → Prop"
    elabUserDecl "opaque DepPred : (n : ℕ) → n > 0 → Prop"
    let r35a ← compareStmtStrings
      "∀ n : ℕ, GuardP n → OpaqueP n → OpaqueC n"
      "∀ m : ℕ, OpaqueQ m → GuardP m → (m > 0) → OpaqueC m"
    let hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1
    let r35aStmt := (r35a.residual.bind (·.residualStmt)).getD ""
    let ok35a :=
      r35a.verdict == .unknown &&
      (r35a.residual.map (·.status) == some .reduced) &&
      (r35a.residual.bind (·.exactness) == some .exact) &&
      hasSub r35aStmt "GuardP n →" &&
      (hasSub r35aStmt "OpaqueP n ↔ OpaqueQ n ∧ 0 < n" || hasSub r35aStmt "OpaqueP n ↔ OpaqueQ n ∧ n > 0") &&
      !hasSub r35aStmt "OpaqueP n ↔ OpaqueQ n)" &&
      !hasSub r35aStmt "∧ ∀"
    let r35b ← compareStmtStrings
      "∀ n : ℕ, ∀ (hn : n > 0), DepPred n hn → OpaqueP n"
      "∀ m : ℕ, ∀ (hm : m > 0), OpaqueQ m → DepPred m hm"
    assertCond "35. Whole-premise unordered matching cancels GuardP without positional OpaqueP ↔ OpaqueQ pairing or splitting dependent proofs"
      (ok35a && (r35b.residual.map (·.status) == some .unreduced))
      s!"r35a={r35aStmt} (res={repr r35a.residual}), r35b={repr r35b.residual}"

    -- 36. Primary EXACT residual preserved alongside strictly shorter LOSSY companion (`compactLossy*`)
    elabUserDecl "opaque OpaqueTypeP : Type → Prop"
    elabUserDecl "opaque OpaqueTypeQ : Type → Prop"
    let r36 ← compareStmtStrings
      "∀ {G : Type} [Group G], (∃ g : G, g ≠ 1) → OpaqueTypeP G"
      "∀ {H : Type} [Group H], (∃ h : H, h ≠ 1) → OpaqueTypeQ H"
    let ok36 :=
      r36.verdict == .unknown &&
      match r36.residual with
      | some res =>
        res.status == .reduced &&
        res.exactness == some .exact &&
        res.exactTargetCert.isSome &&
        res.sufficiencyCert.isSome &&
        res.compactLossyStmt.isSome &&
        res.compactLossyCert.isSome &&
        res.compactLossyOps.contains "R_DROP_SHARED_PREMISE_GUARD" &&
        res.compactLossyAstNodes.getD 9999 < res.residualAstNodes.getD 0
      | none => false
    assertCond "36. EXACT residual remains primary with shorter kernel-certified compactLossy companion"
      ok36
      s!"res={repr r36.residual}"

    -- 37. safe_omega prevents C++ `Nat.pow exponent is too big` abort on power towers (`Putnam 2010 A4` valid_0316)
    let bigPowGoal ← parsePropString "10 ^ 10 ^ 10 ^ 1 + 10 ^ 10 ^ 1 + 10 ^ 1 - 1 ≠ 0"
    let bigPowRes ← tryProveWithTacticExpr bigPowGoal (← `(tactic| safe_omega)) (8000 * 1000)
    let r37 ← compareStmtStrings
      "∀ (n : ℕ), n > 0 → ¬ Nat.Prime (10^10^10^n + 10^10^n + 10^n - 1)"
      "∀ {n : ℕ}, 0 < n → ¬ Prime (10 ^ (10 ^ (10 ^ n)) + 10 ^ (10 ^ n) + 10 ^ n - 1)"
    let ok37 :=
      bigPowRes.isNone &&
      (r37.verdict == .equivalent ||
       (r37.residual.map (·.status) == some .reduced &&
        r37.residual.bind (·.exactness) == some .exact))
    assertCond "37. safe_omega blocks >256 ground Nat.pow panic cleanly and Putnam 2010 A4 completes"
      ok37
      s!"bigPowRes={bigPowRes.isSome}, verdict={r37.verdict}, res={repr r37.residual}"

    -- 38. Commit 1 metadata enrichment: actual used axioms, directional separationWitnesses, and single-statement truth/counterexample
    let r38HasCertText := r5.kernelCert.map (·.theoremType != "") |>.getD false
    let r38HasSepWits := match r2.componentDiff with
      | some cd =>
        cd.separationWitnesses.size == 2 &&
        cd.aAssumptionsImplyB == "DISPROVED" &&
        cd.bAssumptionsImplyA == "DISPROVED" &&
        cd.aConclusionImpliesBUnconditional == "PROVED"
      | none => false
    let r38HasSingleTruth := r1.rightSanity.truthCert.isSome && r6.rightSanity.truthCert.isSome && (r6.rightSanity.counterexample.map (!·.isEmpty) |>.getD false)
    assertCond "38. Commit 1 metadata enrichment (theoremType, directional separationWitnesses, single truthCert/counterexample)"
      (r38HasCertText && r38HasSepWits && r38HasSingleTruth)
      s!"certText={r38HasCertText}, sepWits={r38HasSepWits}, singleTruth={r38HasSingleTruth}"

    -- 39. Commit 2 OutputV1 overall relation, trivial-truth certs, 4-tier provenance, and disjoint ComponentDiff relations
    let r39TruePair ← compareStmtStrings
      "∀ n : ℕ, n = n"
      "∀ x : ℤ, x + 0 = x"
    let ok39True :=
      r39TruePair.verdict == .bothTrue &&
      r39TruePair.method == "both-proved-true" &&
      match r39TruePair.overallRelationV1 with
      | some ov =>
        ov.status == "TRIVIALLY_EQUIVALENT_BOTH_TRUE" &&
        ov.aImpliesB == "PROVED_TRIVIALLY" &&
        ov.bImpliesA == "PROVED_TRIVIALLY" &&
        (ov.certificate.map (·.certKind == "trivially_equivalent_both_true") |>.getD false)
      | none => false
    let r39FalsePair ← compareStmtStrings
      "∀ n : ℕ, n > 5"
      "∀ x : ℤ, x > 0"
    let ok39False :=
      r39FalsePair.verdict == .bothFalsified &&
      match r39FalsePair.overallRelationV1 with
      | some ov =>
        ov.status == "TRIVIALLY_EQUIVALENT_BOTH_FALSE" &&
        ov.aImpliesB == "PROVED_TRIVIALLY" &&
        ov.bImpliesA == "PROVED_TRIVIALLY" &&
        ov.certificate.isSome
      | none => false
    let r39OneFalse ← compareStmtStrings
      "∀ n : ℕ, OpaqueP n → OpaqueC n"
      "∀ p : ℕ, Nat.Prime p → Odd p"
    let ok39OneFalse :=
      r39OneFalse.verdict == .rightFalsified &&
      match r39OneFalse.overallRelationV1 with
      | some ov =>
        ov.status == "RIGHT_FALSIFIED" && ov.certificate.isSome &&
        ov.bImpliesA == "PROVED_TRIVIALLY" &&
        ov.aImpliesB == "UNPROVED"
      | none => false
    let r39Def ← compareStmtStrings "∀ n : ℕ, n + 0 = n" "∀ m : ℕ, m + 0 = m"
    let r39Iso ← compareStmtStrings "∀ (a b : ℕ), OpaqueP a → OpaqueC b → True" "∀ (b a : ℕ), OpaqueC b → OpaqueP a → True"
    let ok39Tiers :=
      (r39Def.overallRelationV1.bind (·.equivalenceTier) == some "DEFINITIONAL") &&
      (r39Def.overallRelationV1.bind (·.advisoryWarning) == none) &&
      (r39Iso.overallRelationV1.bind (·.equivalenceTier) == some "STRUCTURAL_ISOMORPHISM") &&
      (r5.overallRelationV1.bind (·.equivalenceTier) == some "ALIGNED_COMPONENT_SEARCH") &&
      (r5.overallRelationV1.bind (·.advisoryWarning) |>.isSome) &&
      (r2.componentDiff.map (·.assumptionsRelationV1 == "INCOMPARABLE") |>.getD false)
    assertCond "39. Commit 2 OutputV1 overallRelationV1, trivial-truth certs, 4-tier provenance, and disjoint ComponentDiff relations"
      (ok39True && ok39False && ok39OneFalse && ok39Tiers)
      s!"true={ok39True}, false={ok39False}, oneFalse={ok39OneFalse}, tiers={ok39Tiers} | iso={repr r39Iso.overallRelationV1} r5={repr r5.overallRelationV1}"

    -- 40. `11-B` premise-component (`rPre`) refutation exemption: remains `refuted = true` / `REFUTED_IN_DOMAIN`
    let r40 ← compareStmtStrings
      "∀ n : ℕ, n > 0 → OpaqueP n"
      "∀ m : ℕ, m > 1 → OpaqueP m"
    let ok40 :=
      match r40.residual with
      | some res =>
        res.status == .reduced &&
        res.exactness == some .exact &&
        res.targetKind == some .contract &&
        res.refuted &&
        res.refuteStatus == some "REFUTED_IN_DOMAIN" &&
        res.exactRefuteCert.isSome
      | none => false
    assertCond "40. 11-B assumption-component (rPre) refutation is exempt and stays REFUTED_IN_DOMAIN"
      ok40
      s!"verdict={r40.verdict}, res={repr r40.residual}"

    -- 41. `11-B` conclusion-component (`rConc`) refutation domain check: off-domain witness demoted vs in-domain witness preserved
    let r41a ← compareStmtStrings
      "∀ n : ℕ, n > 0 → ((n = 0 ∧ True) ∨ (n > 0 ∧ OpaqueP n))"
      "∀ m : ℕ, 0 < m → ((m = 0 ∧ False) ∨ (m > 0 ∧ OpaqueQ m))"
    let ok41a :=
      r41a.verdict == .unknown &&
      match r41a.residual with
      | some res =>
        res.status == .reduced &&
        res.exactness == some .exact &&
        res.targetKind == some .contract &&
        !res.refuted &&
        res.refuteStatus == some "REFUTED_OFF_DOMAIN" &&
        res.exactRefuteCert.isSome &&
        res.refuteWitness.isSome
      | none => false
    let r41b ← compareStmtStrings
      "∀ n : ℕ, n > 0 → (OpaqueP n ↔ (n = 1 ∨ OpaqueQ n))"
      "∀ m : ℕ, 0 < m → (OpaqueP m ↔ (¬(m = 1) ∧ OpaqueQ m))"
    let ok41b :=
      r41b.verdict == .unknown &&
      match r41b.residual with
      | some res =>
        res.status == .reduced &&
        res.exactness == some .exact &&
        res.targetKind == some .contract &&
        res.refuted &&
        res.refuteStatus == some "REFUTED_IN_DOMAIN" &&
        res.exactRefuteCert.isSome &&
        res.refuteWitness.isSome
      | none => false
    assertCond "41. 11-B conclusion refutation demotes off-domain witness and preserves provably in-domain witness"
      (ok41a && ok41b)
      s!"ok41a={ok41a} (r41a={r41a.verdict}, res={repr r41a.residual}), ok41b={ok41b} (r41b={r41b.verdict}, res={repr r41b.residual})"

    -- 42. `10-A` additive independent-provability flag (`s1Proved`, `s2Proved`, `anySideProved`) without changing verdict
    let r42 ← compareStmtStrings
      "∀ (a b : ℤ), (-a) ∣ b → a ∣ b"
      "∀ (a b : ℤ), a ∣ b → a ∣ b"
    let r42Def ← compareStmtStrings
      "∀ (a b : ℤ), a ∣ b → a ∣ b"
      "∀ (x y : ℤ), x ∣ y → x ∣ y"
    let ok42 :=
      r42.verdict == .equivalent &&
      r42.kernelCert.isSome &&
      r42.s2Proved &&
      r42.anySideProved &&
      r42Def.verdict == .equivalent &&
      r42Def.method == "definitional-equivalence" &&
      r42Def.s1Proved && r42Def.s2Proved && r42Def.anySideProved
    assertCond "42. 10-A tautological translation & definitional equivalence record anySideProved=true while keeping EQUIVALENT unchanged"
      ok42
      s!"r42=(verdict={r42.verdict}, method={r42.method}, s1={r42.s1Proved}, s2={r42.s2Proved}, any={r42.anySideProved}), r42Def=(verdict={r42Def.verdict}, method={r42Def.method}, s1={r42Def.s1Proved}, s2={r42Def.s2Proved}, any={r42Def.anySideProved})"

    -- 43. Backlog Item #1: batch target selection tracks elaborated declarations instead of source text substrings
    let test43Env ← getEnv
    let row43a : BatchInputRow := {
      sampleId := "helper-comment"
      problemId := "Item1|helper_comment"
      header := ""
      refStmt := "theorem helper : True := trivial\naxiom target : False -- see helper"
      predStmt := "theorem target : True := trivial"
      datasetCorrect := some false
    }
    let row43b : BatchInputRow := {
      sampleId := "helper-nocomment"
      problemId := "Item1|helper_nocomment"
      header := ""
      refStmt := "theorem helper : True := trivial\naxiom target : False"
      predStmt := "theorem target : True := trivial"
      datasetCorrect := some false
    }
    let row43c : BatchInputRow := {
      sampleId := "helper-renamed"
      problemId := "Item1|helper_renamed"
      header := ""
      refStmt := "theorem aux_lemma : True := trivial\naxiom target : False -- see aux_lemma"
      predStmt := "theorem target : True := trivial"
      datasetCorrect := some false
    }
    let row43d : BatchInputRow := {
      sampleId := "single-equiv"
      problemId := "Item1|single_equiv"
      header := ""
      refStmt := "theorem target : True := trivial"
      predStmt := "theorem target : True := trivial"
      datasetCorrect := some true
    }
    let row43e : BatchInputRow := {
      sampleId := "trailing-struct"
      problemId := "Item1|trailing_struct"
      header := ""
      refStmt := "theorem target : True := trivial\nstructure AuxBox where x : Nat"
      predStmt := "theorem target : True := trivial"
      datasetCorrect := some true
    }
    let (rec43a, cert43a?) ← liftM (evaluateBatchRowDetailed test43Env row43a false)
    let (rec43b, cert43b?) ← liftM (evaluateBatchRowDetailed test43Env row43b false)
    let (rec43c, cert43c?) ← liftM (evaluateBatchRowDetailed test43Env row43c false)
    let (rec43d, _cert43d?) ← liftM (evaluateBatchRowDetailed test43Env row43d false)
    let (rec43e, _cert43e?) ← liftM (evaluateBatchRowDetailed test43Env row43e false)
    let ok43Sub (rec : BatchEvalRecord) (cert? : Option KernelCert) : Bool :=
      rec.status == "OK" &&
      rec.refDeclName == some "StatDiffRef.target" &&
      rec.predDeclName == some "StatDiffPred.target" &&
      rec.verdict == some .rightTrueLeftFalse &&
      rec.hasCert &&
      (cert?.map (fun c => c.theoremType == "¬False ∧ True")).getD false
    let ok43 :=
      ok43Sub rec43a cert43a? &&
      ok43Sub rec43b cert43b? &&
      ok43Sub rec43c cert43c? &&
      (rec43d.status == "OK" && rec43d.refDeclName == some "StatDiffRef.target" &&
       rec43d.predDeclName == some "StatDiffPred.target" && rec43d.verdict == some .equivalent && rec43d.hasCert) &&
      (rec43e.status == "OK" && rec43e.refDeclName == some "StatDiffRef.target" &&
       rec43e.predDeclName == some "StatDiffPred.target" && rec43e.verdict == some .equivalent && rec43e.hasCert)
    assertCond "43. Backlog #1 batch target selection chooses elaborated declaration order over comments/aux structs"
      ok43
      s!"43a=({rec43a.status},{rec43a.refDeclName},{rec43a.predDeclName},{rec43a.verdict},{cert43a?.map (·.theoremType)}), 43b=({rec43b.verdict},{cert43b?.map (·.theoremType)}), 43c=({rec43c.verdict}), 43d=({rec43d.verdict}), 43e=({rec43e.refDeclName},{rec43e.verdict})"

    -- 44. Backlog #2: invalid / non-Prop / sorry-containing / undeclared propositions are rejected with side attribution
    let checkThrows (act : TermElabM DiffResult) (mustContain : List String) : TermElabM (Bool × String) := do
      try
        let res ← act
        return (false, s!"unexpected success: verdict={res.verdict}")
      catch ex =>
        let msg ← ex.toMessageData.toString
        let ok := mustContain.all fun pat => (msg.splitOn pat).length > 1
        return (ok, msg)

    let (ok44a, msg44a) ← checkThrows (compareStmtStrings "BogusUndeclaredToken" "False") ["[left]"]
    let (ok44b, msg44b) ← checkThrows (compareStmtStrings "False" "BogusUndeclaredToken") ["[right]"]
    let (ok44c, msg44c) ← checkThrows (compareStmtStrings "Nat" "True") ["[left]", "Prop"]
    let (ok44d, msg44d) ← checkThrows (compareStmtStrings "True" "Nat") ["[right]", "Prop"]
    let (ok44e, msg44e) ← checkThrows (compareStmtStrings "sorry" "False") ["[left]", "sorry"]
    let r44ok ← compareStmtStrings "False" "True"
    let ok44valid :=
      r44ok.verdict == .rightTrueLeftFalse &&
      (r44ok.kernelCert.map (fun c => c.theoremType == "¬False ∧ True")).getD false
    let test44Env ← getEnv
    let (rec44SorryBody, _) ← liftM (evaluateBatchRowDetailed test44Env {
      sampleId := "item2-sorry-body"
      problemId := "Item2|sorry_body"
      header := ""
      refStmt := "theorem t : True := by sorry"
      predStmt := "theorem t : True := trivial"
      datasetCorrect := some true
    } false)
    let (rec44NonProp, _) ← liftM (evaluateBatchRowDetailed test44Env {
      sampleId := "item2-nonprop"
      problemId := "Item2|nonprop"
      header := ""
      refStmt := "theorem t : True := trivial"
      predStmt := "axiom bad : Nat"
      datasetCorrect := some false
    } false)
    let ok44batch :=
      rec44SorryBody.status == "OK" && rec44SorryBody.verdict == some .equivalent && rec44SorryBody.hasCert &&
      rec44NonProp.status == "PRED_COMPILE_ERROR" &&
      ((rec44NonProp.compileError.map (fun m => decide ((m.splitOn "Prop").length > 1))).getD false)
    assertCond "44. Backlog #2 rejects invalid/non-Prop/sorry propositions with side attribution while preserving valid & batch sorry bodies"
      (ok44a && ok44b && ok44c && ok44d && ok44e && ok44valid && ok44batch)
      s!"a=({ok44a},{msg44a}), b=({ok44b},{msg44b}), c=({ok44c},{msg44c}), d=({ok44d},{msg44d}), e=({ok44e},{msg44e}), valid={ok44valid}, batch={ok44batch} ({rec44NonProp.status}:{rec44NonProp.compileError})"

    -- 45. Backlog #3: preserve universe polymorphism and align only identically-structured renamed universe params
    let exprLevelNames (e : Expr) : Array Name :=
      (Lean.collectLevelParams {} e).params
    let puExpr : Expr :=
      .forallE `α (.sort (.param `u))
        (.forallE `x (.bvar 0)
          (.forallE `y (.bvar 1)
            (mkApp3 (mkConst ``Eq [.param `u]) (.bvar 2) (.bvar 1) (.bvar 0))
            .default)
          .default)
        .default
    let pvExpr : Expr :=
      .forallE `α (.sort (.param `v))
        (.forallE `x (.bvar 0)
          (.forallE `y (.bvar 1)
            (mkApp3 (mkConst ``Eq [.param `v]) (.bvar 2) (.bvar 1) (.bvar 0))
            .default)
          .default)
        .default
    let p0Expr : Expr :=
      .forallE `p (.sort .zero)
        (.forallE `x (.bvar 0)
          (.forallE `y (.bvar 1)
            (mkApp3 (mkConst ``Eq [.zero]) (.bvar 2) (.bvar 1) (.bvar 0))
            .default)
          .default)
        .default
    let p1Expr : Expr :=
      .forallE `α (.sort .one)
        (.forallE `x (.bvar 0)
          (.forallE `y (.bvar 1)
            (mkApp3 (mkConst ``Eq [.one]) (.bvar 2) (.bvar 1) (.bvar 0))
            .default)
          .default)
        .default

    let r45_u_vs_0 ← compareExprs puExpr p0Expr (some "P(u)") (some "P(0)")
    let r45_1_vs_0 ← compareExprs p1Expr p0Expr (some "P(1)") (some "P(0)")
    let r45_0_vs_0 ← compareExprs p0Expr p0Expr (some "P(0)") (some "P(0)")
    let r45_u_vs_v ← compareExprs puExpr pvExpr (some "P(u)") (some "P(v)")

    -- Direct Boolean witness certificate for ¬P(1): ∀ h : P(1), Bool.true = Bool.false
    let boolFalseNotTrue : Expr :=
      mkApp (mkConst ``Not) p1Expr
    elabUserDecl "theorem item3_bool_refutes_p1 : ¬(∀ (α : Type) (x y : α), x = y) := fun h => Bool.noConfusion (h Bool Bool.true Bool.false)"
    let boolRefuteKernelOk ← verifyInKernel boolFalseNotTrue (mkConst `item3_bool_refutes_p1)

    -- Polymorphic decl elaboration keeps universe params without grounding
    elabUserDecl "universe u in theorem item3_poly_u (α : Sort u) (x y : α) : x = y := sorry"
    elabUserDecl "universe v in theorem item3_poly_v (α : Sort v) (x y : α) : x = y := sorry"
    let env45 ← getEnv
    let r45_decl ← compareExprs
      (env45.find? `item3_poly_u).get!.type
      (env45.find? `item3_poly_v).get!.type
      none none

    -- Parameter independence, succ, and max relation checks
    let r45_indep ← compareExprs
      (.forallE `α (.sort (.succ (.param `u)))
        (.forallE `β (.sort (.succ (.param `v)))
          (← mkArrow (mkApp (mkConst ``Nonempty [.succ (.param `u)]) (.bvar 1))
                     (mkApp (mkConst ``Nonempty [.succ (.param `v)]) (.bvar 1))) .default) .default)
      (.forallE `α (.sort (.succ (.param `u)))
        (.forallE `β (.sort (.succ (.param `u)))
          (← mkArrow (mkApp (mkConst ``Nonempty [.succ (.param `u)]) (.bvar 1))
                     (mkApp (mkConst ``Nonempty [.succ (.param `u)]) (.bvar 1))) .default) .default)
      none none
    let r45_succ ← compareExprs
      (.forallE `α (.sort (.succ (.param `u)))
        (.forallE `x (.bvar 0)
          (.forallE `y (.bvar 1)
            (mkApp3 (mkConst ``Eq [.succ (.param `u)]) (.bvar 2) (.bvar 1) (.bvar 0))
            .default)
          .default)
        .default)
      puExpr
      none none
    let r45_max ← compareExprs
      (.forallE `α (.sort (.succ (.max (.param `u) (.param `v))))
        (mkApp3 (mkConst ``Eq [.succ (.succ (.max (.param `u) (.param `v)))])
          (.sort (.succ (.max (.param `u) (.param `v)))) (.bvar 0) (.bvar 0))
        .default)
      (.forallE `α (.sort (.succ (.max (.param `a) (.param `b))))
        (mkApp3 (mkConst ``Eq [.succ (.succ (.max (.param `a) (.param `b)))])
          (.sort (.succ (.max (.param `a) (.param `b)))) (.bvar 0) (.bvar 0))
        .default)
      none none

    let r45_swapped ← compareStmtStrings
      "∀ {X : Type*} {Y : Type*} [LinearOrder Y] [Zero Y] (f : X → Y) (x : X), 0 < f x → ∃ y : Y, f x < y"
      "∀ {Y : Type*} [LinearOrder Y] [Zero Y] {X : Type*} (f : X → Y) (x : X), 0 < f x → ∃ y : Y, f x < y"
    let r45_fixed_vs_poly ← compareStmtStrings
      "∀ {α : Type} {β : Type} [LinearOrder β] [Zero β] (f : α → β) (x : α), 0 < f x → ∃ y : β, f x < y"
      "∀ {X : Type*} {Y : Type*} [LinearOrder Y] [Zero Y] (f : X → Y) (x : X), 0 < f x → ∃ y : Y, f x < y"
    let r45_poly_to_concrete ← compareStmtStrings
      "∀ (I : Ideal (Matrix (Fin 2) (Fin 2) ℝ)), I = ⊥ ∨ I = ⊤"
      "∀ {R : Type*} [Ring R] (I : Ideal (Matrix (Fin 2) (Fin 2) R)), I = ⊥ ∨ I = ⊤"
    elabUserDecl "opaque OpenProp45 : Prop"
    let r45_poly_refute ← compareStmtStrings
      "OpenProp45"
      "∀ {α : Type*}, ¬ Nonempty α"
    let r45_l2_sep ← compareStmtStrings
      "∀ {G : Type*} [Group G] (x g : G), orderOf x = orderOf (g⁻¹ * x * g)"
      "∀ {G : Type*} [Group G] {x g : G} (h : x * g = g * x), orderOf x = orderOf (g⁻¹ * x * g)"
    elabUserDecl "opaque GrpHyp45A {G : Type*} [Group G] : Prop"
    elabUserDecl "opaque GrpHyp45B {G : Type*} [Group G] : Prop"
    elabUserDecl "universe u_r45 in theorem item3_res45_rhs {G : Type u_r45} [Group G] (h : GrpHyp45B (G := G)) : ∀ a b : G, a * b = b * a := sorry"
    elabUserDecl "universe u_imp45 in theorem item3_imp45_rhs {G : Type u_imp45} [Group G] {a b : G} {H : Subgroup G} (hH : H = Subgroup.closure ({a, b} : Set G)) (ha : a ∈ H) (hb : b ∈ H) (hcomm : a * b = b * a) : ∀ g h : H, g * h = h * g := sorry"
    elabUserDecl "universe u_unk45 in theorem item3_unk45_rhs (X Y : Type u_unk45) [TopologicalSpace X] [TopologicalSpace Y] : Continuous (Prod.fst : X × Y → X) := sorry"
    let env45r ← getEnv
    let s45_res_lhs ← parsePropString "∀ {G : Type*} [Group G], GrpHyp45A (G := G) → ∀ a b : G, a * b = b * a"
    let s45_res_rhs := (env45r.find? `item3_res45_rhs).get!.type
    let (r45_res_renamed, _) ← compareExprsWithResidualProof s45_res_lhs s45_res_rhs none none
    let s45_imp_lhs ← parsePropString "∀ {G : Type*} [Group G] {a b : G}, a * b = b * a → ∀ x y : Subgroup.closure {z : G | z = a ∨ z = b}, x * y = y * x"
    let r45_same_arity_imp ← compareExprs s45_imp_lhs (env45r.find? `item3_imp45_rhs).get!.type none none
    let s45_unk_lhs ← parsePropString "∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (π₁ : X × Y → X) (π₂ : X × Y → Y), π₁ = Prod.fst → π₂ = Prod.snd → Continuous π₁ ∧ Continuous π₂"
    let r45_partial_unk ← compareExprs s45_unk_lhs (env45r.find? `item3_unk45_rhs).get!.type none none
    let san45_poly_hazard ← analyzeSanity (← parsePropString "∀ {K : Type*} [Field K] {a p : K}, a / p = a")
    let r45_poly_exact_refute ← compareStmtStrings
      "∀ {R : Type*} [CommRing R] [IsDomain R] {x : R}, x ^ 2 = 1 → (x = 1 ∨ x = -1)"
      "∀ {R : Type*} [CommRing R] [IsDomain R] {x : R}, x ^ 2 = 1 → ∃ c : R, c = 1 ∨ c = -1"

    let certParamsOk (res : DiffResult) (expected : Array Name) : Bool :=
      match res.kernelCert with
      | some kc =>
        kc.levelParams == expected.map (·.toString) &&
        match kc.theoremExpr with
        | some ex => exprLevelNames ex == expected
        | none => false
      | none => false

    let ok45a :=
      r45_u_vs_0.verdict != .equivalent &&
      r45_u_vs_0.verdict == .impliesLeftOnly && r45_u_vs_0.kernelCert.isSome &&
      !r45_u_vs_0.levelSpecializedEquiv && r45_u_vs_0.levelSpecializedEquivCert.isNone &&
      r45_1_vs_0.verdict == .rightTrueLeftFalse && r45_1_vs_0.kernelCert.isSome && boolRefuteKernelOk &&
      r45_0_vs_0.verdict == .equivalent && certParamsOk r45_0_vs_0 #[] &&
      r45_u_vs_v.verdict == .equivalent && certParamsOk r45_u_vs_v #[`u] &&
      r45_decl.verdict == .equivalent && certParamsOk r45_decl #[`u]
    let ok45b :=
      r45_indep.verdict == .bothFalsified && r45_indep.kernelCert.isSome &&
      r45_indep.levelSpecializedEquivCert.isSome &&
      (r45_indep.logicalRelation.any fun l => l.aImpliesBProvedDirectly && l.aImpliesBCert.isSome) &&
      (r45_indep.statementTruth.any fun s => s.left.assignments.any (fun a => a.value == "Empty") &&
        s.right.assignments.any (fun a => a.value == "Empty")) &&
      r45_succ.verdict == .bothFalsified && r45_succ.kernelCert.isSome &&
      ((r45_succ.statementTruth.map fun s => s.left.status == .refutedFalse &&
        s.right.source == some .derivedFromImplication && s.right.certificate.isSome && s.right.assignments.isEmpty).getD false) &&
      r45_max.verdict == .equivalent && certParamsOk r45_max #[`u, `v] &&
      r45_swapped.verdict == .equivalent && r45_swapped.kernelCert.isSome &&
      ((r45_swapped.kernelCert.map (·.levelParams.size == 2)).getD false) &&
      r45_fixed_vs_poly.verdict == .impliesRightOnly && r45_fixed_vs_poly.kernelCert.isSome &&
      r45_fixed_vs_poly.levelSpecializedEquiv && r45_fixed_vs_poly.levelSpecializedEquivCert.isSome
    let ok45c :=
      r45_poly_to_concrete.verdict == .impliesRightOnly && r45_poly_to_concrete.kernelCert.isSome &&
      r45_poly_refute.verdict == .rightFalsified && r45_poly_refute.kernelCert.isSome &&
      r45_l2_sep.verdict == .impliesLeftOnly && r45_l2_sep.contractRel == .leftBroaderDomain &&
      r45_l2_sep.contractCert.isSome && r45_l2_sep.allAlignmentsRefuted && !r45_l2_sep.witnesses.isEmpty &&
      r45_res_renamed.verdict == .unknown && ((r45_res_renamed.residual.map (·.status == .reduced)).getD false) &&
      r45_same_arity_imp.verdict == .impliesRightOnly && r45_same_arity_imp.kernelCert.isSome &&
      r45_partial_unk.verdict == .unknown &&
      san45_poly_hazard.domainHazards.any (·.status == "VIOLATED_ON_ASSUMPTIONS") &&
      ((r45_poly_exact_refute.residual.map (fun rr => rr.refuteStatus == some "REFUTED_OFF_DOMAIN" && rr.exactRefuteCert.isSome && rr.refuteWitness.isSome)).getD false)
    assertCond "45. Backlog #3 universal-level semantics: variable-aligned params, premise/refute/L2 specialization, residual & specialized-equiv cert"
      (ok45a && ok45b && ok45c)
      s!"ok45=({ok45a},{ok45b},{ok45c}) sameImp={r45_same_arity_imp.verdict} partUnk={r45_partial_unk.verdict} haz={san45_poly_hazard.junkHazards} exRef={r45_poly_exact_refute.residual.map (·.refuteStatus)}"

    -- 46. Backlog #4: abstract subject witness is never emitted as an original-component counterexample or alignment refutation
    let r46_abs ← compareStmtStrings
      "∀ n : ℕ, n + 2 ≥ 2"
      "∀ n : ℕ, n + 2 ≥ 1"
    let r46_pw_goal ← parsePropString "∀ n : ℕ, (n + 2 ≥ 2 ↔ n + 2 ≥ 1)"
    let r46_pw_prf ← tryProveWithTacticExpr r46_pw_goal (← `(tactic| intro n; omega)) (15000 * 1000)
    let r46_ctrl ← compareStmtStrings
      "∀ n : ℕ, n ≥ 2"
      "∀ n : ℕ, n ≥ 1"
    let ok46_abs :=
      r46_abs.contractRel == .leftTighterSubjectBound &&
      r46_abs.contractCert.isSome &&
      !r46_abs.allAlignmentsRefuted &&
      r46_abs.witnesses.isEmpty &&
      r46_pw_prf.isSome &&
      match r46_abs.componentDiff with
      | some cd =>
        cd.conclusionWitness.isNone &&
        cd.separationWitnesses.isEmpty &&
        match cd.abstractSubjectWitness with
        | some aw => aw.target == "ABSTRACT_SUBJECT_BOUND" && aw.abstractedTerm.isSome
        | none => false
      | none => false
    let ok46_ctrl :=
      r46_ctrl.verdict == .bothFalsified &&
      r46_ctrl.kernelCert.isSome &&
      r46_ctrl.contractRel == .leftSharperConclusion &&
      r46_ctrl.allAlignmentsRefuted &&
      r46_ctrl.witnesses.any (fun w => (w.splitOn "conclusion:").length > 1) &&
      match r46_ctrl.componentDiff with
      | some cd =>
        cd.conclusionWitness.isSome &&
        cd.separationWitnesses.any (fun sw => sw.target == "CONCLUSIONS_ON_SHARED")
      | none => false
    assertCond "46. Backlog #4 abstract subject witness excluded from original component counterexamples & alignment refutations"
      (ok46_abs && ok46_ctrl)
      s!"abs=({ok46_abs}, v={r46_abs.verdict}, crel={r46_abs.contractRel}, allRef={r46_abs.allAlignmentsRefuted}, wits={r46_abs.witnesses}, cd={repr r46_abs.componentDiff}), ctrl=({ok46_ctrl}, v={r46_ctrl.verdict}, crel={r46_ctrl.contractRel}, allRef={r46_ctrl.allAlignmentsRefuted}, wits={r46_ctrl.witnesses})"

    -- 47. Backlog #5: single-side vacuity combined with other side's evidence into verified overall relation & batch/aggregator Proved-Ineq
    elabUserDecl "opaque OpenProp47 : Prop"
    let baseEnv47 ← getEnv
    let r47_af ← compareStmtStrings "False → True" "False"
    let r47_fa ← compareStmtStrings "False" "False → True"
    let r47_at ← compareStmtStrings "False → True" "True"
    let r47_ta ← compareStmtStrings "True" "False → True"
    let r47_aq ← compareStmtStrings "False → True" "OpenProp47"
    let r47_qa ← compareStmtStrings "OpenProp47" "False → True"

    let ok47_af :=
      r47_af.verdict == .vacuousLeft && r47_af.leftSanity.isVacuous && r47_af.kernelCert.isSome &&
      !r47_af.witnesses.isEmpty &&
      decide (((r47_af.prettyPrint.splitOn "OverallRel  : INEQUIVALENT").length > 1)) &&
      match r47_af.overallRelationV1 with
      | some ov =>
        ov.status == "INEQUIVALENT" && ov.aImpliesB == "DISPROVED" && ov.bImpliesA == "PROVED_TRIVIALLY" &&
        ((ov.certificate.map (fun c => c.theoremType == "(False → True) ∧ ¬False")).getD false)
      | none => false
    let ok47_fa :=
      r47_fa.verdict == .vacuousRight && r47_fa.rightSanity.isVacuous && r47_fa.kernelCert.isSome &&
      !r47_fa.witnesses.isEmpty &&
      match r47_fa.overallRelationV1 with
      | some ov =>
        ov.status == "INEQUIVALENT" && ov.aImpliesB == "PROVED_TRIVIALLY" && ov.bImpliesA == "DISPROVED" &&
        ((ov.certificate.map (fun c => c.theoremType == "¬False ∧ (False → True)")).getD false)
      | none => false
    let ok47_at :=
      r47_at.verdict == .vacuousLeft && r47_at.leftSanity.isVacuous && r47_at.kernelCert.isSome &&
      match r47_at.overallRelationV1 with
      | some ov =>
        ov.status == "TRIVIALLY_EQUIVALENT_BOTH_TRUE" && ov.aImpliesB == "PROVED_TRIVIALLY" && ov.bImpliesA == "PROVED_TRIVIALLY" &&
        ((ov.certificate.map (fun c => c.theoremType == "(False → True) ∧ True")).getD false)
      | none => false
    let ok47_ta :=
      r47_ta.verdict == .vacuousRight && r47_ta.rightSanity.isVacuous && r47_ta.kernelCert.isSome &&
      match r47_ta.overallRelationV1 with
      | some ov =>
        ov.status == "TRIVIALLY_EQUIVALENT_BOTH_TRUE" && ov.aImpliesB == "PROVED_TRIVIALLY" && ov.bImpliesA == "PROVED_TRIVIALLY" &&
        ((ov.certificate.map (fun c => c.theoremType == "True ∧ (False → True)")).getD false)
      | none => false
    let ok47_aq :=
      r47_aq.verdict == .vacuousLeft && r47_aq.leftSanity.isVacuous && r47_aq.kernelCert.isSome &&
      match r47_aq.overallRelationV1 with
      | some ov =>
        ov.status == "VACUOUS_LEFT" && ov.aImpliesB == "UNPROVED" && ov.bImpliesA == "PROVED_TRIVIALLY" && ov.certificate.isSome
      | none => false
    let ok47_qa :=
      r47_qa.verdict == .vacuousRight && r47_qa.rightSanity.isVacuous && r47_qa.kernelCert.isSome &&
      match r47_qa.overallRelationV1 with
      | some ov =>
        ov.status == "VACUOUS_RIGHT" && ov.aImpliesB == "PROVED_TRIVIALLY" && ov.bImpliesA == "UNPROVED" && ov.certificate.isSome
      | none => false

    let mkBatch47 (sid l r : String) : TermElabM BatchEvalRecord :=
      liftM (m := IO) (evaluateBatchRow baseEnv47 {
        sampleId := sid, problemId := "Item5", header := "",
        refStmt := s!"theorem t_ref : {l} := sorry",
        predStmt := s!"theorem t_pred : {r} := sorry",
        datasetCorrect := some false
      } false)
    let b47_af ← mkBatch47 "b47_af" "False → True" "False"
    let b47_fa ← mkBatch47 "b47_fa" "False" "False → True"
    let b47_at ← mkBatch47 "b47_at" "False → True" "True"
    let b47_ta ← mkBatch47 "b47_ta" "True" "False → True"
    let b47_aq ← mkBatch47 "b47_aq" "False → True" "OpenProp47"
    let b47_qa ← mkBatch47 "b47_qa" "OpenProp47" "False → True"
    let b47_legacy : BatchEvalRecord := {
      b47_qa with
      overallStatus := none
      hasOverallCert := false
    }
    let ok47_batch :=
      isVerifiedProvedInequivRecord b47_af && b47_af.overallStatus == some "INEQUIVALENT" && b47_af.hasOverallCert &&
      isVerifiedProvedInequivRecord b47_fa && b47_fa.overallStatus == some "INEQUIVALENT" && b47_fa.hasOverallCert &&
      !isVerifiedProvedInequivRecord b47_at && b47_at.overallStatus == some "TRIVIALLY_EQUIVALENT_BOTH_TRUE" && b47_at.hasOverallCert &&
      !isVerifiedProvedInequivRecord b47_ta && b47_ta.overallStatus == some "TRIVIALLY_EQUIVALENT_BOTH_TRUE" && b47_ta.hasOverallCert &&
      !isVerifiedProvedInequivRecord b47_aq && b47_aq.overallStatus == some "VACUOUS_LEFT" && b47_aq.hasOverallCert &&
      !isVerifiedProvedInequivRecord b47_qa && b47_qa.overallStatus == some "VACUOUS_RIGHT" && b47_qa.hasOverallCert &&
      !isVerifiedProvedInequivRecord b47_legacy
    assertCond "47. Backlog #5 single-side vacuity builds truth proof & verified overall relation without inflating Proved-Ineq"
      (ok47_af && ok47_fa && ok47_at && ok47_ta && ok47_aq && ok47_qa && ok47_batch)
      s!"af=({ok47_af},{repr r47_af.overallRelationV1}), fa=({ok47_fa},{repr r47_fa.overallRelationV1}), at=({ok47_at},{repr r47_at.overallRelationV1}), ta=({ok47_ta},{repr r47_ta.overallRelationV1}), aq=({ok47_aq},{repr r47_aq.overallRelationV1}), qa=({ok47_qa},{repr r47_qa.overallRelationV1}), batch={ok47_batch}"

    -- 48. Backlog #7: `isAntiValidOnDomain` requires BOTH `∀ x, Pre x → ¬Conc x` and a satisfying domain witness
    let e48_fin0 ← parsePropString "∀ i : Fin 0, False"
    let san48_fin0 ← analyzeSanityCert e48_fin0
    let rep48_fin0 := san48_fin0.report
    let e48_unsat_neg ← parsePropString "∀ n : Nat, n < 0 → False"
    let san48_unsat_neg ← analyzeSanity e48_unsat_neg
    let e48_nat_lt ← parsePropString "∀ n : Nat, n < n"
    let san48_nat_lt ← analyzeSanityCert e48_nat_lt
    let rep48_nat_lt := san48_nat_lt.report
    let ok48_fin0 :=
      !rep48_fin0.isAntiValidOnDomain &&
      san48_fin0.antiValidCert?.isNone &&
      san48_fin0.truthProof?.isSome &&
      match rep48_fin0.truthStatus with | .provedTrue _ => true | _ => false
    let ok48_unsat :=
      !san48_unsat_neg.isAntiValidOnDomain &&
      match san48_unsat_neg.truthStatus with | .provedTrue _ => true | _ => false
    let ok48_nat :=
      rep48_nat_lt.isAntiValidOnDomain &&
      san48_nat_lt.antiValidCert?.isSome &&
      san48_nat_lt.truthProof?.isSome &&
      ((rep48_nat_lt.counterexample.map (fun cs => cs.any (fun c => c.varName == "n" && c.value == "0"))).getD false) &&
      match rep48_nat_lt.truthStatus with | .refutedFalse _ => true | _ => false
    assertCond "48. Backlog #7 isAntiValidOnDomain stays false on empty/unsatisfiable domains and true with witness on Fin0 vs Nat"
      (ok48_fin0 && ok48_unsat && ok48_nat)
      s!"fin0=({ok48_fin0},{repr rep48_fin0}), unsat=({ok48_unsat},{repr san48_unsat_neg}), nat=({ok48_nat},{repr rep48_nat_lt})"

    -- 49. Backlog #8: polymorphic universe-level & fixed-universe truncation propagates to allAlignmentsComplete/allAlignmentsRefuted/residual
    elabUserDecl "opaque PolyOpenP49 : Prop"
    let pConst49 := Lean.mkConst `PolyOpenP49
    let mkPoly5 (names : Array Name) (lvlNames : Array Name) (useIdx : Nat) (padTrue : Bool := false) : MetaM Expr := do
      let uLvls := lvlNames.map Level.param
      let tySorts := uLvls.map fun u => mkSort (Level.succ u)
      withLocalDeclD names[0]! tySorts[0]! fun a0 =>
      withLocalDeclD names[1]! tySorts[1]! fun a1 =>
      withLocalDeclD names[2]! tySorts[2]! fun a2 =>
      withLocalDeclD names[3]! tySorts[3]! fun a3 =>
      withLocalDeclD names[4]! tySorts[4]! fun a4 => do
        let vars := #[a0, a1, a2, a3, a4]
        let chosen := vars[useIdx]!
        let nonEmp ← mkAppM ``Nonempty #[chosen]
        let conc := if padTrue then mkApp2 (Lean.mkConst ``And) pConst49 (Lean.mkConst ``True) else pConst49
        let body ← mkArrow nonEmp conc
        mkForallFVars vars body
    let polyS1 ← mkPoly5 #[`α₁, `α₂, `α₃, `α₄, `α₅] #[`u₁, `u₂, `u₃, `u₄, `u₅] 4 false
    let polyS2 ← mkPoly5 #[`β₁, `β₂, `β₃, `β₄, `β₅] #[`v₁, `v₂, `v₃, `v₄, `v₅] 0 false
    let (bijs49, substTrunc49) ← discoverBinderLevelSubstsWithStatus polyS1 polyS2 false
    let (_, allComp49) ← forEachLevelAlignedCandidates polyS1 polyS2 true (fun cs _ => pure (cs, false))
    let dummySan49 : SanityReport := default
    let baseUnk49 : DiffResult := {
      leftStmt := "polyS1", rightStmt := "polyS2", verdict := .unknown,
      method := "exhausted", explanation := "test", witnesses := #[],
      leftSanity := dummySan49, rightSanity := dummySan49,
      componentDiff := none, elapsedMs := 0, allAlignmentsComplete := false
    }
    let (rr49, _) ← computeResidualReduction polyS1 polyS2 polyS1 polyS2
      (mkApp (Lean.mkConst ``Iff.refl) polyS1) (mkApp (Lean.mkConst ``Iff.refl) polyS2)
      baseUnk49 none false
    let polyS1_e2e ← mkPoly5 #[`α₁, `α₂, `α₃, `α₄, `α₅] #[`u₁, `u₂, `u₃, `u₄, `u₅] 4 true
    let polyS2_e2e ← mkPoly5 #[`β₁, `β₂, `β₃, `β₄, `β₅] #[`v₁, `v₂, `v₃, `v₄, `v₅] 0 false
    let res49_poly ← compareExprs polyS1_e2e polyS2_e2e
    let e49_nat1 ← parsePropString "∀ (n₁ n₂ n₃ n₄ n₅ : Nat) (P : Prop), n₅ = 0 → (P ∧ True)"
    let e49_nat2 ← parsePropString "∀ (m₁ m₂ m₃ m₄ m₅ : Nat) (P : Prop), m₁ = 0 → P"
    let res49_nat ← compareExprs e49_nat1 e49_nat2
    let ok49_poly := substTrunc49 && !bijs49.isEmpty && !allComp49 && !rr49.alignmentComplete && (rr49.exactness != some .exact)
    let ok49_poly_e2e := res49_poly.verdict == .unknown && !res49_poly.allAlignmentsComplete && !res49_poly.allAlignmentsRefuted &&
      ((res49_poly.residual.map (fun (r : ResidualReduction) => r.alignmentComplete)) == some false) &&
      ((res49_poly.residual.bind (fun (r : ResidualReduction) => r.exactness)) != some .exact)
    let ok49_nat := !res49_nat.allAlignmentsComplete && !res49_nat.allAlignmentsRefuted &&
      ((res49_nat.residual.bind (fun (r : ResidualReduction) => r.exactness)) != some .exact)
    assertCond "49. Backlog #8 truncated polymorphic (unit + end-to-end compareExprs) and fixed-universe alignment searches never claim completeness or exact residual"
      (ok49_poly && ok49_poly_e2e && ok49_nat)
      s!"poly=({substTrunc49},{allComp49},{rr49.alignmentComplete},{repr rr49.exactness}), polyE2E=({res49_poly.verdict},{res49_poly.allAlignmentsComplete},{res49_poly.allAlignmentsRefuted},{repr res49_poly.residual}), nat=({res49_nat.allAlignmentsComplete},{res49_nat.allAlignmentsRefuted},{repr (res49_nat.residual.bind (fun (r : ResidualReduction) => r.exactness))})"

    -- 50. Backlog #9: `ite`/`dite` path-condition tracking in well-definedness checks + path-aware deduplication
    let e50_guarded ← parsePropString "∀ n : Nat, (if n = 0 then 0 else 1 / n) = 0"
    let san50_guarded ← analyzeSanity e50_guarded
    let e50_viol ← parsePropString "∀ n : Nat, (if n = 0 then 1 / n else 0) = 0"
    let san50_viol ← analyzeSanity e50_viol
    let e50_unreach ← parsePropString "∀ n : Nat, n > 0 → (if n = 0 then 1 / n else 0) = 0"
    let san50_unreach ← analyzeSanity e50_unreach
    let e50_dedup ← parsePropString "∀ n : Nat, (if n = 0 then 0 else 1 / n) + (if n = 0 then 1 / n else 0) = 0"
    let san50_dedup ← analyzeSanity e50_dedup
    let e50_dite ← parsePropString "∀ n : Nat, (if _h : n = 0 then 0 else 1 / n) = 0"
    let san50_dite ← analyzeSanity e50_dite
    let hasViol50 (s : SanityReport) (witSub : String := "") : Bool :=
      s.domainHazards.any fun d =>
        d.status == "VIOLATED_ON_ASSUMPTIONS" &&
        (witSub.isEmpty || (d.witnessLabel.map (fun l => l == witSub)).getD false)
    let ok50_guarded := san50_guarded.junkHazards.isEmpty && san50_guarded.domainHazards.isEmpty
    let ok50_viol := hasViol50 san50_viol "n := 0"
    let ok50_unreach := san50_unreach.junkHazards.isEmpty && san50_unreach.domainHazards.isEmpty
    let ok50_dedup := hasViol50 san50_dedup "n := 0"
    let ok50_dite := san50_dite.junkHazards.isEmpty && san50_dite.domainHazards.isEmpty
    assertCond "50. Backlog #9 ite/dite path conditions discharge guarded/unreachable branches and catch unguarded branches with path-aware dedup"
      (ok50_guarded && ok50_viol && ok50_unreach && ok50_dedup && ok50_dite)
      s!"guarded=({ok50_guarded},{repr san50_guarded.domainHazards}), viol=({ok50_viol},{repr san50_viol.domainHazards}), unreach=({ok50_unreach},{repr san50_unreach.domainHazards}), dedup=({ok50_dedup},{repr san50_dedup.domainHazards}), dite=({ok50_dite},{repr san50_dite.domainHazards})"

    -- 51. Per-statement Lean elaboration inspection ("Lean 实际解析结果")
    let env51 ← getEnv
    let hasSub51 (hay needle : String) : Bool := (hay.splitOn needle).length > 1
    let row51_auto : BatchInputRow := {
      sampleId := "t51_auto"
      problemId := "t51"
      header := "import Mathlib\nopen Real Polynomial"
      refStmt := "theorem dummy : Irreducible (x^3 + 6*x + 12 : Polynomial ℚ) := by sorry"
      predStmt := "theorem shadowed : Irreducible (x^3 + 6*x + 12 : Polynomial ℚ) ∧ (∃ x : ℕ, x = 1) := by sorry"
      datasetCorrect := none
    }
    let rec51_auto ← evaluateBatchRow env51 row51_auto false
    let ok51_auto :=
      match rec51_auto.refElaborated, rec51_auto.predElaborated with
      | some re, some pe =>
        re.autoBoundVars == some #["x"] &&
        (re.binders.size == 1 && re.binders[0]!.name == "x" && re.binders[0]!.kind == "implicit" &&
         hasSub51 re.binders[0]!.type "Polynomial" && re.binders[0]!.isAutoBound == some true) &&
        re.unusedVars.isEmpty &&
        re.fullStmtRoundtrip == some true &&
        pe.autoBoundVars == some #["x"] &&
        pe.fullStmtRoundtrip == some true
      | _, _ => false

    let row51_unused_trig : BatchInputRow := {
      sampleId := "t51_unused_trig"
      problemId := "t51"
      header := "import Mathlib\nopen Real\nsection S51\nvariable {R : Type*} [CommRing R]"
      refStmt := "theorem unused_ex : ∀ N : ℕ, ∃ p, p.Prime ∧ p % 6 = 5 := by sorry"
      predStmt := "theorem trig_ex (x : ℝ) (a : R) : sin π * x = 0 ∧ log x = 0 ∧ (∃ q, q * q = 12) ∧ (a + 0 = a) ∧ (∃ k : ℕ, True) := by sorry"
      datasetCorrect := none
    }
    let rec51_ut ← evaluateBatchRow env51 row51_unused_trig false
    let ok51_unused :=
      match rec51_ut.refElaborated with
      | some re =>
        re.autoBoundVars == some #[] &&
        re.unusedVars.any (fun u => u.name == "N" && u.scope == "top_level" && u.kind == "explicit") &&
        re.fullStmtRoundtrip == some true &&
        hasSub51 re.conclusion "∃ (p : ℕ)" &&
        hasSub51 re.conclusion "Nat.Prime"
      | none => false
    let ok51_trig :=
      match rec51_ut.predElaborated with
      | some pe =>
        pe.autoBoundVars == some #[] &&
        pe.binders.any (fun b => b.name == "R" && b.kind == "implicit" && b.isAutoBound == some false) &&
        pe.binders.any (fun b => b.kind == "inst_implicit") &&
        pe.binders.any (fun b => b.name == "x" && b.kind == "explicit") &&
        pe.unusedVars.any (fun u => u.name == "k" && u.scope == "exists" && u.kind == "explicit") &&
        pe.fullStmtRoundtrip == some true &&
        hasSub51 pe.conclusion "((Real.sin Real.pi) * x)" &&
        hasSub51 pe.conclusion "Real.log x" &&
        hasSub51 pe.conclusion "∃ (q : ℕ)"
      | none => false

    let row51_euc : BatchInputRow := {
      sampleId := "t51_euc"
      problemId := "t51"
      header := "import Mathlib\nopen Topology"
      refStmt := "theorem euc_ref (k : ℕ) (E P : Set (EuclideanSpace ℝ (Fin k))) (hE : ¬ Set.Countable E) (hP : P = {x | ∀ U ∈ 𝓝 x, ¬ Set.Countable (U ∩ E)}) : Set.Nonempty P := by sorry"
      predStmt := "theorem euc_pred (k : ℕ) (a b : EuclideanSpace ℝ (Fin k)) : ‖a - b‖ = ‖b - a‖ := by sorry"
      datasetCorrect := none
    }
    let rec51_euc ← evaluateBatchRow env51 row51_euc false
    let ok51_euc :=
      match rec51_euc.refElaborated, rec51_euc.predElaborated with
      | some re, some pe =>
        !re.unusedVars.any (fun u => u.scope == "fun") &&
        !pe.unusedVars.any (fun u => u.scope == "fun") &&
        re.unusedVars.isEmpty &&
        pe.unusedVars.isEmpty &&
        re.fullStmtRoundtrip == some true &&
        pe.fullStmtRoundtrip == some true
      | _, _ => false

    assertCond "51. Per-statement Lean elaboration inspection captures auto-bound x, unused N, variable non-auto R, full-parens Real.sin/Real.pi/∃(q:ℕ), roundtrip, and filters EuclideanSpace hidden fun binders"
      (ok51_auto && ok51_unused && ok51_trig && ok51_euc)
      s!"auto=({ok51_auto},{repr rec51_auto.refElaborated},{repr rec51_auto.predElaborated}), unused=({ok51_unused},{repr rec51_ut.refElaborated}), trig=({ok51_trig},{repr rec51_ut.predElaborated}), euc=({ok51_euc},{repr rec51_euc.refElaborated},{repr rec51_euc.predElaborated})"

  let failures ← failedChecks.get
  if failures > 0 then
    IO.eprintln s!"{failures} checks failed"
    return 1
  IO.println "All legacy and v2 evidence checks passed."
  return 0