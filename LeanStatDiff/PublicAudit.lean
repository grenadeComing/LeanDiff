import Lean
import LeanStatDiff.Types
import LeanStatDiff.Engine

namespace LeanStatDiff

open Lean Meta Elab Term

structure PublicAuditCase where
  id : String
  source : String
  stmt : String
  deriving Repr, Inhabited

structure PublicAuditRecord where
  id : String
  source : String
  stmt : String
  sanity : SanityReport
  elapsedMs : Nat
  deriving Repr

instance : ToJson PublicAuditRecord where
  toJson r := Json.mkObj [
    ("id", toJson r.id),
    ("source", toJson r.source),
    ("stmt", toJson r.stmt),
    ("sanity", toJson r.sanity),
    ("elapsedMs", toJson r.elapsedMs)
  ]

def publicAuditCases : Array PublicAuditCase := #[
  { id := "mf_aime_1983_p1", source := "miniF2F-lean4",
    stmt := "∀ (x w : ℕ), 1 < x ∧ 0 ≤ w ∧ Real.log w / Real.log x = 24 → w ≠ 1" },
  { id := "mf_algebra_9onxpypz_ok", source := "miniF2F-lean4",
    stmt := "∀ (x y z : ℝ), 0 < x ∧ 0 < y ∧ 0 < z → 9 / (x + y + z) ≤ 2 / (x + y) + 2 / (y + z) + 2 / (z + x)" },
  { id := "mf_algebra_9onxpypz_relaxed", source := "miniF2F-mutation",
    stmt := "∀ (x y z : ℝ), 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z → 9 / (x + y + z) ≤ 2 / (x + y) + 2 / (y + z) + 2 / (z + x)" },
  { id := "mf_algebra_bleqa_unguarded", source := "miniF2F-mutation",
    stmt := "∀ (a b : ℝ), 0 < a ∧ 0 < b → (a + b) / 2 - Real.sqrt (a * b) ≤ (a - b) ^ 2 / (8 * b)" },
  { id := "pn_rudin_1_1b_ok", source := "ProofNet-lean4",
    stmt := "∀ (x : ℝ) (y : ℚ), y ≠ 0 ∧ Irrational x → Irrational (x * y)" },
  { id := "pn_rudin_1_1b_missing_guard", source := "ProofNet-mutation",
    stmt := "∀ (x : ℝ) (y : ℚ), Irrational x → Irrational (x * y)" },
  { id := "pn_shakarchi_1_13a_safe", source := "ProofNet-adapted",
    stmt := "∀ (f : ℝ → ℝ) (s : Set ℝ), IsOpen s ∧ IsPreconnected s ∧ DifferentiableOn ℝ f s ∧ (∀ x ∈ s, deriv f x = 0) → ∀ a ∈ s, ∀ b ∈ s, f a = f b" },
  { id := "pn_herstein_group_sq_bug", source := "ProofNet-mutation",
    stmt := "∀ {G : Type*} [Group G] (a b : G), (a * b) ^ 2 = a ^ 2 * b ^ 2" },
  { id := "pn_dummit_domain_bug", source := "ProofNet-mutation",
    stmt := "∀ {R : Type*} [CommRing R] (a b : R), a * b = 0 → a = 0 ∨ b = 0" },
  { id := "hazard_nat_sub", source := "LLM-common-bug",
    stmt := "∀ a b : ℕ, a - b = 0 → a = b" },
  { id := "hazard_real_div", source := "LLM-common-bug",
    stmt := "∀ x y : ℝ, x / y = 0 → x = 0" },
  { id := "hazard_real_sqrt", source := "LLM-common-bug",
    stmt := "∀ x : ℝ, (Real.sqrt x) ^ 2 = x" },
  { id := "hazard_real_log", source := "LLM-common-bug",
    stmt := "∀ x : ℝ, Real.exp (Real.log x) = x" },
  { id := "hazard_nat_choose", source := "LLM-common-bug",
    stmt := "∀ n k : ℕ, Nat.choose n k ≥ 1" },
  { id := "vacuous_crt_parity", source := "LLM-vacuous-trap",
    stmt := "∀ n : ℕ, n % 4 = 1 ∧ n % 6 = 2 → n % 12 = 9" },
  { id := "vacuous_sqrt_lt_zero", source := "LLM-vacuous-trap",
    stmt := "∀ x : ℝ, Real.sqrt x < 0 → x < 0" },
  { id := "vacuous_even_prime_gt2", source := "LLM-vacuous-trap",
    stmt := "∀ p : ℕ, Nat.Prime p ∧ p > 2 ∧ Even p → p = 4" },
  { id := "redundant_hyp_nat", source := "LLM-redundant-guard",
    stmt := "∀ n : ℕ, n > 5 → n + 0 = n" }
]

def runPublicAuditSuite : TermElabM (Array PublicAuditRecord) := do
  let mut records : Array PublicAuditRecord := #[]
  for c in publicAuditCases do
    let t0 ← IO.monoMsNow
    let e ← parsePropString c.stmt
    let san ← withAmpleHeartbeats do
      analyzeSanity e
    let t1 ← IO.monoMsNow
    records := records.push {
      id := c.id
      source := c.source
      stmt := c.stmt
      sanity := san
      elapsedMs := t1 - t0
    }
  return records

def printPublicAuditSummary (records : Array PublicAuditRecord) : IO Unit := do
  let total := records.size
  let vacCount := records.filter (·.sanity.isVacuous) |>.size
  let redCount := records.filter (·.sanity.hasRedundantHyp) |>.size
  let refCount := records.filter (fun r => match r.sanity.truthStatus with | .refutedFalse _ => true | _ => false) |>.size
  let hazCount := records.filter (!·.sanity.junkHazards.isEmpty) |>.size
  let totalMs := records.foldl (fun a r => a + r.elapsedMs) 0

  IO.println "================================================================================"
  IO.println s!"  PUBLIC BENCHMARK SANITY & CEDAR neverErrors AUDIT ({total} Statements, {totalMs} ms)"
  IO.println "================================================================================"
  IO.println s!"  Vacuous Traps Caught        : {vacCount}"
  IO.println s!"  Redundant Hypotheses Caught : {redCount}"
  IO.println s!"  Refuted by Concrete Witness : {refCount}"
  IO.println s!"  Junk-Value Hazards Flagged  : {hazCount}"
  IO.println "--------------------------------------------------------------------------------"
  for r in records do
    let mut flags : Array String := #[]
    if r.sanity.isVacuous then flags := flags.push "VACUOUS"
    if r.sanity.isAntiValidOnDomain then flags := flags.push "ANTI_VALID"
    if r.sanity.hasRedundantHyp then flags := flags.push "REDUNDANT_HYP"
    if !r.sanity.junkHazards.isEmpty then flags := flags.push s!"HAZARDS({r.sanity.junkHazards.size})"
    if flags.isEmpty then flags := flags.push "CLEAN"
    IO.println s!"  [{r.id}] ({r.source}) | truth={r.sanity.truthStatus.toSummary} | flags={String.intercalate "," flags.toList} ({r.elapsedMs} ms)"
    for h in r.sanity.junkHazards do
      IO.println s!"      -> {h}"
  IO.println "================================================================================"

end LeanStatDiff
