import Lean
import LeanStatDiff.Types
import LeanStatDiff.Engine
import LeanStatDiff.Cluster

namespace LeanStatDiff

open Lean Meta Elab Term

structure BenchmarkPair where
  id : String
  category : String     -- "equivalent" | "left_subsumes" | "right_subsumes" | "vacuous" | "incomparable" | "unrelated_true"
  note : String
  left : String
  right : String
  expected : String
  deriving Repr, Inhabited

/-- Check if `DiffResult` (Layer 1 + Layer 2) satisfies the benchmark pair's `expected` semantic category. -/
def verdictMatches (res : DiffResult) (expected : String) : Bool :=
  match expected with
  | "equivalent" => res.verdict == .equivalent
  | "vacuous_left" => res.verdict == .vacuousLeft
  | "vacuous_right" => res.verdict == .vacuousRight
  | "vacuous_both" => res.verdict == .vacuousBoth
  | "left_subsumes" =>
    res.verdict == .impliesLeftOnly || res.verdict == .rightTrueLeftFalse ||
    res.verdict == .leftFalsified || res.contractRel == .leftBroaderDomain ||
    res.contractRel == .leftSharperConclusion || res.contractRel == .leftTighterSubjectBound
  | "right_subsumes" =>
    res.verdict == .impliesRightOnly || res.verdict == .leftTrueRightFalse ||
    res.verdict == .rightFalsified || res.contractRel == .rightBroaderDomain ||
    res.contractRel == .rightSharperConclusion || res.contractRel == .rightTighterSubjectBound
  | "incomparable" =>
    res.verdict == .leftTrueRightFalse || res.verdict == .rightTrueLeftFalse ||
    res.verdict == .bothFalsified || res.verdict == .leftFalsified || res.verdict == .rightFalsified ||
    res.contractRel == .disjointConclusions || res.contractRel == .separatedComponents
  | "unrelated_true" =>
    res.verdict == .unknown && res.method == "both-provably-true-unaligned"
  | _ => false

/--
101 Pilot Benchmark Pairs (incl. miniF2F algebra/number-theory/AMC problems) spanning:
  1. `EQUIVALENT` (20 pairs)
  2. `LEFT_SUBSUMES_RIGHT` (18 pairs)
  3. `RIGHT_SUBSUMES_LEFT` (19 pairs)
  4. `VACUOUS` (14 pairs)
  5. `INCOMPARABLE` (16 pairs)
  6. `UNRELATED_TRUE` (14 pairs)
-/
def pilotBenchmarkPairs : Array BenchmarkPair := #[
  -- =========================================================================
  -- 1. EQUIVALENT (16 pairs)
  -- =========================================================================
  { id := "eq_01", category := "equivalent", note := "Binder rename + strict/non-strict Nat bound + commutative mul",
    left := "∀ n : Nat, n > 0 → n * (n + 1) ≥ 2",
    right := "∀ k : Nat, 1 ≤ k → (k + 1) * k ≥ 2",
    expected := "equivalent" },
  { id := "eq_02", category := "equivalent", note := "Permuted 2 binders + curried vs conjunction + bound shift",
    left := "∀ a b : Nat, a > 0 → b > 2 → a + b ≥ 4",
    right := "∀ y x : Nat, x ≥ 3 ∧ y ≥ 1 → x + y > 3",
    expected := "equivalent" },
  { id := "eq_03", category := "equivalent", note := "Int inequality transposition across sign",
    left := "∀ a b : Int, a + b > 0 → a > -b",
    right := "∀ x y : Int, y + x > 0 → -x < y",
    expected := "equivalent" },
  { id := "eq_04", category := "equivalent", note := "Contrapositive of odd square parity (miniF2F style)",
    left := "∀ n : Nat, n % 2 = 1 → (n * n) % 2 = 1",
    right := "∀ k : Nat, (k * k) % 2 ≠ 1 → k % 2 ≠ 1",
    expected := "equivalent" },
  { id := "eq_05", category := "equivalent", note := "Additive commutativity with renamed vars and flipped Eq",
    left := "∀ a b : Nat, a + b = b + a",
    right := "∀ x y : Nat, y + x = x + y",
    expected := "equivalent" },
  { id := "eq_06", category := "equivalent", note := "De Morgan 1st Law with symmetric Iff/And/Or",
    left := "∀ P Q : Prop, ¬(P ∨ Q) ↔ (¬P ∧ ¬Q)",
    right := "∀ A B : Prop, (¬B ∧ ¬A) ↔ ¬(B ∨ A)",
    expected := "equivalent" },
  { id := "eq_07", category := "equivalent", note := "Guarded Nat subtraction identity with flipped ≥ and +",
    left := "∀ a b : Nat, b ≤ a → a - b + b = a",
    right := "∀ x y : Nat, x ≥ y → y + (x - y) = x",
    expected := "equivalent" },
  { id := "eq_08", category := "equivalent", note := "Higher-order function monotonicity formulation",
    left := "∀ (f : Nat → Nat), (∀ x : Nat, f x ≤ f (x + 1)) → f 0 ≤ f 3",
    right := "∀ (g : Nat → Nat), (∀ n : Nat, g (1 + n) ≥ g n) → g 3 ≥ g 0",
    expected := "equivalent" },
  { id := "eq_09", category := "equivalent", note := "Modular divisibility mod 6 -> mod 2 & mod 3",
    left := "∀ n : Nat, n % 6 = 0 → n % 2 = 0 ∧ n % 3 = 0",
    right := "∀ m : Nat, 0 = m % 6 → m % 3 = 0 ∧ m % 2 = 0",
    expected := "equivalent" },
  { id := "eq_10", category := "equivalent", note := "Bounded Int interval with uncurried reversed inequalities",
    left := "∀ x : Int, -3 ≤ x ∧ x ≤ 3 → x * x ≤ 9",
    right := "∀ z : Int, z ≤ 3 → z ≥ -3 → 9 ≥ z * z",
    expected := "equivalent" },
  { id := "eq_11", category := "equivalent", note := "AMC-style linear system reformulation",
    left := "∀ x y : Int, x + y = 10 ∧ x - y = 2 → x + 2 * y = 14",
    right := "∀ a b : Int, a = 6 → b = 4 → 2 * b + a = 14",
    expected := "equivalent" },
  { id := "eq_12", category := "equivalent", note := "Nat half-open vs closed interval equivalence",
    left := "∀ n : Nat, 2 ≤ n ∧ n < 6 → 2 * n ≥ 4",
    right := "∀ k : Nat, 1 < k → k ≤ 5 → k + k > 3",
    expected := "equivalent" },
  { id := "eq_13", category := "equivalent", note := "3-binder full reversal (a,b,c) <-> (z,y,x) on transitivity",
    left := "∀ a b c : Int, a ≤ b ∧ b ≤ c → a ≤ c",
    right := "∀ z y x : Int, y ≥ x → z ≥ y → z ≥ x",
    expected := "equivalent" },
  { id := "eq_14", category := "equivalent", note := "Non-empty List length bound",
    left := "∀ (l : List Nat), l ≠ [] → l.length ≥ 1",
    right := "∀ (xs : List Nat), ¬(xs = []) → 1 ≤ xs.length",
    expected := "equivalent" },
  { id := "eq_15", category := "equivalent", note := "Option non-none vs isSome",
    left := "∀ (o : Option Nat), o ≠ none → o.isSome = true",
    right := "∀ (x : Option Nat), ¬(x = none) → true = x.isSome",
    expected := "equivalent" },
  { id := "eq_16", category := "equivalent", note := "Linear inequality 2*a < a+b vs x+y > x+x",
    left := "∀ a b : Int, a < b → 2 * a < a + b",
    right := "∀ x y : Int, y > x → x + y > x + x",
    expected := "equivalent" },

  -- =========================================================================
  -- 2. LEFT_SUBSUMES_RIGHT (14 pairs: S₁ strictly stronger than S₂)
  -- =========================================================================
  { id := "lsr_01", category := "left_subsumes", note := "Cand over-restricted n ≥ 1 to n ≥ 2 (BEq trap)",
    left := "∀ n : Nat, n ≥ 1 → n * n ≥ n",
    right := "∀ n : Nat, n ≥ 2 → n * n ≥ n",
    expected := "left_subsumes" },
  { id := "lsr_02", category := "left_subsumes", note := "Cand weakened sharp ≥ 2 bound to redundant ≥ 1 (BEq trap)",
    left := "∀ n : Nat, n > 0 → n + 1 ≥ 2",
    right := "∀ n : Nat, n > 0 → n + 1 ≥ 1",
    expected := "left_subsumes" },
  { id := "lsr_03", category := "left_subsumes", note := "WeakMono vs StrictMono hypothesis (witness: const fn)",
    left := "∀ (f : Nat → Nat), (∀ x : Nat, f x ≤ f (x + 1)) → f 0 ≤ f 2",
    right := "∀ (f : Nat → Nat), (∀ x : Nat, f x < f (x + 1)) → f 0 ≤ f 2",
    expected := "left_subsumes" },
  { id := "lsr_04", category := "left_subsumes", note := "Cand restricted positive (> 0) to > 1",
    left := "∀ a b : Int, a > 0 ∧ b > 0 → a + b ≥ 2",
    right := "∀ a b : Int, a > 1 ∧ b > 1 → a + b ≥ 2",
    expected := "left_subsumes" },
  { id := "lsr_05", category := "left_subsumes", note := "Divisibility mod 4 weakened to mod 8",
    left := "∀ n : Nat, n % 4 = 0 → n % 2 = 0",
    right := "∀ n : Nat, n % 8 = 0 → n % 2 = 0",
    expected := "left_subsumes" },
  { id := "lsr_06", category := "left_subsumes", note := "LLM confused non-negative (≥ 0) with positive (> 0)",
    left := "∀ x : Int, x ≥ 0 → 2 * x ≥ x",
    right := "∀ x : Int, x > 0 → 2 * x ≥ x",
    expected := "left_subsumes" },
  { id := "lsr_07", category := "left_subsumes", note := "Replaced a ≤ b with strict a < b while keeping ≤ conclusion",
    left := "∀ a b : Int, a ≤ b → a + a ≤ a + b",
    right := "∀ a b : Int, a < b → a + a ≤ a + b",
    expected := "left_subsumes" },
  { id := "lsr_08", category := "left_subsumes", note := "Weakened conclusion 2*n ≥ 6 to 2*n ≥ 4",
    left := "∀ n : Nat, n ≥ 3 → 2 * n ≥ 6",
    right := "∀ n : Nat, n ≥ 3 → 2 * n ≥ 4",
    expected := "left_subsumes" },
  { id := "lsr_09", category := "left_subsumes", note := "Weakened sum lower bound ≥ 4 to ≥ 2",
    left := "∀ a b : Nat, a ≥ 2 ∧ b ≥ 2 → a + b ≥ 4",
    right := "∀ a b : Nat, a ≥ 2 ∧ b ≥ 2 → a + b ≥ 2",
    expected := "left_subsumes" },
  { id := "lsr_10", category := "left_subsumes", note := "Over-specialized x + y = 10 to x = 5 ∧ y = 5",
    left := "∀ x y : Int, x + y = 10 → 2 * x + 2 * y = 20",
    right := "∀ x y : Int, x = 5 ∧ y = 5 → 2 * x + 2 * y = 20",
    expected := "left_subsumes" },
  { id := "lsr_11", category := "left_subsumes", note := "List length ≥ 2 weakened to ≥ 3",
    left := "∀ (l : List Nat), l.length ≥ 2 → l.length ≥ 1",
    right := "∀ (l : List Nat), l.length ≥ 3 → l.length ≥ 1",
    expected := "left_subsumes" },
  { id := "lsr_12", category := "left_subsumes", note := "Dropped second conjunct of conclusion (n % 3 = 0)",
    left := "∀ n : Nat, n % 6 = 0 → n % 2 = 0 ∧ n % 3 = 0",
    right := "∀ n : Nat, n % 6 = 0 → n % 2 = 0",
    expected := "left_subsumes" },
  { id := "lsr_13", category := "left_subsumes", note := "Weakened strict > 7 to ≥ 7 in conclusion",
    left := "∀ x : Int, x > 2 → x + 5 > 7",
    right := "∀ x : Int, x > 2 → x + 5 ≥ 7",
    expected := "left_subsumes" },
  { id := "lsr_14", category := "left_subsumes", note := "Restricted second variable from b ≥ 0 to b > 0",
    left := "∀ a b : Int, a ≥ 0 ∧ b ≥ 0 → a + b ≥ 0",
    right := "∀ a b : Int, a ≥ 0 ∧ b > 0 → a + b ≥ 0",
    expected := "left_subsumes" },

  -- =========================================================================
  -- 3. RIGHT_SUBSUMES_LEFT (14 pairs: S₂ strictly stronger, incl. missing guards)
  -- =========================================================================
  { id := "rsl_01", category := "right_subsumes", note := "Dropped n > 0 guard (overshot: fails at n = 0)",
    left := "∀ n : Nat, n > 0 → n * n ≥ 1",
    right := "∀ n : Nat, n * n ≥ 1",
    expected := "right_subsumes" },
  { id := "rsl_02", category := "right_subsumes", note := "Nat truncated subtraction trap: forgot b ≤ a in a - b + b = a",
    left := "∀ a b : Nat, b ≤ a → a - b + b = a",
    right := "∀ a b : Nat, a - b + b = a",
    expected := "right_subsumes" },
  { id := "rsl_03", category := "right_subsumes", note := "Nat truncated subtraction trap: forgot b ≤ a in a - b = 0 → a = b",
    left := "∀ a b : Nat, b ≤ a ∧ a - b = 0 → a = b",
    right := "∀ a b : Nat, a - b = 0 → a = b",
    expected := "right_subsumes" },
  { id := "rsl_04", category := "right_subsumes", note := "Nat integer division trap: forgot n % 2 = 0 in (n / 2) * 2 = n",
    left := "∀ n : Nat, n % 2 = 0 → (n / 2) * 2 = n",
    right := "∀ n : Nat, (n / 2) * 2 = n",
    expected := "right_subsumes" },
  { id := "rsl_05", category := "right_subsumes", note := "Forgot non-empty list guard l ≠ []",
    left := "∀ (l : List Nat), l ≠ [] → l.length ≥ 1",
    right := "∀ (l : List Nat), l.length ≥ 1",
    expected := "right_subsumes" },
  { id := "rsl_06", category := "right_subsumes", note := "Erroneously tightened ≥ to > without b > 0",
    left := "∀ a b : Nat, a + b ≥ a",
    right := "∀ a b : Nat, a + b > a",
    expected := "right_subsumes" },
  { id := "rsl_07", category := "right_subsumes", note := "Forgot x ≥ 0 on Int (fails at x = -1)",
    left := "∀ x : Int, x ≥ 0 → 2 * x ≥ x",
    right := "∀ x : Int, 2 * x ≥ x",
    expected := "right_subsumes" },
  { id := "rsl_08", category := "right_subsumes", note := "Forgot n ≥ 2 in 2 * n ≥ n + 2",
    left := "∀ n : Nat, n ≥ 2 → 2 * n ≥ n + 2",
    right := "∀ n : Nat, 2 * n ≥ n + 2",
    expected := "right_subsumes" },
  { id := "rsl_09", category := "right_subsumes", note := "Forgot o ≠ none on Option.isSome",
    left := "∀ (o : Option Nat), o ≠ none → o.isSome = true",
    right := "∀ (o : Option Nat), o.isSome = true",
    expected := "right_subsumes" },
  { id := "rsl_10", category := "right_subsumes", note := "Over-tightened conclusion ≥ 2 to ≥ 3 (fails at n = 1)",
    left := "∀ n : Nat, n > 0 → n + 1 ≥ 2",
    right := "∀ n : Nat, n > 0 → n + 1 ≥ 3",
    expected := "right_subsumes" },
  { id := "rsl_11", category := "right_subsumes", note := "Dropped b ≥ 0 in sum non-negativity",
    left := "∀ a b : Int, a ≥ 0 ∧ b ≥ 0 → a + b ≥ 0",
    right := "∀ a b : Int, a ≥ 0 → a + b ≥ 0",
    expected := "right_subsumes" },
  { id := "rsl_12", category := "right_subsumes", note := "Nat predecessor trap: n - 1 < n fails at n = 0",
    left := "∀ n : Nat, n > 0 → n - 1 < n",
    right := "∀ n : Nat, n - 1 < n",
    expected := "right_subsumes" },
  { id := "rsl_13", category := "right_subsumes", note := "Valid generalization: S₂ broadened n ≥ 2 to n ≥ 1",
    left := "∀ n : Nat, n ≥ 2 → n + 1 ≥ 2",
    right := "∀ n : Nat, n ≥ 1 → n + 1 ≥ 2",
    expected := "right_subsumes" },
  { id := "rsl_14", category := "right_subsumes", note := "Valid generalization: S₂ broadened mod 12 to mod 6",
    left := "∀ n : Nat, n % 12 = 0 → n % 3 = 0",
    right := "∀ n : Nat, n % 6 = 0 → n % 3 = 0",
    expected := "right_subsumes" },

  -- =========================================================================
  -- 4. VACUOUS (10 pairs: contradictory preconditions -> vacuous truth trap!)
  -- =========================================================================
  { id := "vac_01", category := "vacuous", note := "Flipped interval bounds n > 10 ∧ n < 2",
    left := "∀ n : Nat, n > 2 ∧ n < 10 → n ≥ 3",
    right := "∀ n : Nat, n > 10 ∧ n < 2 → n ≥ 3",
    expected := "vacuous_right" },
  { id := "vac_02", category := "vacuous", note := "Impossible negative Nat hypothesis n < 0",
    left := "∀ n : Nat, n > 0 → n ≥ 1",
    right := "∀ n : Nat, n < 0 → n ≥ 1",
    expected := "vacuous_right" },
  { id := "vac_03", category := "vacuous", note := "Strict/non-strict contradiction a < b ∧ b ≤ a",
    left := "∀ a b : Int, a ≤ b ∧ b ≤ a → a = b",
    right := "∀ a b : Int, a < b ∧ b ≤ a → a = b",
    expected := "vacuous_right" },
  { id := "vac_04", category := "vacuous", note := "Simultaneously even and odd hypothesis",
    left := "∀ n : Nat, n % 2 = 0 → (n + 2) % 2 = 0",
    right := "∀ n : Nat, n % 2 = 0 ∧ n % 2 = 1 → (n + 2) % 2 = 1",
    expected := "vacuous_right" },
  { id := "vac_05", category := "vacuous", note := "Empty list with positive length hypothesis",
    left := "∀ (l : List Nat), l = [] → l.length = 0",
    right := "∀ (l : List Nat), l = [] ∧ l.length > 0 → l.length = 99",
    expected := "vacuous_right" },
  { id := "vac_06", category := "vacuous", note := "Disjoint Int bounds x ≥ 5 ∧ x + 1 ≤ 5",
    left := "∀ x : Int, x > 0 ∧ x < 5 → 2 * x < 10",
    right := "∀ x : Int, x ≥ 5 ∧ x + 1 ≤ 5 → 2 * x < 10",
    expected := "vacuous_right" },
  { id := "vac_07", category := "vacuous", note := "Left statement has impossible Nat successor n + 1 = 0",
    left := "∀ n : Nat, n + 1 = 0 → n = 0",
    right := "∀ n : Nat, n + 1 = 1 → n = 0",
    expected := "vacuous_left" },
  { id := "vac_08", category := "vacuous", note := "Left statement has explicit P ∧ ¬P hypothesis",
    left := "∀ P : Prop, P ∧ ¬P → P",
    right := "∀ P : Prop, P → P",
    expected := "vacuous_left" },
  { id := "vac_09", category := "vacuous", note := "Both statements are vacuously true",
    left := "∀ n : Nat, n < 0 → n = 1",
    right := "∀ k : Nat, k > 5 ∧ k < 3 → k = 2",
    expected := "vacuous_both" },
  { id := "vac_10", category := "vacuous", note := "Option simultaneously none and some 0",
    left := "∀ (o : Option Nat), o = none → o.isNone = true",
    right := "∀ (o : Option Nat), o = none ∧ o = some 0 → o.isNone = false",
    expected := "vacuous_right" },

  -- =========================================================================
  -- 5. INCOMPARABLE (16 pairs) & Existential-Universal Strengthening (`rsl_qswap_01`)
  -- =========================================================================
  { id := "rsl_qswap_01", category := "right_subsumes", note := "Existential-universal strengthening: (∃ y ∀ x, y > x) strictly implies (∀ x ∃ y, y > x)",
    left := "∀ x : Nat, ∃ y : Nat, y > x",
    right := "∃ y : Nat, ∀ x : Nat, y > x",
    expected := "right_subsumes" },
  { id := "inc_01", category := "incomparable", note := "General binary relation quantifier swap: (∀ x ∃ y, R x y) vs (∀ y ∃ x, R x y)",
    left := "∀ (R : Bool → Bool → Prop) (G : Prop), (∀ x : Bool, ∃ y : Bool, R x y) → G",
    right := "∀ (R : Bool → Bool → Prop) (G : Prop), (∀ y : Bool, ∃ x : Bool, R x y) → G",
    expected := "incomparable" },
  { id := "inc_02", category := "incomparable", note := "Freshman's Dream (a + b)^2 = a^2 + b^2",
    left := "∀ a b : Nat, (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2",
    right := "∀ a b : Nat, (a + b) ^ 2 = a ^ 2 + b ^ 2",
    expected := "incomparable" },
  { id := "inc_03", category := "incomparable", note := "Opposite conclusion inequality ≥ 2 vs ≤ 1",
    left := "∀ n : Nat, n > 0 → n + 1 ≥ 2",
    right := "∀ n : Nat, n > 0 → n + 1 ≤ 1",
    expected := "incomparable" },
  { id := "inc_04", category := "incomparable", note := "Parity bug: even + odd = even",
    left := "∀ a b : Nat, a % 2 = 0 ∧ b % 2 = 1 → (a + b) % 2 = 1",
    right := "∀ a b : Nat, a % 2 = 0 ∧ b % 2 = 1 → (a + b) % 2 = 0",
    expected := "incomparable" },
  { id := "inc_05", category := "incomparable", note := "Overlapping incomparable domains mod 2 vs mod 3",
    left := "∀ n : Nat, n % 2 = 0 → (2 * n) % 4 = 0",
    right := "∀ n : Nat, n % 3 = 0 → (2 * n) % 6 = 0",
    expected := "incomparable" },
  { id := "inc_06", category := "incomparable", note := "Flipped condition a < b to b < a without flipping b - a > 0",
    left := "∀ a b : Int, a < b → b - a > 0",
    right := "∀ a b : Int, b < a → b - a > 0",
    expected := "incomparable" },
  { id := "inc_07", category := "incomparable", note := "Domain/conclusion tradeoff: broader domain vs sharper bound",
    left := "∀ n : Nat, n ≥ 1 → 2 * n ≥ 2",
    right := "∀ n : Nat, n ≥ 2 → 2 * n ≥ 4",
    expected := "incomparable" },
  { id := "inc_08", category := "incomparable", note := "Distinct non-equivalent true conclusions under n > 2",
    left := "∀ n : Nat, n > 2 → n ≠ 1",
    right := "∀ n : Nat, n > 2 → n ≠ 2",
    expected := "incomparable" },
  { id := "inc_09", category := "incomparable", note := "Contrapositive vs Converse fallacy",
    left := "∀ P Q : Prop, (P → Q) → (¬Q → ¬P)",
    right := "∀ P Q : Prop, (P → Q) → (Q → P)",
    expected := "incomparable" },
  { id := "inc_10", category := "incomparable", note := "Sign flip bug on sum of negative integers",
    left := "∀ a b : Int, a < 0 ∧ b < 0 → a + b < 0",
    right := "∀ a b : Int, a < 0 ∧ b < 0 → a + b > 0",
    expected := "incomparable" },
  { id := "inc_11", category := "incomparable", note := "a = b vs a ≠ b precondition on Nat subtraction symmetry",
    left := "∀ a b : Nat, a = b → a - b = b - a",
    right := "∀ a b : Nat, a ≠ b → a - b = b - a",
    expected := "incomparable" },
  { id := "inc_12", category := "incomparable", note := "Off-by-one modular remainder (1 vs 2)",
    left := "∀ n : Nat, (3 * n + 1) % 3 = 1",
    right := "∀ n : Nat, (3 * n + 1) % 3 = 2",
    expected := "incomparable" },

  -- =========================================================================
  -- 6. UNRELATED_TRUE (10 pairs: Anti-BEq False-Positive Stress Test!)
  -- =========================================================================
  { id := "unr_01", category := "unrelated_true", note := "Additive identity vs Multiplicative identity",
    left := "∀ n : Nat, n + 0 = n",
    right := "∀ n : Nat, n * 1 = n",
    expected := "unrelated_true" },
  { id := "unr_02", category := "unrelated_true", note := "Commutativity of + vs Associativity of +",
    left := "∀ a b : Nat, a + b = b + a",
    right := "∀ a b c : Nat, (a + b) + c = a + (b + c)",
    expected := "unrelated_true" },
  { id := "unr_03", category := "unrelated_true", note := "De Morgan 1st Law vs De Morgan 2nd Law",
    left := "∀ P Q : Prop, ¬(P ∨ Q) ↔ (¬P ∧ ¬Q)",
    right := "∀ P Q : Prop, ¬(P ∧ Q) ↔ (¬P ∨ ¬Q)",
    expected := "unrelated_true" },
  { id := "unr_04", category := "unrelated_true", note := "Ground arithmetic 2 + 2 = 4 vs 3 * 3 = 9",
    left := "(2 : Nat) + 2 = 4",
    right := "(3 : Nat) * 3 = 9",
    expected := "unrelated_true" },
  { id := "unr_05", category := "unrelated_true", note := "Zero multiplication vs Self subtraction",
    left := "∀ n : Nat, n * 0 = 0",
    right := "∀ n : Nat, n - n = 0",
    expected := "unrelated_true" },
  { id := "unr_06", category := "unrelated_true", note := "Binomial square expansion vs Mul commutativity",
    left := "∀ a b : Nat, (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2",
    right := "∀ a b : Nat, a * b = b * a",
    expected := "unrelated_true" },
  { id := "unr_07", category := "unrelated_true", note := "List append nil vs empty list length",
    left := "∀ (l : List Nat), l ++ [] = l",
    right := "([] : List Nat).length = 0",
    expected := "unrelated_true" },
  { id := "unr_08", category := "unrelated_true", note := "Bool excluded middle vs Bool double negation",
    left := "∀ b : Bool, b = true ∨ b = false",
    right := "∀ b : Bool, (!(!b)) = b",
    expected := "unrelated_true" },
  { id := "unr_09", category := "unrelated_true", note := "Int additive inverse vs Int successor bound",
    left := "∀ x : Int, x + (-x) = 0",
    right := "∀ x : Int, x ≤ x + 1",
    expected := "unrelated_true" },
  { id := "unr_10", category := "unrelated_true", note := "Redundant guard wrapping two unrelated truths",
    left := "∀ n : Nat, n > 5 → n + 0 = n",
    right := "∀ n : Nat, n > 5 → n * 1 = n",
    expected := "unrelated_true" },

  -- =========================================================================
  -- 7. MINIF2F-STYLE EXPANSION (+24 pairs -> 100 total!)
  -- =========================================================================
  -- miniF2F Equivalent (+4)
  { id := "mf_eq_17", category := "equivalent", note := "mathd_algebra_141: symmetric sum/product to sum of squares",
    left := "∀ a b : Int, a + b = 20 ∧ a * b = 64 → a ^ 2 + b ^ 2 = 272",
    right := "∀ x y : Int, y * x = 64 → x + y = 20 → 272 = y ^ 2 + x ^ 2",
    expected := "equivalent" },
  { id := "mf_eq_18", category := "equivalent", note := "mathd_algebra cubic identity with substituted linear condition",
    left := "∀ x y : Int, x - y = 4 ∧ x * y = 12 → x ^ 3 - y ^ 3 = 208",
    right := "∀ a b : Int, a = b + 4 → b * a = 12 → a ^ 3 - b ^ 3 = 208",
    expected := "equivalent" },
  { id := "mf_eq_19", category := "equivalent", note := "mathd_algebra 3-variable cyclic linear system",
    left := "∀ x y z : Int, x + y = 7 ∧ y + z = 9 ∧ z + x = 8 → x + y + z = 12",
    right := "∀ c b a : Int, a + b = 7 → b + c = 9 → c + a = 8 → c + b + a = 12",
    expected := "equivalent" },
  { id := "mf_eq_20", category := "equivalent", note := "mathd_numbertheory_229: modular linear congruence",
    left := "∀ n : Nat, n % 10 = 7 → (3 * n + 2) % 10 = 3",
    right := "∀ k : Nat, 7 = k % 10 → (2 + k * 3) % 10 = 3",
    expected := "equivalent" },

  -- miniF2F Left Subsumes Right (+4)
  { id := "mf_lsr_15", category := "left_subsumes", note := "LLM baked one root (2,3) into hypothesis instead of symmetric Vieta system",
    left := "∀ a b : Int, a + b = 5 ∧ a * b = 6 → a ^ 2 + b ^ 2 = 13",
    right := "∀ a b : Int, a = 2 ∧ b = 3 → a ^ 2 + b ^ 2 = 13",
    expected := "left_subsumes" },
  { id := "mf_lsr_16", category := "left_subsumes", note := "mathd_numbertheory: over-restricted mod 3 = 1 to mod 6 = 1",
    left := "∀ n : Nat, n % 3 = 1 → (2 * n + 1) % 3 = 0",
    right := "∀ n : Nat, n % 6 = 1 → (2 * n + 1) % 3 = 0",
    expected := "left_subsumes" },
  { id := "mf_lsr_17", category := "left_subsumes", note := "AMC linear system: exact product = 8 weakened to ≥ 8",
    left := "∀ x y : Int, x + y = 6 ∧ x - y = 2 → x * y = 8",
    right := "∀ x y : Int, x + y = 6 ∧ x - y = 2 → x * y ≥ 8",
    expected := "left_subsumes" },
  { id := "mf_lsr_18", category := "left_subsumes", note := "LLM added unnecessary Nat-style x ≥ y guard onto Int ring identity",
    left := "∀ x y : Int, (x + y) * (x - y) = x ^ 2 - y ^ 2",
    right := "∀ x y : Int, x ≥ y → (x + y) * (x - y) = x ^ 2 - y ^ 2",
    expected := "left_subsumes" },

  -- miniF2F Right Subsumes Left (+4)
  { id := "mf_rsl_15", category := "right_subsumes", note := "Nat binomial square with subtraction: forgot b ≤ a (fails at a=0, b=1)",
    left := "∀ a b : Nat, b ≤ a → (a - b) ^ 2 + 2 * a * b = a ^ 2 + b ^ 2",
    right := "∀ a b : Nat, (a - b) ^ 2 + 2 * a * b = a ^ 2 + b ^ 2",
    expected := "right_subsumes" },
  { id := "mf_rsl_16", category := "right_subsumes", note := "AMC midpoint integer division trap: forgot even sum guard",
    left := "∀ a b : Nat, (a + b) % 2 = 0 → 2 * ((a + b) / 2) = a + b",
    right := "∀ a b : Nat, 2 * ((a + b) / 2) = a + b",
    expected := "right_subsumes" },
  { id := "mf_rsl_17", category := "right_subsumes", note := "Dropped second equation x - y = 2 in linear system",
    left := "∀ x y : Int, x + y = 10 ∧ x - y = 2 → x = 6",
    right := "∀ x y : Int, x + y = 10 → x = 6",
    expected := "right_subsumes" },
  { id := "mf_rsl_18", category := "right_subsumes", note := "Dropped mod 6 = 3 to broader mod 2 = 1",
    left := "∀ n : Nat, n % 6 = 3 → n % 3 = 0",
    right := "∀ n : Nat, n % 2 = 1 → n % 3 = 0",
    expected := "right_subsumes" },

  -- miniF2F Vacuous (+4)
  { id := "mf_vac_11", category := "vacuous", note := "Inconsistent linear equations x + y = 4 ∧ 2x + 2y = 10",
    left := "∀ x y : Int, x + y = 4 ∧ x - y = 2 → x = 3",
    right := "∀ x y : Int, x + y = 4 ∧ 2 * x + 2 * y = 10 → x = 3",
    expected := "vacuous_right" },
  { id := "mf_vac_12", category := "vacuous", note := "Chinese Remainder Theorem parity contradiction n % 4 = 1 ∧ n % 6 = 2",
    left := "∀ n : Nat, n % 4 = 1 ∧ n % 6 = 3 → n % 12 = 9",
    right := "∀ n : Nat, n % 4 = 1 ∧ n % 6 = 2 → n % 12 = 9",
    expected := "vacuous_right" },
  { id := "mf_vac_13", category := "vacuous", note := "Linear upper bounds contradicting sum lower bound",
    left := "∀ x y : Int, x ≤ 4 ∧ y ≤ 5 → x + y ≤ 9",
    right := "∀ x y : Int, x ≤ 4 ∧ y ≤ 5 ∧ x + y ≥ 10 → x = y",
    expected := "vacuous_right" },
  { id := "mf_vac_14", category := "vacuous", note := "Impossible Nat quotient n < 4 ∧ n / 4 ≥ 1",
    left := "∀ n : Nat, n ≥ 4 → n / 4 ≥ 1",
    right := "∀ n : Nat, n < 4 ∧ n / 4 ≥ 1 → n = 4",
    expected := "vacuous_right" },

  -- miniF2F Incomparable (+4)
  { id := "mf_inc_13", category := "incomparable", note := "Sign error in Vieta sum of squares (+2ab instead of -2ab -> 37 vs 13)",
    left := "∀ a b : Int, a + b = 5 ∧ a * b = 6 → a ^ 2 + b ^ 2 = 13",
    right := "∀ a b : Int, a + b = 5 ∧ a * b = 6 → a ^ 2 + b ^ 2 = 37",
    expected := "incomparable" },
  { id := "mf_inc_14", category := "incomparable", note := "Wrong target remainder in modular arithmetic",
    left := "∀ n : Nat, n % 10 = 7 → (3 * n + 2) % 10 = 3",
    right := "∀ n : Nat, n % 10 = 7 → (3 * n + 2) % 10 = 1",
    expected := "incomparable" },
  { id := "mf_inc_15", category := "incomparable", note := "Difference of cubes sign error (- vs +)",
    left := "∀ x y : Int, (x - y) * (x ^ 2 + x * y + y ^ 2) = x ^ 3 - y ^ 3",
    right := "∀ x y : Int, (x - y) * (x ^ 2 + x * y + y ^ 2) = x ^ 3 + y ^ 3",
    expected := "incomparable" },
  { id := "mf_inc_16", category := "incomparable", note := "Swapped sum and product constants in Vieta hypotheses",
    left := "∀ a b : Int, a + b = 5 ∧ a * b = 6 → a ^ 2 + b ^ 2 = 13",
    right := "∀ a b : Int, a + b = 6 ∧ a * b = 5 → a ^ 2 + b ^ 2 = 13",
    expected := "incomparable" },

  -- miniF2F Unrelated True (+4)
  { id := "mf_unr_11", category := "unrelated_true", note := "Difference of squares vs Cube of sum on Int",
    left := "∀ a b : Int, (a + b) * (a - b) = a ^ 2 - b ^ 2",
    right := "∀ a b : Int, (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3",
    expected := "unrelated_true" },
  { id := "mf_unr_12", category := "unrelated_true", note := "Ground Gauss sum vs Fermat little theorem instance",
    left := "(1 : Nat) + 2 + 3 + 4 = 10",
    right := "(2 : Nat) ^ 5 % 5 = 2",
    expected := "unrelated_true" },
  { id := "mf_unr_13", category := "unrelated_true", note := "Int double negation vs Int zero multiplication",
    left := "∀ x : Int, -(-x) = x",
    right := "∀ x : Int, 0 * x = 0",
    expected := "unrelated_true" },
  { id := "mf_unr_14", category := "unrelated_true", note := "Singleton list reverse vs Option.some isSome",
    left := "∀ x : Nat, [x].reverse = [x]",
    right := "∀ x : Nat, (some x).isSome = true",
    expected := "unrelated_true" }
]

/-- Demo scenario: 6 LLM-generated candidates for "For any natural numbers a ≥ b, (a - b) + b = a". -/
def demoCandidateGroup : Array String := #[
  "∀ a b : Nat, b ≤ a → a - b + b = a",                 -- #0: Correct!
  "∀ x y : Nat, x ≥ y → y + (x - y) = x",               -- #1: Correct (equivalent reformulation!)
  "∀ m n : Nat, n ≤ m → (m - n) + n = m",               -- #2: Correct (equivalent rename!)
  "∀ a b : Nat, a - b + b = a",                         -- #3: Bug! Dropped `b ≤ a` (fails at a=0, b=1)
  "∀ a b : Nat, b < a → a - b + b = a",                 -- #4: Over-restricted `b < a` instead of `b ≤ a` (misses a=b)
  "∀ a b : Nat, a < b ∧ b ≤ a → a - b + b = a"          -- #5: Vacuous! Contradictory hypothesis `a < b ∧ b ≤ a`
]

structure PairEvalRecord where
  id : String
  category : String
  note : String
  expected : String
  actual : Verdict
  passed : Bool
  falsePositiveEquiv : Bool
  hasWitness : Bool
  elapsedMs : Nat
  explanation : String
  deriving Inhabited

instance : ToJson PairEvalRecord where
  toJson r := Json.mkObj [
    ("id", toJson r.id),
    ("category", toJson r.category),
    ("note", toJson r.note),
    ("expected", toJson r.expected),
    ("actual", toJson r.actual),
    ("passed", toJson r.passed),
    ("falsePositiveEquiv", toJson r.falsePositiveEquiv),
    ("hasWitness", toJson r.hasWitness),
    ("elapsedMs", toJson r.elapsedMs),
    ("explanation", toJson r.explanation)
  ]

/-- Run the full 101-pair Pilot Benchmark Suite and return detailed records. -/
def runPilotBenchmark : TermElabM (Array PairEvalRecord) := do
  let mut records : Array PairEvalRecord := #[]
  for pair in pilotBenchmarkPairs do
    let res ← withCurrHeartbeats (compareStmtStrings pair.left pair.right)
    let ok := verdictMatches res pair.expected
    let fpEquiv := (pair.category != "equivalent") && (res.verdict == .equivalent)
    records := records.push {
      id := pair.id
      category := pair.category
      note := pair.note
      expected := pair.expected
      actual := res.verdict
      passed := ok
      falsePositiveEquiv := fpEquiv
      hasWitness := !res.witnesses.isEmpty
      elapsedMs := res.elapsedMs
      explanation := res.explanation
    }
  return records

end LeanStatDiff
