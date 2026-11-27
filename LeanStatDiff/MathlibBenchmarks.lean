import Lean
import LeanStatDiff.Types
import LeanStatDiff.Engine
import LeanStatDiff.Cluster
import LeanStatDiff.Benchmarks

namespace LeanStatDiff

open Lean Meta Elab Term

/--
61 Hard Mathlib Benchmark Pairs (`v0.3`) drawn from `ProofNet` (Rudin, Herstein, Artin,
Dummit-Foote, Munkres, Shakarchi, Ireland-Rosen) and `miniF2F-lean4` (`aime`, `amc12`, `algebra_*`):
  - Domain 1 (`algebra_typeclass`, 12 pairs): Group/CommGroup, Ring/CommRing/Field/IsDomain/Nontrivial, Topology/Metric
  - Domain 2 (`junk_values`, 14 pairs): Division by 0 on ℝ, `Real.sqrt`, `Real.log`, `Real.exp`, `Nat.choose`, `Complex.I`, `Irrational`
  - Domain 3 (`big_operators`, 10 pairs): `Finset.sum` (`∑`), `Finset.prod` (`∏`), `Finset.range` off-by-one, empty `Finset`
  - Domain 4 (`analysis_topology`, 15 pairs): `StrictMono`/`Monotone`, `Set.InjOn`, `Continuous`/`Differentiable`, `IsPreconnected`, Cauchy-Schwarz, AM-GM
  - Domain 5 (`number_theory`, 10 pairs): `Nat.Prime`, `Nat.Coprime` vs non-divisibility, Euclid's lemma, Fermat's Little Theorem, `ModEq`
-/
def mathlibBenchmarkPairs : Array BenchmarkPair := #[
  -- =========================================================================
  -- 1. ABSTRACT ALGEBRA & TYPECLASS HIERARCHIES (12 pairs — ProofNet style)
  -- =========================================================================
  { id := "ml_alg_01", category := "left_subsumes", note := "Group anti-involution over-restricted from [Group G] to [CommGroup G]",
    left := "∀ {G : Type*} [Group G] (a b : G), (a * b)⁻¹ = b⁻¹ * a⁻¹",
    right := "∀ {G : Type*} [CommGroup G] (a b : G), (a * b)⁻¹ = b⁻¹ * a⁻¹",
    expected := "left_subsumes" },
  { id := "ml_alg_02", category := "right_subsumes", note := "Herstein: (ab)^2 = a^2 b^2 dropped CommGroup to Group (refuted in S_3!)",
    left := "∀ {G : Type*} [CommGroup G] (a b : G), (a * b) ^ 2 = a ^ 2 * b ^ 2",
    right := "∀ {G : Type*} [Group G] (a b : G), (a * b) ^ 2 = a ^ 2 * b ^ 2",
    expected := "right_subsumes" },
  { id := "ml_alg_03", category := "right_subsumes", note := "Dummit-Foote: zero-product property dropped [IsDomain R] (refuted in ZMod 6!)",
    left := "∀ {R : Type*} [CommRing R] [IsDomain R] (a b : R), a * b = 0 → a = 0 ∨ b = 0",
    right := "∀ {R : Type*} [CommRing R] (a b : R), a * b = 0 → a = 0 ∨ b = 0",
    expected := "right_subsumes" },
  { id := "ml_alg_04", category := "left_subsumes", note := "Right distributivity over-restricted from [Ring R] to [Field R]",
    left := "∀ {R : Type*} [Ring R] (a b c : R), (a + b) * c = a * c + b * c",
    right := "∀ {R : Type*} [Field R] (a b c : R), (a + b) * c = a * c + b * c",
    expected := "left_subsumes" },
  { id := "ml_alg_05", category := "right_subsumes", note := "Forgot [Nontrivial R] in 0 ≠ 1 (refuted in zero ring ZMod 1!)",
    left := "∀ {R : Type*} [Ring R] [Nontrivial R], (0 : R) ≠ 1",
    right := "∀ {R : Type*} [Ring R], (0 : R) ≠ 1",
    expected := "right_subsumes" },
  { id := "ml_alg_06", category := "equivalent", note := "Herstein 2.1.18: order-2 element a^2 = 1 vs a * a = 1 -> a = a⁻¹",
    left := "∀ {G : Type*} [Group G] (a : G), a ≠ 1 ∧ a ^ 2 = 1 → a = a⁻¹",
    right := "∀ {H : Type*} [Group H] (x : H), x * x = 1 → x ≠ 1 → x⁻¹ = x",
    expected := "equivalent" },
  { id := "ml_alg_07", category := "incomparable", note := "Non-abelian inverse order bug: (ab)⁻¹ = a⁻¹ b⁻¹ vs b⁻¹ a⁻¹ (witness in S_3)",
    left := "∀ {G : Type*} [Group G] (a b : G), (a * b)⁻¹ = b⁻¹ * a⁻¹",
    right := "∀ {G : Type*} [Group G] (a b : G), (a * b)⁻¹ = a⁻¹ * b⁻¹",
    expected := "incomparable" },
  { id := "ml_alg_08", category := "equivalent", note := "Dummit-Foote: Int.ModEq [ZMOD n] vs % equality",
    left := "∀ (n a b : ℤ), a ≡ b [ZMOD n] → a + n ≡ b [ZMOD n]",
    right := "∀ (m x y : ℤ), x % m = y % m → (x + m) % m = y % m",
    expected := "equivalent" },
  { id := "ml_alg_09", category := "equivalent", note := "Artin: group conjugation g * a * g⁻¹ = b <-> g * a = b * g",
    left := "∀ {G : Type*} [Group G] (g a b : G), g * a * g⁻¹ = b → g * a = b * g",
    right := "∀ {H : Type*} [Group H] (u x y : H), y = u * x * u⁻¹ → u * x = y * u",
    expected := "equivalent" },
  { id := "ml_alg_10", category := "left_subsumes", note := "Munkres: open intersection over-restricted from TopologicalSpace to MetricSpace",
    left := "∀ {X : Type*} [TopologicalSpace X] (A B : Set X), IsOpen A ∧ IsOpen B → IsOpen (A ∩ B)",
    right := "∀ {X : Type*} [MetricSpace X] (A B : Set X), IsOpen A ∧ IsOpen B → IsOpen (A ∩ B)",
    expected := "left_subsumes" },
  { id := "ml_alg_11", category := "right_subsumes", note := "Reduced/domain nilpotent a^2 = 0 -> a = 0 dropped [IsDomain R] (refuted in ZMod 4!)",
    left := "∀ {R : Type*} [CommRing R] [IsDomain R] (a : R), a ^ 2 = 0 → a = 0",
    right := "∀ {R : Type*} [CommRing R] (a : R), a ^ 2 = 0 → a = 0",
    expected := "right_subsumes" },
  { id := "ml_alg_12", category := "unrelated_true", note := "Distinct group axioms: left identity vs right inverse",
    left := "∀ {G : Type*} [Group G] (a : G), 1 * a = a",
    right := "∀ {G : Type*} [Group G] (a : G), a * a⁻¹ = 1",
    expected := "unrelated_true" },

  -- =========================================================================
  -- 2. MATHLIB JUNK-VALUE & DOMAIN TRAPS (14 pairs — miniF2F / ProofNet)
  -- =========================================================================
  { id := "ml_junk_01", category := "equivalent", note := "aime_1983_p1: 0 ≤ w vs 0 < w equivalent under Real.log w / Real.log x = 24 (since log 0 = 0)",
    left := "∀ (x w : ℕ), 1 < x ∧ 0 ≤ w ∧ Real.log w / Real.log x = 24 → w ≠ 1",
    right := "∀ (x w : ℕ), 1 < x ∧ 0 < w ∧ Real.log w / Real.log x = 24 → w ≠ 1",
    expected := "equivalent" },
  { id := "ml_junk_02", category := "right_subsumes", note := "miniF2F algebra_9onxpypz: relaxing 0 < x to 0 ≤ x fails at (1,0,0) due to 2/0 = 0!",
    left := "∀ (x y z : ℝ), 0 < x ∧ 0 < y ∧ 0 < z → 9 / (x + y + z) ≤ 2 / (x + y) + 2 / (y + z) + 2 / (z + x)",
    right := "∀ (x y z : ℝ), 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z → 9 / (x + y + z) ≤ 2 / (x + y) + 2 / (y + z) + 2 / (z + x)",
    expected := "right_subsumes" },
  { id := "ml_junk_03", category := "right_subsumes", note := "miniF2F algebra_bleqa: dropping b ≤ a fails at a=1, b=4",
    left := "∀ (a b : ℝ), 0 < a ∧ 0 < b ∧ b ≤ a → (a + b) / 2 - Real.sqrt (a * b) ≤ (a - b) ^ 2 / (8 * b)",
    right := "∀ (a b : ℝ), 0 < a ∧ 0 < b → (a + b) / 2 - Real.sqrt (a * b) ≤ (a - b) ^ 2 / (8 * b)",
    expected := "right_subsumes" },
  { id := "ml_junk_04", category := "right_subsumes", note := "Real.sqrt negative junk trap: (sqrt x)^2 = x fails at x = -1",
    left := "∀ x : ℝ, 0 ≤ x → (Real.sqrt x) ^ 2 = x",
    right := "∀ x : ℝ, (Real.sqrt x) ^ 2 = x",
    expected := "right_subsumes" },
  { id := "ml_junk_05", category := "incomparable", note := "sqrt(x^2) = |x| vs sqrt(x^2) = x (fails at x = -1)",
    left := "∀ x : ℝ, Real.sqrt (x ^ 2) = |x|",
    right := "∀ x : ℝ, Real.sqrt (x ^ 2) = x",
    expected := "incomparable" },
  { id := "ml_junk_06", category := "right_subsumes", note := "Real division cancellation x/z = y/z -> x = y forgot z ≠ 0 (0/0 = 1/0 = 0!)",
    left := "∀ x y z : ℝ, z ≠ 0 ∧ x / z = y / z → x = y",
    right := "∀ x y z : ℝ, x / z = y / z → x = y",
    expected := "right_subsumes" },
  { id := "ml_junk_07", category := "right_subsumes", note := "Field inverse x * x⁻¹ = 1 forgot x ≠ 0 (0 * 0⁻¹ = 0)",
    left := "∀ x : ℝ, x ≠ 0 → x * x⁻¹ = 1",
    right := "∀ x : ℝ, x * x⁻¹ = 1",
    expected := "right_subsumes" },
  { id := "ml_junk_08", category := "right_subsumes", note := "Real.exp (Real.log x) = x forgot 0 < x (fails at x = 0: exp 0 = 1 ≠ 0)",
    left := "∀ x : ℝ, 0 < x → Real.exp (Real.log x) = x",
    right := "∀ x : ℝ, Real.exp (Real.log x) = x",
    expected := "right_subsumes" },
  { id := "ml_junk_09", category := "right_subsumes", note := "Nat.choose out-of-range junk: choose n k ≥ 1 forgot k ≤ n (choose 0 1 = 0)",
    left := "∀ n k : ℕ, k ≤ n → Nat.choose n k ≥ 1",
    right := "∀ n k : ℕ, Nat.choose n k ≥ 1",
    expected := "right_subsumes" },
  { id := "ml_junk_10", category := "right_subsumes", note := "Porting Nat bound x > 0 -> x^2 ≥ x onto ℝ fails at x = 1/2",
    left := "∀ x : ℝ, x ≥ 1 → x ^ 2 ≥ x",
    right := "∀ x : ℝ, x > 0 → x ^ 2 ≥ x",
    expected := "right_subsumes" },
  { id := "ml_junk_11", category := "right_subsumes", note := "Complex square real part ≥ 0 forgot z.im = 0 (fails at z = I)",
    left := "∀ z : ℂ, z.im = 0 → (z ^ 2).re ≥ 0",
    right := "∀ z : ℂ, (z ^ 2).re ≥ 0",
    expected := "right_subsumes" },
  { id := "ml_junk_12", category := "vacuous", note := "Real.sqrt x < 0 is impossible in Mathlib even for negative x!",
    left := "∀ x : ℝ, Real.sqrt x > 0 → x > 0",
    right := "∀ x : ℝ, Real.sqrt x < 0 → x < 0",
    expected := "vacuous_right" },
  { id := "ml_junk_13", category := "right_subsumes", note := "Rudin 1.1b (ProofNet): Irrational (x * y) dropped y ≠ 0 (fails at sqrt 2, 0)",
    left := "∀ (x : ℝ) (y : ℚ), y ≠ 0 ∧ Irrational x → Irrational (x * y)",
    right := "∀ (x : ℝ) (y : ℚ), Irrational x → Irrational (x * y)",
    expected := "right_subsumes" },
  { id := "ml_junk_14", category := "vacuous", note := "Sum of real squares strictly negative is vacuous",
    left := "∀ x y : ℝ, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0",
    right := "∀ x y : ℝ, x ^ 2 + y ^ 2 < 0 → x = y",
    expected := "vacuous_right" },

  -- =========================================================================
  -- 3. BIG OPERATORS (`∑`, `∏`, `Finset.range`, `Finset.Icc`) (10 pairs)
  -- =========================================================================
  { id := "ml_sum_01", category := "incomparable", note := "Finset.range n is 0..n-1 (off-by-one Gauss sum bug!)",
    left := "∀ n : ℕ, 2 * (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1)",
    right := "∀ n : ℕ, 2 * (∑ i ∈ Finset.range n, i) = n * (n + 1)",
    expected := "incomparable" },
  { id := "ml_sum_02", category := "right_subsumes", note := "Forgot s.Nonempty in positive Finset sum (fails at s = ∅!)",
    left := "∀ (s : Finset ℕ), s.Nonempty ∧ (∀ x ∈ s, x ≥ 1) → (∑ x ∈ s, x) ≥ 1",
    right := "∀ (s : Finset ℕ), (∀ x ∈ s, x ≥ 1) → (∑ x ∈ s, x) ≥ 1",
    expected := "right_subsumes" },
  { id := "ml_sum_03", category := "incomparable", note := "Factorial product over range n includes 0 and collapses to 0!",
    left := "∀ n : ℕ, n ≥ 1 → (∏ i ∈ Finset.range n, (i + 1)) ≥ 1",
    right := "∀ n : ℕ, n ≥ 1 → (∏ i ∈ Finset.range n, i) ≥ 1",
    expected := "incomparable" },
  { id := "ml_sum_04", category := "equivalent", note := "Linearity of Finset.sum over ℝ",
    left := "∀ (f g : ℕ → ℝ) (s : Finset ℕ), (∑ i ∈ s, (f i + g i)) ≥ 1 → (∑ i ∈ s, f i) + (∑ i ∈ s, g i) ≥ 1",
    right := "∀ (u v : ℕ → ℝ) (t : Finset ℕ), 1 ≤ (∑ k ∈ t, u k) + (∑ k ∈ t, v k) → 1 ≤ ∑ k ∈ t, (v k + u k)",
    expected := "equivalent" },
  { id := "ml_sum_05", category := "right_subsumes", note := "Sum of squares ≤ square of sum tightened to = (overshot, witness s = {1, 2})",
    left := "∀ (s : Finset ℕ), (∑ i ∈ s, i ^ 2) ≤ (∑ i ∈ s, i) ^ 2",
    right := "∀ (s : Finset ℕ), (∑ i ∈ s, i ^ 2) = (∑ i ∈ s, i) ^ 2",
    expected := "right_subsumes" },
  { id := "ml_sum_06", category := "left_subsumes", note := "Over-restricted s.card ≥ 1 to s.card ≥ 2 (witness s = {1})",
    left := "∀ (s : Finset ℕ), s.card ≥ 1 ∧ (∀ x ∈ s, x ≥ 1) → (∑ x ∈ s, x) ≥ 1",
    right := "∀ (s : Finset ℕ), s.card ≥ 2 ∧ (∀ x ∈ s, x ≥ 1) → (∑ x ∈ s, x) ≥ 1",
    expected := "left_subsumes" },
  { id := "ml_sum_07", category := "equivalent", note := "Finset.Nonempty vs 1 ≤ Finset.card",
    left := "∀ (s : Finset ℕ), s.Nonempty → (∑ x ∈ s, (x + 1)) ≥ 1",
    right := "∀ (t : Finset ℕ), 1 ≤ t.card → 1 ≤ ∑ k ∈ t, (1 + k)",
    expected := "equivalent" },
  { id := "ml_sum_08", category := "vacuous", note := "Contradictory empty Finset with card ≥ 1",
    left := "∀ (s : Finset ℕ), s = ∅ → (∑ x ∈ s, x) = 0",
    right := "∀ (s : Finset ℕ), s = ∅ ∧ s.card ≥ 1 → (∑ x ∈ s, x) = 42",
    expected := "vacuous_right" },
  { id := "ml_sum_09", category := "equivalent", note := "Closed interval Finset.Icc 1 n vs half-open Finset.Ico 1 (n + 1)",
    left := "∀ (f : ℕ → ℝ) (n : ℕ), (∑ i ∈ Finset.Icc 1 n, f i) ≠ 0 → 1 ≤ n",
    right := "∀ (g : ℕ → ℝ) (m : ℕ), ¬((∑ k ∈ Finset.Ico 1 (m + 1), g k) = 0) → m ≥ 1",
    expected := "equivalent" },
  { id := "ml_sum_10", category := "unrelated_true", note := "Empty Finset sum = 0 vs Empty Finset product = 1",
    left := "(∑ i ∈ (∅ : Finset ℕ), i) = 0",
    right := "(∏ i ∈ (∅ : Finset ℕ), i) = 1",
    expected := "unrelated_true" },

  -- =========================================================================
  -- 4. REAL/COMPLEX ANALYSIS & TOPOLOGY (14 pairs — Rudin / Shakarchi / miniF2F)
  -- =========================================================================
  { id := "ml_ana_01", category := "right_subsumes", note := "StrictMono -> Injective weakened to Monotone -> Injective (fails on const 0)",
    left := "∀ (f : ℝ → ℝ), StrictMono f → Function.Injective f",
    right := "∀ (f : ℝ → ℝ), Monotone f → Function.Injective f",
    expected := "right_subsumes" },
  { id := "ml_ana_02", category := "right_subsumes", note := "Global Injective vs Set.InjOn [0, ∞): weakened Pre and sharpened Conc -> overshoots and fails on x^2",
    left := "∀ (f : ℝ → ℝ), Function.Injective f → Set.InjOn f (Set.Ici 0)",
    right := "∀ (f : ℝ → ℝ), Set.InjOn f (Set.Ici 0) → Function.Injective f",
    expected := "right_subsumes" },
  { id := "ml_ana_03", category := "left_subsumes", note := "AM-GM on ℝ over-restricted from 0 ≤ a,b to 0 < a,b",
    left := "∀ a b : ℝ, 0 ≤ a ∧ 0 ≤ b → 4 * a * b ≤ (a + b) ^ 2",
    right := "∀ a b : ℝ, 0 < a ∧ 0 < b → 4 * a * b ≤ (a + b) ^ 2",
    expected := "left_subsumes" },
  { id := "ml_ana_04", category := "equivalent", note := "Unit-sphere 2D Cauchy-Schwarz reformulation",
    left := "∀ (a b c d : ℝ), a ^ 2 + b ^ 2 = 1 ∧ c ^ 2 + d ^ 2 = 1 → (a * c + b * d) ^ 2 ≤ 1",
    right := "∀ (x y u v : ℝ), 1 = u ^ 2 + v ^ 2 → x ^ 2 + y ^ 2 = 1 → (x * u + y * v) ^ 2 ≤ 1",
    expected := "equivalent" },
  { id := "ml_ana_05", category := "equivalent", note := "Rudin 1.1a (ProofNet): Irrational (x + y) vs contrapositive with permuted binders",
    left := "∀ (x : ℝ) (y : ℚ), Irrational x → Irrational (x + y)",
    right := "∀ (q : ℚ) (r : ℝ), ¬Irrational (r + q) → ¬Irrational r",
    expected := "equivalent" },
  { id := "ml_ana_06", category := "incomparable", note := "Complex real-part vs imaginary-part hypotheses (Shakarchi 1.13a vs 1.13b pattern)",
    left := "∀ (z w : ℂ), z.re = w.re → (z + w).re = 2 * z.re",
    right := "∀ (z w : ℂ), z.im = w.im → (z + w).im = 2 * z.im",
    expected := "incomparable" },
  { id := "ml_ana_07", category := "right_subsumes", note := "ProofNet Shakarchi 1.13a bug: dropping IsPreconnected on open differentiable domain!",
    left := "∀ (f : ℝ → ℝ) (s : Set ℝ), IsOpen s ∧ IsPreconnected s ∧ DifferentiableOn ℝ f s ∧ (∀ x ∈ s, deriv f x = 0) → ∀ a ∈ s, ∀ b ∈ s, f a = f b",
    right := "∀ (f : ℝ → ℝ) (s : Set ℝ), IsOpen s ∧ DifferentiableOn ℝ f s ∧ (∀ x ∈ s, deriv f x = 0) → ∀ a ∈ s, ∀ b ∈ s, f a = f b",
    expected := "right_subsumes" },
  { id := "ml_ana_08", category := "equivalent", note := "miniF2F aime_1983_p2: absolute value piecewise lower bound",
    left := "∀ (x p : ℝ), 0 < p ∧ p < 15 ∧ p ≤ x ∧ x ≤ 15 → 15 ≤ |x - p| + |x - 15| + |x - p - 15|",
    right := "∀ (t q : ℝ), 0 < q → q < 15 → q ≤ t → t ≤ 15 → |t - q| + |t - 15| + |t - q - 15| ≥ 15",
    expected := "equivalent" },
  { id := "ml_ana_09", category := "left_subsumes", note := "miniF2F algebra_sqineq_unitcircatbpabsamblt1 weakened bound ≤ 1 to ≤ 2",
    left := "∀ (a b : ℝ), a ^ 2 + b ^ 2 = 1 → a * b + |a - b| ≤ 1",
    right := "∀ (a b : ℝ), a ^ 2 + b ^ 2 = 1 → a * b + |a - b| ≤ 2",
    expected := "left_subsumes" },
  { id := "ml_ana_10", category := "vacuous", note := "aime_1983_p2 with contradictory interval bounds p < 15 ≤ x < p",
    left := "∀ (x p : ℝ), 0 < p ∧ p < 15 ∧ p ≤ x ∧ x ≤ 15 → 15 ≤ |x - p| + |x - 15| + |x - p - 15|",
    right := "∀ (x p : ℝ), 0 < p ∧ p < 15 ∧ 15 ≤ x ∧ x < p → 15 ≤ |x - p| + |x - 15| + |x - p - 15|",
    expected := "vacuous_right" },
  { id := "ml_ana_11", category := "equivalent", note := "Complex unit circle z.re^2 + z.im^2 = 1 vs Complex.normSq z = 1",
    left := "∀ z : ℂ, z.re ^ 2 + z.im ^ 2 = 1 → z ≠ 0",
    right := "∀ w : ℂ, Complex.normSq w = 1 → ¬(w = 0)",
    expected := "equivalent" },
  { id := "ml_ana_12", category := "incomparable", note := "Real triangle inequality vs reverse inequality fallacy",
    left := "∀ a b : ℝ, |a + b| ≤ |a| + |b|",
    right := "∀ a b : ℝ, |a - b| ≥ |a| + |b|",
    expected := "incomparable" },
  { id := "ml_ana_13", category := "left_subsumes", note := "Continuous hypothesis over-restricted to Differentiable ℝ",
    left := "∀ (f : ℝ → ℝ), Continuous f → Continuous (fun x => f x + 1)",
    right := "∀ (f : ℝ → ℝ), Differentiable ℝ f → Continuous (fun x => f x + 1)",
    expected := "left_subsumes" },
  { id := "ml_ana_14", category := "unrelated_true", note := "Complex I^2 = -1 vs Real square non-negativity",
    left := "(Complex.I : ℂ) ^ 2 = -1",
    right := "∀ x : ℝ, 0 ≤ x ^ 2",
    expected := "unrelated_true" },
  { id := "ml_ana_15", category := "incomparable", note := "Disjoint half-line injectivity domains Set.Ici 0 vs Set.Iic 0",
    left := "∀ (f : ℝ → ℝ), Set.InjOn f (Set.Ici 0) → f 1 ≠ f 2",
    right := "∀ (f : ℝ → ℝ), Set.InjOn f (Set.Iic 0) → f (-1) ≠ f (-2)",
    expected := "incomparable" },

  -- =========================================================================
  -- 5. NUMBER THEORY (10 pairs — Nat.Prime, Nat.Coprime, ModEq, Fermat/Euclid)
  -- =========================================================================
  { id := "ml_nt_01", category := "right_subsumes", note := "Every prime > 2 is odd vs forgot p > 2 (refuted at p = 2!)",
    left := "∀ p : ℕ, Nat.Prime p ∧ p > 2 → Odd p",
    right := "∀ p : ℕ, Nat.Prime p → Odd p",
    expected := "right_subsumes" },
  { id := "ml_nt_02", category := "incomparable", note := "Nat.Coprime vs naive mutual non-divisibility (refuted at a=4, b=6!)",
    left := "∀ a b : ℕ, a > 1 ∧ b > 1 ∧ Nat.Coprime a b → ¬(a ∣ b) ∧ ¬(b ∣ a)",
    right := "∀ a b : ℕ, a > 1 ∧ b > 1 ∧ ¬(a ∣ b) ∧ ¬(b ∣ a) → Nat.Coprime a b",
    expected := "incomparable" },
  { id := "ml_nt_03", category := "right_subsumes", note := "Euclid's lemma p | ab -> p | a ∨ p | b dropped Nat.Prime p (fails at p=4, a=2, b=2)",
    left := "∀ p a b : ℕ, Nat.Prime p ∧ p ∣ a * b → p ∣ a ∨ p ∣ b",
    right := "∀ p a b : ℕ, p > 1 ∧ p ∣ a * b → p ∣ a ∨ p ∣ b",
    expected := "right_subsumes" },
  { id := "ml_nt_04", category := "equivalent", note := "Nat.ModEq [MOD n] vs % remainder equality",
    left := "∀ n a b : ℕ, a ≡ b [MOD n] → a + n ≡ b [MOD n]",
    right := "∀ m x y : ℕ, x % m = y % m → (x + m) % m = y % m",
    expected := "equivalent" },
  { id := "ml_nt_05", category := "incomparable", note := "Prime > 2 -> Odd vs converse Odd > 2 -> Prime (fails at n = 9!)",
    left := "∀ n : ℕ, Nat.Prime n ∧ n > 2 → Odd n",
    right := "∀ n : ℕ, Odd n ∧ n > 2 → Nat.Prime n",
    expected := "incomparable" },
  { id := "ml_nt_06", category := "left_subsumes", note := "amc12_2000_p12 over-restricted from ℕ (allowing 0) to positive integers",
    left := "∀ a m c : ℕ, a + m + c = 12 → a * m * c + a * m + m * c + a * c ≤ 112",
    right := "∀ a m c : ℕ, a > 0 ∧ m > 0 ∧ c > 0 ∧ a + m + c = 12 → a * m * c + a * m + m * c + a * c ≤ 112",
    expected := "left_subsumes" },
  { id := "ml_nt_07", category := "vacuous", note := "Even prime strictly greater than 2 is vacuous!",
    left := "∀ p : ℕ, Nat.Prime p ∧ Even p → p = 2",
    right := "∀ p : ℕ, Nat.Prime p ∧ p > 2 ∧ Even p → p = 4",
    expected := "vacuous_right" },
  { id := "ml_nt_08", category := "equivalent", note := "Nat.Coprime symmetry vs Nat.gcd = 1 symmetry",
    left := "∀ a b : ℕ, Nat.Coprime a b → Nat.Coprime b a",
    right := "∀ x y : ℕ, Nat.gcd x y = 1 → 1 = Nat.gcd y x",
    expected := "equivalent" },
  { id := "ml_nt_09", category := "right_subsumes", note := "Fermat's Little Theorem a^p ≡ a [MOD p] dropped Nat.Prime p (fails at p=4, a=2)",
    left := "∀ p a : ℕ, Nat.Prime p → a ^ p ≡ a [MOD p]",
    right := "∀ p a : ℕ, p ≥ 2 → a ^ p ≡ a [MOD p]",
    expected := "right_subsumes" },
  { id := "ml_nt_10", category := "unrelated_true", note := "Nat.Prime 2 vs Nat.Coprime 3 5",
    left := "Nat.Prime 2",
    right := "Nat.Coprime 3 5",
    expected := "unrelated_true" }
]

/-- Mathlib Multi-Candidate Clustering Demo: 5 LLM translations of "In an integral domain, if ab = 0 then a = 0 or b = 0". -/
def mathlibAlgebraClusterDemo : Array String := #[
  "∀ {R : Type*} [CommRing R] [IsDomain R] (a b : R), a * b = 0 → a = 0 ∨ b = 0",          -- #0: Ground truth
  "∀ {A : Type*} [CommRing A] [IsDomain A] (x y : A), x ≠ 0 ∧ y ≠ 0 → x * y ≠ 0",          -- #1: Contrapositive (Equivalent!)
  "∀ {R : Type*} [Field R] (a b : R), a * b = 0 → a = 0 ∨ b = 0",                          -- #2: Over-restricted to [Field R]
  "∀ {R : Type*} [CommRing R] (a b : R), a * b = 0 → a = 0 ∨ b = 0",                       -- #3: Forgot [IsDomain R] (fails in ZMod 6: 2*3=0!)
  "∀ {R : Type*} [CommRing R] [IsDomain R] (a b : R), a * b = 0 ∧ a ≠ 0 ∧ b ≠ 0 → a = b"   -- #4: Vacuous! Contradicts domain property!
]

/-- Run the 60-pair Mathlib Benchmark Suite. -/
def runMathlibBenchmark : TermElabM (Array PairEvalRecord) := do
  let mut records : Array PairEvalRecord := #[]
  let total := mathlibBenchmarkPairs.size
  for idx in [0:total] do
    let pair := mathlibBenchmarkPairs[idx]!
    let resOpt ← tryCatchRuntimeEx
      (withAmpleHeartbeats do
          pure (some (← compareStmtStrings pair.left pair.right)))
      (fun ex => do
        let msg ← ex.toMessageData.toString
        return some {
          leftStmt := pair.left, rightStmt := pair.right, verdict := .unknown,
          method := "exception", explanation := s!"Exception: {msg}", witnesses := #[],
          leftSanity := default, rightSanity := default, componentDiff := none, elapsedMs := 0
        })
    let res := resOpt.getD default
    let ok := verdictMatches res pair.expected
    let mark := if ok then "PASS" else "DIFF"
    IO.eprintln s!"[{idx + 1}/{total}] {pair.id} ({mark}): {res.verdict} / {res.contractRel} ({res.elapsedMs} ms)"
    (← IO.getStderr).flush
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
