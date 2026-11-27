import LeanStatDiff

open LeanStatDiff
open scoped BigOperators Topology

-- 1. Abstract Algebra (Herstein): Dropping [CommGroup G] to [Group G] in (ab)² = a²b²
--    Automatically synthesizes a counterexample in the non-abelian symmetric group S₃!
#stat_diff
  (∀ {G : Type*} [CommGroup G] (a b : G), (a * b) ^ 2 = a ^ 2 * b ^ 2)
  vs
  (∀ {G : Type*} [Group G] (a b : G), (a * b) ^ 2 = a ^ 2 * b ^ 2)

-- 2. Ring Theory (Dummit-Foote): Dropping [IsDomain R] vs over-restricting to [Field R]
--    Catches zero divisors 2 * 3 = 0 in ZMod 6!
#stat_diff
  (∀ {R : Type*} [CommRing R] [IsDomain R] (a b : R), a * b = 0 → a = 0 ∨ b = 0)
  vs
  (∀ {R : Type*} [CommRing R] (a b : R), a * b = 0 → a = 0 ∨ b = 0)

-- 3. Olympiad Inequality + Mathlib Division-by-Zero Junk Trap (`miniF2F` algebra_9onxpypz)
--    Relaxing `0 < x,y,z` to `0 ≤ x,y,z` silently breaks at (1, 0, 0) because `2 / 0 = 0` in Mathlib!
#stat_diff
  (∀ (x y z : ℝ), 0 < x ∧ 0 < y ∧ 0 < z → 9 / (x + y + z) ≤ 2 / (x + y) + 2 / (y + z) + 2 / (z + x))
  vs
  (∀ (x y z : ℝ), 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z → 9 / (x + y + z) ≤ 2 / (x + y) + 2 / (y + z) + 2 / (z + x))

-- 4. Subtle Log Domain Equivalence (`miniF2F` aime_1983_p1):
--    Why `0 ≤ w` and `0 < w` are actually EQUIVALENT here: at `w = 0`, `Real.log 0 = 0`, contradicting `= 24`!
#stat_diff
  (∀ (x w : ℕ), 1 < x ∧ 0 ≤ w ∧ Real.log w / Real.log x = 24 → w ≠ 1)
  vs
  (∀ (x w : ℕ), 1 < x ∧ 0 < w ∧ Real.log w / Real.log x = 24 → w ≠ 1)

-- 5. Mathlib `Finset.range n` Off-By-One Trap (`range n` is `{0..n-1}`, NOT `{1..n}`)
#stat_diff
  (∀ n : ℕ, 2 * (∑ i ∈ Finset.range (n + 1), i) = n * (n + 1))
  vs
  (∀ n : ℕ, 2 * (∑ i ∈ Finset.range n, i) = n * (n + 1))

-- 6. Real Analysis (`ProofNet` Shakarchi 1.13a Bug): Missing `IsPreconnected` on open differentiable domain!
axiom const_on_open_connected (f : ℝ → ℝ) (s : Set ℝ)
    (hs : IsOpen s) (hc : IsPreconnected s) (hd : DifferentiableOn ℝ f s) (hf : ∀ x ∈ s, deriv f x = 0) :
    ∀ a ∈ s, ∀ b ∈ s, f a = f b

axiom const_on_open_buggy (f : ℝ → ℝ) (s : Set ℝ)
    (hs : IsOpen s) (hd : DifferentiableOn ℝ f s) (hf : ∀ x ∈ s, deriv f x = 0) :
    ∀ a ∈ s, ∀ b ∈ s, f a = f b

#stat_diff_decl const_on_open_connected const_on_open_buggy

-- 7. Cedar `neverErrors` Junk-Value Hazard & Quantifier Order Diagnostics (`v0.3`)
#stat_sanity (∀ x y : ℝ, x / y = 0 → x = 0)
#stat_sanity (∀ a b : ℕ, a - b = 0 → a = b)
#stat_diff (∀ x : ℕ, ∃ y : ℕ, y > x) vs (∃ y : ℕ, ∀ x : ℕ, y > x)

-- 8. Language-Level CIC Normalization, EUF Abstraction, Unseen User Defs & Inductive Counterexamples (`v2.0`)
def MyCustomRel (a b : ℤ) : Prop := a + b = 0
inductive TrafficLight where | red | yellow | green deriving DecidableEq

#stat_diff (∀ (x : {r : ℝ // 0 < r}), 0 < x.1 ^ 2) vs (∀ (r : ℝ), 0 < r → 0 < r ^ 2)
#stat_diff (∀ x : ℝ, x > 0 → Real.exp x ≥ 1 + x + x ^ 2 / 2) vs (∀ x : ℝ, x > 0 → Real.exp x ≥ 1 + x)
#stat_diff (∀ x y : ℤ, MyCustomRel x y → 2 * x + 2 * y = 0) vs (∀ x y : ℤ, y = -x → 2 * x + 2 * y = 0)
#stat_diff (∀ c : TrafficLight, c ≠ .red → c = .green) vs (∀ c : TrafficLight, c ≠ .red → c = .green ∨ c = .yellow)
