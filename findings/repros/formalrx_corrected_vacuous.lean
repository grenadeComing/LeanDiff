import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.NormNum

/-!
Minimal reproductions for four `corrected_statement` issues in `LARK-Lab/FormalRx-Test`
(commit `94c1d649764473f694c85a88a5b9d3986c61b8a8`):

1. `formalrx_6816` (`Redundant Premise`): dropping `n ≥ 1` makes the premises contradictory (`2 = 1`).
2. `formalrx_0342` (`Redundant Premise`): dropping `n ≥ 1` makes the recurrence contradictory (`4 = 2`).
3. `formalrx_1509` (`Positivity Constraint Error`): dropping `sin x > 0` without `sin x ≠ 0` fails at `x = 0`.
4. `formalrx_6836` (`Object Type Error`): omitting `: ℝ` defaults `n : ℕ` where `1 / 2 = 0`, refuting `IsLeast ... 5`.
-/

/-- `formalrx_6816`: dropping `n ≥ 1` yields `a 1 = 2` at `n = 0`, contradicting `a 1 = 1`. -/
theorem formalrx_6816_vacuous (a : ℕ → ℝ) (h₀ : a 1 = 1)
    (h₁ : ∀ n, a (n + 1) = 1 / ((n : ℝ) + 1) + 1 / (∏ i ∈ Finset.Icc 1 n, a i)) : False := by
  have h := h₁ 0
  simp [h₀] at h

/-- `formalrx_0342`: dropping `n ≥ 1` forces `x 0 = 0` at `n = 0` and `x 2 = 4 ≠ 2` at `n = 1`. -/
theorem formalrx_0342_vacuous (x : ℕ → ℤ) (h₀ : x 1 = 1) (h₁ : x 2 = 2)
    (h₂ : ∀ n, x (n + 1) = 2 * x n - x (n - 1) + 2 ^ n) : False := by
  have hz := h₂ 0
  have ho := h₂ 1
  simp [h₀, h₁] at hz ho
  omega

/-- `formalrx_1509`: dropping `sin x > 0` without keeping `sin x ≠ 0` fails at `x = 0`. -/
theorem formalrx_1509_refuted :
    ¬ (∀ x : ℝ, Real.sin x * (1 / Real.sin x - Real.sin x) = Real.cos x ^ 2) := by
  intro h
  have h0 := h 0
  norm_num at h0

/-- `formalrx_6836`: untyped `n` defaults to `ℕ`, where `1 / 2 = 0`, so `5` is not even in the set (`5 / 9 = 0`). -/
theorem formalrx_6836_refuted : ¬ IsLeast {n : ℕ | 1 / 2 < n / 9} 5 := by
  rintro ⟨hmem, _⟩
  norm_num at hmem
