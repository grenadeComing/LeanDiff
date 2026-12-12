import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Minimal reproduction for `aime_1988_p3` on `yangky11/miniF2F-lean4` (`6306b5f` / `5746b7d6`).

The published theorem states `(h₀ : 0 < x)` instead of `(h₀ : 1 < x)`.
At `x = 1`, `Real.logb 8 1 = 0` and `Real.logb 2 1 = 0`, and in Mathlib `Real.logb b 0 = 0`,
so the premise holds (`0 = 0`) while the conclusion reduces to `0 = 27`.
With `(h₀ : 1 < x)` (as in `miniF2F-v2s`), both inner logarithms are positive and the
conclusion `(Real.logb 2 x) ^ 2 = 27` holds.
-/

/-- Refutes the `yangky11/miniF2F-lean4` statement (`0 < x`) at `x = 1`. -/
theorem refute_aime_1988_p3_original :
    ¬ (∀ (x : ℝ), 0 < x →
        Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x) →
        Real.logb 2 x ^ 2 = 27) := by
  intro h
  have h1 := h 1 (by norm_num) (by simp)
  norm_num at h1

/-- Proves the revised statement under `1 < x` (matching `miniF2F-v2s`). -/
theorem aime_1988_p3_revised (x : ℝ) (h₀ : 1 < x)
    (h₁ : Real.logb 2 (Real.logb 8 x) = Real.logb 8 (Real.logb 2 x)) :
    Real.logb 2 x ^ 2 = 27 := by
  have h2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h8eq : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    ring
  have hxpos : (0 : ℝ) < Real.log x := Real.log_pos h₀
  set u : ℝ := Real.logb 2 x with hu_def
  have hupos : 0 < u := by
    rw [hu_def, Real.logb]
    exact div_pos hxpos h2pos
  have hlog8x : Real.logb 8 x = u / 3 := by
    rw [hu_def, Real.logb, Real.logb, h8eq]
    field_simp
  rw [hlog8x] at h₁
  rw [Real.logb, Real.logb, h8eq] at h₁
  have hdiv : Real.log (u / 3) = Real.log u - Real.log 3 :=
    Real.log_div (ne_of_gt hupos) (by norm_num)
  rw [hdiv] at h₁
  have h2ne : Real.log 2 ≠ 0 := ne_of_gt h2pos
  have h3ne : (3 : ℝ) * Real.log 2 ≠ 0 := by positivity
  field_simp [h2ne, h3ne] at h₁
  have hlog_u : 2 * Real.log u = 3 * Real.log 3 := by linarith
  have hpow : Real.log (u ^ 2) = Real.log (27 : ℝ) := by
    have h27 : (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [Real.log_pow, h27, Real.log_pow]
    push_cast
    linarith
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by norm_num)) hpow
