import Mathlib

/-!
Minimal reproduction for Lean Workbook Plus `#26685` (`lean_workbook_plus_26685`).

The published Lean statement claims `x = 12 ∧ y = 7` under the premises
`2 * x - 3 * y = 8` and `6 * y - 4 * x = 9`, and ships with a passing upstream proof.
Because `-2 * (2 * x - 3 * y) = 6 * y - 4 * x = -16 ≠ 9`, the premises are contradictory.
-/

theorem premises_contradictory (x y : ℝ) (h₁ : 2 * x - 3 * y = 8) (h₂ : 6 * y - 4 * x = 9) :
    False := by
  linarith

theorem published_statement_holds_vacuously (x y : ℝ)
    (h₁ : 2 * x - 3 * y = 8) (h₂ : 6 * y - 4 * x = 9) :
    x = 12 ∧ y = 7 := by
  exfalso
  exact premises_contradictory x y h₁ h₂
