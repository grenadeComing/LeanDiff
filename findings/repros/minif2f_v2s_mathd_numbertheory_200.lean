import Mathlib

/-! A counterexample to `mathd_numbertheory_200` in miniF2F-v2s at `905eca84`. -/

/-- The constant zero function meets both equalities at x = 0. -/
theorem periodic_function_counterexample :
    ∃ (x p : ℕ) (f : ℕ → ℝ),
      Function.Periodic f p ∧ f 11 = f 0 ∧ f 139 = f x ∧ x ≠ 7 := by
  exact ⟨0, 0, fun _ => 0, fun _ => rfl, rfl, rfl, by decide⟩
