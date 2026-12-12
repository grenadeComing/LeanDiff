import Mathlib

/-!
Minimal reproduction for the cross-fork version difference on `mathd_numbertheory_582`
between `yangky11/miniF2F-lean4` (`6306b5f`) and `miniF2F-v2s` (`905eca84`).

Both statements are true theorems—so whole-statement equivalence holds trivially—yet
`miniF2F-v2s` drops the positivity hypothesis `0 < n`, admitting `n = 0`.
-/

/-- `yangky11/miniF2F-lean4` (`6306b5f`) version: requires `0 < n` and `3 ∣ n`. -/
theorem minif2f_6306b5f_true (n : ℕ) (h₀ : 0 < n) (h₁ : 3 ∣ n) :
    ((n + 4) + (n + 6) + (n + 8)) % 9 = 0 := by
  rcases h₁ with ⟨k, rfl⟩
  omega

/-- `miniF2F-v2s` (`905eca84`) version: requires only `3 ∣ n`. -/
theorem minif2f_v2s_true (n : ℕ) (h₁ : 3 ∣ n) :
    (n + 4 + (n + 6) + (n + 8)) % 9 = 0 := by
  rcases h₁ with ⟨k, rfl⟩
  omega

/-- Separation witness `n := 0`: satisfies the `miniF2F-v2s` premises but not `6306b5f`. -/
theorem premises_differ_at_zero :
    (3 ∣ (0 : ℕ)) ∧ ¬ (0 < (0 : ℕ) ∧ 3 ∣ (0 : ℕ)) := by
  decide
