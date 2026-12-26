import Mathlib

/-!
Two independent checks of FormalMATH-All findings in the v3.0 audit.
The first refutes a fixed-point claim. The second isolates a contradiction.
-/

namespace LeanDiffExamples

/-- `olymid-ref-base_2774`. A constant map can send the only point outside
the set. On a singleton the distance condition still holds. -/
theorem singleton_without_fixed_point :
    ∃ (S : Set (ℤ × ℤ)) (f : ℤ × ℤ → ℤ × ℤ),
      Odd S.ncard ∧
      (∀ a ∈ S, ∀ b ∈ S, dist a b ≤ dist (f a) (f b)) ∧
      ¬ ∃ x ∈ S, f x = x := by
  refine ⟨{(0, 0)}, fun _ => (1, 1), ?_, ?_, ?_⟩
  · simp
  · simp
  · simp

/-- `aime_all_2007_II_4`. Two of the hypotheses force different values for a. -/
theorem incompatible_equations (a : ℝ) (h₁ : 100 * a = 300)
    (h₂ : 60 * 2 * a = 240) : False := by
  linarith

end LeanDiffExamples
