import Mathlib

/-!
Minimal reproduction for DeepSeek-ProverBench `linear_algebra__p10_1`,
`linear_algebra__p10_2`, and `linear_algebra__p10_3`.

The shared upstream definition `column_full_rank` checks linear independence of the
rows (`fun i => A i`) rather than the columns (`fun j i => A i j`).
Two zero matrices over `ZMod 2`—of shapes `1 × 0` (`Unit × Empty`) and `0 × 1`
(`Empty × Unit`)—refute all three published statements.
-/

open Matrix

/-- Exact upstream definition from DeepSeek-ProverBench `linear_algebra__p10_{1,2,3}`. -/
def column_full_rank {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n K) : Prop :=
  LinearIndependent K (fun i => A i)

/-- Refutes `linear_algebra__p10_1` (`column_full_rank A ↔ A.rank = Fintype.card n`)
with the `1 × 0` zero matrix over `ZMod 2`. -/
theorem refute_p10_1 :
    ¬ (∀ {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n K),
        column_full_rank A ↔ A.rank = Fintype.card n) := by
  intro h
  have h0 := (h (K := ZMod 2) (m := Unit) (n := Empty) (0 : Matrix Unit Empty (ZMod 2))).mpr
  have hrank : (0 : Matrix Unit Empty (ZMod 2)).rank = Fintype.card Empty := by
    simp
  have hli : column_full_rank (0 : Matrix Unit Empty (ZMod 2)) := h0 hrank
  have hne : (0 : Matrix Unit Empty (ZMod 2)) () ≠ 0 := hli.ne_zero ()
  exact hne rfl

/-- Refutes `linear_algebra__p10_2` (`column_full_rank A → A.rank = Fintype.card n`)
with the `0 × 1` zero matrix over `ZMod 2`. -/
theorem refute_p10_2 :
    ¬ (∀ {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n K),
        column_full_rank A → A.rank = Fintype.card n) := by
  intro h
  have h0 := h (K := ZMod 2) (m := Empty) (n := Unit) (0 : Matrix Empty Unit (ZMod 2))
  have hli : column_full_rank (0 : Matrix Empty Unit (ZMod 2)) := linearIndependent_empty_type
  have hrank : (0 : Matrix Empty Unit (ZMod 2)).rank = Fintype.card Unit := h0 hli
  simp at hrank

/-- Refutes `linear_algebra__p10_3` (`A.rank = Fintype.card n → column_full_rank A`)
with the `1 × 0` zero matrix over `ZMod 2`. -/
theorem refute_p10_3 :
    ¬ (∀ {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n K),
        A.rank = Fintype.card n → column_full_rank A) := by
  intro h
  have h0 := h (K := ZMod 2) (m := Unit) (n := Empty) (0 : Matrix Unit Empty (ZMod 2))
  have hrank : (0 : Matrix Unit Empty (ZMod 2)).rank = Fintype.card Empty := by
    simp
  have hli : column_full_rank (0 : Matrix Unit Empty (ZMod 2)) := h0 hrank
  have hne : (0 : Matrix Unit Empty (ZMod 2)) () ≠ 0 := hli.ne_zero ()
  exact hne rfl
