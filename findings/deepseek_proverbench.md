# DeepSeek-ProverBench Audit Tracker

- **Upstream dataset:** [`deepseek-ai/DeepSeek-ProverBench`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/tree/3b9f067088e5e005fab91434ddc05a903e0a6252) (`proverbench.jsonl`, commit `3b9f067088e5e005fab91434ddc05a903e0a6252`, SHA-256 `37974883...`)
- **Audit.** LeanDiff [v3.0](https://github.com/grenadeComing/LeanDiff/tree/c7a5f05b6685c003edee1b7b15a9c6baff518b8d) and Mathlib 4.36.0. LeanDiff completed 302 of 325 statements within 120 seconds per statement. Both tools completed 301.
- **[31 findings](catalog.jsonl#L455-L485).** LeanDiff refuted 30 statements and showed that one had contradictory assumptions. All 31 also appeared in the [v2.0 audit](archive/v2.0/catalog.jsonl#L248-L278).
- **Interpretation.** Of the 31, 13 involve hypotheses lost during the Lean 4.36 port and two involve global axioms. The other 16 include the three `column_full_rank` cases. The upstream reporting history below comes from the earlier audit.

---

## Upstream Reporting Tracker

We file one upstream report per independently fixable issue and track each affected statement separately below.

| Issue group | Affected statements | Upstream report | Status | Fix / retest |
| :--- | :--- | :--- | :--- | :--- |
| Shared `column_full_rank` row-vs-column indexing | `linear_algebra__p10_1`, `p10_2`, `p10_3` (3) | [HF Discussion #3](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/discussions/3) (2026-12-11) | `reported` | Fix `LinearIndependent K Aᵀ` verified on Lean `v4.36.0` |

---

## 1. Affected Statements (16)

All 16 statements below carry kernel-checked refutation (`FALSIFIED`, 15) or vacuity (`VACUOUS`, 1) certificates under `{propext, Classical.choice, Quot.sound}`.

| Problem ID (upstream line) | Verdict | LeanDiff evidence | Summary | Upstream report | Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| [`linear_algebra__p10_1`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L106) | `FALSIFIED` | `K := ZMod 2, m := Unit, n := Empty, A := 0` | Shared `column_full_rank` checks row independence (`fun i => A i`) rather than column independence. The `1 × 0` zero matrix has rank `0 = card Empty` while its single row is `0`. ([repro](repros/deepseek_column_full_rank.lean)) | [HF #3](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/discussions/3) | `reported` |
| [`linear_algebra__p10_2`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L107) | `FALSIFIED` | `K := ZMod 2, m := Empty, n := Unit, A := 0` | Forward direction of the same definition. The `0 × 1` zero matrix has vacuously linearly independent rows but rank `0 ≠ 1`. Note: the upstream header includes `_1` as an `axiom`, which masks the bug when proved from the header. ([repro](repros/deepseek_column_full_rank.lean)) | [HF #3](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/discussions/3) | `reported` |
| [`linear_algebra__p10_3`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L108) | `FALSIFIED` | `K := ZMod 2, m := Unit, n := Empty, A := 0` | Reverse direction of the same definition; refuted by the `1 × 0` zero matrix. Also includes `_1` and `_2` as header `axiom`s. ([repro](repros/deepseek_column_full_rank.lean)) | [HF #3](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/discussions/3) | `reported` |
| [`elementary_algebra__p15`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L74) | `VACUOUS` | `grind` | Uses the same variable `n` for both the cube-difference starting point and the square base, making the premises unsatisfiable over `ℕ`. | — | `unknown` |
| [`aime_2024ii_p13`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L6) | `FALSIFIED` | `refuted by norm_num (⊢ ¬S)` | Remainder `% 1000` is applied at type `ℂ`, where field remainder modulo nonzero `1000` is identically `0`; the informal problem asks for an integer remainder. | — | `unknown` |
| [`abstract_algebra__p34`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L174) | `FALSIFIED` | `n := 0, x := (1 : ℝ)` | `Finset.range (2*n + 1)` stops at index `2*n`; at `n = 0, x = 1`, the two sides evaluate to `1` and `2`. | — | `unknown` |
| [`calculus__p29`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L210) | `FALSIFIED` | `x := (-1 : ℝ)` | For negative `x`, `Set.Icc 0 x` is empty so the set integral is `0`, whereas the oriented interval integral flips sign. | — | `unknown` |
| [`calculus__p52`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L242) | `FALSIFIED` | `C := (1 : ℝ), x := (0 : ℝ)` | Free constant of integration `C` on the RHS is auto-bound as a universally quantified real variable. | — | `unknown` |
| [`calculus__p64_3`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L259) | `FALSIFIED` | `x := (0 : ℝ)` | `x = 0` belongs to the stated solution set, where `equation 0 = 1` instead of the goal's `0` (the comment mentions RHS `√2`). | — | `unknown` |
| [`calculus__p67`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L264) | `FALSIFIED` | `C := (0 : ℝ), x := (0 : ℝ)` | Auto-bound universally quantified constant `C` on the RHS; at `C = 0, x = 0`, the two sides evaluate to `0` and `-9/20`. | — | `unknown` |
| [`elementary_algebra__p19`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L80) | `FALSIFIED` | `a := (0 : ℝ), b := (0 : ℝ), c := (1 : ℝ), s := (3 : ℝ)` | Semi-perimeter definition and positivity hypotheses are absent from the formal statement, allowing `a = b = 0, c = 1, s = 3`. | — | `unknown` |
| [`number_theory__p6`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L23) | `FALSIFIED` | `d := (1 : ℤ), t := (1 : ℚ)` | `d = 1, t = 1` zeroes both denominators; under Lean's totalized division this yields `x = y = 0`, violating the equation. | — | `unknown` |
| [`number_theory__p13`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L30) | `FALSIFIED` | `d := (-1 : ℤ), x := (0 : ℤ)` | `d` is typed as `ℤ`, admitting the negative odd divisor `d = -1`, whose remainder mod `20` is `19`. | — | `unknown` |
| [`number_theory__p20`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L43) | `FALSIFIED` | `n := 0, a := 0, b := 1, c := 2, d := 3, e := 4, f := 5` | Formal statement allows `0` among the six consecutive natural numbers and `n = 0`, whereas the informal problem asks for positive integers. | — | `unknown` |
| [`number_theory__p28`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L51) | `FALSIFIED` | `p := 2` | `p = 2` refutes the `else` branch; additionally, `Finset.range (p - 1)` multiplies from `0` to `p - 2` rather than `1` to `p - 1`. | — | `unknown` |
| [`real_analysis__p13_3`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L294) | `FALSIFIED` | `x := (1 : ℝ)` | Comment includes endpoint `1`, while the formal target uses an open interval excluding `1`; at `x = 1`, the two sides evaluate to `True` and `False`. | — | `unknown` |

---

## 2. Lean ≥4.11 Header-Variable `include` Notes (13)

DeepSeek-ProverBench was originally evaluated on Lean 4.9. Starting in [Lean 4.11](https://lean-lang.org/doc/reference/latest/releases/v4.11.0/), `variable` hypotheses used only in a proof body are no longer automatically added to a theorem's signature without `include`. Under Lean `v4.36.0`, the header hypotheses in these 13 declarations do not enter the theorem signature (replaying each with explicit `include` restores them). These are logged separately as toolchain-migration notes rather than defects in the original Lean 4.9 setup.

| Problem ID (upstream line) | Lean `v4.36.0` witness (without `include`) | Omitted header hypotheses |
| :--- | :--- | :--- |
| [`abstract_algebra__p9`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L146) | `x := (0 : ℝ), y := (0 : ℝ), z := (0 : ℝ)` | Three positivity hypotheses |
| [`abstract_algebra__p14`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L153) | `P := 0, n := 1` | Polynomial degree condition |
| [`abstract_algebra__p31`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L171) | `R := ZMod 2, P := 0, Q := 0, R := 0, n := 0` | Three polynomial-defining equations |
| [`abstract_algebra__p32`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L172) | `R := Int, e := (0 : ℤ), g := (0 : ℤ), f := (1 : ℤ)` | Three idempotence hypotheses and zero-sum condition |
| [`calculus__p20`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L199) | `u := (fun _ : ℝ => 0), v := (fun _ : ℝ => 0)` | Four function-value and derivative conditions |
| [`complex_analysis__p1`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L296) | `f := 0` | Polynomial-defining equation |
| [`elementary_algebra__p1`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L56) | `P := 0, n := 0` | Constraints on polynomial values at initial integers |
| [`elementary_algebra__p3`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L58) | `a := (0 : ℝ), b := (0 : ℝ), c := (-1 : ℝ)` | Three positivity hypotheses |
| [`elementary_algebra__p13`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L70) | `a := 0, b := 0, c := 0, x := 0, y := 0, z := 0, S := 0` (in `ℝ`) | Six positivity hypotheses and three sum-equals-`S` equations |
| [`elementary_algebra__p24`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L85) | `catPrice := (0 : ℤ), dogPrice := (0 : ℤ)` | Two price equations |
| [`number_theory__p12`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L29) | `a := 0, b := 0, c := 0` | Three positivity hypotheses |
| [`number_theory__p30`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L53) | `p := 0, k := 0, a := (0 : ℤ)` | Primality, `p`/`k` relation, and quadratic-residue hypotheses |
| [`real_analysis__p5`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L273) | `a := (0 : ℝ), b := (0 : ℝ), c := (0 : ℝ), d := (1 : ℝ)` | Quadratic equation relating the four variables |

---

## 3. Closed Goals Paired with Global `axiom` Declarations (2)

These two files declare conditions on an additive homomorphism `T` as global `axiom`s quantifying over all `T`, while the target theorem also quantifies over all `T`. LeanDiff's refutation proves the negation of the standalone closed target using only `{propext}`.

| Problem ID (upstream line) | LeanDiff witness (standalone target) | Header note |
| :--- | :--- | :--- |
| [`linear_algebra__p13_1`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L112) | `T := 0, x := (0 : ℤ), y := (1 : ℤ)` | Two value constraints on `T` are declared as global `axiom`s for all `T` |
| [`linear_algebra__p13_2`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/blob/3b9f067088e5e005fab91434ddc05a903e0a6252/proverbench.jsonl#L113) | `T := 0, x := (0 : ℤ), y := (1 : ℤ)` | Pointwise variant of `p13_1`; header also declares the general formula as a global `axiom` |
