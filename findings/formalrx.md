# FormalRx-Test `corrected_statement` Audit Tracker

- **Upstream dataset:** [`LARK-Lab/FormalRx-Test`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/tree/94c1d649764473f694c85a88a5b9d3986c61b8a8) (`FormalRx_Test.jsonl`, commit `94c1d649764473f694c85a88a5b9d3986c61b8a8`, verified 2026-12-11)
- **Engine & environment:** LeanDiff [`v2.0`](https://github.com/grenadeComing/LeanDiff/releases/tag/v2.0) (`cbaed0c`), Lean `v4.36.0` / Mathlib `v4.36.0`
- **Scope:** Across the 1,719 mutually loadable simple-header theorem pairs evaluated in the paper (§4.2), LeanDiff certified **19** pairs where the author's **`diagnosis.corrected_statement`** (`S₁`) alone is provably false (**16**) or vacuous (**3**) while the misaligned statement (`S₂`) is not refuted. All **19 / 19** match HEAD `94c1d64976` verbatim.
- **Minimal Lean reproduction (4 showcase cases):** [`repros/formalrx_corrected_vacuous.lean`](repros/formalrx_corrected_vacuous.lean)

---

## Upstream Reporting Tracker

| Issue group | Affected entries | Upstream report | Status |
| :--- | :--- | :--- | :--- |
| Vacuous & over-broadened `corrected_statement` entries (19 total) | 3 vacuous + 16 falsified (listed below) | [HF Discussion #2](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/discussions/2) (2026-12-11) | `reported` |

---

## 1. Dropping an Index/Domain Guard Makes `corrected_statement` Vacuous (3)

| Entry (upstream line) | FormalRx `error_type` | Verdict | Why `corrected_statement` is vacuous |
| :--- | :--- | :--- | :--- |
| [`formalrx_0342`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L342) | `Redundant Premise` | `VACUOUS` | Recurrence `x (n + 1) = 2 * x n - x (n - 1) + 2 ^ n` drops `n ≥ 1`; `n = 0` forces `x 0 = 0`, while `n = 1` with `x 1 = 1, x 2 = 2` forces `x 0 = 2`. ([repro](repros/formalrx_corrected_vacuous.lean)) |
| [`formalrx_6816`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L6816) | `Redundant Premise` | `VACUOUS` | Recurrence drops `n ≥ 1`; at `n = 0`, `∏ i ∈ Icc 1 0, a i = 1`, forcing `a 1 = 1 + 1 = 2 ≠ 1`. ([repro](repros/formalrx_corrected_vacuous.lean)) |
| [`formalrx_5926`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L5926) | `Quantifier Weakening` | `VACUOUS` | Informal problem defines `ρ` only on `ℕ*`; both versions share `hρ : ∀ n, 2^(ρ n) ∣ n ∧ ¬2^(ρ n + 1) ∣ n` over all `ℕ`, which is contradictory at `n = 0` (every `2^k ∣ 0`). |

---

## 2. Dropped or Over-Broadened Domain / Range / Type Conditions (9)

| Entry (upstream line) | FormalRx `error_type` | Counterexample | Why `corrected_statement` is false |
| :--- | :--- | :--- | :--- |
| [`formalrx_0330`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L330) | `Range Error` | `n := 1` | Informal problem counts proper divisors (*except `n`*); `corrected_statement` uses `n.divisors.card` instead of `(n.divisors.erase n).card`, so `n = 1` satisfies `0 + 1 = 1` while `1 ≠ 2 * m^2`. |
| [`formalrx_1126`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L1126) | `Missing Premise` | `k := (0 : ℝ), f := fun _ => 0` | Informal problem states `f : ℕ → ℝ₊`; `corrected_statement` omits `∀ x, f x > 0` (and `4 / 19 = 0` in `ℕ`), failing at `f ≡ 0, k = 0` (`0 = 16`). |
| [`formalrx_1349`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L1349) | `Quantifier Strengthening` | `S := (∅ : Finset ℕ)` | Informal problem asks for the largest possible prime across all valid sets; `corrected_statement` claims every valid set has `S.max = 139`, refuted by `S = ∅`. |
| [`formalrx_1509`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L1509) | `Positivity Constraint Error` | `x := (0 : ℝ)` | Drops `sin x > 0` without keeping `sin x ≠ 0`; at `x = 0`, `sin 0 * (...) = 0 ≠ 1 = cos 0 ^ 2`. ([repro](repros/formalrx_corrected_vacuous.lean)) |
| [`formalrx_1850`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L1850) | `Range Error` | `l := [0]` | Edge-length condition `i < l.length - 1` is vacuous on the 1-element list `[0]` (odd length `1`), refuting `False`. |
| [`formalrx_2041`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L2041) | `Redundant Premise` | `x := (0 : ℝ), A := 1/2, C := 4` | Informal problem asks for the *positive* real `x`; dropping `x ≠ 0` (without `x > 0`) admits `x = 0` (`√4 + √0 = √4`). |
| [`formalrx_4076`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L4076) | `Range Error` | `n := 0, A := {0, 1}` | Uses `A ⊆ Finset.Icc 0 (5^n)` with `n : ℕ` unrestricted (the informal text also omits `n ≥ 1`); at `n = 0`, `A = {0, 1}` has cardinality `2`, so no three elements `a < b < c` exist. |
| [`formalrx_4717`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L4717) | `Quantifier Weakening` | `x := (0 : ℝ)` | Claims `∀ x, ⌊x⌋ * (x - ⌊x⌋) = 1991 * x → x = -1/1992`, but `x = 0` also solves the equation (the supplied informal answer itself omits `0`). |
| [`formalrx_6836`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L6836) | `Object Type Error` | kernel-checked proof of `¬S` (closed proposition) | Omitting `: ℝ` makes `n` default to `ℕ`, where `1 / 2 = 0` and `5 / 9 = 0`, so `5` does not even belong to `{n : ℕ \| 1 / 2 < n / 9}`. ([repro](repros/formalrx_corrected_vacuous.lean)) |

---

## 3. Precedence, Binder, and Formula Translation Errors (7)

| Entry (upstream line) | FormalRx `error_type` | Counterexample | Why `corrected_statement` is false |
| :--- | :--- | :--- | :--- |
| [`formalrx_0792`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L792) | `Positivity Constraint Error` | `x := 0, y := 0` | `∃ z` binds looser than `↔`, parsing as `x > 0 ∧ y > 0 ∧ (∃ z, ... ↔ ...)` instead of `(x > 0 ∧ y > 0 ∧ ∃ z, ...) ↔ ...`. |
| [`formalrx_0895`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L895) | `Quantifier Weakening` | `ε := (0 : ℝ), a := fun _ => 1` | `ε` in the conclusion is a free auto-bound variable separate from `∃ ε` in `h`. |
| [`formalrx_0956`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L956) | `Missing Premise` | `a := 0, b := 0, c := 0, d := 1` (in `ℝ`) | Nonzero guards `a ≠ 0 → ... → d ≠ 0 →` are placed inside the RHS of `↔`, making RHS vacuously `True` while LHS is `False`. |
| [`formalrx_1087`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L1087) | `Quantifier Weakening` | `k := 0, n := ⊥, sols := {0}` | Uses `∑ i, (n i + 1)` instead of `∏ i, (n i + 1)`; at `k = 0`, `sols.card = 1 ≠ 0`. |
| [`formalrx_1184`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L1184) | `Quantifier Weakening` | `x := (0 : ℝ)` | Asserts `¬(3*x + 6 = (1/3)*(3*x) + (2/3)*9)` for all `x`, which is false at `x = 0` (`6 = 6`). |
| [`formalrx_1548`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L1548) | `Quantifier Weakening` | `C := (0 : ℝ), a := 1` | `h₀` holds for a single constant sequence `a ≡ 1` with `C = 0`, refuting `C ≥ 1 / 2`. |
| [`formalrx_5853`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/blob/94c1d649764473f694c85a88a5b9d3986c61b8a8/FormalRx_Test.jsonl#L5853) | `Quantifier Weakening` | `ε := (0 : ℝ), a := fun _ => 1` | Same free auto-bound `ε` issue as `formalrx_0895`. |
