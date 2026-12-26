# LeanDiff v3.0 benchmark findings

[`catalog.jsonl`](catalog.jsonl) contains the **485 statements** flagged by LeanDiff in [Table 2 of the paper](../README.md#findings-by-benchmark). LeanDiff refuted 454 statements and found contradictory assumptions in 31 more. Both LeanDiff and `atp-checkers` completed checks on all 8,974 statements in the comparison.

Use [`main`](https://github.com/grenadeComing/LeanDiff/tree/main/findings) for the current catalog and examples. The `v3.0` tag freezes the engine and still carries the earlier catalog. Choose a benchmark below to see the problem IDs and evidence.

| Benchmark | Checked by both | False | Vacuously true | Catalog records |
| --- | ---: | ---: | ---: | ---: |
| [Lean Workbook Plus](lean_workbook_plus.md) | 950 | 181 | 6 | [187](catalog.jsonl#L1-L187) |
| [DeepSeek-ProverBench](deepseek_proverbench.md) | 301 | 30 | 1 | [31](catalog.jsonl#L455-L485) |
| [NuminaMath-LEAN](numinamath_lean.md) | 929 | 56 | 10 | [66](catalog.jsonl#L188-L253) |
| [FormalMATH-All](formalmath.md) | 5,212 | 173 | 11 | [184](catalog.jsonl#L254-L437) |
| [miniF2F-v2s](minif2f.md#v2s) | 471 | 10 | 1 | [11](catalog.jsonl#L438-L448) |
| [miniF2F (`6306b5f`)](minif2f.md#yangky11) | 472 | 4 | 2 | [6](catalog.jsonl#L449-L454) |
| PutnamBench | 639 | 0 | 0 | 0 |
| **Total** | **8,974** | **454** | **31** | **485** |

These findings concern the declarations as checked in Lean 4.36.0. For example, 13 [DeepSeek-ProverBench](deepseek_proverbench.md) findings reflect hypotheses lost during the port, and two involve upstream global axioms. A zero count means the search found no issue within its 120-second budget per statement.

[`additional.jsonl`](additional.jsonl) contains seven further refutations, two in NuminaMath-LEAN and five in FormalMATH-All. The baseline could not complete those checks, so Table 2 excludes them.

## Read a record

- `FALSIFIED` means Lean checked a proof that the statement is false. `leandiff_evidence` gives the witness when available. A closed proposition may have a direct refutation with no variable assignments.
- `VACUOUS` means the assumptions cannot all hold. The evidence field records how LeanDiff established this.
- `verified_in` identifies the run that produced the evidence. `detected_in` gives the earliest of the two frozen engine runs that found the issue. `first_catalog_version` records when it entered the public catalog.
- `upstream_status` reflects the linked reporting history. An `unknown` status leaves the maintainer's assessment open. `repro_file` points to a runnable Lean example when one is available.

The catalog gives evidence summaries. [`sources.json`](sources.json) records the frozen input and result hashes, upstream revisions where available, and per-benchmark totals. From the repository root, look up a problem and run its Lean example.

```sh
grep -F 'mathd_numbertheory_200' findings/catalog.jsonl
lake env lean findings/repros/minif2f_v2s_mathd_numbertheory_200.lean
```

For two contrasting cases, run [the FormalMATH examples](repros/formalmath.lean). One exhibits a fixed-point claim that fails on a singleton. The other shows that two equations force incompatible values for the same variable.

```sh
lake env lean findings/repros/formalmath.lean
```

## Check the counts

Run `python3 findings/check.py` from the repository root. To compare every row with [the published aggregate results](https://github.com/grenadeComing/LeanDiff/releases/download/v3.0/LeanDiff-v3.0-results.zip), pass the path to the extracted `table2.csv` as an argument. The script checks the catalog and its counts offline. Use [the Lean examples](repros/) to replay selected proofs.

## Earlier audits

The [v2.0 archive](archive/v2.0/) preserves all 340 original records. Its 292 jointly checked single-statement findings recur in Table 2. Of the 193 additions to that public list, 175 had already appeared in a separate v2.0 run on FormalMATH. The remaining 18 were first detected in the v3.0 run.

The [14 miniF2F cross-fork differences](minif2f.md), [32 ProofNet and ProofNet# reference refutations](archive/v2.0/catalog.jsonl#L309-L340) and [19 FormalRx-Test cases](formalrx.md) are separate audits.

## Featured Cases

### 1. Vacuous Theorem Shipped with an Upstream Proof (`Lean Workbook Plus #26685`)

- **Upstream source:** [`internlm/Lean-Workbook`](https://huggingface.co/datasets/internlm/Lean-Workbook) (`lean_workbook_plus_26685`, `has_upstream_proof = true`)
- **Finding:** `VACUOUS` (contradictory premises)
- **What happened:** The informal problem asks to solve $2x - 3y = 8,\; 6y - 4x = 9$, which has no solution ($-2(2x - 3y) = 6y - 4x = -16 \neq 9$). The published Lean statement concludes `x = 12 ∧ y = 7` from those two equations and ships with a passing Lean proof—which succeeds only because the premises imply `False`.
- **Reproduce in Lean (`v4.36.0`):**

```lean
import Mathlib
example (x y : ℝ) (h₁ : 2 * x - 3 * y = 8) (h₂ : 6 * y - 4 * x = 9) : False := by
  linarith
```

```bash
lake env lean findings/repros/lean_workbook_plus_26685.lean
```

Among the jointly checked statements with upstream proofs, LeanDiff found three vacuous statements in 77 Lean Workbook Plus examples and eight in 238 automatic NuminaMath-LEAN formalizations. To see these 11 cases, select records with `verdict == "VACUOUS"` and `upstream_has_proof == true`.

---

### 2. Shared Definition Bug Falsifying Three Theorems (`DeepSeek-ProverBench`: `column_full_rank`)

- **Upstream source:** [`deepseek-ai/DeepSeek-ProverBench`](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench) (`linear_algebra__p10_1`, `linear_algebra__p10_2`, `linear_algebra__p10_3`)
- **Finding:** `FALSIFIED` (all 3 theorems)
- **What happened:** The shared helper definition states in its docstring that a matrix has column full rank when its *columns* are linearly independent, but defines it over the **rows** (`fun i => A i`):

```lean
def column_full_rank (A : Matrix m n K) : Prop := LinearIndependent K (fun i => A i)
```

Two zero matrices over `ZMod 2` refute all three published statements:
- `1 × 0` zero matrix (`m := Unit`, `n := Empty`, `A := 0`): `rank = 0 = card Empty`, yet its single row is zero (not linearly independent) → refutes `p10_1` and `p10_3`.
- `0 × 1` zero matrix (`m := Empty`, `n := Unit`, `A := 0`): empty row family is vacuously linearly independent, yet `rank = 0 ≠ 1 = card Unit` → refutes `p10_2`.

- **Reproduce in Lean (`v4.36.0`):**

```bash
lake env lean findings/repros/deepseek_column_full_rank.lean
```

*(Note: `_2` and `_3` also include the equivalence from `_1` as a header `axiom`, which masks the bug when those theorems are proved from their headers. Changing the body to `LinearIndependent K Aᵀ` makes the full equivalence provable without the benchmark axioms. See the dedicated **[DeepSeek-ProverBench tracker](deepseek_proverbench.md)** for all 31 checked records: 16 affected statements separated from 13 Lean ≥4.11 `include` notes and 2 global-`axiom` entries.)*

---

### 3. Archived v2.0 comparison of two true theorems (`miniF2F`: `mathd_numbertheory_582`)

- **Upstream sources:** [`yangky11/miniF2F-lean4`](https://github.com/yangky11/miniF2F-lean4) (`6306b5f`) vs. [`roozbeh-mohit/miniF2F_v2`](https://github.com/roozbeh-mohit/miniF2F_v2) (`miniF2F-v2s`, `905eca84`)
- **Category:** **Version difference** (`BOTH_TRUE` + `RIGHT_BROADER_DOMAIN`) — *flagged as a domain change, not necessarily an error*
- **What happened:** Both forks state a true theorem about multiples of 3, so whole-statement equivalence holds trivially:
  - `6306b5f`: `(n : ℕ) (h₀ : 0 < n) (h₁ : 3 ∣ n) : ((n + 4) + (n + 6) + (n + 8)) % 9 = 0`
  - `miniF2F-v2s`: `(n : ℕ) (h₁ : 3 ∣ n) : (n + 4 + (n + 6) + (n + 8)) % 9 = 0`

  `miniF2F-v2s` drops the positivity assumption `0 < n`. LeanDiff certifies that both versions are true and exhibits the premise separation witness **`n := 0`** (admitted by `miniF2F-v2s`, excluded by `6306b5f`). On another both-true cross-fork pair (`mathd_algebra_245`), `miniF2F-v2s` drops `x ≠ 0` while remaining provable at `x = 0` via Lean's totalized division.
- **Reproduce in Lean (`v4.36.0`):**

```bash
lake env lean findings/repros/minif2f_mathd_numbertheory_582.lean
```

The [miniF2F tracker](minif2f.md) lists all 14 cross-fork differences separately from the 17 single-statement findings.

---

## Upstream Reporting Tracker

The tracker links preserve the dates and findings of the original reports.

| Benchmark | Report | Scope |
| --- | --- | --- |
| [miniF2F](minif2f.md) | [PR #35](https://github.com/yangky11/miniF2F-lean4/pull/35) and [v2s issue #2](https://github.com/roozbeh-mohit/miniF2F_v2/issues/2) | `aime_1988_p3` and the ten previously cataloged v2s cases |
| [DeepSeek-ProverBench](deepseek_proverbench.md) | [Discussion #3](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/discussions/3) | Three statements using `column_full_rank` |
| [Lean Workbook Plus](lean_workbook_plus.md) | [Prove2Me issue #1](https://github.com/wamlat/prove2me-errors/issues/1) | `lean_workbook_plus_26685` |
| [FormalRx-Test](formalrx.md) | [Discussion #2](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/discussions/2) | Separate audit of 19 corrected statements |
