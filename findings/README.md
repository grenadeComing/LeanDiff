# Verified Findings Across Published Lean 4 Benchmarks

> This catalog covers the v2.0 audit. See [v3.0 findings by benchmark](../README.md#findings-by-benchmark) for the latest counts across seven benchmarks.

This directory collects LeanDiff's kernel-checked findings across published Lean 4 benchmarks—including false statements, vacuous theorems shipped with upstream proofs, and cross-fork version differences—so maintainers and readers can inspect individual problem IDs and reproduce key cases directly in Lean `v4.36.0`.

- **Aggregate counts & paper tables:** see [`benchmarks/README.md`](../benchmarks/README.md) (Paper Tables 8–9 and Appendix C).
- **Full per-problem index:** [`catalog.jsonl`](catalog.jsonl) (**340 audit records with 5 runnable reproductions**: **294** single-statement findings across six external corpora, **14** miniF2F cross-fork differences, and **32** ProofNet / ProofNet# reference refutations), plus a dedicated tracker for **19** `FormalRx-Test` `corrected_statement` issues ([`formalrx.md`](formalrx.md)).
- **Pinned corpus revisions & SHA-256 checksums:** [`sources.json`](sources.json) (every record in `catalog.jsonl` references its `source_id` and `frozen_input_sha256`; cross-fork records list left and right sources separately).
- **Minimal Lean reproductions:** [`repros/`](repros/) (verified with `lake env lean` under Lean `v4.36.0` / Mathlib `v4.36.0` from `main`).

---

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

*(Across the two sampled training corpora, LeanDiff certified **11** vacuous theorems shipped with upstream proofs: **3 / 79** proved items in Lean Workbook Plus and **8 / 248** proved `autoformalizer` items in NuminaMath-LEAN; filter `catalog.jsonl` by `verdict == "VACUOUS"` and `upstream_has_proof == true`.)*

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

### 3. Version Difference Between Two True Theorems (`miniF2F`: `mathd_numbertheory_582`)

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

*(See the dedicated **[miniF2F tracker](minif2f.md)** for all 6 `yangky11/miniF2F-lean4` findings checked against HEAD `5746b7d6`—including [`aime_1988_p3`](repros/minif2f_aime_1988_p3.lean)—all 10 `miniF2F-v2s` findings, and all 14 cross-fork differences.)*

---

## Upstream Reporting Tracker

Per-benchmark tracking pages record what has been reported upstream, maintainer responses, merged fixes, and retests as LeanDiff evolves.

| Benchmark | Tracker page | Records | Reported upstream | Confirmed / fixed |
| :--- | :--- | ---: | :--- | :--- |
| miniF2F (`yangky11` & `v2s`) | [`minif2f.md`](minif2f.md) | 30 (6 + 10 single; 14 cross-fork) | [PR #35](https://github.com/yangky11/miniF2F-lean4/pull/35) (`aime_1988_p3`, opened 2026-12-11) | 2 fixed in [PR #33](https://github.com/yangky11/miniF2F-lean4/pull/33); 2 pending in [PR #34](https://github.com/yangky11/miniF2F-lean4/pull/34); 10/10 `v2s` in [Issue #2](https://github.com/roozbeh-mohit/miniF2F_v2/issues/2) |
| DeepSeek-ProverBench | [`deepseek_proverbench.md`](deepseek_proverbench.md) | 31 (16 affected + 15 env/axiom) | [HF Discussion #3](https://huggingface.co/datasets/deepseek-ai/DeepSeek-ProverBench/discussions/3) (`column_full_rank` on `p10_{1,2,3}`, opened 2026-12-11) | — |
| Lean Workbook Plus / Prove2Me | [`catalog.jsonl#L1-L183`](catalog.jsonl#L1-L183) | 183 (3 vacuous with proofs) | [Prove2Me Issue #1](https://github.com/wamlat/prove2me-errors/issues/1) (`#26685`, opened 2026-12-11) | 12 exact-statement matches in [`prove2me-errors`](https://github.com/wamlat/prove2me-errors/blob/main/audit-data.json) |
| FormalRx-Test (`corrected_statement`) | [`formalrx.md`](formalrx.md) | 19 (3 vacuous + 16 falsified) | [HF Discussion #2](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test/discussions/2) (19 entries, opened 2026-12-11) | — |

---

## Full Catalog (`catalog.jsonl`)

[`catalog.jsonl`](catalog.jsonl) stores one JSON object per finding (**340** total) without redistributing third-party benchmark statements:

| Kind / Corpus | Records | Breakdown & Notes |
| :--- | ---: | :--- |
| **Single-statement audit (6 external corpora)** | **294** | **274** `FALSIFIED`, **20** `VACUOUS` across 3,851 LeanDiff-checked items (**292** on the 3,769 jointly checked subset reported in Paper Table 8; the 2 extra are NuminaMath `autoformalizer` refutations where `atp-checkers` hit infra errors) |
| — Lean Workbook Plus (`sample1000, seed=42`) | 183 | 177 falsified, 6 vacuous (**3** vacuous with upstream proofs; **12** exact-statement matches attributed to [`wamlat/prove2me-errors`](https://github.com/wamlat/prove2me-errors/blob/main/audit-data.json)) |
| — NuminaMath-LEAN (`sample1000, seed=42`) | 64 | 54 falsified, 10 vacuous (**8** vacuous with upstream proofs; 62 on jointly checked subset) |
| — DeepSeek-ProverBench (full 325) | 31 | 30 falsified, 1 vacuous (**16** affected statements + **13** `lean_4_36_missing_include` + **2** `upstream_global_axiom`; see [`deepseek_proverbench.md`](deepseek_proverbench.md)) |
| — miniF2F-v2s (`905eca84`) | 10 | 9 falsified, 1 vacuous (all **10/10** confirmed in [`ibrahimmian36/minif2f-v2-audit`](https://github.com/ibrahimmian36/minif2f-v2-audit); see [`minif2f.md`](minif2f.md)) |
| — miniF2F (`6306b5f`) | 6 | 4 falsified, 2 vacuous (2 fixed in [PR #33](https://github.com/yangky11/miniF2F-lean4/pull/33), 2 pending in [PR #34](https://github.com/yangky11/miniF2F-lean4/pull/34), 1 in Anchor, 1 unfixed on HEAD; see [`minif2f.md`](minif2f.md)) |
| — PutnamBench (`5fb50bbc`, answers inlined) | 0 | 0 findings within 120 s budget |
| **Cross-fork Diff (`miniF2F 6306b5f` ↔ `v2s`)** | **14** | Certified premise or conclusion differences across 484 checked pairs (**4** where both versions are proved true), tagged `version_difference` (see [`minif2f.md`](minif2f.md)) |
| **Reference audit (`ProofNet` / `ProofNet#`)** | **32** | 24 ProofNet + 8 ProofNet# refutations across 24 exercises (all **32/32** marked false in [`marcusm117/ProofNet-Verified`](https://github.com/marcusm117/ProofNet-Verified)) |

Each record includes `kind`, `corpus`, `source_id`, `frozen_input_sha256` (with `left_source` / `right_source` on cross-fork entries), `problem_id`, `verdict`, `leandiff_evidence`, `detected_in`, `upstream_status` (`unknown` where prior upstream reporting history was not audited), `reported_date`, `upstream_report_url`, `maintainer_response_url`, `fix_commit`, `retest_status`, `external_audit_url` (plus `external_audit_detail` for the 12 Prove2Me matches), and `repro_file`. Full corpus provenance and raw/input SHA-256 checksums are recorded in [`sources.json`](sources.json).
