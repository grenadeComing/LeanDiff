# Verified Findings Across Published Lean 4 Benchmarks

This directory collects LeanDiff's kernel-checked findings across published Lean 4 benchmarks—including false statements, vacuous theorems shipped with upstream proofs, and cross-fork version differences—so maintainers and readers can inspect individual problem IDs and reproduce key cases directly in Lean `v4.36.0`.

- **Aggregate counts & paper tables:** see [`benchmarks/README.md`](../benchmarks/README.md) (Paper Tables 7–8 and Appendix C).
- **Full per-problem index:** [`catalog.jsonl`](catalog.jsonl) (**340 audit records with 3 runnable reproductions**: **294** single-statement findings across six external corpora, **14** miniF2F cross-fork differences, and **32** ProofNet / ProofNet# reference refutations).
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

*(Note: among the 31 DeepSeek-ProverBench items flagged under Lean `v4.36.0`, **13** depend on header variables omitted without `include` after Lean 4.11 and **2** pair a universally quantified goal with global `axiom` declarations. Those 15 items are tagged explicitly via `environment_note` in [`catalog.jsonl`](catalog.jsonl) and separated from the 16 affected statements—three of which share the `column_full_rank` definition above.)*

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

---

## Full Catalog (`catalog.jsonl`)

[`catalog.jsonl`](catalog.jsonl) stores one JSON object per finding (**340** total) without redistributing third-party benchmark statements:

| Kind / Corpus | Records | Breakdown & Notes |
| :--- | ---: | :--- |
| **Single-statement audit (6 external corpora)** | **294** | **274** `FALSIFIED`, **20** `VACUOUS` across 3,851 LeanDiff-checked items (**292** on the 3,769 jointly checked subset reported in Paper Table 7; the 2 extra are NuminaMath `autoformalizer` refutations where `atp-checkers` hit infra errors) |
| — Lean Workbook Plus (`sample1000, seed=42`) | 183 | 177 falsified, 6 vacuous (**3** vacuous with upstream proofs; **12** exact-statement matches attributed to [`wamlat/prove2me-errors`](https://github.com/wamlat/prove2me-errors/blob/main/audit-data.json)) |
| — NuminaMath-LEAN (`sample1000, seed=42`) | 64 | 54 falsified, 10 vacuous (**8** vacuous with upstream proofs; 62 on jointly checked subset) |
| — DeepSeek-ProverBench (full 325) | 31 | 30 falsified, 1 vacuous (**16** affected statements + **13** `lean_4_36_missing_include` + **2** `upstream_global_axiom`) |
| — miniF2F-v2s (`905eca84`) | 10 | 9 falsified, 1 vacuous (all **10/10** confirmed in [`ibrahimmian36/minif2f-v2-audit`](https://github.com/ibrahimmian36/minif2f-v2-audit)) |
| — miniF2F (`6306b5f`) | 6 | 4 falsified, 2 vacuous |
| — PutnamBench (`5fb50bbc`, answers inlined) | 0 | 0 findings within 120 s budget |
| **Cross-fork Diff (`miniF2F 6306b5f` ↔ `v2s`)** | **14** | Certified premise or conclusion differences across 484 checked pairs (**4** where both versions are proved true), tagged `version_difference` |
| **Reference audit (`ProofNet` / `ProofNet#`)** | **32** | 24 ProofNet + 8 ProofNet# refutations across 24 exercises (all **32/32** marked false in [`marcusm117/ProofNet-Verified`](https://github.com/marcusm117/ProofNet-Verified)) |

Each record includes `kind`, `corpus`, `source_id`, `frozen_input_sha256` (with `left_source` / `right_source` on cross-fork entries), `problem_id`, `verdict`, `leandiff_evidence`, `upstream_status` (`unknown` where prior upstream reporting history was not audited), `external_audit_url` (plus `external_audit_detail` for the 12 Prove2Me matches), and `repro_file`. Full corpus provenance and raw/input SHA-256 checksums are recorded in [`sources.json`](sources.json).
