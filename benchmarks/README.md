# Archived benchmark summaries for v2.0 and earlier

For the current paper, download the [v3.0 aggregate results](https://github.com/grenadeComing/LeanDiff/releases/download/v3.0/LeanDiff-v3.0-results.zip). The table numbers and values below correspond to earlier versions of the paper.

This directory contains machine-readable JSON summaries for the finalized LeanDiff paper, evaluated with the frozen Lean engine at tag [`v2.0`](https://github.com/grenadeComing/LeanDiff/releases/tag/v2.0) (`cbaed0c378f163473fc88435883554ef3b25a26a`, Lean `v4.36.0` / Mathlib `v4.36.0`).

> **Versioning note:** Use tag `v2.0` (`git checkout --detach v2.0`) to reproduce the frozen Lean engine. The finalized paper summaries below live in `benchmarks/` on `main`. Legacy `v1.0` and archived downstream-judge files are kept at the bottom of this page so existing links continue to work.

---

## Index by Paper Table

| Paper Table / Section | Scope | Summary File |
| :--- | :--- | :--- |
| **Table 3** (§4.1) | Overall coverage on ProofNetVerif `test` (1,276 pairs; 811 incorrect) and FormalRx (1,719 mutually loadable pairs) | [`v2.0_paper_metrics.json`](v2.0_paper_metrics.json) · [`v2.0_paper_numbers.json`](v2.0_paper_numbers.json) |
| **Table 4** (§4.2) | Standalone candidate-side non-scalar witness ablation on ProofNetVerif `test` (1,276) and FormalRx (1,719), plus ProofNetVerif exercise coverage (`24 → 58 / 161`) | [`v2.0_nonscalar_ablation.json`](v2.0_nonscalar_ablation.json) |
| **Table 5** (§4.2) | LeanDiff results when BEq+ does not certify equivalence and SemantEq returns `Inconclusive` (strong evidence + completed unresolved open exact residuals) | [`v2.0_paper_metrics.json`](v2.0_paper_metrics.json) · [`v2.0_residual_ablation_683.json`](v2.0_residual_ablation_683.json) |
| **Table 6** (§4.3) | Agreement with published and SemantEq-revised error labels on ProofNetVerif `test` | [`v2.0_paper_metrics.json`](v2.0_paper_metrics.json) · [`v2.0_supplement_summary.json`](v2.0_supplement_summary.json) |
| **Table 7** (§4.3) | FormalRx edit-location alignment on non-refuted pairs | [`v2.0_formalrx_location.json`](v2.0_formalrx_location.json) |
| **Table 8** (§5.1) | Single-statement audit across six external Lean 4 corpora (3,973 statements; 3,769 jointly checked vs. `atp-checkers`) | [`v2.0_external_audit_single.json`](v2.0_external_audit_single.json) · [`v2.0_nonscalar_ablation.json`](v2.0_nonscalar_ablation.json) |
| **Table 9** (§5.2) | Full 488-problem pairwise miniF2F Diff audits (cross-fork `6306b5f` ↔ `miniF2F-v2s` and snapshot `7a2d40b` → `6306b5f`) | [`v2.0_minif2f_diff_audit.json`](v2.0_minif2f_diff_audit.json) |
| **Table 13** (App. B.2) | Full single-statement non-scalar witness ablation across all 8,705 inputs (4,732 paired + 3,973 external) | [`v2.0_nonscalar_ablation.json`](v2.0_nonscalar_ablation.json) |
| **Table 14** (App. B.3) | Expert-audited revisions on ProofNet-Verified (348 compiled pairs) | [`v2.0_proofnet_verified.json`](v2.0_proofnet_verified.json) |
| **Table 15** (§4.3, App. B.4) | Three-arm component-refutation and exact-residual ablation across all 683 exact component residuals from six paired suites | [`v2.0_residual_ablation_683.json`](v2.0_residual_ablation_683.json) |
| **§4.1–§4.2** | `SemantEq-Verif` (226 IMO/Putnam/Erdős pairs) and standalone single-statement / `atp-checkers` comparisons | [`v2.0_supplement_summary.json`](v2.0_supplement_summary.json) |

---

## Controlled Paired Benchmarks (Tables 3–7, §4)

### Headline Coverage (Table 3)

| Metric | ProofNetVerif `test` (`atp` / `BEq+` / `SemantEq` / **LeanDiff**) | FormalRx (`atp` / `BEq+` / `SemantEq` / **LeanDiff**) |
| :--- | :--- | :--- |
| Refuted or vacuous (either side) | 37 / — / — / **157** (4.2×) | 66 / — / — / **214** (3.2×) |
| Equivalent (prec. / rec. %) | — / 98.7/50.5 / **100.0/52.0** / 99.6/50.3 | — / *(no equivalence labels)* |
| One direction proved (headline) | — / — / 217 / 134 *(163 direct)* | — / — / 549 / 470 *(582 direct)* |
| Component difference (non-refuted) | — / — / — / **66** *(34 undecided by all three)* | — / — / — / **126** *(6 undecided by all three)* |
| Exact residual refuted (in-domain) | — / — / — / **8** | — / — / — / **49** |
| **Strong evidence (%)** | 4.2% / 0% / 0% / **24.4%** *(198/811)* | 3.8% / 0% / 0% / **20.0%** *(344/1,719)* |
| **Any evidence (%)** | 4.2% / 0% / 15.7% / **30.9%** *(251/811)* | 3.8% / 0% / 31.9% / **40.5%** *(697/1,719)* |

- **When BEq+ and SemantEq both abstain (Table 5):**
  - **Strong evidence:** **180 / 809 (22.2%)** on ProofNetVerif `test` (179/180 = 99.4% incorrect under SemantEq-revised labels; 140 refuted/vacuous, 6 one-way + located difference, 34 undecided as whole statements with differing components) and **159 / 1,113 (14.3%)** on FormalRx (122 refuted/vacuous, 31 one-way + located difference, 6 undecided with differing components).
  - **Also excluding `atp-checkers` refuted/vacuous pairs:** **155 / 775 (20.0%)** on ProofNetVerif `test` and **124 / 1,075 (11.5%)** on FormalRx.
  - **Completed, unresolved pairs with a smaller open exact residual:** **67 / 595 (11.3%)** on ProofNetVerif `test` and **240 / 785 (30.6%)** on FormalRx (excluding 16 timeouts and 2 abnormal exits on FormalRx; counts strictly smaller unrefuted exact component residuals).
- **Label & edit-location alignment (Tables 6–7):**
  - ProofNetVerif `test` (revised labels): **156 / 157 (99.4%)** refuted/vacuous, **26 / 26 (100.0%)** one-way with located difference vs. **81 / 108 (75.0%)** without one, **37 / 37 (100.0%)** undecided component differences.
  - FormalRx non-refuted pairs: **83 / 84 (98.8%)** `S₂ → S₁` candidate-broader-domain edits fall in a premise vs. **169 / 234 (72.2%)** without a component diagnosis; **44 / 49 (89.8%)** exact residual refutations fall on premise edits.
- **Additional paired checks:**
  - **ProofNet / ProofNet# reference audit:** **32 / 32** refuted reference statements (24 ProofNet, 8 ProofNet# across 24 exercises) are marked false in the independent ProofNet-Verified audit.
  - **ProofNet-Verified (Table 14, 348 compiled pairs):** **156 / 162** faithful pairs certified equivalent (0 false refutations or component differences), **23 / 100** false originals refuted, and **7 / 77** true-but-unfaithful pairs given a component-difference certificate.
  - **`SemantEq-Verif` (226 pairs):** Equivalence parity (**24** vs. **23** of 92 equivalent pairs), plus **8** candidate refutations and **11** undecided component differences on the 134 non-equivalent pairs.

---

## Non-Scalar Witness Ablation (Tables 4 & 13, 8,705 Statements)

Evaluated on an isolated checkout of frozen `v2.0` (`cbaed0c`, Lean/Mathlib `v4.36.0`) with a single-file toggle patch restricting witness assignments to the seven scalar types (`Nat`, `Int`, `Rat`, `Real`, `Complex`, `Bool`, `Prop`, gated by `LEANDIFF_SCALAR_ONLY=1`, not part of the `v2.0` CLI) while keeping both search passes, scalar equality substitution, direct tactics, vacuity checks, 22 workers, and the 120 s per-statement cap identical:

| Benchmark (standalone candidate side) | Candidates | `atp-checkers` | LeanDiff Scalar | **LeanDiff Full** | Lost overall | Lost on `atp`-missed |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| ProofNetVerif `test` | 1,276 | 37 | 54 | **133** | 79 (59.4%) | 78 / 106 (73.6%) |
| FormalRx | 1,719 | 62 | 157 | **195** | 38 (19.5%) | 36 / 138 (26.1%) |

- **ProofNetVerif exercise breadth:** The 79 additional candidate findings span **39** exercises, lifting exercise coverage from **24** to **58 / 161** (**34** newly covered exercises).
- **External §5.1 validation (Table 8 common set):** Restricting to scalar witnesses reduced certified findings from **292** to **256** on the 3,769 common statements (and from **277** to **249** on the 3,754 statements after excluding DeepSeek-ProverBench's 13 missing-`include` and 2 global-`axiom` declarations, where the 3 remaining DeepSeek gains share the `column_full_rank` bug).
- **Full 8,705-statement consistency (Table 13):** Across all 8,705 inputs (4,732 paired + 3,973 external; 8,565 completed in both runs), full LeanDiff retained all **459** scalar-only refutations and added **174** refutations (**459 → 633**; **0** scalar-only-unique refutations, **0** non-scalar leaks, and the same **41** vacuous statements in both runs).
- Full machine-readable summary: [`v2.0_nonscalar_ablation.json`](v2.0_nonscalar_ablation.json).

---

## Component-Splitting vs. Exact-Residual Ablation (Table 15, 683 Pairs)

Evaluated on top of the frozen `v2.0` engine (`cbaed0c`) using a separate three-arm ablation driver (`exp-b`, not part of the `v2.0` CLI) that isolates whole target $T = \bigvee_{\pi \in \Pi} C_\pi$, unreduced component splitting, and exact residual reduction on identical elaborated targets across all 683 pairs from the six paired suites that produced an exact component residual in the frozen runs (24 workers, uniform 120 s per-pair arm cap starting after elaboration and alignment setup; residual timing includes constructing $R$ and verifying $R \leftrightarrow T$):

| Benchmark | Pairs | Whole $T$ (`¬T`/dom/wit) | Split unred. (`¬T`/dom/wit) | Exact residual $R$ (`¬T`/dom/wit) | Timeouts (S / R) | $\|T\| \to \|R\|$ (open) |
| :--- | ---: | :---: | :---: | :---: | :---: | :---: |
| FormalRx (1,719) | 454 | 22 / 19 / 0 | 82 / 56 / 47 | 78 / 55 / 47 | 2 / 0 | −52.0% (−46.1%) |
| ProofNetVerif `test` | 115 | 3 / 3 / 0 | 21 / 21 / 21 | 9 / 9 / 8 | 0 / 0 | −28.3% (−24.7%) |
| ProofNet-Verified | 54 | 1 / 1 / 0 | 6 / 5 / 5 | 4 / 4 / 4 | 2 / 0 | −33.0% (−32.3%) |
| miniF2F cross-fork | 29 | 4 / 4 / 0 | 6 / 6 / 6 | 6 / 6 / 6 | 0 / 0 | −50.9% (−34.2%) |
| `SemantEq-Verif` | 28 | 0 / 0 / 0 | 1 / 1 / 1 | 0 / 0 / 0 | 0 / 0 | −15.7% (−15.7%) |
| miniF2F snapshot | 3 | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 / 0 | 0 / 0 | −46.0% (−46.0%) |
| **Total (6 suites)** | **683** | **30 / 27 / 0** | **116 / 89 / 80** | **97 / 74 / 65** | **4 / 0** | **−45.4% (−38.4%)** |

- **Timing & overlap:** Splitting and exact residual overlap on **73** in-domain pairs (16 split-only, 1 residual-only: `frx_pair_formalrx_3577`). Splitting returned sooner on **67 / 73** shared pairs; exact residual reduction finished the full batch sooner (**358.0 s** vs. **479.5 s** wall-clock; **5,563 s** vs. **7,318 s** cumulative per-pair elapsed time), had **0 vs. 4** timeouts, and finished the 566 all-open pairs sooner (median **5.76 s** vs. **7.29 s**) while shrinking $|T| \to |R|$ by a median of **40.5%** on those 566 pairs (**38.4%** on the 586 pairs left open by reduction).
- Full machine-readable summary: [`v2.0_residual_ablation_683.json`](v2.0_residual_ablation_683.json).

---

## Historical `v1.0` & Legacy Summaries

The following archived files from the earlier [`v1.0` release](https://github.com/grenadeComing/LeanDiff/releases/tag/v1.0) and an earlier downstream LLM-judge evaluation are preserved in place so previously cited URLs remain valid:

- [`v1.0_paper_metrics.json`](v1.0_paper_metrics.json) — `v1.0` ProofNetVerif and FormalRx headline metrics
- [`postfreeze_summary.json`](postfreeze_summary.json) — `v1.0` supplementary `atp-checkers`, single-statement ablation, and `SemantEq-Verif` summary
- [`pnv_judge_8models_summary.json`](pnv_judge_8models_summary.json) — archived 8-model downstream LLM-judge runs on ProofNetVerif (`v1.0`)
- [`semanteq_verif_judge_8models_summary.json`](semanteq_verif_judge_8models_summary.json) — archived 8-model downstream LLM-judge runs on `SemantEq-Verif` (`v1.0`)
