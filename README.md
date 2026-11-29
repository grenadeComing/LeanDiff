# LeanDiff (`lean-stat-diff`, `frozen-v1`)

A **synchronous-kernel-certified differential analyzer** for mathematical formalizations in Lean 4 + Mathlib (`v4.36.0`).

Given a reference statement $S_1$ and a candidate statement $S_2$, **LeanDiff** moves beyond binary equivalence checking (`"are they equivalent?"` $\to$ `"where do they differ?"`). It integrates single-statement counterexample and vacuity search with pairwise equivalence, one-way implication, component-level contract diagnostics (`SEPARATED_COMPONENTS`, `DISJOINT_CONCLUSIONS`, `BROADER_DOMAIN`, `TIGHTER_SUBJECT_BOUND`), and simplified residual obligations ($R$)—serving both as a standalone auditing/evaluation analyzer and as a decisive symbolic frontend for LLM judges.

---

## Verdicts & Trust Model

Every non-`UNKNOWN` Layer 1 verdict (including counterexamples, vacuity proofs, and refuted residuals) and every Layer 2 contract relation (`has_contract_cert`) elaborates into a closed, `sorry`-free, metavariable-free theorem over the original input declarations, checked synchronously by Lean 4's C++ kernel (`Environment.addDeclCore` with `Elab.async = false`) and audited via `Lean.collectAxioms` to depend only on `{propext, Classical.choice, Quot.sound}`.

| Layer 1 Verdict | Kernel-Checked Certificate |
| :--- | :--- |
| **`EQUIVALENT`** *(strict / lenient)* | Proof of $S_1 \leftrightarrow S_2$ (`strict` filters whole-statement truth collapses where `any_side_proved = true`, except `definitional_iff` and `structural_iso_equiv`) |
| **`LEFT_FALSIFIED` / `RIGHT_FALSIFIED` / `BOTH_FALSIFIED`** | Proof of $\neg S_1$, $\neg S_2$, or $\neg S_1 \wedge \neg S_2$ (with concrete counterexample witnesses when found by finite instantiation) |
| **`LEFT_TRUE_RIGHT_FALSE` / `RIGHT_TRUE_LEFT_FALSE`** | Proofs of $S_i$ and $\neg S_j$ |
| **`VACUOUS_LEFT` / `VACUOUS_RIGHT` / `VACUOUS_BOTH`** | Proof that premises of $S_i$ are contradictory (non-trivial precondition refutation) |
| **`IMPLIES_LEFT_ONLY` / `IMPLIES_RIGHT_ONLY`** | Proof of $S_1 \to S_2$ or $S_2 \to S_1$ (converse unresolved) |
| **`UNKNOWN`** | None (may still emit Layer 2 component-contract certificates or residual $R$) |

---

## Key Results (`frozen-v1`, Lean `v4.36.0`)

Full pre-freeze splits (`valid`, `test`, `sharp_audit`, `Excl-7`) are archived in [`benchmarks/frozen_v1_paper_metrics.json`](benchmarks/frozen_v1_paper_metrics.json); all post-freeze supplementary evaluations (`atp-checkers`, same-version single-statement ablation, Layer 2 `contract_rel` breakdowns, and `SemantEq-Verif`) are archived in [`benchmarks/postfreeze_summary.json`](benchmarks/postfreeze_summary.json).

### 1. ProofNetVerif `test` (1,276 compiled pairs: 465 published correct, 811 published incorrect)

| Metric | `BEq+` (`v4.8.0`) | `SemantEq-Eval` (`v1.4.2`) | `LeanDiff` (Ours) |
| :--- | :---: | :---: | :---: |
| Pairs with a certified conclusion | 238 (18.7%) | 459 (36.0%) | **489 (38.3%)** |
| Incorrect: certified refutation / vacuity | 0 | 0 | **80 (9.9% of 811)** |
| Incorrect: certified conclusion other than equiv. | 0 | 127 (15.7%, 1-way) | **167 (20.6% of 811)** |
| Certified one-way implications | 0 | **217** | 157 |
| Correct equivs lost if dropped from 3-way union | +7 | +5 | **+21** *(union recall 55.1% $\to$ 59.6%)* |
| Equivalence precision / recall (%) | 98.7 / 50.5 | **100.0 / 52.0** | 99.6 / 50.8 *(lenient: 98.0 / 52.3)* |

- **Refutation, vacuity, and relabelling audit:** Across all 84 `test` pairs with a Layer 1 refutation/vacuity certificate, **80 / 84** carry a published `incorrect` label (77 on the candidate side—including 4 both-side refutations—and 3 refuting only the flawed reference Munkres 29.4). Under the SemantEq authors' positive-split re-adjudication (which inspected only originally `correct` pairs, moving 101 pairs from `True` to `False`: 364 `correct`, 912 `incorrect`), LeanDiff refutation/vacuity shifts from `80 / 84` to **84 / 84** `incorrect`, one-way implications shift from `70 / 87` to **40 / 117** (Cor. / Inc.), and strict equivalence shifts from `236 / 1` (99.6% / 50.8%) to **234 / 3** (98.7% / 64.3%, due to dual-false Munkres 29.4 pairs `test_0010` and `test_1448`).
- **Layer 2 component separations:** Where both baselines and Layer 1 emit no verdict (698 pairs), Layer 2 still certifies `SEPARATED_COMPONENTS` on **24 pairs** across 7 exercises (all 24 published `incorrect`; 28 pairs across 11 exercises overall on PNV `test`).
- **Single-statement reference audit:** Confirms **12 / 12** expert-verified false reference statements (`9 / 9` on original ProofNet, `3 / 3` on ProofNet#) with 0 false alarms.
- *Baseline note:* `SemantEq-Eval` (`hlxr89/SemantEq` v1.4.2, Lean `v4.30`) also emits 217 audited one-way Lean proofs (`LikelyTooStrong`: 119, `LikelyTooWeak`: 98) without refuting the converse. `BEq+` was run on Lean `v4.8.0` (and also matched at `v4.30` in `frozen_v1_paper_metrics.json`).

### 2. Zero-Tuning OOD Comparison: FormalRx-Test (1,719 mutually loadable pairs; 1,746 standalone loadable)

Evaluated with zero benchmark-specific tuning on the directly loadable simple-header theorem subset (**1,776** of 5,239 misaligned pairs in `LARK-Lab/FormalRx-Test`; 3,463 local-Mathlib-context or non-theorem pairs excluded) under a uniform 35-min per-pair cap (60 s per-proof-attempt cap for `BEq+`). On the **1,719 mutually loadable pairs** (across 1,560 source theorems):

| Metric / Error Group | `n` | `BEq+` (`v4.30`) | `SemantEq-Eval` (`v4.30`) | `LeanDiff` (Ours) | Union |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **All conclusions other than equivalence** | 1,719 | 0 (0.0%) | 549 (31.9%) | **679 (39.5%)** | **807 (46.9%)** |
| — Candidate falsified / vacuous (`137 + 10`) | 1,719 | 0 | 0 | **147 (8.6%)** | — |
| — One-way implication (`cand→ref / ref→cand`) | 1,719 | 0 | **549 (382 + 167)** | 490 (333 + 157) | — |
| — Other refutation / vacuity (both or ref. side) | 1,719 | 0 | 0 | **42 (2.4%)** | — |
| `EQUIVALENT` *(LeanDiff strict / lenient)* | 1,719 | 39 (2.3%) | 41 (2.4%) | 82 / 91 (4.8 / 5.3%) | — |
| **A1:** Strength-changing (premise, quant.) | 546 | — | **54.0%** | 50.0% | 60.3% |
| **A2:** Premise, constraint, order, or conn. | 615 | — | 35.9% | **45.9%** | 55.0% |
| **B:** Object, value, op., range, or concl. | 521 | — | 5.8% | **20.0%** | 23.0% |
| **C:** Concept (extremum, cardinality, aux.) | 37 | — | 8.1% | **54.1%** | 54.1% |

- **Advantage & agreement:** `+7.6 pp` over `SemantEq-Eval` (theorem-clustered 95% CI `[+5.3, +9.8]` pp, $p < 10^{-4}$), with **341 / 341 (100%)** directional agreement on shared one-way implications. Standalone across all 1,746 loadable FormalRx pairs, LeanDiff certifies `687` conclusions other than equivalence (`39.3%`: `148` candidate falsified/vacuous, `496` one-way, `43` other refutation/vacuity).

<details>
<summary>Full FormalRx breakdown across all 25 present error types (1,719 mutually loadable pairs)</summary>

Three of FormalRx's 28 misaligned categories have zero pairs in the 1,776-pair simple-header subset because all instances require local Mathlib context or non-theorem headers: *Exponent/Power Error*, *Infinity Misinterpretation*, and *Integration/Differentiation Confusion*.

| Grp | Error Type | `n` | `LeanDiff` (Rate) | Ref/Vac | `SemantEq` (Rate) | Union (Rate) |
| :---: | :--- | ---: | ---: | ---: | ---: | ---: |
| A1 | Missing Premise | 265 | 170 (64.2%) | 33 | **190 (71.7%)** | 200 (75.5%) |
| A1 | Quantifier Weakening | 164 | 52 (31.7%) | 11 | **53 (32.3%)** | 69 (42.1%) |
| A1 | Quantifier Strengthening | 90 | 31 (34.4%) | 9 | 31 (34.4%) | 39 (43.3%) |
| A1 | Redundant Premise | 27 | 20 (74.1%) | 4 | **21 (77.8%)** | 21 (77.8%) |
| A2 | Positivity Constraint Error | 226 | **121 (53.5%)** | 31 | 105 (46.5%) | 137 (60.6%) |
| A2 | Partial Order Error | 124 | **47 (37.9%)** | 7 | 15 (12.1%) | 50 (40.3%) |
| A2 | Logical Connective Misuse | 103 | 54 (52.4%) | 13 | **65 (63.1%)** | 79 (76.7%) |
| A2 | Bound Constraint Error | 62 | **28 (45.2%)** | 8 | 21 (33.9%) | 36 (58.1%) |
| A2 | Incorrect Premise | 50 | **24 (48.0%)** | 4 | 8 (16.0%) | 26 (52.0%) |
| A2 | Domain Constraint Error | 48 | **8 (16.7%)** | 1 | 7 (14.6%) | 10 (20.8%) |
| A2 | Variable Constraint Error | 2 | 0 (0.0%) | 0 | 0 (0.0%) | 0 (0.0%) |
| B | Coefficient/Constant Error | 90 | **24 (26.7%)** | 18 | 0 (0.0%) | 24 (26.7%) |
| B | Range Error | 88 | **14 (15.9%)** | 9 | 1 (1.1%) | 14 (15.9%) |
| B | Operator Precedence Error | 87 | **16 (18.4%)** | 13 | 0 (0.0%) | 16 (18.4%) |
| B | Conclusion Error | 83 | **27 (32.5%)** | 9 | 22 (26.5%) | 40 (48.2%) |
| B | Range Shift | 64 | **6 (9.4%)** | 4 | 2 (3.1%) | 6 (9.4%) |
| B | Operator Confusion | 28 | **2 (7.1%)** | 2 | 0 (0.0%) | 2 (7.1%) |
| B | Index/Subscript Error | 24 | **3 (12.5%)** | 1 | 1 (4.2%) | 3 (12.5%) |
| B | Function Confusion | 21 | **4 (19.0%)** | 3 | 2 (9.5%) | 6 (28.6%) |
| B | Object Type Error | 18 | **7 (38.9%)** | 6 | 2 (11.1%) | 8 (44.4%) |
| B | Truncation Error | 18 | **1 (5.6%)** | 1 | 0 (0.0%) | 1 (5.6%) |
| C | Extremum Concept Error | 26 | **17 (65.4%)** | 1 | 3 (11.5%) | 17 (65.4%) |
| C | Cardinality Error | 6 | **3 (50.0%)** | 1 | 0 (0.0%) | 3 (50.0%) |
| C | Auxiliary Construction Error | 4 | 0 (0.0%) | 0 | 0 (0.0%) | 0 (0.0%) |
| C | Geometric Relationship Error | 1 | 0 (0.0%) | 0 | 0 (0.0%) | 0 (0.0%) |
| **All** | **Total (25 present categories)** | **1,719** | **679 (39.5%)** | **189** | **549 (31.9%)** | **807 (46.9%)** |

</details>

### 3. Post-Freeze Supplementary Evaluations (`atp-checkers`, Single-Statement Ablation, & `SemantEq-Verif`)

1. **Single-statement refutation & same-toolchain ablation (`4,732` unique statements across PNV `test` and FormalRx):**

| Dataset / Tool (Toolchain) | Completed (pred/ref) | Cand. (Inc.) | Any (Inc.) | Overlap vs. Pairwise (`Sh / LD / Tool`) |
| :--- | :---: | :---: | :---: | :---: |
| **PNV test** (`1,276`; Pairwise LD: cand 81 [77], any 84 [80]) | | | | |
| `atp-checkers` (`v4.30.0-rc2`, proven CEx/Vac) | 1275 / 1276 | 37 (34) | 37 (34) | 26 / 58 / 11 *(6 decide, 5 Plausible)* |
| `LeanDiff sanity` ablation (`v4.36.0`) | 1274 / 1270 | 83 (77) | 86 (80) | 84 / 0 / 2 *(2 dual-false equivs)* |
| **FormalRx** (`1,719`; Pairwise LD: cand 172, any 189) | | | | |
| `atp-checkers` (`v4.30.0-rc2`, proven CEx/Vac) | 1681 / 1681 | 62 (62) | 66 (66) | 54 / 135 / 12 *(8 decide, 4 Plausible)* |
| `LeanDiff sanity` ablation (`v4.36.0`) | 1711 / 1714 | 177 (177) | 194 (194) | 189 / 0 / 5 *(3 dual-false, 2 crashed)* |

- `LeanDiff sanity` recovers **84 / 84** (PNV test) and **189 / 189** (FormalRx) pairwise Layer 1 refutations, confirming that whole-statement refutation comes from the single-statement engine while pairwise comparison adds equivalence, one-way implications, and Layer 2 `SEPARATED_COMPONENTS` (**28** PNV test pairs across 11 exercises; **6** FormalRx pairs).
- Against `atp-checkers`, LeanDiff certifies **84 vs. 37** refutations/vacuities on PNV test (union **95**; all `37 / 37` `atp-checkers` hits carry `incorrect` verdicts under SemantEq's positive-split relabel) and **189 vs. 66** on FormalRx (union **201**).

2. **Competition & research-level benchmark: `SemantEq-Verif` (`226` IMO, Putnam, and Erdős pairs: `92` equiv, `134` non-equiv; `210 / 226` status `OK` on `v4.36.0`):**

| Metric / Diagnostic Category | `BEq+` (`v4.30`) | `SemantEq-Eval` (`v4.30`) | `LeanDiff strict` (`v4.36.0`) |
| :--- | :---: | :---: | :---: |
| Equivalent (92): TP / FP | 21 / 0 | 23 / 0 | 24 / 1 *(3-way union: 25 / 92)* |
| Equivalent (92): Precision / Recall | 100.0% / 22.8% | 100.0% / 25.0% | 96.0% / 26.1% |
| Non-equiv. (134): One-way (`cand→ref / ref→cand`) | 0 | 18 (10 + 8) | **22 (9 + 13)** *(11/11 shared agree)* |
| Non-equiv. (134): Candidate refuted ($\neg S_2$) | 0 | 0 | **7** *(5 IMO/Putnam, 2 Erdős)* |
| Non-equiv. (134): `SEPARATED_COMPONENTS` | 0 | 0 | **9** *(3 IMO problems)* |

### 4. Downstream LLM Judge (`ProofNetVerif test`, 1,276 pairs, 6 open models $\times$ 3 runs)

Accuracy gain (percentage points vs. `Alone`) when feeding only kernel-proved conclusions (`Proved-only`) under an identical prompt and gating interface:

| Model | Alone (%) | `+Ours` | `+BEq+` | `+SemantEq (eq.)` | `+SemantEq (all)` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| Llama 3.1 8B | 46.6 | **+1.9** | +0.3 | +0.3 | +0.9 |
| Gemma 3 4B | 72.2 | **+4.6** | +2.5 | +2.8 | +2.9 |
| Mistral Small 24B | 77.5 | **+2.4** | +0.5 | +0.4 | +0.6 |
| Llama 3.3 70B | 83.1 | +0.3 | **+0.7** | +0.5 | -0.3 |
| Qwen 2.5 72B | 80.3 | **+2.1** | +0.8 | +0.8 | -0.2 |
| Gemma 4 26B | 83.0 | **+1.0** | +0.1 | +0.2 | +0.3 |

LeanDiff delivers the highest gain on **5 / 6** models overall and **6 / 6** against full SemantEq (`+SemantEq (all)`). Across **465 net correct judgments** gained over `Alone` on the valid confirmation half (18 runs), **76% (353 / 465)** come from pairs with a proved refutation/vacuity (`+181`) or equivalence (`+172`), whereas unrefuted one-way implications turn both 70B-class judges negative. Under exact post-freeze Alone fallback for 6 over-strong pre-freeze residual prompt strings, per-model mean test accuracy shifts by at most 0.16 pp and all 18 runs remain positive.

---

## Quick Start

### 1. Native Build (Lean `v4.36.0` + Mathlib Cache)

Install [`elan`](https://github.com/leanprover/elan) (which selects `leanprover/lean4:v4.36.0` automatically via `lean-toolchain`), then clone and build:

```bash
git clone https://github.com/grenadeComing/lean-stat-diff.git
cd lean-stat-diff

# Fetch precompiled Mathlib v4.36.0 oleans (avoids building Mathlib from scratch)
lake exe cache get
lake build stat-diff stat-diff-test

# Run the 51-test synchronous-kernel regression suite and interactive Lean examples
lake test
lake env lean Examples.lean
```

Compare or sanity-check statements directly via `./stat-diff` (or `lake exe stat-diff`):

```bash
./stat-diff compare \
  "∀ {R : Type*} [CommRing R] [IsDomain R] (a b : R), a * b = 0 → a = 0 ∨ b = 0" \
  "∀ {R : Type*} [CommRing R] (a b : R), a * b = 0 → a = 0 ∨ b = 0"

./stat-diff sanity "∀ (n : ℕ), n < n"
```

Example output from `./stat-diff compare`:

```text
Verdict     : LEFT_TRUE_RIGHT_FALSE (via truth-divergence)
Sanity S₁   : truth=proved_true(env_forward_saturate), vacuous=false, redundantHyp=false
Sanity S₂   : truth=refuted_false(R := ZMod 6, a := (2 : ZMod 6), b := (3 : ZMod 6)), vacuous=false, redundantHyp=false
CertKind    : truth_divergence
CertStatus  : Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified
OverallRel  : INEQUIVALENT (A→B=DISPROVED, B→A=PROVED_TRIVIALLY)
Witnesses   : ¬S₂: R := ZMod 6, a := (2 : ZMod 6), b := (3 : ZMod 6)
```

Run batch evaluation on the bundled synthetic demo ([examples/demo.jsonl](examples/demo.jsonl)) or multi-shard benchmarks:

```bash
./stat-diff eval-jsonl examples/demo.jsonl --out demo_results.jsonl --eval-downstream
python3 scripts/aggregate_eval_jsonl.py demo_results.jsonl

# Large benchmarks (crash-isolated shards, full Mathlib, resume support)
lake env python3 scripts/run_eval_supervised.py \
  --input <input.jsonl> \
  --run-dir runs/my_eval/shards \
  --shards 6 \
  --full-mathlib \
  --eval-downstream \
  --merged-out runs/my_eval/results.jsonl
```

### 2. Docker (Self-Contained Environment)

Build a self-contained image with `elan`, Lean `v4.36.0`, cached Mathlib `.olean`s, and the compiled `stat-diff` binary:

```bash
docker build -t lean-stat-diff:frozen-v1 .
docker run --rm lean-stat-diff:frozen-v1 compare \
  "∀ (n : ℕ), n < n + 1" \
  "∀ (n : ℕ), n < n"
```

---

## Benchmarks & Third-Party Licensing

Third-party benchmark datasets and external scripts are **not redistributed** inside this repository. Use [`scripts/download_benchmarks.py`](scripts/download_benchmarks.py) to fetch upstream artifacts directly:

| Resource | Upstream Source | License | Redistribution Status |
|---|---|---|---|
| `ProofNetVerif` | `PAug/ProofNetVerif` (HuggingFace) | MIT (card) + textbook informal problems | Downloaded via script |
| `ProofNet-Verified` | `marcusm117/ProofNet-Verified` (`57c4e00`) | Apache-2.0 | Downloaded via script |
| `FormalRx-Test` | `LARK-Lab/FormalRx-Test` (HuggingFace) | Upstream dataset terms | Not bundled (fetched from HuggingFace) |
| `LeanInteract` (`beq_plus.py`) | `augustepoiroux/LeanInteract` | MIT (`Copyright (c) 2025`) | Downloaded via script |
| `SemantEq` (`pnv_test_verdicts.jsonl`, `SemantEq-Verif`) | `hlxr89/SemantEq` (`v1.4.2`, `31947564`) | Apache-2.0 (repo) | Not bundled or fetched; see `scripts/download_benchmarks.py --print-semanteq-info` |
| `atp-checkers` | Upstream `Lean v4.30.0-rc2` repo (`3e7e99d`) | Upstream repo terms | Not bundled (run externally for supplementary baseline) |

All bundled synthetic examples in [`examples/demo.jsonl`](examples/demo.jsonl) and [`Examples.lean`](Examples.lean) are original to this repository.

---

## Known Limitations

1. **Truth collapse & dual-false masking:** `strict` mode filters whole-statement truth collapses (`any_side_proved = true`), but cannot prevent classical *sub-goal* collapses inside biconditionals (9 observed on FormalRx) and does not filter *dual-false* pairs where `EQUIVALENT` returns before `BOTH_FALSIFIED` with `any_side_proved = false` (5 pairs observed across PNV `test` and FormalRx, whose single-statement refutations are suppressed from the top-level verdict).
2. **About half of pairs remain `UNKNOWN`:** Primarily due to incompatible binder signatures or search/alignment budget limits (~half of pairs across ProofNetVerif and FormalRx yield no certified conclusion; coverage on FormalRx climbs from 14.2% at 60 s to 39.5% at 35 min).
3. **Lean / Mathlib toolchain pin:** Verified on Lean `v4.36.0` / Mathlib `v4.36.0`. Porting to other Lean releases requires updating `lean-toolchain` and metaprogramming APIs.
4. **Cross-toolchain evaluation & baseline versions:** Archived `BEq+` runs span Lean `v4.8.0` (ProofNetVerif) and `v4.30.0-rc1` (FormalRx / SemantEq-Verif), `SemantEq` runs span `v4.30`, `atp-checkers` ran on `v4.30.0-rc2`, and 14 pairs in `SemantEq-Verif` failed elaboration when moved to `v4.36.0` alongside 2 timeout/crash runs.

---

## Citation & License

- **License**: [Apache License 2.0](LICENSE)
- **Citation**: See [CITATION.cff](CITATION.cff)
