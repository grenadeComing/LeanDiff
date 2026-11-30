# LeanDiff (`lean-stat-diff`, `frozen-v1`)

A **synchronous-kernel-certified differential analyzer** for Lean 4 / Mathlib statements (`v4.36.0`).

Given any two Lean 4 statements $S_1$ and $S_2$ in a shared import context, **LeanDiff** extends evaluation beyond binary equivalence checking (`"are they equivalent?"`) to also answer `"where do they differ?"`. It combines single-statement counterexample and vacuity search with pairwise equivalence, one-way implication, component-level contract analysis (`SEPARATED_COMPONENTS`, `DISJOINT_CONCLUSIONS`, `BROADER_DOMAIN`, `SHARPER_CONCLUSION`, `TIGHTER_SUBJECT_BOUND`), and simplified residual obligations ($R$)—serving both as a standalone auditing tool and as a verified symbolic frontend for LLM judges.

---

## Structured Diagnostic Output & Trust Model

Every non-`UNKNOWN` Layer 1 verdict, counterexample, vacuity proof, Layer 2 contract certificate, and refuted residual elaborates into a closed, `sorry`-free, metavariable-free theorem over the original input declarations, checked synchronously by Lean 4's C++ kernel (`Environment.addDeclCore` with `Elab.async = false`) and audited via `Lean.collectAxioms` to depend solely on `{propext, Classical.choice, Quot.sound}`.

| Module | Diagnostic Information Returned | Certificate / Key Verdicts |
| :--- | :--- | :--- |
| **Elaboration & Domain** | Full elaborated types, implicit & typeclass binders, silent `autoImplicit` alerts, partial-op guards ($\mathbb{N}$ sub, `/`, $^{-1}$, `sqrt`, `log`, `choose`) | Concrete violation witness $\vec{w}$ when premises permit hazard |
| **Single-Statement** | Independent falsity with typed counterexample bindings (`x := w`), vacuous-premise detection, standalone provability flag | $\vdash \neg S_i$, $\vdash \forall \vec{x}_i, \neg\mathrm{Pre}_i$, or $\vdash S_i$ (`*_FALSIFIED`, `VACUOUS_*`) |
| **Whole-Statement (Layer 1)** | Closed logical relation over $(S_1, S_2)$, equivalence proof-route tier (definitional, structural, or search), strict truth-collapse filter | $\vdash S_1 \leftrightarrow S_2$ (`EQUIVALENT`), $\vdash S_i \land \neg S_j$ (`*_TRUE_*_FALSE`), $\vdash S_i \to S_j$ (`IMPLIES_*_ONLY`), or `UNKNOWN` |
| **Component Contract (Layer 2)** | Matched binder bijection $\pi$, alignment exhaustion count, domain or conclusion asymmetry, directional separation witnesses | `ALIGNED_EQUIVALENT`, `SEPARATED_COMPONENTS`, `*_BROADER_DOMAIN`, `*_SHARPER_CONCLUSION`, `*_TIGHTER_SUBJECT_BOUND`, `DISJOINT_CONCLUSIONS` |
| **Residual ($R$) & Judge Prompt** | Simplified remaining obligation $R$ after cancelling shared clauses, $\neg R$ witness search, deterministic `Proved:` bullets | Exact $\vdash R \leftrightarrow C_\pi$ or sufficient $\vdash R \to C_\pi$; $\vdash \neg R$ if refuted |

*Wildcards `*` denote side prefixes `LEFT`, `RIGHT`, or `BOTH` (for $S_1$, $S_2$, or both).*

---

## Quick Start

### 1. Native Build (Lean `v4.36.0` + Mathlib Cache)

Install [`elan`](https://github.com/leanprover/elan) (`lean-toolchain` selects `leanprover/lean4:v4.36.0` automatically), then clone and build:

```bash
git clone https://github.com/grenadeComing/lean-stat-diff.git
cd lean-stat-diff

# Fetch precompiled Mathlib v4.36.0 oleans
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

Run batch evaluation on the bundled synthetic demo ([`examples/demo.jsonl`](examples/demo.jsonl)) or multi-shard benchmarks:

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

## Benchmark Results (`frozen-v1`, Lean `v4.36.0`)

Full per-split and per-model summary tables are archived in [`benchmarks/`](benchmarks/):
- [`benchmarks/frozen_v1_paper_metrics.json`](benchmarks/frozen_v1_paper_metrics.json) — ProofNetVerif (`valid`, `test`, `Excl-7`) and FormalRx headline metrics
- [`benchmarks/postfreeze_summary.json`](benchmarks/postfreeze_summary.json) — `atp-checkers`, same-version single-statement ablation, Layer 2 `contract_rel` breakdowns, and `SemantEq-Verif`
- [`benchmarks/pnv_judge_8models_summary.json`](benchmarks/pnv_judge_8models_summary.json) — 8-model × 3-run downstream judge results on ProofNetVerif `valid` / `test`
- [`benchmarks/semanteq_verif_judge_8models_summary.json`](benchmarks/semanteq_verif_judge_8models_summary.json) — 8-model × 3-run out-of-distribution judge results on `SemantEq-Verif`

### 1. ProofNetVerif `test` (1,276 compiled pairs: 465 published correct, 811 published incorrect)

| Metric | `BEq+` (`v4.8.0`) | `SemantEq-Eval` (`v1.4.2`) | `LeanDiff` (Ours) |
| :--- | :---: | :---: | :---: |
| Pairs with a certified conclusion | 238 (18.7%) | 459 (36.0%) | **489 (38.3%)** |
| Incorrect: certified refutation / vacuity | 0 | 0 | **80 (9.9% of 811)** |
| Incorrect: certified conclusion other than equiv. | 0 | 127 (15.7%, 1-way) | **167 (20.6% of 811)** |
| Certified one-way implications | 0 | **217** | 157 |
| Correct equivs lost if dropped from 3-way union | +7 | +5 | **+21** *(union recall 55.1% $\to$ 59.6%)* |
| Equivalence precision / recall (%) | 98.7 / 50.5 | **100.0 / 52.0** | 99.6 / 50.8 *(lenient: 98.0 / 52.3)* |

- **Refutation & relabelling audit:** **80 / 84** refutation/vacuity certificates carry a published `incorrect` label (77 candidate-side, 3 flawed reference Munkres 29.4); all remaining 4 move to `incorrect` under SemantEq's positive-split re-adjudication (**84 / 84**).
- **Layer 2 component separations:** Where BEq+, SemantEq, and LeanDiff whole-statement checks return no verdict, Layer 2 still pinpoints `SEPARATED_COMPONENTS` on **24 additional pairs** across 7 exercises (all 24 published `incorrect`; 23 / 24 also unflagged by `atp-checkers`; 28 pairs overall on PNV `test`).
- **Single-statement reference audit:** Confirms **12 / 12** expert-verified false references (`9 / 9` on ProofNet, `3 / 3` on ProofNet#) with 0 false alarms.

### 2. FormalRx-Test OOD Comparison (1,719 mutually loadable pairs; 1,746 standalone)

Evaluated with zero benchmark-specific tuning on the directly loadable simple-header theorem subset (**1,776** of 5,239 misaligned pairs in `LARK-Lab/FormalRx-Test`) under a uniform 35-min per-pair cap (60 s per-proof-attempt cap for `BEq+`):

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

- `+7.6 pp` over `SemantEq-Eval` (theorem-clustered 95% CI `[+5.3, +9.8]` pp, $p < 10^{-4}$), with **341 / 341 (100%)** directional agreement on shared one-way implications (standalone 1,746-loadable total: `687 / 1,746 = 39.3%`).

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

### 3. Single-Statement Refutation (`atp-checkers` & Ablation) and `SemantEq-Verif`

1. **Single-statement refutation & same-toolchain ablation (`4,732` unique statements across PNV `test` and FormalRx):**

| Dataset / Tool (Toolchain) | Completed (pred/ref) | Cand. (Inc.) | Any (Inc.) | Overlap vs. Pairwise (`Sh / LD / Tool`) |
| :--- | :---: | :---: | :---: | :---: |
| **PNV test** (`1,276`; Pairwise LD: cand 81 [77], any 84 [80]) | | | | |
| `atp-checkers` (`v4.30.0-rc2`, proven CEx/Vac) | 1275 / 1276 | 37 (34) | 37 (34) | 26 / 58 / 11 *(6 decide, 5 Plausible)* |
| `LeanDiff sanity` ablation (`v4.36.0`) | 1274 / 1270 | 83 (77) | 86 (80) | 84 / 0 / 2 *(2 dual-false equivs)* |
| **FormalRx** (`1,719`; Pairwise LD: cand 172, any 189) | | | | |
| `atp-checkers` (`v4.30.0-rc2`, proven CEx/Vac) | 1681 / 1681 | 62 (62) | 66 (66) | 54 / 135 / 12 *(8 decide, 4 Plausible)* |
| `LeanDiff sanity` ablation (`v4.36.0`) | 1711 / 1714 | 177 (177) | 194 (194) | 189 / 0 / 5 *(3 dual-false, 2 crashed)* |

- `LeanDiff sanity` recovers **84 / 84** (PNV test) and **189 / 189** (FormalRx) Layer 1 refutations, confirming that whole-statement refutations come from single-statement search while pairwise comparison adds equivalence, one-way implications, and Layer 2 `SEPARATED_COMPONENTS` (**28** PNV test pairs; **6** FormalRx pairs).

2. **Competition & research benchmark: `SemantEq-Verif` (`226` IMO, Putnam, and Erdős pairs: `92` equiv, `134` non-equiv; `210 / 226` `OK` on `v4.36.0`):**

| Metric / Diagnostic Category | `BEq+` (`v4.30`) | `SemantEq-Eval` (`v4.30`) | `LeanDiff strict` (`v4.36.0`) |
| :--- | :---: | :---: | :---: |
| Equivalent (92): TP / FP | 21 / 0 | 23 / 0 | 24 / 1 *(3-way union: 25 / 92)* |
| Equivalent (92): Precision / Recall | 100.0% / 22.8% | 100.0% / 25.0% | 96.0% / 26.1% |
| Non-equiv. (134): One-way (`cand→ref / ref→cand`) | 0 | 18 (10 + 8) | **22 (9 + 13)** *(11/11 shared agree)* |
| Non-equiv. (134): Candidate refuted ($\neg S_2$) | 0 | 0 | **7** *(5 IMO/Putnam, 2 Erdős)* |
| Non-equiv. (134): `SEPARATED_COMPONENTS` | 0 | 0 | **9** *(3 IMO problems)* |

### 4. Downstream LLM Judges (8 Open Models, 4B–685B, 3 Runs per Arm)

Passing only kernel-proved outputs (`Proved-only`, omitting unresolved $R$) under an identical prompt and gating template across 8 open-weight models (`4B` to `685B`, temperature 0, mean gain in percentage points vs. `Alone`):

1. **ProofNetVerif `test` (`1,276` pairs, 7-arm paired comparison):**

| Model | `Alone` (%) | `+LeanDiff` (%) | Gain | `+BEq+` | `+B∪ATP` | `+Sem. (eq.)` | `+Sem. (all)` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Gemma 3 4B | 72.2 | 76.8 | **+4.6** | +2.5 | +3.0 | +2.8 | +2.9 |
| Llama 3.1 8B | 46.6 | 48.2 | **+1.6** | +0.3 | +1.0 | +0.3 | +0.9 |
| Mistral Small 24B | 77.5 | 79.8 | **+2.4** | +0.6 | +0.6 | +0.4 | +0.6 |
| Gemma 4 26B | 83.0 | 84.0 | **+1.0** | +0.1 | +0.1 | +0.2 | +0.3 |
| Llama 3.3 70B | 83.1 | 83.4 | +0.3 | +0.7 | **+0.8** | +0.5 | -0.3 |
| Qwen 2.5 72B | 80.3 | 82.4 | **+2.1** | +0.8 | +1.0 | +0.8 | -0.2 |
| Qwen3 235B-A22B | 84.5 | 85.4 | **+0.9** | +0.4 | +0.4 | +0.4 | +0.1 |
| DeepSeek V3.2 | 86.8 | 86.8 | 0.0 | **+0.1** | **+0.1** | **+0.1** | **+0.1** |

- Leads all external baseline arms on **6 / 8** models overall and **8 / 8** across the 418-pair decisive-certificate union (`+1.0` to `+13.5` pp over `Alone`; `+0.6` to `+4.9` pp above the best baseline per model). Across **+493** net correct test judgments in 24 runs (`943` fixed / `450` broken), gains come from separation/domain witnesses (**+203** on 41 pairs, including **+22.4 pp** over character-identical `+Sem. (all)` one-way prompts on 11 shared pairs), refutation/vacuity (**+201** on 84 pairs), and equivalence (**+183** on 248 pairs), partially offset by bare one-way implications (**-94** on 140 pairs).

2. **Out-of-distribution `SemantEq-Verif` (`226` IMO, Putnam, and Erdős pairs, 6-arm comparison):**

| Model | `Alone` (%) | `+LeanDiff` (%) | Gain | `+BEq+` | `+Sem. (eq.)` | `+Sem. (all)` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| Gemma 3 4B | 59.7 | 63.9 | **+4.1** | +2.4 | +2.8 | +2.7 |
| Llama 3.1 8B | 44.0 | 43.7 | -0.3 | 0.0 | 0.0 | **+0.6** |
| Mistral Small 24B | 61.2 | 62.7 | **+1.5** | +0.3 | +0.3 | -1.0 |
| Gemma 4 26B | 71.4 | 73.9 | **+2.5** | +0.1 | +0.1 | +0.9 |
| Llama 3.3 70B | 71.5 | 73.5 | **+1.9** | 0.0 | 0.0 | -1.3 |
| Qwen 2.5 72B | 66.1 | 67.6 | **+1.5** | +0.4 | +0.4 | -1.9 |
| Qwen3 235B-A22B | 67.1 | 70.1 | **+2.9** | 0.0 | 0.0 | -0.7 |
| DeepSeek V3.2 | 78.2 | 78.8 | **+0.6** | **+0.6** | **+0.6** | +0.3 |

- Improves **7 / 8** models and beats all external baselines on **6 / 8** (tying equivalence baselines on DeepSeek V3.2 at `+0.6` pp), lifting Llama 3.3 70B (`+1.9` pp) and Qwen3 235B-A22B (`+2.9` pp) where equivalence baselines give `0.0` pp. Across **+100** net correct judgments in 24 runs (`192` fixed / `92` broken), gains are driven by 9 IMO `SEPARATED_COMPONENTS` pairs (**+61**) and 7 candidate refutations (**+53**), plus equivalences (**+10**), partially offset by bare one-way implications (**-25**).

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
3. **Frontier-judge ceiling & FormalRx judge scope:** Even where `SemantEq-Verif` restores headroom for 70B–235B judges (`+1.9` / `+2.9` pp), gains on DeepSeek V3.2 remain modest (`0.0` pp on PNV `test`; `+0.6` pp on `SemantEq-Verif`); FormalRx pairs lack second-statement counterparts for `Aligned` entries and are 100% negative on the loadable `Misaligned` set, so downstream judge tests focus on PNV and `SemantEq-Verif`.
4. **Lean / Mathlib toolchain pin:** Verified on Lean `v4.36.0` / Mathlib `v4.36.0`. Porting to other Lean releases requires updating `lean-toolchain` and metaprogramming APIs.
5. **Cross-toolchain evaluation & baseline versions:** Archived `BEq+` runs span Lean `v4.8.0` (ProofNetVerif) and `v4.30.0-rc1` (FormalRx / SemantEq-Verif), `SemantEq` runs span `v4.30`, `atp-checkers` ran on `v4.30.0-rc2`, and 14 pairs in `SemantEq-Verif` failed elaboration when moved to `v4.36.0` alongside 2 timeout/crash runs.

---

## Citation & License

- **License**: [Apache License 2.0](LICENSE)
- **Citation**: See [CITATION.cff](CITATION.cff)
