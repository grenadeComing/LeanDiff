# `lean-stat-diff` (`frozen-v1`)

A **synchronous-kernel-certified differential analyzer** for mathematical formalizations in Lean 4 + Mathlib (`v4.36.0`).

Given a reference statement $S_1$ and a candidate statement $S_2$, `lean-stat-diff` moves beyond binary equivalence checking. It emits Lean-kernel-checked **equivalence proofs**, **concrete counterexamples**, **premise-vacuity proofs**, **one-way implications**, and **simplified residual obligations**—serving both as a standalone auditing/evaluation analyzer and as a decisive symbolic frontend for LLM judges.

---

## Verdicts & Trust Model

Every non-`UNKNOWN` verdict (including counterexamples, vacuity proofs, and refuted residuals) elaborates into a closed, `sorry`-free, metavariable-free theorem over the original input declarations, checked synchronously by Lean 4's C++ kernel (`Environment.addDeclCore` with `Elab.async = false`) and audited via `Lean.collectAxioms` to depend only on `{propext, Classical.choice, Quot.sound}`.

| Verdict | Kernel-Checked Certificate |
| :--- | :--- |
| **Equivalent** | Proof of $S_1 \leftrightarrow S_2$ |
| **One side false** | Proof of $\neg S_i$ with a concrete counterexample witness |
| **One true, one false** | Proofs of $S_i$ and $\neg S_j$ |
| **Vacuous** | Proof that premises of $S_i$ are contradictory |
| **One-way implication** | Proof of $S_i \to S_j$ |
| **Unknown** | None |

---

## Key Results (`frozen-v1`, Lean `v4.36.0`)

Full per-split metrics (`valid`, `test`, `sharp_audit`, and `Excl-7`) are archived in [benchmarks/frozen_v1_paper_metrics.json](benchmarks/frozen_v1_paper_metrics.json).

### 1. ProofNetVerif `test` (1,276 compiled pairs: 465 correct, 811 incorrect)

| Metric | `BEq+` (`v4.8.0`) | `SemantEq-Eval` (`v1.4.2`) | `lean-stat-diff` (Ours) |
| :--- | :---: | :---: | :---: |
| Pairs with a certified conclusion | 238 (18.7%) | 459 (36.0%) | **489 (38.3%)** |
| Incorrect: certified refutation / vacuity | 0 | 0 | **80 (9.9% of 811)** |
| Incorrect: any certified conclusion | 3 (false equiv.) | 127 (15.7%, 1-way) | **172 (21.2%)** |
| Equivalence precision / recall | 98.7% / 50.5% | 100.0% / 52.0% | 99.6% / 50.8% *(lenient: 98.0% / 52.3%)* |
| Unique correct equiv. lost if removed from 3-way union | +7 | +5 | **+21** *(union recall 55.1% → 59.6%)* |

- Across all 84 test pairs with a kernel-checked refutation or vacuity certificate, **95.2%** (80 / 84) match the benchmark's incorrect label.
- **Single-statement reference audit:** Confirms **12 / 12** expert-verified false reference statements (`9 / 9` on original ProofNet, `3 / 3` on ProofNet#) with **0 false alarms**.
- *Baseline note:* `SemantEq-Eval` (`hlxr89/SemantEq` v1.4.2, Lean `v4.30`) also emits 217 audited one-way Lean proofs (`LikelyTooStrong`: 119, `LikelyTooWeak`: 98) without refuting the converse. `BEq+` was run on Lean `v4.8.0`. See [benchmarks/frozen_v1_paper_metrics.json](benchmarks/frozen_v1_paper_metrics.json) for full `valid` (`1,533` compiled), `sharp_audit` (`959` test), and `Excl-7` (`1,202` test) tables.

### 2. Downstream LLM Judge (`ProofNetVerif test`, 1,276 pairs, 6 open models × 3 runs)

Accuracy gain (percentage points vs. `Alone`) when feeding only kernel-proved conclusions (`Proved-only`) under an identical prompt and gating interface:

| Model | Alone (%) | `+Ours` | `+BEq+` | `+SemantEq (eq.)` | `+SemantEq (all)` |
| :--- | :---: | :---: | :---: | :---: | :---: |
| Llama 3.1 8B | 46.6 | **+1.9** | +0.3 | +0.3 | +0.9 |
| Gemma 3 4B | 72.2 | **+4.6** | +2.5 | +2.8 | +2.9 |
| Mistral Small 24B | 77.5 | **+2.4** | +0.5 | +0.4 | +0.6 |
| Llama 3.3 70B | 83.1 | +0.3 | **+0.7** | +0.5 | -0.3 |
| Qwen 2.5 72B | 80.3 | **+2.1** | +0.8 | +0.8 | -0.2 |
| Gemma 4 26B | 83.0 | **+1.0** | +0.1 | +0.2 | +0.3 |

`lean-stat-diff` delivers the highest gain on **5 / 6** models overall and **6 / 6** against full SemantEq (`+SemantEq (all)`). Kernel-certified refutations and vacuity proofs drive the largest improvement (**+12.3 pp** net gain on test), whereas unrefuted one-way implications hurt 70B judges regardless of which tool emits them.

### 3. Zero-Tuning OOD Profile: FormalRx (1,776-pair theorem subset; 1,746 loadable under 35-min cap)

Evaluated with zero benchmark-specific tuning on the **1,776** directly loadable simple-header competition/textbook theorem pairs out of 5,239 misaligned pairs in `LARK-Lab/FormalRx-Test` (3,463 Mathlib file-context or non-theorem pairs excluded).

| Error Group | Loadable | Certified Non-Equiv. | Detection Rate |
| :--- | :---: | :---: | :---: |
| **A1:** Strength-changing (missing/redundant premise, quantifier) | 550 | 276 | 50.2% |
| **A2:** Premise, constraint, order, or connective errors | 620 | 285 | 46.0% |
| **B:** Object, value, operator, range, or conclusion changes | 538 | 106 | 19.7% |
| **C:** Concept-level errors (extremum, cardinality, auxiliary) | 38 | 20 | 52.6% |
| **All loadable pairs** | **1,746** | **687** | **39.3%** |

*Overall breakdown (1,746 loadable): 687 certified non-equivalence conclusions (148 candidate falsified/vacuous, 496 one-way implications, 43 other refutations/vacuity), 94 `EQUIVALENT`, 928 `UNKNOWN`, and 37 timeouts/crashes (>35 min).*

#### Highlighted Error Types (Aligned with Tool Strengths)

Strongest coverage on logical, constraint, and concept shifts alongside Group B perturbations where concrete counterexamples settle differences that implication-only checks miss:

| Grp | Error Type | Detected / Loadable | Rate | Breakdown |
| :---: | :--- | :---: | :---: | :--- |
| A1 | `Redundant Premise` | 20 / 27 | **74.1%** | 16 1-way, 1 cand refuted, 3 other |
| C | `Extremum Concept Error` | 17 / 26 | **65.4%** | 16 1-way, 1 cand refuted |
| A1 | `Missing Premise` | 173 / 268 | **64.6%** | 140 1-way, 31 cand refuted, 2 other |
| A2 | `Positivity Constraint Error` | 123 / 228 | **53.9%** | 92 1-way, 23 cand refuted, 8 other |
| A2 | `Logical Connective Misuse` | 54 / 103 | **52.4%** | 41 1-way, 10 cand refuted, 3 other |
| A2 | `Incorrect Premise` | 25 / 52 | **48.1%** | 20 1-way, 5 cand refuted |
| A2 | `Bound Constraint Error` | 28 / 62 | **45.2%** | 20 1-way, 6 cand refuted, 2 other |
| A2 | `Partial Order Error` | 47 / 125 | **37.6%** | 40 1-way, 7 cand refuted |
| B | `Object Type Error` | 7 / 20 | **35.0%** | 4 cand refuted, 2 other, 1 1-way |
| B | `Conclusion Error` | 27 / 83 | **32.5%** | 7 cand refuted, 2 other, 18 1-way |
| B | `Coefficient/Constant Error` | 24 / 94 | **25.5%** | 18 cand refuted, 6 1-way |
| B | `Operator Precedence Error` | 16 / 87 | **18.4%** | 10 cand refuted, 3 other, 3 1-way |
| B | `Range Error` | 14 / 90 | **15.6%** | 6 cand refuted, 3 other, 5 1-way |

<details>
<summary>Full breakdown across all 25 present FormalRx error types</summary>

Three of FormalRx's 28 misaligned categories have zero pairs in this directly loadable 1,776-pair subset because all instances require local Mathlib context or non-theorem headers: *Exponent/Power Error* (73 pairs in the 5,239 set), *Infinity Misinterpretation* (7), and *Integration/Differentiation Confusion* (10).

| Grp | Error Type | Loadable | Detected | Rate | CandF | 1-Way | Other | Equiv. | Unk. | TO |
| :---: | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| A1 | Redundant Premise | 27 | 20 | 74.1% | 1 | 16 | 3 | 1 | 6 | 0 |
| A1 | Missing Premise | 268 | 173 | 64.6% | 31 | 140 | 2 | 9 | 77 | 9 |
| A1 | Quantifier Strengthening | 91 | 31 | 34.1% | 8 | 22 | 1 | 10 | 49 | 1 |
| A1 | Quantifier Weakening | 164 | 52 | 31.7% | 1 | 41 | 10 | 2 | 109 | 1 |
| A2 | Positivity Constraint Error | 228 | 123 | 53.9% | 23 | 92 | 8 | 11 | 89 | 5 |
| A2 | Logical Connective Misuse | 103 | 54 | 52.4% | 10 | 41 | 3 | 9 | 38 | 2 |
| A2 | Incorrect Premise | 52 | 25 | 48.1% | 5 | 20 | 0 | 2 | 25 | 0 |
| A2 | Bound Constraint Error | 62 | 28 | 45.2% | 6 | 20 | 2 | 4 | 30 | 0 |
| A2 | Partial Order Error | 125 | 47 | 37.6% | 7 | 40 | 0 | 3 | 74 | 1 |
| A2 | Domain Constraint Error | 48 | 8 | 16.7% | 1 | 7 | 0 | 5 | 34 | 1 |
| A2 | Variable Constraint Error | 2 | 0 | 0.0% | 0 | 0 | 0 | 0 | 2 | 0 |
| B | Object Type Error | 20 | 7 | 35.0% | 4 | 1 | 2 | 1 | 12 | 0 |
| B | Conclusion Error | 83 | 27 | 32.5% | 7 | 18 | 2 | 8 | 44 | 4 |
| B | Coefficient/Constant Error | 94 | 24 | 25.5% | 18 | 6 | 0 | 2 | 67 | 1 |
| B | Operator Precedence Error | 87 | 16 | 18.4% | 10 | 3 | 3 | 10 | 53 | 8 |
| B | Function Confusion | 22 | 4 | 18.2% | 3 | 1 | 0 | 3 | 15 | 0 |
| B | Range Error | 90 | 14 | 15.6% | 6 | 5 | 3 | 0 | 74 | 2 |
| B | Index/Subscript Error | 25 | 3 | 12.0% | 1 | 2 | 0 | 3 | 18 | 1 |
| B | Range Shift | 69 | 8 | 11.6% | 3 | 3 | 2 | 1 | 60 | 0 |
| B | Operator Confusion | 30 | 2 | 6.7% | 1 | 0 | 1 | 2 | 25 | 1 |
| B | Truncation Error | 18 | 1 | 5.6% | 1 | 0 | 0 | 7 | 10 | 0 |
| C | Extremum Concept Error | 26 | 17 | 65.4% | 1 | 16 | 0 | 0 | 9 | 0 |
| C | Cardinality Error | 6 | 3 | 50.0% | 0 | 2 | 1 | 0 | 3 | 0 |
| C | Geometric Relationship Error | 1 | 0 | 0.0% | 0 | 0 | 0 | 0 | 1 | 0 |
| C | Auxiliary Construction Error | 5 | 0 | 0.0% | 0 | 0 | 0 | 1 | 4 | 0 |
| **All** | **Total (25 present categories)** | **1,746** | **687** | **39.3%** | **148** | **496** | **43** | **94** | **928** | **37** |

</details>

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
| `SemantEq` (`pnv_test_verdicts.jsonl`) | `hlxr89/SemantEq` (`v1.4.2`, `31947564`) | Apache-2.0 (repo) | Not bundled or fetched; see `scripts/download_benchmarks.py --print-semanteq-info` for URL and SHA256 (`59361e37da90168e4ac6e8815aa0da8442849388355d781d23c0238abf2e5432`) |

All bundled synthetic examples in [`examples/demo.jsonl`](examples/demo.jsonl) and [`Examples.lean`](Examples.lean) are original to this repository.

---

## Known Limitations

1. **Both-false propositions:** Logically, $S_1 \leftrightarrow S_2$ holds whenever both $S_1$ and $S_2$ are false. When both sides are refuted explicitly, `lean-stat-diff` reports `BOTH_FALSIFIED` with concrete witnesses; if two unrefuted false statements are proved biconditional, strict equivalence (`10-A`) filters independent-truth collapse (`any_side_proved`) but not shared falsity.
2. **About half of pairs remain `UNKNOWN`:** Primarily due to incompatible binder signatures or search/alignment budget limits (~half of pairs across ProofNetVerif and FormalRx yield no certified conclusion).
3. **Lean / Mathlib toolchain pin:** Verified on Lean `v4.36.0` / Mathlib `v4.36.0`. Porting to other Lean releases requires updating `lean-toolchain` and metaprogramming APIs.
4. **Baseline Lean-version asymmetry:** Archived `BEq+` comparison numbers on ProofNetVerif were measured on Lean `v4.8.0` / Mathlib `v4.8.0`, and `SemantEq` published `test`-only verdicts on Lean `v4.30`.

---

## Citation & License

- **License**: [Apache License 2.0](LICENSE)
- **Citation**: See [CITATION.cff](CITATION.cff)
