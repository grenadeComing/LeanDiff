# LeanDiff: Kernel-Checked Differential Analysis of Lean 4 Statements

[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](https://github.com/leanprover/lean4)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-blue.svg)](https://github.com/leanprover-community/mathlib4)
[![Release](https://img.shields.io/badge/release-v2.0-green.svg)](https://github.com/grenadeComing/LeanDiff/releases/tag/v2.0)
[![License](https://img.shields.io/badge/License-Apache_2.0-lightgrey.svg)](LICENSE)

**LeanDiff** (`lean-stat-diff`) is a **purely symbolic, deterministic, zero-LLM** failure and differential analyzer for Lean 4 / Mathlib (`v4.36.0`).

Given any two Lean 4 statements `S₁` and `S₂` in a shared import context, existing symbolic equivalence checkers ask only `"are they equivalent?"` and abstain or return a bare one-way arrow when equivalence search fails. **LeanDiff** goes further to answer **`"where do they differ?"`**—unifying higher-order single-statement counterexample and vacuity search with pairwise binder alignment, bidirectional entailment, component-contract comparison, and simplified residual extraction (`R`). Every emitted verdict, witness, vacuity theorem, component relation, and residual refutation is compiled into a closed, `sorry`-free theorem and checked synchronously by Lean 4's C++ kernel (`Environment.addDeclCore` with `Elab.async = false`) under `{propext, Classical.choice, Quot.sound}`.

---

## What's new in v2

- **Consistent verdicts.** LeanDiff now collects every kernel-checked fact
  first and derives the verdict from them. Pairs where both statements are
  false are reported as such, not just as "equivalent".
- **Three-layer output.** Each result reports (1) whether each statement is
  true, false, or vacuous, (2) the logical relation between the two, and
  (3) where they differ, with the source of every conclusion marked.
- **Stronger counterexample search.** Generic boundary values (0, ⊥, ∅),
  the types `Unit` and `Empty`, types taken from the statement itself, and
  substitution from equality premises.
- **Report for unaligned pairs.** When two statements cannot be aligned,
  LeanDiff lists each side's variables, premises, and conclusion and states
  why alignment failed, without making a judgment.

The previous version is available in the [v1.0 release](https://github.com/grenadeComing/LeanDiff/releases/tag/v1.0).

The v2 acceptance suite covers 40 single-statement cases, 22 residual cases and 200 validation pairs. The full benchmark tables below report v1.0. [Acceptance reports](https://github.com/grenadeComing/LeanDiff/blob/main/docs/releases/v2.0/README.md) · [GCP reproduction guide](https://github.com/grenadeComing/LeanDiff/blob/main/docs/releases/v2.0/GCP.md) · [Output field migration](https://github.com/grenadeComing/LeanDiff/blob/main/docs/releases/v2.0/fields.md)

## Why LeanDiff?

| System | Scope | Equiv. | One-way | Refute+Wit. | Vacuity | Residual | Kernel Proof | Public Code |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Lean Disprove (2026) | Single | — | — | ✓ | — | — | ✓ | ✓ |
| atp-checkers (ICML '26) | Single | — | — | ✓ | ✓ | — | Partial | ✓ |
| BEq+ (EMNLP '25) | Pairwise | ✓ | — | — | — | — | ✓ | ✓ |
| ACE (2026) | Pairwise | ✓ | — | `SAE-Ineq.` | — | — | Partial | — |
| SemantEq-Eval (2026) | Pairwise | ✓ | ✓ | — | — | — | ✓ | ✓ |
| **LeanDiff (Ours)** | **Single + Pair.** | **✓** | **✓** | **✓** | **✓** | **✓** | **✓** | **✓** |

- **Separates diverging true theorems:** When *both* `S₁` and `S₂` are true theorems (so single-statement refutation cannot fire), LeanDiff cancels matched clauses and extracts concrete separation witnesses—recovering **24** ProofNetVerif `test` pairs (7 exercises, all published incorrect; 23/24 missed by `atp-checkers`), **25** FormalRx `UNKNOWN` pairs, and **9** IMO pairs on `SemantEq-Verif` left undecided by all whole-statement checkers.
- **Disambiguates bare one-way implications:** A bare one-way proof (`S₁ → S₂`) leaves open whether an assumption was narrowed or the converse simply failed to prove. On ProofNetVerif `test`, **17 / 17 (100%)** one-way pairs accompanied by a LeanDiff separation witness are labelled incorrect, versus **70 / 140 (50.0%)** on bare one-way pairs.
- **2.3×–2.9× more refutations and vacuity proofs than `atp-checkers`:** Certifies **84 vs. 37** refutations/vacuities on ProofNetVerif `test` (**84 / 84** confirmed incorrect under SemantEq re-adjudication, catching **4 / 4** false `correct` labels) and **189 vs. 66** on FormalRx, plus **12 / 12** flawed references on ProofNet (`9/9`) and ProofNet# (`3/3`) with 0 false alarms.
- **Practical speed & verified LLM judge utility:** Runs at a median of **22.7 s** per pair on ProofNetVerif `test` and matches `SemantEq-Eval` end-to-end wall-clock throughput on 1,776 FormalRx pairs (**7.4 h vs. 7.5 h**). When assisting 8 open-weight LLM judges, LeanDiff improves accuracy on **7 / 8** models on both ProofNetVerif and `SemantEq-Verif` (and adds **+22.4 pp** over byte-identical SemantEq bare one-way prompts on shared separated pairs), while showing that bare one-way implications and unproved residuals degrade larger judges.

---

## Flagship Showcase (`./stat-diff compare`)

### Example A: Separating Two True Theorems (`test_0219`, Herstein Ex. 2.1.18)

`S₁` states that every finite group of **even order** contains an involution; `S₂` narrows the assumption to **groups of order 2**. Both statements are true theorems—so `BEq+`, `SemantEq-Eval`, and `atp-checkers` all return no verdict—yet LeanDiff cancels the shared conclusion and exhibits the order-6 group `S₃` (`Equiv.Perm (Fin 3)`) missed by `S₂`:

```bash
./stat-diff compare --full-mathlib \
  "∀ {G : Type*} [Group G] [Fintype G], Even (Fintype.card G) → ∃ (a : G), a ≠ 1 ∧ a = a⁻¹" \
  "∀ {G : Type*} [Group G] [Fintype G], Fintype.card G = 2 → ∃ (a : G), a ≠ 1 ∧ a⁻¹ = a"
```

```text
Verdict     : IMPLIES_LEFT_ONLY (via domain-subsumption, 25822 ms)
Left  (S₁)  : ∀ {G : Type*} [Group G] [Fintype G], Even (Fintype.card G) → ∃ (a : G), a ≠ 1 ∧ a = a⁻¹
Right (S₂)  : ∀ {G : Type*} [Group G] [Fintype G], Fintype.card G = 2 → ∃ (a : G), a ≠ 1 ∧ a⁻¹ = a
Explanation : S₁ applies to a strictly broader precondition domain than S₂ while preserving the conclusion.
Alignment   : aligned (G) ↔ (G) [all 1/1 alignments refuted]
Sanity S₁   : truth=open_or_contingent, vacuous=false, redundantHyp=false
Sanity S₂   : truth=open_or_contingent, vacuous=false, redundantHyp=false
Contract    : rel=LEFT_BROADER_DOMAIN, domain=left_broader, sharedConc=equivalent, rawConc=equivalent
ContractRel : LEFT_BROADER_DOMAIN
CertKind    : one_way_aligned_imp
CertTheorem : (∀ {G : Type*} [inst : Group G] [inst_1 : Fintype G], Even (Fintype.card G) → ∃ a, a ≠ 1 ∧ a = a⁻¹) →
  ∀ {G : Type*} [inst : Group G] [inst_1 : Fintype G], Fintype.card G = 2 → ∃ a, a ≠ 1 ∧ a⁻¹ = a
CertStatus  : Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified
ContractCert: [domain_subsumes] (∀ {G : Type} [Group G] [inst : Fintype G], Fintype.card G = 2 → Even (Fintype.card G)) ∧
  (¬∀ {G : Type} [Group G] [inst : Fintype G], Even (Fintype.card G) → Fintype.card G = 2) ∧
    ∀ {G : Type} [inst : Group G] [inst_1 : Fintype G],
      Even (Fintype.card G) ∧ Fintype.card G = 2 → (∃ a, a ≠ 1 ∧ a = a⁻¹) → ∃ a, a ≠ 1 ∧ a⁻¹ = a
Components  : [aligned (G) ↔ (G)] domain=left_broader, conc(shared)=equivalent, conc(raw)=equivalent, disjoint=false
Residual    : [EXACT/CONTRACT] ∀ {G : Type} [Group G] [inst : Fintype G], Even (Fintype.card G) ↔ Fintype.card G = 2 (ast: 43/197)
ResidualCert: [residual_suff_exact_contract] (∀ {G : Type} [Group G] [inst : Fintype G], Even (Fintype.card G) ↔ Fintype.card G = 2) →
  ((∀ {G : Type} [inst : Group G] [inst_1 : Fintype G], Even (Fintype.card G) → ∃ a, a ≠ 1 ∧ a = a⁻¹) ↔
    ∀ {G : Type} [inst : Group G] [inst_1 : Fintype G], Fintype.card G = 2 → ∃ a, a ≠ 1 ∧ a⁻¹ = a)
ResidualRef : REFUTED (G := Equiv.Perm (Fin 3))
RefuteCert  : [residual_refuted_exact_target] ¬((∀ {G : Type} [Group G] [inst : Fintype G], Even (Fintype.card G) ↔ Fintype.card G = 2) ∧
    ∀ {G : Type} [inst : Group G] [Fintype G], (∃ a, a ≠ 1 ∧ a = a⁻¹) ↔ ∃ a, a ≠ 1 ∧ a⁻¹ = a)
Witnesses   : domain: G := Equiv.Perm (Fin 3)
```

### Example B: Higher-Order Algebraic Counterexample (`ZMod 6`)

When `S₂` drops `[IsDomain R]` from an integral-domain cancellation property, LeanDiff's higher-order witness DFS instantiates `Type*` and `[CommRing R]` dynamically via `ZMod 6` (`2 * 3 = 0`):

```bash
./stat-diff compare --full-mathlib \
  "∀ {R : Type*} [CommRing R] [IsDomain R] (a b : R), a * b = 0 → a = 0 ∨ b = 0" \
  "∀ {R : Type*} [CommRing R] (a b : R), a * b = 0 → a = 0 ∨ b = 0"
```

```text
Verdict     : LEFT_TRUE_RIGHT_FALSE (via truth-divergence)
Sanity S₁   : truth=proved_true(env_forward_saturate), vacuous=false, redundantHyp=false
Sanity S₂   : truth=refuted_false(R := ZMod 6, a := (2 : ZMod 6), b := (3 : ZMod 6)), vacuous=false, redundantHyp=false
CertKind    : truth_divergence
CertStatus  : Lean.Environment.addDeclCore sync kernel + 3-axiom whitelist verified
OverallRel  : INEQUIVALENT (A→B=DISPROVED, B→A=PROVED_TRIVIALLY)
Witnesses   : ¬S₂: R := ZMod 6, a := (2 : ZMod 6), b := (3 : ZMod 6)
```

---

## Architecture & Diagnostic Output

LeanDiff runs a four-block pipeline with deterministic strict/lenient reporting and cross-layer arbitration:

| Module | Diagnostic Information Returned | Kernel Certificate / Key Verdicts |
| :--- | :--- | :--- |
| **Elaboration & Domain Guards** | Full elaborated types, implicit/typeclass binders, `autoImplicit` alerts, path-sensitive partial-op guards (`ℕ` sub, `/`, `⁻¹`, `sqrt`, `log`, `choose`) | Concrete violation witness when premises permit hazard |
| **Block 1: Single-Statement** | Higher-order dependent DFS (`ZMod 6/4/2/1`, `Equiv.Perm (Fin 3)`, sets, functions, AST boundary seeds) + 3-tier `Prover` | `⊢ ¬Sᵢ`, `⊢ ∀ xᵢ, ¬Preᵢ`, or `⊢ Sᵢ` (`*_FALSIFIED`, `VACUOUS_*`) |
| **Block 2: Whole-Statement (Layer 1)** | 4-tier equivalence/implication cascade (`defEq` → `aligned_iff` → `tactic_cascade` → `skeleton_fol_equiv`) + `strict` collapse filter | `EQUIVALENT`, `*_TRUE_*_FALSE`, `IMPLIES_*_ONLY`, or `UNKNOWN` |
| **Block 3: Component Contract (Layer 2)** | Binder alignment search (`\|Π\| ≤ 24`), `ALIGNED_EQUIVALENT`, domain/conclusion asymmetry & witness synthesis | `SEPARATED_COMPONENTS`, `*_BROADER_DOMAIN`, `*_SHARPER_CONCLUSION`, `*_TIGHTER_SUBJECT_BOUND`, `DISJOINT_CONCLUSIONS` |
| **Block 4: Residual (`R`) & Prompt** | 22-rule rewrite engine (**13 `EXACT` + 9 `SUFFICIENT`**), `¬R` witness refutation, kernel-gated `Proved:` formatter | `⊢ R ↔ C_π` or `⊢ R → C_π`; `⊢ ¬R` if refuted (unresolved `R` suppressed for judges) |

- **`strict` vs. `lenient`:** `strict` demotes `EQUIVALENT` to `UNKNOWN` whenever `any_side_proved = true` to block independent-provability truth collapses.
- **Cross-layer arbitration:** When a non-isomorphic Layer 1 `EQUIVALENT` co-occurs with Layer 2 `*_BROADER_DOMAIN` (e.g., `↔` weakened to `→` with an arithmetically closed converse), consumers are warned of a composite sub-clause collapse.

---

## Quick Start

For a human-readable v2 comparison or a selectable evidence report for a judge, use the [modular report CLI and Python API](docs/modular-report/README.md).

### 1. Native Build (Lean `v4.36.0` + Mathlib Cache)

Install [`elan`](https://github.com/leanprover/elan) (`lean-toolchain` selects `leanprover/lean4:v4.36.0` automatically), then clone and build:

```bash
git clone https://github.com/grenadeComing/LeanDiff.git
cd LeanDiff
git checkout --detach v2.0

# Fetch precompiled Mathlib v4.36.0 oleans
lake exe cache get
lake build stat-diff stat-diff-test

# Run the 79-check regression suite and interactive Lean examples
lake test
lake env lean Examples.lean
```

Run single comparisons, sanity checks, or multi-shard batch evaluations:

```bash
./stat-diff sanity "∀ (n : ℕ), n < n"
./stat-diff eval-jsonl examples/demo.jsonl --out demo_results.jsonl
python3 scripts/aggregate_eval_jsonl.py demo_results.jsonl

# Multi-shard supervised batch evaluation (full Mathlib, resume support; add --eval-downstream only for baseline prover ablations)
lake env python3 scripts/run_eval_supervised.py \
  --input <input.jsonl> \
  --run-dir runs/my_eval/shards \
  --shards 6 \
  --full-mathlib \
  --merged-out runs/my_eval/results.jsonl
```

### 2. Docker (Self-Contained Environment)

```bash
docker build -t lean-stat-diff:v2.0 .
docker run --rm lean-stat-diff:v2.0 compare \
  "∀ (n : ℕ), n < n + 1" \
  "∀ (n : ℕ), n < n"
```

---

## Benchmark Results (`v1.0`, Lean `v4.36.0`)

Full machine-readable summaries are archived in [`benchmarks/`](benchmarks/):
- [`benchmarks/v1.0_paper_metrics.json`](benchmarks/v1.0_paper_metrics.json) — ProofNetVerif (`valid`, `test`, `Excl-7`) and FormalRx headline metrics
- [`benchmarks/postfreeze_summary.json`](benchmarks/postfreeze_summary.json) — `atp-checkers`, same-version single-statement ablation, Layer 2 `contract_rel` breakdowns, and `SemantEq-Verif`
- [`benchmarks/pnv_judge_8models_summary.json`](benchmarks/pnv_judge_8models_summary.json) — 8-model × 3-run downstream judge results on ProofNetVerif `valid` / `test`
- [`benchmarks/semanteq_verif_judge_8models_summary.json`](benchmarks/semanteq_verif_judge_8models_summary.json) — 8-model × 3-run out-of-distribution judge results on `SemantEq-Verif`

### 1. ProofNetVerif `test` (1,276 compiled pairs: 465 published correct, 811 incorrect)

| Metric | `BEq+` (`v4.8.0`) | `SemantEq-Eval` (`v1.4.2`) | `LeanDiff` (Ours) |
| :--- | :---: | :---: | :---: |
| Layer 1 certified verdict *(strict / lenient)* | 238 (18.7%) | 459 (36.0%) | **478 / 489 (37.5 / 38.3%)** |
| — `EQUIVALENT` *(strict TP / FP)* | 235 / 3 | **242 / 0** | 236 / 1 *(lenient: 243 / 5)* |
| — One-way implication (`cand→ref / ref→cand`) | 0 | **217 (98 + 119)** | 157 (75 + 82) |
| — Any-side refutation or vacuity | 0 | 0 | **84 (80 inc.; 84 / 84 relabelled)** |
| **Layer 2 `SEPARATED_COMPONENTS`** | 0 | 0 | **28 (27 inc.; 24 on all-baseline Unknown)** |
| Correct equivs lost if dropped from 3-way union | +7 | +5 | **+21** *(union recall 55.1% → 59.6%)* |

- **Median runtime:** **22.7 s** per pair (mean **36.6 s**).
- **One-way disambiguation:** **17 / 17 (100%)** accompanied one-way pairs carry an `incorrect` label vs. **70 / 140 (50.0%)** bare one-way pairs; **12 / 12** flawed reference statements refuted on ProofNet (`9/9`) and ProofNet# (`3/3`).

### 2. FormalRx-Test OOD (1,719 mutually loadable pairs; 1,746 standalone)

Evaluated with zero benchmark-specific tuning on the directly loadable simple-header theorem subset (**1,776** of 5,239 misaligned pairs in `LARK-Lab/FormalRx-Test`):

| Metric / Error Group | `n` | `BEq+` (`v4.30`) | `SemantEq-Eval` (`v4.30`) | `LeanDiff` (Ours) | Union |
| :--- | :---: | :---: | :---: | :---: | :---: |
| **Conclusions other than equivalence** | 1,719 | 0 (0.0%) | 549 (31.9%) | **679 (39.5%)** | **807 (46.9%)** |
| — Candidate falsified / vacuous (`137 + 10`) | 1,719 | 0 | 0 | **147 (8.6%)** | — |
| — One-way implication (`cand→ref / ref→cand`) | 1,719 | 0 | **549 (382 + 167)** | 490 (333 + 157) | — |
| — Other refutation / vacuity (both or ref. side) | 1,719 | 0 | 0 | **42 (2.4%)** | — |
| **Layer 2 `SEPARATED` / `DISJOINT`** | 1,719 | 0 | 0 | **27 (25 on L1-Unknown)** | — |
| `EQUIVALENT` *(LeanDiff strict / lenient)* | 1,719 | 39 (2.3%) | 41 (2.4%) | 82 / 91 (4.8 / 5.3%) | — |
| **A1:** Strength-changing (premise, quant.) | 546 | — | **54.0%** | 50.0% | 60.3% |
| **A2:** Premise, constraint, order, or conn. | 615 | — | 35.9% | **45.9%** | 55.0% |
| **B:** Object, value, op., range, or concl. | 521 | — | 5.8% | **20.0%** | 23.0% |
| **C:** Concept (extremum, cardinality, aux.) | 37 | — | 8.1% | **54.1%** | 54.1% |

- **+7.6 pp** over `SemantEq-Eval` (theorem-clustered 95% CI `[+5.3, +9.8]` pp, *p* < 10⁻⁴), with **341 / 341 (100%)** directional agreement on shared one-way implications, **95** accompanied one-ways, and **36** in-domain residual refutations (`⊢ ¬R`). Standalone 1,746-loadable coverage is **687 / 1,746 (39.3%)**.
- **Runtime comparison:** Across all 1,776 pairs, end-to-end wall-clock runtime is nearly identical (**7.4 h** for LeanDiff vs. **7.5 h** for `SemantEq-Eval`). A 35-minute per-pair watchdog serves strictly as a runaway guard (triggered on **2.2%** of LeanDiff pairs vs. **0.6%** for SemantEq); non-timeout per-pair medians are **104.8 s** for LeanDiff (**40.1–41.8 s** on certified refutations and equivalences) versus **60.3 s** for `SemantEq-Eval`, despite LeanDiff running oversubscribed (24 shards on 16 physical cores with raw-header elaboration and `--eval-downstream`) while SemantEq ran undersubscribed (20 lanes on 28 physical cores with normalized `import Mathlib` headers).

<details>
<summary>Full FormalRx breakdown across all 25 present error types (1,719 mutually loadable pairs)</summary>

Three of FormalRx's 28 misaligned categories have zero pairs in the 1,776-pair simple-header subset because all instances require local Mathlib context or non-theorem headers: *Exponent/Power Error*, *Infinity Misinterpretation*, and *Integration/Differentiation Confusion*.

| Grp | Error Type | `n` | `SemantEq` (Rate) | Ref/Vac | `LeanDiff` (Rate) | Union (Rate) |
| :---: | :--- | ---: | ---: | ---: | ---: | ---: |
| A1 | Missing Premise | 265 | **190 (71.7%)** | 33 | 170 (64.2%) | 200 (75.5%) |
| A1 | Quantifier Weakening | 164 | **53 (32.3%)** | 11 | 52 (31.7%) | 69 (42.1%) |
| A1 | Quantifier Strengthening | 90 | 31 (34.4%) | 9 | 31 (34.4%) | 39 (43.3%) |
| A1 | Redundant Premise | 27 | **21 (77.8%)** | 4 | 20 (74.1%) | 21 (77.8%) |
| A2 | Positivity Constraint Error | 226 | 105 (46.5%) | 31 | **121 (53.5%)** | 137 (60.6%) |
| A2 | Partial Order Error | 124 | 15 (12.1%) | 7 | **47 (37.9%)** | 50 (40.3%) |
| A2 | Logical Connective Misuse | 103 | **65 (63.1%)** | 13 | 54 (52.4%) | 79 (76.7%) |
| A2 | Bound Constraint Error | 62 | 21 (33.9%) | 8 | **28 (45.2%)** | 36 (58.1%) |
| A2 | Incorrect Premise | 50 | 8 (16.0%) | 4 | **24 (48.0%)** | 26 (52.0%) |
| A2 | Domain Constraint Error | 48 | 7 (14.6%) | 1 | **8 (16.7%)** | 10 (20.8%) |
| A2 | Variable Constraint Error | 2 | 0 (0.0%) | 0 | 0 (0.0%) | 0 (0.0%) |
| B | Coefficient/Constant Error | 90 | 0 (0.0%) | 18 | **24 (26.7%)** | 24 (26.7%) |
| B | Range Error | 88 | 1 (1.1%) | 9 | **14 (15.9%)** | 14 (15.9%) |
| B | Operator Precedence Error | 87 | 0 (0.0%) | 13 | **16 (18.4%)** | 16 (18.4%) |
| B | Conclusion Error | 83 | 22 (26.5%) | 9 | **27 (32.5%)** | 40 (48.2%) |
| B | Range Shift | 64 | 2 (3.1%) | 4 | **6 (9.4%)** | 6 (9.4%) |
| B | Operator Confusion | 28 | 0 (0.0%) | 2 | **2 (7.1%)** | 2 (7.1%) |
| B | Index/Subscript Error | 24 | 1 (4.2%) | 1 | **3 (12.5%)** | 3 (12.5%) |
| B | Function Confusion | 21 | 2 (9.5%) | 3 | **4 (19.0%)** | 6 (28.6%) |
| B | Object Type Error | 18 | 2 (11.1%) | 6 | **7 (38.9%)** | 8 (44.4%) |
| B | Truncation Error | 18 | 0 (0.0%) | 1 | **1 (5.6%)** | 1 (5.6%) |
| C | Extremum Concept Error | 26 | 3 (11.5%) | 1 | **17 (65.4%)** | 17 (65.4%) |
| C | Cardinality Error | 6 | 0 (0.0%) | 1 | **3 (50.0%)** | 3 (50.0%) |
| C | Auxiliary Construction Error | 4 | 0 (0.0%) | 0 | 0 (0.0%) | 0 (0.0%) |
| C | Geometric Relationship Error | 1 | 0 (0.0%) | 0 | 0 (0.0%) | 0 (0.0%) |
| **All** | **Total (25 present categories)** | **1,719** | **549 (31.9%)** | **189** | **679 (39.5%)** | **807 (46.9%)** |

</details>

### 3. Block 1 Refutation (`atp-checkers` & Ablation) and `SemantEq-Verif`

1. **Single-statement refutation & same-toolchain ablation (`4,732` unique statements across PNV `test` and FormalRx):**

| Dataset / Tool (Toolchain) | Completed (P / R) | Cand. (Inc.) | Any (Inc.) | Overlap vs. Pairwise (`Sh / LD / Tool`) |
| :--- | :---: | :---: | :---: | :---: |
| **PNV `test`** (`1,276`; Pairwise LD: cand 81 [77], any 84 [80]) | | | | |
| `atp-checkers` (`v4.30-rc2`, proven CEx/Vac) | 1275 / 1276 | 37 (34) | 37 (34) | 26 / **58** / 11 *(6 decide, 5 Plausible)* |
| `LeanDiff single-stmt` (`v4.36.0`) | 1274 / 1270 | **83 (77)** | **86 (80)** | 84 / 0 / 2 *(2 dual-false equivs)* |
| **FormalRx** (`1,719`; Pairwise LD: cand 172, any 189) | | | | |
| `atp-checkers` (`v4.30-rc2`, proven CEx/Vac) | 1681 / 1681 | 62 | 66 | 54 / **135** / 12 *(8 decide, 4 Plausible)* |
| `LeanDiff single-stmt` (`v4.36.0`) | 1711 / 1714 | **177** | **194** | 189 / 0 / 5 *(3 dual-false, 2 crashed)* |

- `LeanDiff single-stmt` recovers **84 / 84** (PNV `test`) and **189 / 189** (FormalRx) Layer 1 refutations, confirming that whole-statement refutations come from single-statement search while pairwise comparison adds equivalence, one-way implications, and Layer 2 separations (**28** PNV `test`; **27** FormalRx).

2. **Competition & research benchmark: `SemantEq-Verif` (`226` IMO, Putnam, and Erdős pairs: `92` equiv, `134` non-equiv; `210 / 226` `OK` on `v4.36.0`):**

| Metric / Diagnostic Category | `BEq+` (`v4.30`) | `SemantEq-Eval` (`v4.30`) | `LeanDiff` (`v4.36.0`) |
| :--- | :---: | :---: | :---: |
| Equivalent (92): TP / FP | 21 / 0 | 23 / 0 | 24 / 1 *(3-way union: 25 / 92)* |
| Equivalent (92): Precision / Recall | 100.0% / 22.8% | 100.0% / 25.0% | 96.0% / 26.1% |
| Non-equiv. (134): One-way (`cand→ref / ref→cand`) | 0 | 18 (10 + 8) | **22 (9 + 13)** *(11/11 shared agree)* |
| Non-equiv. (134): Candidate refuted (`¬S₂`) | 0 | 0 | **7** *(5 IMO/Putnam, 2 Erdős)* |
| Non-equiv. (134): `SEPARATED_COMPONENTS` | 0 | 0 | **9** *(3 IMO problems)* |

### 4. Downstream LLM Judges (8 Open-Weight Models, 4B–685B, 3 Runs per Arm)

Passing only kernel-proved outputs (**LeanDiff Proved-only**, suppressing unresolved `R`) under an identical prompt and gating template across 8 open-weight models (`4B`–`685B`, temperature 0; `Direct` = unassisted baseline without tool output):

1. **ProofNetVerif `test` (`1,276` pairs; 513 gated by LeanDiff; baseline columns show gain in pp over `Direct`):**

| Model | Direct (%) | BEq+ | B∪ATP | Sem. (eq.) | Sem. (all) | **LeanDiff Acc.** | **Gain** | **95% CI** | **Bal.** |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Gemma 3 4B | 72.2 | +2.5 | +3.0 | +2.8 | +2.9 | 76.8 | **+4.6 ± 0.2** | [+2.6, +6.7] | +4.7 |
| Llama 3.1 8B | 46.6 | +0.3 | +1.0 | +0.3 | +0.9 | 48.2 | **+1.6 ± 0.2** | [+0.3, +3.0] | +1.3 |
| Mistral Small 24B | 77.5 | +0.6 | +0.6 | +0.4 | +0.6 | 79.8 | **+2.4 ± 0.4** | [+0.7, +4.2] | +1.7 |
| Gemma 4 26B | 83.0 | +0.1 | +0.1 | +0.2 | +0.3 | 84.0 | **+1.0 ± 0.2** | [-0.3, +2.4] | +0.5 |
| Llama 3.3 70B | 83.1 | +0.7 | **+0.8** | +0.5 | -0.3 | 83.4 | +0.3 ± 0.2 | [-1.4, +2.2] | -0.1 |
| Qwen 2.5 72B | 80.3 | +0.8 | +1.0 | +0.8 | -0.2 | 82.4 | **+2.1 ± 0.4** | [+0.5, +3.9] | +1.9 |
| Qwen3 235B-A22B | 84.5 | +0.4 | +0.4 | +0.4 | +0.1 | 85.4 | **+0.9 ± 0.3** | [-0.1, +2.2] | +0.8 |
| DeepSeek V3.2 | 86.8 | **+0.1** | **+0.1** | **+0.1** | **+0.1** | 86.8 | 0.0 ± 0.8 | [-0.7, +0.7] | -0.1 |

- **Highlights:** Leads all external baselines on **6 / 8** models overall and **8 / 8** across the 418-pair decisive-certificate union (`+1.0` to `+13.5` pp over `Direct`). Across 24 runs (`+493` net fixes: 943 fixed / 450 broken), gains come from separation/domain diagnostics (**+203**, including **+22.4 pp** over byte-identical `Sem. (all)` one-way prompts on 11 shared pairs), refutations/vacuities (**+201**), and equivalences (**+183**), whereas bare one-way implications lose **-94** and un-gated `LeanDiff (Full)` loses **-251** on unresolved `R`. In a 3-model witness-stripping pilot (`122` concrete-witness pairs), proved abstract diagnostic labels explain most binary accuracy gains over `Direct`, while explicit witnesses supply inspectable mathematical evidence.

2. **Out-of-distribution `SemantEq-Verif` (`226` IMO, Putnam, and Erdős pairs; 67 gated by LeanDiff):**

| Model | Direct (%) | BEq+ | Sem. (eq.) | Sem. (all) | **LeanDiff Acc.** | **Gain** | **95% CI** | **Bal.** |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Gemma 3 4B | 59.7 | +2.4 | +2.8 | +2.7 | 63.9 | **+4.1 ± 0.7** | [+0.9, +7.8] | +4.6 |
| Llama 3.1 8B | 44.0 | 0.0 | 0.0 | **+0.6** | 43.7 | -0.3 ± 0.3 | [-2.9, +1.8] | -0.6 |
| Mistral Small 24B | 61.2 | +0.3 | +0.3 | -1.0 | 62.7 | **+1.5 ± 1.0** | [-2.4, +5.5] | +1.2 |
| Gemma 4 26B | 71.4 | +0.1 | +0.1 | +0.9 | 73.9 | **+2.5 ± 0.7** | [-0.9, +5.4] | +1.9 |
| Llama 3.3 70B | 71.5 | 0.0 | 0.0 | -1.3 | 73.5 | **+1.9 ± 0.3** | [-1.5, +6.0] | +1.2 |
| Qwen 2.5 72B | 66.1 | +0.4 | +0.4 | -1.9 | 67.6 | **+1.5 ± 0.7** | [-1.8, +4.9] | +1.4 |
| Qwen3 235B-A22B | 67.1 | 0.0 | 0.0 | -0.7 | 70.1 | **+2.9 ± 1.6** | [-0.6, +7.3] | +2.3 |
| DeepSeek V3.2 | 78.2 | **+0.6** | **+0.6** | +0.3 | 78.8 | **+0.6 ± 0.5** | [-1.0, +2.2] | +0.7 |

- Improves **7 / 8** models and outperforms all external baselines on **6 / 8**, lifting Llama 3.3 70B (`+1.9` pp) and Qwen3 235B-A22B (`+2.9` pp) where equivalence baselines yield `0.0` pp, while `Sem. (all)` turns negative on four 24B–235B judges (`-25` net judgments on bare one-way pairs vs. `+62` component separation and `+53` refutation).

---

## Benchmarks & Third-Party Licensing

Third-party benchmark datasets and external scripts are **not redistributed** inside this repository. Use [`scripts/download_benchmarks.py`](scripts/download_benchmarks.py) to fetch upstream artifacts directly:

| Resource | Upstream Source | License | Redistribution Status |
| :--- | :--- | :--- | :--- |
| `ProofNetVerif` | `PAug/ProofNetVerif` (HuggingFace) | MIT (card) + textbook informal problems | Downloaded via script |
| `ProofNet-Verified` | `marcusm117/ProofNet-Verified` (`57c4e00`) | Apache-2.0 | Downloaded via script |
| `FormalRx-Test` | `LARK-Lab/FormalRx-Test` (HuggingFace) | Upstream dataset terms | Not bundled (fetched from HuggingFace) |
| `LeanInteract` (`beq_plus.py`) | `augustepoiroux/LeanInteract` | MIT (`Copyright (c) 2025`) | Downloaded via script |
| `SemantEq` (`pnv_test_verdicts.jsonl`, `SemantEq-Verif`) | `hlxr89/SemantEq` (`v1.4.2`, `31947564`) | Apache-2.0 (repo) | Not bundled or fetched; see `scripts/download_benchmarks.py --print-semanteq-info` |
| `atp-checkers` | Upstream `Lean v4.30.0-rc2` repo (`3e7e99d`) | Upstream repo terms | Not bundled (run externally for supplementary baseline) |

All bundled synthetic examples in [`examples/demo.jsonl`](examples/demo.jsonl) and [`Examples.lean`](Examples.lean) are original to this repository.

---

## Known Limitations of the v1.0 Experiments

1. **Truth collapse & dual-false masking:** `strict` mode filters whole-statement truth collapses (`any_side_proved = true`), but cannot prevent classical *sub-goal* collapses inside biconditionals (9 observed on FormalRx, 6 flagged by Layer 2 `LEFT_BROADER_DOMAIN` via cross-layer arbitration) and does not filter *dual-false* pairs where `EQUIVALENT` returns before `BOTH_FALSIFIED` with `any_side_proved = false` (5 pairs observed across PNV `test` and FormalRx).
2. **About half of pairs remain `UNKNOWN` at Layer 1:** Primarily due to incompatible binder signatures (e.g., 459/787 `Unknown` pairs on PNV `test`) or implication search hitting the tail up to the 35-min runaway watchdog on FormalRx.
3. **Frontier-judge ceiling & FormalRx judge scope:** Even where `SemantEq-Verif` restores headroom for 70B–235B judges (`+1.9` / `+2.9` pp), gains on DeepSeek V3.2 remain modest (`0.0` pp on PNV `test`; `+0.6` pp on `SemantEq-Verif`); FormalRx lacks second-statement pairs for `Aligned` entries, so judge evaluation focuses on PNV and `SemantEq-Verif`.
4. **Lean / Mathlib toolchain pin:** Verified on Lean `v4.36.0` / Mathlib `v4.36.0`; archived baselines span `v4.8.0`, `v4.30`, `v4.30.0-rc1`, and `v4.30.0-rc2`.

---

## Citation & License

- **License**: [Apache License 2.0](LICENSE)
- **Citation**: See [CITATION.cff](CITATION.cff)
