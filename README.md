# `lean-stat-diff` (`frozen-v1`)

A **synchronous-kernel-verified differential analyzer** for mathematical formalizations in Lean 4 + Mathlib (`v4.36.0`).

Unlike binary equivalence checkers that only emit pass/fail verdicts, `lean-stat-diff` returns **machine-checked evidence** across two layers plus a rule-based post-decision reduction:

- **Layer 1 (`verdict` + kernel certificate)**: Certifies `EQUIVALENT`, `IMPLIES_LEFT_ONLY`, `IMPLIES_RIGHT_ONLY`, `LEFT_FALSIFIED` / `RIGHT_FALSIFIED` / `BOTH_FALSIFIED` (with concrete Lean-checked counterexample witnesses), `LEFT_TRUE_RIGHT_FALSE` / `RIGHT_TRUE_LEFT_FALSE` (proved inequivalence), and `VACUOUS_LEFT` / `VACUOUS_RIGHT` / `VACUOUS_BOTH` (unsatisfiable hypotheses). Every non-`UNKNOWN` verdict must carry a `sorry`-free, metavariable-free proof verified synchronously by Lean 4's C++ kernel (`Environment.addDeclCore` with `Elab.async = false`) using only `{propext, Classical.choice, Quot.sound}` (`LeanStatDiff/Cert.lean`, enforced at `enforceCertifiedResult` in `LeanStatDiff/Engine.lean`).
- **`overall_status` relation**: Combines closed-statement truth/refutation/vacuity proofs with Layer 1 implications into explicit overall outcomes (`EQUIVALENT`, `INEQUIVALENT`, `A_IMPLIES_B_ONLY`, `B_IMPLIES_A_ONLY`, `TRIVIALLY_EQUIVALENT_BOTH_TRUE`, `TRIVIALLY_EQUIVALENT_BOTH_FALSE`, `NEITHER_PROVED`).
- **Layer 2 (`contract_rel` + component witnesses)**: Decomposes aligned `(Binders, Preconditions, Conclusion)` contracts and certifies fine-grained structural differences (`LEFT_BROADER_DOMAIN`, `RIGHT_BROADER_DOMAIN`, `DISJOINT_CONCLUSIONS`, `SEPARATED_COMPONENTS`, `LEFT_SHARPER_CONCLUSION`, `RIGHT_SHARPER_CONCLUSION`, `LEFT_TIGHTER_SUBJECT_BOUND`, `RIGHT_TIGHTER_SUBJECT_BOUND`). Component separation requires refutation across all enumerated type-compatible alignments (`all_alignments_refuted`).
- **Post-Decision Obligation Reduction (`Residual R`)**: Strictly after Layer 1 and Layer 2 decisions, a rule-based proof-producing reducer simplifies unresolved goals into a smaller residual obligation `R` accompanied by kernel-checked sufficiency (`R → target`) and, when exact-preserving rules apply, dual (`EXACT`) equivalence certificates.
- **Per-Statement Lean Elaboration Inspection (`ref_elaborated`, `pred_elaborated`)**: Reports elaborated binder order/kinds/types, visible auto-bound implicit variables, visible unused binders, and a fully parenthesized/qualified `full_stmt` print with an empirical `full_stmt_roundtrip` re-elaboration check.

---

## Quick Start

### 1. Native Build (Lean `v4.36.0` + Mathlib Cache)

Install [`elan`](https://github.com/leanprover/elan) (Lean toolchain manager), then clone and build:

```bash
git clone https://github.com/grenadeComing/lean-stat-diff.git
cd lean-stat-diff

# Fetch precompiled Mathlib v4.36.0 oleans (avoids building Mathlib from scratch)
lake exe cache get
lake build stat-diff stat-diff-test
```

Run the 51-test synchronous-kernel regression suite and interactive Lean examples:

```bash
lake test
lake env lean Examples.lean
```

Compare or sanity-check statements directly via the wrapper script `./stat-diff` (or `lake exe stat-diff`):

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

Run batch evaluation on the bundled synthetic demo (`examples/demo.jsonl`) and summarize:

```bash
./stat-diff eval-jsonl examples/demo.jsonl --out demo_results.jsonl --eval-downstream
python3 scripts/aggregate_eval_jsonl.py demo_results.jsonl
```

For large benchmarks (supporting `--full-mathlib`, `--shards`, `--resume`, and crash-isolated restarts), use `scripts/run_eval_supervised.py`:

```bash
lake env python3 scripts/run_eval_supervised.py \
  --input <input.jsonl> \
  --run-dir runs/my_eval/shards \
  --shards 6 \
  --full-mathlib \
  --eval-downstream \
  --merged-out runs/my_eval/results.jsonl
```

### 2. Docker (Self-Contained Environment)

Build a self-contained image containing `elan`, Lean `v4.36.0`, cached Mathlib `.olean`s, and the compiled `stat-diff` binary:

```bash
docker build -t lean-stat-diff:frozen-v1 .
docker run --rm lean-stat-diff:frozen-v1 compare \
  "∀ (n : ℕ), n < n + 1" \
  "∀ (n : ℕ), n < n"
```

---

## Benchmark Results (`frozen-v1`, Lean `v4.36.0`)

All metrics below are computed directly from [benchmarks/frozen_v1_paper_metrics.json](benchmarks/frozen_v1_paper_metrics.json) with zero post-hoc filtering.

- **Evaluation configuration**: `--full-mathlib --eval-downstream` on `PAug/ProofNetVerif` (`valid`: 2,050 rows evaluated cleanly with `1,533 OK`, `295 PRED_COMPILE_ERROR`, `222 REF_ENV_SKIPPED`, `0 PROCESS_CRASHED`; `test`: 1,452 rows evaluated cleanly with `1,276 OK`, `85 PRED_COMPILE_ERROR`, `91 REF_ENV_SKIPPED`, `0 PROCESS_CRASHED`).
- **Two columns reported in every table**:
  1. **Full `OK`**: All pairs that compile cleanly on both sides (`valid`: `1,533`; `test All`: `1,276`; `test Excl-7`: `1,202`).
  2. **Reliable Reference Subset (`sharp_audit`)**: Problems audited by `ProofNet-Verified` (`sharp_audit.q2_faithfulness == "faithful"` and `sharp_audit.q3_provability != "false"`, matching `ProofNetVerif`'s verbatim `ProofNet#` reference statements): `valid` **`1,113` rows / `110` problems** (`True=389, False=724`), `test All` **`959` rows / `119` problems** (`True=369, False=590`), `test Excl-7` **`893` rows / `113` problems** (`True=340, False=553`). *(Note: `orig_audit` counts — `valid 806 / 78` and `test All 520 / 66` — are also archived in `benchmarks/frozen_v1_paper_metrics.json`.)*
- **Equivalence modes**:
  - **Strict (`10-A Strict`)**: `EQUIVALENT` pairs excluding rows where `cert_kind ∉ {definitional_iff, structural_iso_equiv}` and `any_side_proved == true` (guards against truth collapse when a formula is independently proved true).
  - **Lenient**: All `EQUIVALENT` pairs (`verdict == EQUIVALENT`, each backed by a kernel-checked `Iff` certificate).
- **Baselines**: `BEq+` was run using `LeanInteract`'s official `beq_plus.py` script on **Lean `v4.8.0` / Mathlib `v4.8.0`** (not `v4.36.0`; 100% of our `valid OK` and `test OK` rows are well-typed there). `SemantEq` metrics on `test` are computed from `hlxr89/SemantEq` (`v1.4.2`, commit `31947564`) published verdicts; `SemantEq` did not publish `valid` verdicts.

### 1. ProofNetVerif `valid` (`1,533` OK / `1,113` `sharp_audit`)

*(Note: `valid` has `0` overlap with the 7 `test` benchmark-overlap problems, so `All = Excl-7`.)*

#### Table 1a: Equivalence Judgment (`valid`)

| Method / Regime | Full `OK` (`N=1,533`, `T=502`, `F=1,031`) | Reliable Reference `sharp_audit` (`N=1,113`, `T=389`, `F=724`) |
|---|---|---|
| `lean-stat-diff` **Strict** | **260** (TP=254, FP=6), P=**97.7%**, R=**50.6%** | **217** (TP=212, FP=5), P=**97.7%**, R=**54.5%** |
| `lean-stat-diff` **Lenient** | **274** (TP=268, FP=6), P=**97.8%**, R=**53.4%** | **231** (TP=226, FP=5), P=**97.8%**, R=**58.1%** |
| `BEq+` (Lean `v4.8.0`) | **254** (TP=251, FP=3), P=**98.8%**, R=**50.0%** | **220** (TP=218, FP=2), P=**99.1%**, R=**56.0%** |
| `SemantEq` | Not published for `valid` | Not published for `valid` |

#### Table 1b: Complementarity on `valid` (`Strict`: Total / `True` / `False`)

| Partition | Full `OK` (`N=1,533`) | Reliable `sharp_audit` (`N=1,113`) |
|---|---|---|
| Both (`Ours_Strict ∧ BEq+`) | 203 (202 / 1) | 170 (170 / 0) |
| Ours only (`Ours_Strict ∧ ¬BEq+`) | 57 (52 / 5) | 47 (42 / 5) |
| `BEq+` only (`¬Ours_Strict ∧ BEq+`) | 51 (49 / 2) | 50 (48 / 2) |
| Neither | 1,222 (199 / 1,023) | 846 (129 / 717) |
| **Union (`≥ 1` tool)** | **311 (303 / 8)**, P=97.4%, R=**60.4%** | **267 (260 / 7)**, P=97.4%, R=**66.8%** |

#### Table 1c: Certified Inequivalence, Falsification & One-Way Evidence (`valid`: Total / `True` / `False`)

| Evidence Category | Full `OK` (`N=1,533`) | Reliable `sharp_audit` (`N=1,113`) | `BEq+` | `SemantEq` |
|---|---|---|---|---|
| Proved Inequivalent (1 True, 1 False) | 9 (0 / 9) | 7 (0 / 7) | None | N/A |
| Single-Side Falsified (other unresolved) | 97 (4 / 93) | 69 (0 / 69) | None | N/A |
| Both Sides Falsified | 7 (2 / 5) | 0 (0 / 0) | None | N/A |
| Single-Side Vacuous Only | 14 (1 / 13) | 13 (1 / 12) | None | N/A |
| *Layer 2 Structural Separation (`CONTRACT_SEP`)* | *59 (3 / 56)* | *54 (2 / 52)* | *None* | *N/A* |
| *Residual `EXACT` In-Domain Refuted* | *4 (0 / 4)* | *4 (0 / 4)* | *None* | *N/A* |
| One-Way Implication (`IMPLIES_LEFT` / `IMPLIES_RIGHT`) | 172 (62 / 110) *(59 / 113)* | 142 (55 / 87) *(47 / 95)* | None | N/A |
| `UNKNOWN` (`lean-stat-diff`) / Rejected (`BEq+`) | 960 (165 / 795) / 1,279 (251 / 1,028) | 651 (107 / 544) / 893 (171 / 722) | — | — |

---

### 2. ProofNetVerif `test` — All 178 Problems (`1,276` OK / `959` `sharp_audit`)

#### Table 2a: Equivalence Judgment (`test`, All)

| Method / Regime | Full `OK` (`N=1,276`, `T=465`, `F=811`) | Reliable Reference `sharp_audit` (`N=959`, `T=369`, `F=590`) |
|---|---|---|
| `lean-stat-diff` **Strict** | **237** (TP=236, FP=1), P=**99.6%**, R=**50.8%** | **220** (TP=219, FP=1), P=**99.5%**, R=**59.3%** |
| `lean-stat-diff` **Lenient** | **248** (TP=243, FP=5), P=**98.0%**, R=**52.3%** | **231** (TP=226, FP=5), P=**97.8%**, R=**61.2%** |
| `BEq+` (Lean `v4.8.0`) | **238** (TP=235, FP=3), P=**98.7%**, R=**50.5%** | **220** (TP=218, FP=2), P=**99.1%**, R=**59.1%** |
| `SemantEq` (`v1.4.2`) | **242** (TP=242, FP=0), P=**100.0%**, R=**52.0%** | **227** (TP=227, FP=0), P=**100.0%**, R=**61.5%** |
| *Footnote: `BEq+` (Lean `v4.30`, via SemantEq repo)* | *238 (TP=230, FP=8), P=96.6%, R=49.5%* | *218 (TP=213, FP=5), P=97.7%, R=57.7%* |

#### Table 2b: Three-Way Complementarity on `test`, All (`Strict`: Total / `True` / `False`)

| Partition | Full `OK` (`N=1,276`) | Reliable `sharp_audit` (`N=959`) |
|---|---|---|
| `Ours_Strict ∧ BEq+ ∧ SemantEq` | 192 (192 / 0) | 177 (177 / 0) |
| `Ours_Strict` only | 22 (21 / 1) | 22 (21 / 1) |
| `BEq+` only | 10 (7 / 3) | 9 (7 / 2) |
| `SemantEq` only | 5 (5 / 0) | 5 (5 / 0) |
| `Ours_Strict ∧ BEq+ ∧ ¬SemantEq` | 7 (7 / 0) | 5 (5 / 0) |
| `Ours_Strict ∧ ¬BEq+ ∧ SemantEq` | 16 (16 / 0) | 16 (16 / 0) |
| `¬Ours_Strict ∧ BEq+ ∧ SemantEq` | 29 (29 / 0) | 29 (29 / 0) |
| None | 995 (188 / 807) | 696 (109 / 587) |
| **Union (`≥ 1` tool)** | **281 (277 / 4)**, P=98.6%, R=**59.6%** | **263 (260 / 3)**, P=98.9%, R=**70.5%** |

*(Under **Lenient** mode on `test All`, Union is `285 (277 / 8)` on Full `OK` and `267 (260 / 7)` on `sharp_audit`; `Ours ∧ BEq+ ∧ SemantEq` is `199` / `184`.)*

#### Table 2c: Certified Inequivalence, Falsification & One-Way Evidence (`test`, All: Total / `True` / `False`)

| Evidence Category | Full `OK` (`N=1,276`) | Reliable `sharp_audit` (`N=959`) | `BEq+` | `SemantEq` |
|---|---|---|---|---|
| Proved Inequivalent (1 True, 1 False) | 7 (1 / 6) | 7 (1 / 6) | None | None |
| Single-Side Falsified (other unresolved) | 70 (3 / 67) | 53 (3 / 50) | None | None |
| Both Sides Falsified | 4 (0 / 4) | 0 (0 / 0) | None | None |
| Single-Side Vacuous Only | 3 (0 / 3) | 3 (0 / 3) | None | None |
| *Layer 2 Structural Separation (`CONTRACT_SEP`)* | *55 (2 / 53)* | *43 (2 / 41)* | *None* | *None* |
| *Residual `EXACT` In-Domain Refuted* | *4 (0 / 4)* | *4 (0 / 4)* | *None* | *None* |
| One-Way Implication (`IMPLIES_LEFT` / `IMPLIES_RIGHT`) | 157 (70 / 87) *(62 / 95)* | 118 (47 / 71) *(40 / 78)* | None | *Note below* |
| `UNKNOWN` (`lean-stat-diff`) / Rejected (`BEq+`) | 787 (148 / 639) / 1,038 (230 / 808) | 547 (92 / 455) / 739 (151 / 588) | — | — |

*Note on `SemantEq` non-equivalent classifications (`test` All, uncertified heuristic labels): `LikelyTooStrong = 119 (39 / 80)` (`sharp_audit: 90 (29 / 61)`), `LikelyTooWeak = 98 (51 / 47)` (`sharp_audit: 81 (45 / 36)`), `Inconclusive = 817 (133 / 684)` (`sharp_audit: 561 (68 / 493)`).*

---

### 3. ProofNetVerif `test` — Excluding 7 Benchmark-Overlap Problems (`1,202` OK / `893` `sharp_audit`)

The 7 excluded `test` problems (`74` `OK` rows) overlap pre-existing repository benchmarks or unit tests (`Rudin|exercise_1_1b`, `Herstein|exercise_2_1_18`, `Dummit-Foote|exercise_3_2_16`, `Dummit-Foote|exercise_7_4_27`, `Shakarchi|exercise_1_13b`, `Artin|exercise_2_3_2`, `Putnam|exercise_1998_b6`).

| Method / Metric | Full `OK` (`N=1,202`, `T=434`, `F=768`) | Reliable `sharp_audit` (`N=893`, `T=340`, `F=553`) |
|---|---|---|
| `lean-stat-diff` **Strict** | **226** (TP=225, FP=1), P=**99.6%**, R=**51.8%** | **209** (TP=208, FP=1), P=**99.5%**, R=**61.2%** |
| `lean-stat-diff` **Lenient** | **231** (TP=226, FP=5), P=**97.8%**, R=**52.1%** | **214** (TP=209, FP=5), P=**97.7%**, R=**61.5%** |
| `BEq+` (Lean `v4.8.0`) | **222** (TP=220, FP=2), P=**99.1%**, R=**50.7%** | **204** (TP=203, FP=1), P=**99.5%**, R=**59.7%** |
| `SemantEq` (`v1.4.2`) | **226** (TP=226, FP=0), P=**100.0%**, R=**52.1%** | **211** (TP=211, FP=0), P=**100.0%**, R=**62.1%** |
| 3-Tool Union (**Strict**) | **260** (257 / 3), P=98.8%, R=**59.2%** | **242** (240 / 2), P=99.2%, R=**70.6%** |
| Proved Inequiv / 1-Fals / 2-Fals / 1-Vac | 5 (1/4) · 65 (3/62) · 4 (0/4) · 2 (0/2) | 5 (1/4) · 48 (3/45) · 0 (0/0) · 2 (0/2) |
| One-Way Implication / `UNKNOWN` | 144 (67 / 77) / 751 (137 / 614) | 106 (44 / 62) / 518 (83 / 435) |

---

### 4. Combined Reference-Statement Audit vs. `ProofNet-Verified` (`valid + test`, deduplicated by problem)

Across the `320` unique `OK` problems (`317` linked in `ProofNet-Verified` triplets):
- **Proved reference-side errors**: **`3` problems** falsified with concrete kernel-checked counterexamples (`Artin|exercise_13_4_10` in `valid`, witness `p := 2, x := 0`; `Rudin|exercise_4_8b` in `valid`, witness `E := ∅`; `Munkres|exercise_29_4` in `test`, refuted by `tauto`), `0` vacuous reference problems, `0` proved domain violations.
- **Agreement with expert audits**: **`3 / 3` (100%)** were independently marked as false propositions (`q3_provability == "false"`) and unfaithful/wrong (`q2 != "faithful"`), and **`3 / 3`** were revised in `ProofNet-Verified` (`0` unrevised false positives). Recall on expert-marked false references among compiled pairs is `3 / 55` (`5.5%`) under `sharp_audit` and `3 / 90` (`3.3%`) under `orig_audit`.

---

### 5. `FormalRx-Test` Benchmark

Evaluation on `LARK-Lab/FormalRx-Test` is planned for a future update.

---

## Benchmarks & Third-Party Licensing

Third-party benchmark datasets and external scripts are **not redistributed** inside this repository. Use [`scripts/download_benchmarks.py`](scripts/download_benchmarks.py) to fetch them directly from their upstream sources:

| Resource | Upstream Source | License | Redistribution Status |
|---|---|---|---|
| `ProofNetVerif` | `PAug/ProofNetVerif` (HuggingFace) | MIT (card) + textbook informal problems | Downloaded via script |
| `ProofNet-Verified` | `marcusm117/ProofNet-Verified` (`57c4e00`) | Apache-2.0 | Downloaded via script |
| `LeanInteract` (`beq_plus.py`) | `augustepoiroux/LeanInteract` | MIT (`Copyright (c) 2025`) | Downloaded via script |
| `SemantEq` (`pnv_test_verdicts.jsonl`) | `hlxr89/SemantEq` (`v1.4.2`, `31947564`) | Apache-2.0 (repo) | Not bundled or fetched; see `scripts/download_benchmarks.py --print-semanteq-info` for URL and SHA256 (`59361e37da90168e4ac6e8815aa0da8442849388355d781d23c0238abf2e5432`) |

All bundled synthetic examples in [`examples/demo.jsonl`](examples/demo.jsonl) and [`Examples.lean`](Examples.lean) are original to this repository.

---

## Known Limitations

1. **`definitional-equivalence` ordering (Backlog #6)**: `definitional-equivalence` runs after `canonicalizeStmtWithProof`, so pairs that become definitionally equal only after subtype uncurrying or assumption canonicalization can carry `definitional (raw)` alignment metadata. The kernel certificate itself still certifies equivalence over the original input propositions `(s1Raw, s2Raw)`.
2. **Two false propositions**: Logically, `S₁ ↔ S₂` holds whenever both `S₁` and `S₂` are false. When both sides are refuted independently in sanity analysis, `lean-stat-diff` reports `verdict = BOTH_FALSIFIED` (with `overall_status = TRIVIALLY_EQUIVALENT_BOTH_FALSE`); however, if two unrefuted false statements are proved biconditional (e.g., structurally identical buggy formalizations or equivalent false predicates), they will be certified as `EQUIVALENT`. Strict `10-A` guards against independent-truth collapse (`any_side_proved`), not shared falsity.
3. **Lean / Mathlib toolchain pin**: Verified only on **Lean `v4.36.0` / Mathlib `v4.36.0`**. Porting to other Lean releases requires updating `lean-toolchain` and any Mathlib API changes.
4. **Baseline version asymmetry**: The archived `BEq+` comparison numbers were measured on **Lean `v4.8.0` / Mathlib `v4.8.0`** (ProofNetVerif's original target version), whereas `lean-stat-diff` (`frozen-v1`) runs on **Lean `v4.36.0` / Mathlib `v4.36.0`**. `SemantEq` published `test`-only verdicts on Lean `v4.30` and did not publish `valid` verdicts.

---

## Citation & License

- **License**: [Apache License 2.0](LICENSE)
- **Citation**: See [CITATION.cff](CITATION.cff)
