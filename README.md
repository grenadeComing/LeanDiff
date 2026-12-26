# LeanDiff: Kernel-Checked Differential Analysis of Lean 4 Statements

[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](https://github.com/leanprover/lean4)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-blue.svg)](https://github.com/leanprover-community/mathlib4)
[![Release](https://img.shields.io/badge/release-v3.0-green.svg)](https://github.com/grenadeComing/LeanDiff/releases/tag/v3.0)
[![License](https://img.shields.io/badge/License-Apache_2.0-lightgrey.svg)](LICENSE)

**LeanDiff** compares two Lean 4 statements without requiring a proof of either. It checks each statement on its own, tests both implications, and looks for differences in assumptions and conclusions.

- **Certified findings** are facts checked by Lean's kernel, such as a proof of one implication or a counterexample to one statement. You can reuse them even if the comparison remains unresolved.
- **Certified residuals** let you continue the comparison. LeanDiff can use its findings to reduce the comparison to a standalone, often simpler Lean proposition `R`. The kernel checks what proving or refuting `R` would establish.

[Build and run](#build-and-run) · [Paper results (ZIP)](https://github.com/grenadeComing/LeanDiff/releases/download/v3.0/LeanDiff-v3.0-results.zip) · [Frozen source](https://github.com/grenadeComing/LeanDiff/tree/c7a5f05b6685c003edee1b7b15a9c6baff518b8d) · [External provers](docs/V3_DOMAIN.md)

## A first comparison

Suppose you drop the assumption `n > 0` from a theorem about natural numbers. Does the theorem still hold? Which new cases does it cover?

After [building LeanDiff](#build-and-run), compare the original statement `A` with the revised statement `B`.

```sh
python3 scripts/report_v2.py compare \
  '∀ n : ℕ, n > 0 → n + 1 > 0' \
  '∀ n : ℕ, n + 1 > 0'
```

Since the conclusion `n + 1 > 0` is unchanged, only the assumptions remain to be compared. The residual asks whether every natural number is positive. The counterexample `n = 0` reduces it to `False`.

The v3.0 report includes these lines.

```text
Verdict: A and B are both true. The premises differ.
    Witness: `n := 0` satisfies B's premises but not A's.
  R: `False`
  R is false. This alone does not refute A ↔ B.
```

**The revised theorem also covers `n = 0`.** This input shows that the assumptions differ. Both theorems are true, so they are still logically equivalent.

## Build and run

Install [elan](https://github.com/leanprover/elan) and Python 3.9 or later. The local checks require no language model or API key.

```sh
git clone --branch v3.0 --depth 1 https://github.com/grenadeComing/LeanDiff.git
cd LeanDiff
lake exe cache get
lake build stat-diff stat-diff-test
lake test
```

Check one statement, or run the five bundled examples and read their reports.

```sh
./stat-diff sanity '∀ n : ℕ, n < n'
./stat-diff eval-jsonl examples/demo.jsonl --out demo_results.jsonl
python3 scripts/report_v2.py render demo_results.jsonl
python3 scripts/aggregate_eval_jsonl.py demo_results.jsonl
```

The v3.0 report script retains the name `report_v2.py`. See [Examples.lean](Examples.lean) for Lean examples and the [report guide](docs/modular-report/README.md) for output options.

## What remains to be proved?

An implication `A → B` holds whenever `A` is false or `B` is true. To help interpret it, LeanDiff tries to prove or refute each statement and checks for contradictory assumptions.

LeanDiff also checks **component agreement** (`C`). Can the variables be matched so that the assumptions hold for the same inputs and the conclusions agree wherever both sets of assumptions hold? One matching that passes both checks suffices to prove `A ↔ B`.

Individual statements, implications and conditions for each matching are all Lean propositions. They share the same two searches, **PROVE** and **REFUTE**. A proof can eliminate a condition, and a counterexample can rule out a matching. LeanDiff can run both searches again on the resulting `R` or pass it to another prover.

### What does solving a residual establish?

Every certified residual comes with a kernel-checked proof of `R → (A ↔ B)`. An **exact** residual for component agreement also comes with a proof of `R ↔ C`.

| Result | What you can conclude |
| --- | --- |
| `R` proved | `A ↔ B`. A proof of either statement transfers to the other. |
| `R` refuted, exact for `C` | No matching passes both checks. The original statements can still be logically equivalent, as in the [first comparison](#a-first-comparison). |
| `R` refuted, sufficient only | This particular condition fails. Both `C` and `A ↔ B` may still hold. |
| `R` unsolved | You keep the certified findings and can continue from `R` with its certificates. |

### Reusing a finding directly

Even if incompatible variable types prevent a matching, you can reuse individual results and implications directly.

| LeanDiff has established | What remains to decide `A ↔ B` |
| --- | --- |
| `A` is true | Is `B` true? |
| `A` is false | Is `B` false? |
| `A → B` | Does `B → A` hold? |

See the [v3.0 guide](docs/V3_DOMAIN.md) for certificate scope and external proof submission. It calls component agreement `B` internally. The report uses `A` and `B` for the two inputs.

## Results from v3.0

[Download the aggregate results](https://github.com/grenadeComing/LeanDiff/releases/download/v3.0/LeanDiff-v3.0-results.zip) and [SHA-256 checksum](https://github.com/grenadeComing/LeanDiff/releases/download/v3.0/LeanDiff-v3.0-results.zip.sha256). Run `python3 check.py` inside the extracted folder to verify the archive and recompute key totals offline.

| Evaluation | Result |
| --- | --- |
| [Individual statements](#findings-by-benchmark) | Across seven benchmarks, LeanDiff flagged **485 of 8,974** jointly checked statements as false or having contradictory assumptions. Archived `atp-checkers` runs flagged 126. |
| Counterexample search | On 8,705 statements, extending the search beyond numbers and truth values to objects such as sets, functions and finite groups increased certified refutations from 467 to 651 (+39.4%). |
| ProofNetVerif | Among 530 pairs with empty combined reports from BEq+, SemantEq and `atp-checkers`, LeanDiff returned findings for 203 pairs, an unsolved exact residual for another 91, and a sufficient-only residual for 22 more. A finding can concern just one statement. |
| Solving residuals | On 1,490 comparisons, three language-model configurations used 8.0–15.3% fewer tokens in total on exact residuals than on the same component comparisons before simplification. |
| Proof transfer | Across all formulations and configurations, residual solutions yielded proofs or refutations for 31 distinct statements, including three at universe level zero only. |

**Coverage.** LeanDiff returned a finding or residual for **316 of 530 pairs (59.6%)**. The archive's `table3.csv` counts only findings and unsolved *exact* residuals. Of the 236 pairs grouped under `neither`, 22 had a sufficient-only residual and 214 had no finding or residual.

**Reusing findings.** In a separate follow-up on 320 selected pairs, Claude Haiku 5.5 checked only the remaining statement or reverse implication. We combined its proofs with v3.0 certificates in Lean. Compared with direct equivalence checking, reuse increased the number of pairs proved equivalent or inequivalent **from 129 to 169** and cut token use by **20.3%**. The release ZIP predates this experiment.

Token counts measure model use. Symbolic search and Lean verification take additional time.

### Findings by benchmark

LeanDiff refuted **454 statements**. Another **31** were *vacuously true* because their assumptions cannot all hold. Each row covers only statements that both LeanDiff and `atp-checkers` checked.

| Benchmark | Checked | False | Vacuously true | Flagged | Rate |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Lean Workbook Plus](findings/lean_workbook_plus.md) | 950 | 181 | 6 | **187** | 19.7% |
| [DeepSeek-ProverBench](findings/deepseek_proverbench.md) | 301 | 30 | 1 | **31** | 10.3% |
| [NuminaMath-LEAN](findings/numinamath_lean.md) | 929 | 56 | 10 | **66** | 7.1% |
| [FormalMATH](findings/formalmath.md) | 5,212 | 173 | 11 | **184** | 3.5% |
| [miniF2F-v2s](findings/minif2f.md#v2s) | 471 | 10 | 1 | **11** | 2.3% |
| [miniF2F (`6306b5f`)](findings/minif2f.md#yangky11) | 472 | 4 | 2 | **6** | 1.3% |
| PutnamBench | 639 | 0 | 0 | **0** | 0.0% |
| **Total** | **8,974** | **454** | **31** | **485** | **5.4%** |

Of the 31 DeepSeek-ProverBench findings, 13 reflect hypotheses dropped in the Lean 4.36 port and two involve upstream global axioms.

Browse [all 485 findings](findings/) by problem ID, inspect the witnesses and [run selected examples in Lean](findings/repros/).

For older experiments, see the [v2.0 benchmark index](benchmarks/README.md) and the [previous README](https://github.com/grenadeComing/LeanDiff/blob/v2.0/README.md).

## Benchmarks & Third-Party Licensing

Third-party benchmark datasets and external tools are **not redistributed** inside this repository. Use [`scripts/download_benchmarks.py`](scripts/download_benchmarks.py) (`--all`) to fetch ProofNetVerif, ProofNet-Verified, and LeanInteract's `beq_plus.py`; other external datasets and baselines are fetched directly from their upstream sources:

| Resource | Upstream Source | License | Redistribution Status |
| :--- | :--- | :--- | :--- |
| `ProofNetVerif` | `PAug/ProofNetVerif` (HuggingFace) | MIT (card) + textbook informal problems | Downloaded via script |
| `ProofNet-Verified` | `marcusm117/ProofNet-Verified` (`57c4e00`) | Apache-2.0 | Downloaded via script |
| `FormalRx-Test` | [`LARK-Lab/FormalRx-Test`](https://huggingface.co/datasets/LARK-Lab/FormalRx-Test) | Upstream dataset terms | Download separately from Hugging Face |
| `LeanInteract` (`beq_plus.py`) | `augustepoiroux/LeanInteract` | MIT | Downloaded via script |
| `SemantEq` (`pnv_test_verdicts.jsonl`, `SemantEq-Verif`) | `hlxr89/SemantEq` (`v1.4.2`, `31947564`) | Apache-2.0 | Not bundled; see `--print-semanteq-info` |
| `atp-checkers` | `Shashi456/atp-checkers` (`3e7e99d0`, Lean `v4.30.0-rc2`) | Upstream repo terms | Run externally |
| External audit datasets | Lean Workbook Plus, NuminaMath-LEAN, FormalMATH, DeepSeek-ProverBench, miniF2F (`6306b5f`/`7a2d40b`), miniF2F-v2s (`905eca84`), PutnamBench (`5fb50bbc`) | Respective upstream terms | Not bundled |

All bundled synthetic examples in [`examples/demo.jsonl`](examples/demo.jsonl) and [`Examples.lean`](Examples.lean) are original to this repository.

---

## Citation & License

- **License:** [Apache License 2.0](LICENSE)
- **Citation:** See [CITATION.cff](CITATION.cff)
