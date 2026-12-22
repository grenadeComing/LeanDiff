# LeanDiff: Kernel-Checked Differential Analysis of Lean 4 Statements

[![Lean](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](https://github.com/leanprover/lean4)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-blue.svg)](https://github.com/leanprover-community/mathlib4)
[![Release](https://img.shields.io/badge/release-v3.0-green.svg)](https://github.com/grenadeComing/LeanDiff/releases/tag/v3.0)
[![License](https://img.shields.io/badge/License-Apache_2.0-lightgrey.svg)](LICENSE)

**LeanDiff** compares two Lean 4 statements. It can find an input where their assumptions or conclusions differ, prove implications between them, or turn an unfinished comparison into a new Lean proposition that another prover can work on. Lean's kernel checks the certificates connecting these results to the original statements.

[Paper results (ZIP)](https://github.com/grenadeComing/LeanDiff/releases/download/v3.0/LeanDiff-v3.0-results.zip) · [Frozen source](https://github.com/grenadeComing/LeanDiff/tree/c7a5f05b6685c003edee1b7b15a9c6baff518b8d) · [Residuals and external provers](docs/V3_DOMAIN.md)

## A first comparison

Consider two true statements about natural numbers. One assumes that `n` is positive. The other applies to every `n`. After building LeanDiff, run

```sh
python3 scripts/report_v2.py compare \
  '∀ n : ℕ, n > 0 → n + 1 > 0' \
  '∀ n : ℕ, n + 1 > 0'
```

LeanDiff finds `n = 0`. The second statement applies there and the first excludes it. The two statements are logically equivalent and have different domains of application. The report script retains its historical filename in v3.0.

## Build and run

Install [elan](https://github.com/leanprover/elan) and Python 3. To use the engine evaluated in the paper, check out the v3.0 tag.

```sh
git clone --branch v3.0 --depth 1 https://github.com/grenadeComing/LeanDiff.git
cd LeanDiff
lake exe cache get
lake build stat-diff stat-diff-test
lake test
```

For an individual statement or a batch of examples, run

```sh
./stat-diff sanity '∀ n : ℕ, n < n'
./stat-diff eval-jsonl examples/demo.jsonl --out demo_results.jsonl
python3 scripts/aggregate_eval_jsonl.py demo_results.jsonl
```

See [Examples.lean](Examples.lean) for Lean examples and [the report guide](docs/modular-report/README.md) for the command-line interface.

## What remains to be proved?

LeanDiff checks whether the variables can be matched so that the assumptions hold for the same inputs and the conclusions agree wherever both statements apply. The paper calls this **component agreement**. The implementation calls it `B`.

Proofs can discharge conditions, and counterexamples can rule out proposed matchings. LeanDiff can express the remaining comparison as a standalone Lean proposition called a **residual**. LeanDiff itself, another prover or a mathematician can try to solve it.

- Proving a certified residual establishes logical equivalence. A proof of either original statement then transfers to the other.
- Refuting a residual certified equivalent to component agreement rules out that agreement. The original statements can still be logically equivalent, as in the example above.
- An open residual records a goal for further work. Its truth value remains unresolved.

The guarantee depends on the statement decomposition, universe alignment and admissible matchings. A change in binder type can prevent alignment. The [v3.0 guide](docs/V3_DOMAIN.md) describes the comparison targets and how to submit external proofs, refutations and witnesses.

## Results from v3.0

[Download the aggregate results](https://github.com/grenadeComing/LeanDiff/releases/download/v3.0/LeanDiff-v3.0-results.zip) and [SHA-256 checksum](https://github.com/grenadeComing/LeanDiff/releases/download/v3.0/LeanDiff-v3.0-results.zip.sha256). The ZIP contains CSVs for Tables 2–6, supporting summaries and an offline consistency check. Run `python3 check.py` inside the extracted folder.

| Evaluation | Result |
| --- | --- |
| Individual statements | Among 8,974 statements checked by both tools, LeanDiff certified 485 as false or vacuously true. Archived atp-checkers runs flagged 126. |
| ProofNetVerif | On 530 pairs with no report from BEq+, SemantEq or atp-checkers, LeanDiff produced certified findings for 203 and open residuals alone for another 91. |
| Residual solving | On 1,490 open comparisons, three language-model prover configurations used 8.0–15.3% fewer tokens in total on fully reduced goals than on unreduced goals. |
| Proof transfer | Across all formulations and configurations, residual solutions yielded proofs or refutations for 31 distinct statements, including three at universe level zero only. |

The token comparison measures downstream model use. Symbolic computation takes additional time. The archive documents the populations, verification rules and denominators for each experiment.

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
| External audit datasets | Lean Workbook Plus, NuminaMath-LEAN, DeepSeek-ProverBench, miniF2F (`6306b5f`/`7a2d40b`), miniF2F-v2s (`905eca84`), PutnamBench (`5fb50bbc`) | Respective upstream terms | Not bundled |

All bundled synthetic examples in [`examples/demo.jsonl`](examples/demo.jsonl) and [`Examples.lean`](Examples.lean) are original to this repository.

---

## Citation & License

- **License:** [Apache License 2.0](LICENSE)
- **Citation:** See [CITATION.cff](CITATION.cff)
