# Modular report acceptance

The report was developed on `codex/modular-report` in `grenadeComing/LeanDiff`. The Lean binary used for validation was built from `cfe53c3`, which translates the legacy structural-observation printer. The final presentation changes are in Python. The frozen-v2 tag resolves to `ee1ea8f82d673845c7f3c380885626f3d8ca80f1`.

## Validation records

The original native acceptance ran each suite with its frozen-v2 input, pass-two switches, six shards and six workers. It checked the manifest hashes and per-record semantic hashes. For the final renderer, each stored native output was joined to the frozen archive by unique sample ID. Every key and nested JSON value was compared, distinguishing a missing key from JSON null. The table reports actual differences in execution metadata separately. A and B overlap; counts refer to suite records.

| Suite | Records | Records with any other field changed | Changed eval_commit | Changed elapsed_ms | Original native wall time (s) |
|---|---:|---:|---:|---:|---:|
| A | 40 | 0 | 40 | 40 | 1053.70 |
| B | 22 | 0 | 22 | 22 | 509.21 |
| valid_200_v2 | 200 | 0 | 200 | 192 | 1588.90 |

The 200-pair suite still contains 154 completed comparisons, 33 compilation failures for B and 13 skipped environments for A. All original native jobs finished without a process crash. The final renderer produced byte-identical reports from the frozen and rerun records in default, compact, verbose and omission modes. Rendering preserved each input object, including its execution metadata.

## Tests and examples

- All 79 checks in the compiled Lean unit suite and all 22 Python tests passed. The live compact CLI wrapper and offline replay of its JSON gave identical output.
- On both sets of 262 records, the checker compared each fact's certificate with verified certificates in that record. It checked the target and domain of residual refutations and verified that a partial finding cannot become a global verdict. The renderer makes these decisions before formatting Lean expressions. A regression test injects a verified certificate from a different record and requires rejection.
- The six separate modules and default selection matched across native CLI and batch projections for two proposition pairs in four modes (56 comparisons).
- The judge was checked against the actual frozen-v1 prompt functions with each manifest's context and statements. In 232 of 524 role-order checks, all bytes outside the evidence matched the tool condition. In the other 292, the entire prompt matched the original raw condition. The system prompt matched as well.
- The galleries show 22 cases in each mode and five examples of module selection or omission. They include an unlocalized component difference (`orig_vs_ver_147`), six matchings with partial findings (`valid_0439`), and the same `n := 0` witness in Difference and Residual. The last example shows the witness once in the default compact report. [Default](examples.md) · [Compact](examples-compact.md) · [Verbose](examples-verbose.md)

## Provenance of edge cases

The validation records include in-domain and off-domain component residuals, universe specialization, vacuity, decomposition fallback and truth derived from implication. A separate native comparison supplies the elementary example with both statements true and different premises. A native FormalRx comparison supplies the whole-statement proof advisory. Historical watchdog and crash records exercise non-OK statuses.

Frozen-v2 search accepts a residual refutation only for an exact target, and its closed-iff constructors use a sufficient bridge. Two additional presentation examples therefore use [standalone Lean theorems](../../tests/fixtures/ResidualReportExamples.lean) with the actual kernel certificate checker and [serialized certificates](../../tests/fixtures/residual_report_examples.json). One refuted residual is exact for whole-statement equivalence. In the sufficient example both original statements are `True` while R fails at `n = 0`. These are presentation fixtures. [Usage and reproduction](README.md)
