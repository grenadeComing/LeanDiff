# Modular report acceptance

The public repository is `grenadeComing/LeanDiff`. Development used the isolated branch `codex/modular-report` from `main` at `e5e58d6`. The three native reruns used the executable built from `cfe53c3`. The native production change translates the legacy structural-observation display. The Python report runs downstream of JSON serialization. The initial gallery was recorded at `076d77c`. The current galleries include the report consistency and prompt corrections below.

## Fresh native evaluations

Unique sample IDs were joined before comparison. For each ID, every key and nested JSON value was checked, distinguishing an absent key from JSON null. The release regression checker also verified each input SHA-256 and each output's semantic digest. Each suite used six workers and its frozen-v2 pass-two switches. A and B overlap in the validation manifests. The table counts suite records.

| Suite | IDs | Records with changed data outside run metadata | Changed eval_commit | Changed elapsed_ms | Wall time in seconds |
|---|---:|---:|---:|---:|---:|
| A | 40 | 0 | 40 | 40 | 1053.70 |
| B | 22 | 0 | 22 | 22 | 509.21 |
| valid6 | 200 | 0 | 200 | 192 | 1588.90 |

All 262 records retained their verdict, truth statuses, certificates, witnesses, residuals, structural observations, failure statuses and remaining fields. Run metadata was compared as recorded. Rendering the archived and freshly generated JSON produced byte-identical text in every tested mode. All three jobs finished without a process crash. The 200-pair suite retained its 154 completed comparisons, 33 compilation failures for B and 13 skipped environments for A.

## Report checks

- The original native acceptance passed 79/79 Lean checks. This Python-only revision passed 18/18 renderer and judge tests and reused the archived native runs. The live wrapper and offline JSON replay produced byte-identical compact truth and relation sections.
- On the 262 archived and 262 fresh records, the checker validated the English report text, located each finding's backing certificate in its source record, counted printed checkmarks, checked unsupported proof wording, and rendered each section in isolation. It checked that a solely sufficient residual never supplied an inference of inequivalence. Formula identifiers and fenced diagnostic fields are outside the report vocabulary check. Each source record was compared with its original JSON after rendering.
- Two real proposition pairs were run through native single comparison and batch evaluation. The six separate sections and the full report matched in default, compact, verbose and omission modes (56 comparisons).
- The galleries cover 22 cases at each level plus five independent module selections and omission examples. They include an exhaustive enumeration of six matchings, two refuted and four undecided. The unguarded conclusion witness is shown with its scope. [Default](examples.md) · [Compact](examples-compact.md) · [Verbose](examples-verbose.md)

## Module agreement and judge prompt

- The default, compact, verbose and omission modes were replayed for both sets of 262 records. Checks compare the displayed Verdict, Difference and Residual at the same scope. They reject unqualified headlines from partial matches, conflicting claims about an unlocalized component difference, and counts that exceed the number of examined matchings.
- In B-suite samples `orig_vs_ver_123` and `orig_vs_ver_147`, the exact residual establishes a difference without locating it. Difference explicitly directs readers to Residual. In `valid_0439`, the whole-statement verdict is “B is false”. The two premise witnesses concern two distinct matchings, while the unguarded conclusion finding covers three. Each line counts undecided comparisons only among the other matchings.
- The frozen-v1 `stat_diff_full` user prompt was reproduced with the original manifest context and statements. For all 262 records, with either report side as Statement 1 (524 checks), the bytes before and after the tool evidence matched. The system prompt also matched exactly. The portable test fixture captures the original wrapper with a single evidence placeholder.

## Where the edge cases came from

Validation records cover the in-domain and off-domain component residuals, specialization, vacuity, decomposition fallback and implication-derived truth. A separate native comparison supplies the elementary example with both statements true and different premises. One FormalRx example with an omitted premise was rerun for the advisory. The advisory itself says that the certificate compares the closed statements. Historical watchdog and crash records exercise the non-OK status formatter.

Two cases cannot be obtained from the frozen search paths. The closed-iff residual constructors in frozen-v2 use a sufficient bridge, and the search accepts a residual refutation only for an exact target. For the exact whole-statement and refuted sufficient examples, [standalone Lean theorems](../../tests/fixtures/ResidualReportExamples.lean) run through the v2 kernel certificate checker. Regenerating their [fixture JSON](../../tests/fixtures/residual_report_examples.json) reproduced the stored bytes. In the sufficient example both original statements are `True` while R fails at `n = 0`. Neither fixture counts as an evaluation hit.

The frozen-v2 tag still resolves to `ee1ea8f82d673845c7f3c380885626f3d8ca80f1`. [Usage and reproduction](README.md)
