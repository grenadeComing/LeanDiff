# frozen-v2

LeanDiff v2 was accepted on its validation split. This tag packages the code and 79 unit checks tested at development commit `7a8e447`. The public repository has its own Git history. Cite the public commit printed by `git rev-parse 'frozen-v2^{commit}'` when reporting a rerun.

Public release-source commit `4e762e139837f0ee8d12594afb88ed96b81dfd03` corresponds to development archive commit `5f321d5f7ba3f81bd92d07b3ca423b136cf7196b`. The public `frozen-v2` tag includes a subsequent documentation-only commit that records this mapping and the input preparation steps. The Lean sources, tests, build configuration and regression fingerprints match the archived release.

| Development change | Acceptance record |
|---|---|
| Collect and summarize kernel-checked facts, `04e1fd7` | [Report](commit1.md) and [changes by sample](commit1-changes.md) |
| Exhaustive verdict selection and typed provenance, `cdf0b94` | [Hardening report](hardening.md) |
| Second-pass counterexamples, `861fdcf` | [Report](commit2.md) and [performance decision](timing-decision.json) |
| Unaligned statement observations, `7a8e447` | [Report](commit3.md) |

The second pass produced six additional refutations on A/40 and two additional in-domain residual refutations on B/22. Its six-worker regression run took 1,571.04 seconds versus 1,249.74 seconds for v1, an increase of 25.7% against a 20% gate. The project owner accepted this overrun to retain generic structural boundary candidates. The final observational change preserved every previously reported semantic field on A, B and the 200-pair validation set.

The reports reference the development archive for binaries, per-row results, logs and intermediate run metadata. This release includes the acceptance reports and replay fingerprints. Source data and historical full-benchmark numbers retain their upstream provenance. The GCP procedure reproduces the validation evidence before running the full benchmarks.

- [Evidence specification](../../V2_EVIDENCE.md), [ordered verdict rules](../../VERDICT_PRIORITY.tsv), and [field migration](fields.md)
- [GCP build and benchmark commands](GCP.md), [input SHA-256](inputs.sha256), and [per-ID regression fingerprints](regression.json)
- [Open work](../../TODO.md)
