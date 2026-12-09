# Modular comparison reports

The report reads one LeanDiff v2 comparison record and presents its evidence in English. A and B follow input order. The caller supplies any dataset roles separately. The same renderer serves the terminal and the v2 judge prompt.

## Command line

Run these commands from a checkout containing `scripts/report_v2.py`. The Python renderer can read frozen-v2 archives without a Lean installation. Live comparisons also require the repository's compiled `stat-diff` executable.

```bash
python3 scripts/report_v2.py compare '∀ n : ℕ, n > 0 → n + 1 > 0' '∀ n : ℕ, n + 1 > 0'
python3 scripts/report_v2.py --sections truth,relation render results.jsonl
lake env .lake/build/bin/stat-diff compare --json 'True' 'False' | python3 scripts/report_v2.py render
```

Use `compare --full-mathlib` for terms requiring the full import. The wrapper invokes `lake env .lake/build/bin/stat-diff compare --json` by default. Use `compare --bin PATH` to supply an executable and its existing Lean environment. Report options precede the `compare` or `render` subcommand.

## API

```python
from scripts.report_v2 import render
from scripts.judge_v2 import build_prompt

report = render(record, sections=["truth", "relation"], omit_empty=False)
prompt = build_prompt(a, b, record, reference_side="A", sections=["truth", "relation"])
```

| Section | Contents |
|---|---|
| `verdict` | The serialized whole-statement verdict and its scope |
| `truth` | Truth, falsity, vacuity or an open search for each statement, with concrete assignments when available |
| `relation` | Each direction, direct equivalence, truth-derived implications, universe scope and recorded advisories |
| `difference` | Evidence for each recorded matching, including direction, scope, separation witnesses and enumeration completeness |
| `residual` | The remaining proposition, its exact target or sufficient implication, and the domain of a refutation |
| `structure` | Independently listed binders, instances, premises and conclusion when matching fails |

The six sections always appear in table order. Each renders independently. Human reports include unavailable and undecided sections. With `omit_empty=True`, a section appears when it has a verified finding. The context, qualifications and open directions of that finding stay visible. Structure is descriptive throughout. To include it in a judge prompt, explicitly select it and set `omit_empty=False`. A failed input produces a one-line status in either mode. The judge module defaults to `omit_empty=True` and requires an explicit reference side. Dataset labels are never used to build the evidence.

A kernel-checked line identifies a recorded certificate or states the logical consequence of recorded certified facts and names that source. A search which finds one proof has settled that proposition. Each certified line identifies the recorded matching coverage, a derivation from known facts, or an unreported search-exhaustion status. Exhaustive matching is reported only when the record supports it. A component status without a separately exposed certificate is labeled as a search description. Warnings concerning clause loss are reproduced when recorded. An advisory about the scope of a closed equivalence proof does not establish which clauses were lost. For a contract residual, exactness relates the residual to the contract target. A separate sufficient implication connects it to equivalence of the two whole statements.

`verbose=True` includes implementation fields and the recorded theorem text for the selected modules. JSON keys in diagnostic output are normalized to snake case. Raw certificate text may contain Lean identifiers or implementation terminology. Standard reports quote Lean terms as code, preserve string literals and display Han characters in terms with reversible Unicode escapes. [Complete worked examples](examples.md)

## Verification

```bash
python3 -m unittest discover -s tests -p test_report_v2.py
PYTHONPATH=. python3 tests/verify_report_v2.py frozen.jsonl
PYTHONPATH=. python3 tests/verify_report_v2.py frozen.jsonl rerun.jsonl
```

The one-file check renders each record using both omission modes, checks that each section is independent and preserves every original JSON field. The two-file check also compares every field and ID across runs, counting changes by field. Its default is strict. Add `--allow-run-metadata` to evaluate semantic identity while still reporting differences in `elapsed_ms` and `eval_commit`. The frozen A, B and 200-pair regression input and flag definitions are in the [frozen-v2 guide](../releases/frozen-v2/GCP.md). [Acceptance results](acceptance.md)
