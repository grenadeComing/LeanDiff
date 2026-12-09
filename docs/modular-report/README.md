# Modular comparison reports

LeanDiff presents the whole-statement verdict first, then the strongest structural finding when one is available. A and B follow input order. The same Python renderer serves the terminal, saved JSONL evaluations and the v2 judge prompt.

## Run a comparison

```bash
python3 scripts/report_v2.py compare '∀ n : ℕ, n > 0 → n + 1 > 0' '∀ n : ℕ, n + 1 > 0'
python3 scripts/report_v2.py --compact --sections truth,relation render results.jsonl
lake env .lake/build/bin/stat-diff compare --json 'True' 'False' | python3 scripts/report_v2.py render
```

The wrapper runs `lake env .lake/build/bin/stat-diff compare --json` in the checkout. Pass `compare --full-mathlib` for additional imports. Use `compare --bin PATH` for an existing executable in a configured Lean environment. Rendering saved JSON requires only Python 3.9 or later. Report options precede the subcommand.

## Choose what to read

| Mode | Contents | Complete examples |
|---|---|---|
| Default | Six sections, with counterexamples, open directions, applicable limits and unavailable checks | [Human reports](examples.md) |
| `--compact` | Certified findings, cited formulas and assignments. Matching limits qualify the findings to which they apply | [Judge evidence](examples-compact.md) |
| `--verbose` | Default report followed by each selected module's serialized certificate and diagnostic fields. Includes individual matchings and all six component directions when the input records them | [Diagnostic reports](examples-verbose.md) |

A ✓ marks a conclusion backed by a certificate in the record. The renderer reads the recorded theorem type, certificate kind and kernel verification status. The JSON contains certificate summaries and verified theorem types. Recovering Lean proof terms would require information beyond this format. Truth-derived relations without a separate directional certificate are described in the default report. Presence flags and component direction strings alone never supply a ✓. A non-OK input always produces one unmarked status line.

| Section | What it answers |
|---|---|
| `verdict` | What did the comparison establish about the whole statements and their structure? |
| `truth` | What is known about each statement, and which assignment refutes it? |
| `relation` | Which direction holds, what is its universe scope, and is there a direct equivalence proof? |
| `difference` | Where do the aligned premises or conclusions differ, at which witness, and across how many matchings? |
| `residual` | What is the formula R, what exactly does it characterize, and what follows from a refutation? |
| `structure` | Why did matching fail, and what are the variables, instances, premises and conclusion on each side? |

For example, with A equal to `∀ n : ℕ, n > 0 → n + 1 > 0` and B equal to `∀ n : ℕ, n + 1 > 0`, the verdict reads “A and B are both true ✓. Their premises differ ✓”. The Difference section supplies `n := 0`, which satisfies B’s premises and violates A’s. The Residual section identifies the exact target as the aligned components.

## Python API

```python
from scripts.judge_v2 import build_prompt
from scripts.report_v2 import render

human = render(record)
focused = render(record, sections=["truth", "relation"], omit_empty=True)
certified = render(record, sections=["residual"], compact=True)
diagnostics = render(record, sections=["difference"], verbose=True)
prompt = build_prompt(statement_a, statement_b, record, reference_side="A")
```

`render(record, sections=SECTIONS, compact=False, verbose=False, omit_empty=False)` accepts both native compare JSON and evaluation JSONL records. The renderer displays the selected sections in report order. An empty selection yields an empty string for a completed comparison. With `omit_empty=True`, a module needs at least one certified finding to appear. Its descriptive lines remain visible in default mode. Compact suppresses those lines, takes precedence over verbose, and retains the scope of each finding. A failed decomposition and a partial enumeration are separate limitations. Searching every permitted matching does not imply that every matching was decided.

The v2 judge uses compact mode. By default it includes Residual when the input contains a certified, in-domain refutation. Passing `sections=["residual"]` explicitly can also show the certified bridge for an open residual or a certified off-domain finding with its qualification. The prompt defines the reference side separately. Older judge scripts remain available for earlier experiments.

## Reproduce the checks

```bash
python3 -m unittest discover -s tests -p test_report_v2.py
PYTHONPATH=. python3 tests/verify_report_v2.py frozen.jsonl fresh.jsonl --allow-run-metadata
lake env lean tests/fixtures/ResidualReportExamples.lean
```

The JSON comparator checks unique IDs and all fields, including missing fields versus JSON null. Omit `--allow-run-metadata` for strict equality across executions. The Lean fixture command regenerates two standalone residual examples. Another check verifies every displayed ✓ against certificates in its input, independently renders each section and checks the English template outside Lean literals and verbose diagnostic JSON. The [frozen-v2 guide](../releases/frozen-v2/GCP.md) specifies the validation inputs and entry-point switches. See the [acceptance report](acceptance.md) for measured results and fixture provenance.
