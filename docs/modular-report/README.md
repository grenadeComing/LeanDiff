# Modular comparison reports

A and B follow input order. The default report opens with the whole-statement verdict. An alignment finding appears there when its evidence covers every matching. An exact in-domain residual can independently certify a difference. Partial findings stay in Difference.

## Run a comparison

```bash
python3 scripts/report_v2.py compare '∀ n : ℕ, n > 0 → n + 1 > 0' '∀ n : ℕ, n + 1 > 0'
python3 scripts/report_v2.py --compact render results.jsonl
python3 scripts/report_v2.py --sections truth,relation render results.jsonl
lake env .lake/build/bin/stat-diff compare --json 'True' 'False' | python3 scripts/report_v2.py render
```

The wrapper runs the compiled executable in the checkout's Lean environment. Use `compare --full-mathlib` for additional imports or `compare --bin PATH` for a supplied executable in an existing Lean environment. Rendering saved JSON requires Python 3.9 or later. Report options precede the subcommand.

## Read the report

| Section | Contents |
|---|---|
| Verdict | The result for the whole statements and any established structural finding that applies globally |
| Each statement | A and B in order, with their truth status, counterexamples and relevant universe scope |
| Relation | Direct equivalence or directional proofs, open directions and applicable truth-derived relations |
| Difference | Which premises or conclusions differ, witnesses and the scope of each finding |
| Residual | The formula R, its target, and the consequences of a certified refutation |
| Structure (description, not a proof) | The reason for a failed alignment and each side's variables, instances, premises and conclusion |

A fact carries verified certificates from the input record. Open searches, unavailable information and structural descriptions are separate notes. Formulas, identifiers and string literals are displayed as Lean text. A completed report ends with one sentence explaining the kernel guarantee. An input failure gets a single status line.

Choose the [default report](examples.md), [compact evidence](examples-compact.md) or [verbose report](examples-verbose.md). Compact mode gives priority to the detailed finding and its witness. Relation shows direct proofs. If Difference already displays the same typed assignment for a single matching, the default compact report omits a duplicate in-domain component residual. Explicitly selecting Residual shows it independently. Verbose mode adds the recorded certificate text, matchings, component directions and internal fields.

In Difference, *n* counts examined variable matchings and *k* counts distinct matchings supporting the particular finding. The undecided count covers other examined matchings whose overall comparison remains open. For example, in `valid_0439` the premises differ under two of six matchings, leaving four other matchings undecided. An unguarded conclusion witness exists under three of six, leaving three others undecided. One matching with an unguarded witness still has an open overall comparison. Separate lines can use the same matching.

## Python and judge interfaces

```python
from scripts.report_v2 import render
from scripts.judge_v2 import build_prompt, SYSTEM_PROMPT

human = render(record)
truth = render(record, sections=["truth"])
residual = render(record, sections=["residual"], compact=True)
diagnostics = render(record, sections=["difference"], verbose=True)
prompt = build_prompt(statement_a, statement_b, record, reference_side="A")
```

`render(record, sections=None, compact=False, verbose=False, omit_empty=False)` accepts CLI and batch field names. With the default selection an aligned pair omits Structure. Selecting `structure` explicitly shows its applicability. `omit_empty=True` keeps sections containing facts. Compact mode also omits notes and takes precedence over verbose. Failed or skipped comparisons always retain their status when rendered for a person.

The v2 judge uses the frozen-v1 system prompt, Lean context, task and answer format. The reference occupies Statement 1. A key inside the evidence block maps the report back to Statement 1 and Statement 2. Supply Lean context using `record["header"]` or `header=`. By default the judge includes a residual only for a certified in-domain refutation with additional evidence to display. An empty selection of certified findings produces the original v1 raw prompt, with the entire tool block omitted.

## Verification

```bash
python3 -m unittest discover -s tests -p test_report_v2.py
PYTHONPATH=. python3 tests/verify_report_v2.py frozen.jsonl fresh.jsonl --allow-run-metadata
lake env lean tests/fixtures/ResidualReportExamples.lean
```

The checker compares report facts to the source certificates and checks their scope before formatting. The JSON comparison checks unique sample IDs, every nested value and missing fields. Omit `--allow-run-metadata` for strict equality across executions. [Acceptance results](acceptance.md) · [Frozen-v2 inputs and reproduction](../releases/frozen-v2/GCP.md)
