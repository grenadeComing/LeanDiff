"""Check a report replay or compare a fresh evaluation with its frozen JSONL."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

from scripts.report_v2 import render, SECTIONS

# Lean formulas are delimited by Markdown code spans. Identifiers are opaque.
CODE = re.compile(r"(?P<ticks>" + chr(96) + r"+).*?(?P=ticks)", re.DOTALL)
ROLE = re.compile(r"\b(?:reference|candidate|left|right)\b|S[₁₂]|\b(?:stage|pass)\s*\d+", re.I)
INTERNAL = re.compile(r"\b[A-Z][A-Z0-9]+_[A-Z0-9_]+\b")
HAN = re.compile(r"[\u3400-\u9fff]")


def check_text(text):
    template = CODE.sub("", text)
    for pattern, value in ((ROLE, template), (INTERNAL, template), (HAN, text)):
        match = pattern.search(value)
        if match:
            raise ValueError(f"unexpected report text: {match.group()!r}")


def load(path):
    rows = {}
    for line in path.read_text().splitlines():
        if line.strip():
            row = json.loads(line)
            sid = row["sample_id"]
            if sid in rows:
                raise ValueError(f"duplicate ID: {sid}")
            rows[sid] = row
    return rows


def check_record(row):
    before = json.dumps(row, ensure_ascii=False)
    for omit in (False, True):
        text = render(row, omit_empty=omit)
        check_text(text)
        if text != render(row, list(reversed(SECTIONS)), omit_empty=omit):
            raise ValueError("report depends on section argument order")
        if row.get("status", "OK") == "OK":
            individual = [render(row, [key], omit_empty=omit) for key in SECTIONS]
            if text != "\n\n".join(x for x in individual if x):
                raise ValueError("module output depends on other selected modules")
    if before != json.dumps(row, ensure_ascii=False):
        raise ValueError("render changed a JSON field")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frozen", type=Path)
    parser.add_argument("current", type=Path, nargs="?")
    parser.add_argument("--allow-run-metadata", action="store_true",
                        help="separately allow elapsed_ms and eval_commit when comparing two executions")
    args = parser.parse_args()
    frozen = load(args.frozen)
    for sid, row in frozen.items():
        try:
            check_record(row)
        except ValueError as exc:
            sys.exit(f"{sid}: {exc}")
    print(f"{len(frozen)} archived records: all fields preserved; output checks passed")
    if not args.current:
        return
    current = load(args.current)
    if frozen.keys() != current.keys():
        sys.exit(f"different IDs: {sorted(frozen.keys() ^ current.keys())}")
    counts = Counter()
    changed_ids = {}
    for sid, old in frozen.items():
        new = current[sid]
        for key in sorted(old.keys() | new.keys()):
            # A missing field and a field with JSON null are distinct.
            if key not in old or key not in new or json.dumps(old[key], sort_keys=True) != json.dumps(new[key], sort_keys=True):
                counts[key] += 1
                changed_ids.setdefault(key, []).append(sid)
    print(json.dumps(dict(sorted(counts.items())), indent=2))
    allowed = {"eval_commit", "elapsed_ms"} if args.allow_run_metadata else set()
    failed = set(counts) - allowed
    if failed:
        sys.exit("Changed fields: " + json.dumps({k: changed_ids[k] for k in sorted(failed)}))


if __name__ == "__main__":
    main()
