"""Check a report replay or compare a fresh evaluation with its frozen JSONL."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import sys

from scripts.report_v2 import COMPACT_LEGEND, LEGEND, MARK, SECTIONS, analyze_alignment, normalize, render, report_blocks, verified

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


def certificates(value):
    if isinstance(value, dict):
        if verified(value):
            yield json.dumps(value, sort_keys=True)
        else:
            for item in value.values():
                yield from certificates(item)
    elif isinstance(value, list):
        for item in value:
            yield from certificates(item)


def check_difference_agreement(record, verdict, difference, residual):
    """Compare visible conclusions at the same scope, independently of proof-marker counts."""
    verdict, difference, residual = [CODE.sub("", part) for part in (verdict, difference, residual)]
    structural = record.get("structural_diff") or {}
    rr = structural.get("residual") or record.get("residual") or {}
    refuted_target = (rr.get("target_kind") if rr.get("status") == "REDUCED" and rr.get("residual_stmt")
                      and rr.get("refute_status") == "REFUTED_IN_DOMAIN" and rr.get("refuted") is True
                      and rr.get("exactness") == "EXACT" and verified(rr.get("exact_target_cert"))
                      and verified(rr.get("exact_refute_cert")) else None)
    certified_component = "so the aligned premises and conclusions differ" in residual
    if certified_component != (refuted_target == "CONTRACT"):
        raise ValueError("Residual disagrees with the certified target or domain")
    if ("so A and B are not equivalent" in residual) != (refuted_target == "CLOSED_IFF"):
        raise ValueError("Residual disagrees with the recorded whole-statement outcome")
    if refuted_target == "CLOSED_IFF" and ("A and B are not equivalent" not in verdict or
            "Undecided as whole statements" in verdict or "A ↔ B proved" in verdict):
        raise ValueError("Verdict disagrees with the whole-statement residual")

    unlocalized = "A difference is certified (see Residual)" in difference
    if unlocalized and (not certified_component or "no difference found" in difference):
        raise ValueError("Difference contradicts its residual evidence")
    premises = "Premises differ" in difference
    conclusions = "Conclusions differ" in difference
    combined = "The aligned premises and conclusions differ"
    located = premises or "Conclusions differ on shared premises" in difference
    if certified_component:
        if not (unlocalized or located):
            raise ValueError("Difference omits the component difference established by Residual")
        if not any(p in verdict for p in (combined, "Their premises differ", "Conclusions differ on shared premises")):
            raise ValueError("Verdict omits the component difference established by Residual")
    if ("Their premises differ" in verdict and not premises or
        "Conclusions differ" in verdict and not conclusions or
        combined in verdict and not (combined in difference or certified_component or located)):
        raise ValueError("Verdict asserts a difference unsupported by Difference or Residual")
    if (premises and "Premises: no difference found" in difference or
        conclusions and "Conclusions: no difference found" in difference):
        raise ValueError("Difference both reports and denies the same component finding")
    if certified_component and "The aligned premises and conclusions are equivalent" in difference:
        raise ValueError("Difference asserts component equivalence despite a refuted exact component residual")
    if "Their premises differ" in verdict or "Conclusions differ" in verdict:
        align = analyze_alignment(record)
        for phrase, kind in (("Their premises differ", "premise"), ("Conclusions differ", "conclusion")):
            if phrase not in verdict:
                continue
            covered = {f.index for f in align.findings if f.kind == kind and f.difference
                       and (kind == "premise" or f.description in verdict)}
            if align.complete is not True or len(covered) != align.count or not covered:
                raise ValueError("Verdict generalizes a finding from a subset of matchings")
    if "under " in verdict and " ways of matching the variables" in verdict:
        raise ValueError("partial matching finding promoted to Verdict")
    for match in re.finditer(r"under (\d+) of (\d+) ways of matching the variables([^\n]*)", difference):
        supported, examined = map(int, match.group(1, 2))
        count = re.search(r"; (\d+) (?:is|are) undecided", match[3])
        pending = int(count[1]) if count else 0
        if not 0 < supported <= examined or supported + pending > examined:
            raise ValueError("overlapping or invalid matching counts")


def check_record(row):
    before = json.dumps(row, ensure_ascii=False)
    normalized = normalize(row)
    catalog = set(certificates(normalized))
    rr = (normalized.get("structural_diff") or {}).get("residual") or normalized.get("residual") or {}
    blocks = report_blocks(row) if row.get("status", "OK") == "OK" else []
    for block in blocks:
        for line in block.lines:
            if block.title == "Residual" and rr.get("exactness") == "LOSSY" and line.proofs:
                if re.search(r"\b(?:not equivalent|differ)\b", CODE.sub("", line.text), re.I):
                    raise ValueError("a sufficient residual cannot establish inequivalence")
            for cert in line.proofs:
                if json.dumps(cert, sort_keys=True) not in catalog:
                    raise ValueError("finding cites a certificate absent from the input")
            if not line.proofs and re.search(r"\b(?:proved|disproved)\b", CODE.sub("", line.text), re.I):
                raise ValueError("unmarked proof claim: " + line.text)
    for compact, verbose, omit in ((False,False,False), (True,False,False), (False,True,False), (False,False,True)):
        options = dict(compact=compact, verbose=verbose, omit_empty=omit)
        text = render(row, **options)
        if HAN.search(text):
            raise ValueError("report contains an unescaped Chinese character")
        if text != render(row, list(reversed(SECTIONS)), **options):
            raise ValueError("report depends on selection order")
        if not blocks:
            check_text(text)
            if MARK in text or len(text.splitlines()) != 1:
                raise ValueError("incomplete comparison must have one unmarked status line")
            continue
        parts = []
        visible = {}
        for key, block in zip(SECTIONS, blocks):
            single = render(row, [key], **options)
            if not single:
                continue
            legend = COMPACT_LEGEND if compact else LEGEND
            fragment = single.removesuffix("\n\n" + legend)
            parts.append(fragment)
            standard = fragment.split("Recorded details:", 1)[0]
            check_text(standard)
            visible[key] = standard
            count = sum(bool(line.proofs) and not line.attached for line in block.lines)
            if CODE.sub("", standard).count(MARK) != count:
                raise ValueError(f"{key}: marker count differs from certificate-backed findings")
            if compact and any(not line.proofs and not line.attached and line.text in standard
                               for line in block.lines if not line.context):
                raise ValueError(f"{key}: descriptive row leaked into compact report")
        check_difference_agreement(normalized, *(visible.get(k, "") for k in ("verdict", "difference", "residual")))
        expected = "\n\n".join(parts + [COMPACT_LEGEND if compact else LEGEND]) if parts else ""
        if text != expected:
            raise ValueError("module output depends on neighboring modules")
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
