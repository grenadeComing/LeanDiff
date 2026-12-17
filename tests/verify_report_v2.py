"""Check a report replay or compare a fresh evaluation with its frozen JSONL."""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

from scripts.report_v2 import Fact, Note, SECTIONS, analyze_alignment, certificates, normalize, render, report_blocks, verified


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
    """Verify facts and their scope on nodes, before formula or report formatting."""
    original = json.dumps(row, ensure_ascii=False)
    if row.get("status", "OK") != "OK":
        assert len(render(row).splitlines()) == 1
        return
    source = normalize(row)
    catalog = list(certificates(source))
    blocks = dict(zip(SECTIONS, report_blocks(row, SECTIONS)))
    for block in blocks.values():
        for node in block.lines:
            if isinstance(node, Fact):
                if not node.proofs or any(not verified(c) or c not in catalog for c in node.proofs):
                    raise ValueError("a fact is missing its verified source certificate")
            elif not isinstance(node, Note):
                raise ValueError("unexpected report node")

    def keys(section):
        return {key for node in blocks[section].lines if isinstance(node, Fact) for key in node.keys}

    summary, detail, residual = keys("verdict"), keys("difference"), keys("residual")
    rr = (source.get("structural_diff") or {}).get("residual") or source.get("residual") or {}
    exact_negative = (rr.get("status") == "REDUCED" and rr.get("residual_stmt") and rr.get("exactness") == "EXACT"
                      and rr.get("refute_status") == "REFUTED_IN_DOMAIN" and rr.get("refuted") is True
                      and verified(rr.get("exact_refute_cert")) and verified(rr.get("exact_target_cert")))
    if rr.get("target_kind") == "DOMAIN":
        # Independent of compression. Check the guarded proof itself, not the optional ¬A.
        d = rr.get("domain_report") or {}
        exact_negative = (rr.get("status") in ("REDUCED", "SPLIT_ONLY", "UNREDUCED")
                          and d.get("b") == "REFUTED" and rr.get("refuted_target") is True
                          and rr.get("exactness") == "EXACT" and verified(rr.get("exact_target_cert"))
                          and verified(rr.get("exact_refute_cert"))
                          and any(verified(c) and c["cert_kind"] == "refuted_B" for c in rr.get("layer_certs", [])))
    target = rr.get("target_kind") if exact_negative else None
    if ("not_iff" in residual) != (target == "CLOSED_IFF") or ("component_difference" in residual) != (target in ("CONTRACT", "DOMAIN")):
        raise ValueError("residual conclusion disagrees with its exact target")
    if "not_iff" in residual and ("not_iff" not in summary or "iff" in summary):
        raise ValueError("whole-statement verdict contradicts the residual")
    align = analyze_alignment(source)
    for kind, key in (("premise", "premise_difference"), ("conclusion", "conclusion_difference"),
                      ("contract", "component_difference")):
        if key in summary and key not in residual:
            findings = [f for f in align.findings if f.kind == kind and f.difference]
            if not findings or not align.covers_all(findings):
                raise ValueError("a partial difference reached the whole-record verdict")
    if target in ("CONTRACT", "DOMAIN"):
        if not summary.intersection(("component_difference", "premise_difference", "conclusion_difference")):
            raise ValueError("Verdict omits the certified component difference")
        if not any(f.localizes for f in align.findings) and "component_difference" not in detail:
            raise ValueError("Difference omits the unlocalized residual finding")

    for mode in ({}, {"compact": True}, {"verbose": True}, {"omit_empty": True}):
        assert render(row, **mode) == render(source, **mode)
    if original != json.dumps(row, ensure_ascii=False):
        raise ValueError("render changed the input record")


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
