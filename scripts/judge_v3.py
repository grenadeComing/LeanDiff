"""Offline §6.1 evidence rendering. No model, reference labels, or remote I/O."""

from dataclasses import replace

from scripts import report_v2 as report
from scripts.judge_v2 import report_sections

ARMS = ("raw", "existing_tools", "truth", "relation", "joint", "joint_diff_hidden", "full", "full_plus_open_R")


def format_evidence(blocks):
    if not blocks:
        return ""
    return "\n\n".join([report.format_block(b, False) for b in blocks] + [report.FOOTER])


def hide_witness(block):
    """Redact only structural witness values. Keep independent statement counterexamples."""
    if block.title != "Difference":
        return block
    return replace(block, lines=[replace(f, text=f.withheld) if f.withheld else f for f in block.lines])


def pending_comparison(rr):
    if rr.get("status") != "REDUCED" or report.domain_outcome(rr) != "OPEN":
        return ""
    # §6.1 retains its additional size filter relative to the original closed Iff.
    # A valid reduction against the single-guard cap may still exceed this limit.
    e = rr["domain_report"].get("e_nodes")
    if e != rr.get("raw_ast_nodes") or not isinstance(e, int) or rr["residual_ast_nodes"] >= e:
        return ""
    return (
        "Pending guarded comparison (neither proved nor refuted)\n"
        "R = "
        + report.code(rr["residual_stmt"])
        + "\n"
        + report.GUARDED_AGREEMENT
        + " Proving R suffices for A ↔ B. Refuting R alone would not refute A ↔ B."
    )


def build_evidence_arms(record, *, existing_tools=None):
    """Return the six common conditions, or all eight with a pre-rendered PNV baseline."""
    if record.get("status", "OK") != "OK":
        raise ValueError("§6.1 requires a completed comparison")
    s = record.get("structural_diff") or record.get("structuralDiff") or {}
    rr = report.normalize(s.get("residual") or record.get("residual") or {})
    if rr.get("target_kind") == "DOMAIN" and report.domain_outcome(rr) is None:
        raise ValueError("incomplete or conflicting guarded evidence")
    blocks = report.report_blocks(record, report_sections(record), compact=True)

    def select(*titles):
        return format_evidence([b for b in blocks if b.title in titles])

    full = format_evidence(blocks)
    pending = pending_comparison(rr)
    arms = dict(
        raw="",
        truth=select("Each statement"),
        relation=select("Relation"),
        joint=select("Each statement", "Relation"),
        full=full,
        full_plus_open_R="\n\n".join(x for x in (full, pending) if x),
    )
    if existing_tools is not None:
        arms["existing_tools"] = existing_tools
        arms["joint_diff_hidden"] = format_evidence([hide_witness(b) for b in blocks])
    return {k: arms[k] for k in ARMS if k in arms}
