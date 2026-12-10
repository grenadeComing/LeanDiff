"""Frozen-v1 judge prompt with modular v2 evidence in the tool-output block."""
from scripts.report_v2 import SECTIONS, normalize, recorded_residual_refutation, render

SYSTEM_PROMPT = "You are a Lean 4 and mathematics expert. Follow the user's instructions carefully."


def build_prompt(statement_a, statement_b, record, *, reference_side, sections=None, header=None):
    if reference_side not in ("A", "B"):
        raise ValueError("reference_side must be A or B")
    if sections is None:
        s = record.get("structural_diff") or record.get("structuralDiff") or {}
        rr = normalize(s.get("residual") or record.get("residual") or {})
        refuted = rr.get("refute_status") == "REFUTED_IN_DOMAIN" and recorded_residual_refutation(rr)
        if not refuted:
            sections = [key for key in SECTIONS if key != "residual"]
    report = render(record, sections=sections, compact=True) if record.get("status", "OK") == "OK" else ""
    first, second = (statement_a, statement_b) if reference_side == "A" else (statement_b, statement_a)
    other = "B" if reference_side == "A" else "A"
    context = record.get("header", "") if header is None else header
    # Keep the experiment's stat_diff_full wrapper verbatim. The A/B key is
    # inside the evidence block so the reference is always Statement 1.
    parts = [
        "Determine whether the following two Lean 4 statements have the same mathematical meaning.\n"
        "Variable renaming, reordered assumptions, or mathematically equivalent reformulations count as SAME; "
        "added or missing assumptions, stronger or weaker conclusions, or different domains/types count as DIFFERENT.",
        f"Context:\n```lean4\n{(context or '').strip()}\n```",
        f"Statement 1:\n```lean4\n{first.strip()}\n```",
        f"Statement 2:\n```lean4\n{second.strip()}\n```",
    ]
    if report:
        parts.append("Below is the output of an automated Lean comparison tool.\n\n"
                     f"Statement 1 = {reference_side}. Statement 2 = {other}.\n" + report)
    parts.append(
        "Write 1 to 3 brief sentences of reasoning under `REASONING:`, "
        "then on the last line output `FINAL_VERDICT: SAME`, `FINAL_VERDICT: DIFFERENT`, or `FINAL_VERDICT: UNKNOWN`.",
    )
    return "\n\n".join(parts)
