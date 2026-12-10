#!/usr/bin/env python3
"""Convert SemantEq-Verif 226 pairs JSONL into LeanStatDiff BatchEval input JSONL."""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path


def strip_comments_keep_newlines(src: str) -> str:
    """Replace Lean block (`/- ... -/`, nested) and line (`-- ...`) comments with spaces, keeping newlines."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_string = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue
        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  " if src[i + 1] != "\n" else " \n")
                i += 2
                continue
            if ch == '"':
                in_string = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def clean_lean_body(raw_code: str) -> str:
    """Remove top-level `import ...` lines outside comments and auto-close any unclosed namespace/section."""
    masked = strip_comments_keep_newlines(raw_code)
    raw_lines = raw_code.splitlines()
    masked_lines = masked.splitlines()
    assert len(raw_lines) == len(masked_lines)

    kept_raw: list[str] = []
    kept_masked: list[str] = []
    for rline, mline in zip(raw_lines, masked_lines):
        mstrip = mline.strip()
        if re.match(r"^import\b", mstrip):
            continue
        kept_raw.append(rline)
        kept_masked.append(mline)

    # Track unclosed namespace / section scopes on uncommented lines
    scope_stack: list[tuple[str, str | None]] = []
    for mline in kept_masked:
        s = mline.strip()
        if not s:
            continue
        m_ns = re.match(r"^namespace\s+([^\s]+)", s)
        if m_ns:
            scope_stack.append(("namespace", m_ns.group(1)))
            continue
        m_sec = re.match(r"^(?:noncomputable\s+)?section(?:\s+([^\s]+))?$", s)
        if m_sec:
            scope_stack.append(("section", m_sec.group(1)))
            continue
        m_end = re.match(r"^end(?:\s+([^\s]+))?$", s)
        if m_end and scope_stack:
            end_name = m_end.group(1)
            if end_name is None:
                scope_stack.pop()
            else:
                # Pop matching scope (Lean permits nested namespaced end)
                for idx in range(len(scope_stack) - 1, -1, -1):
                    kind, nm = scope_stack[idx]
                    if nm == end_name or (nm is not None and nm.endswith("." + end_name)):
                        del scope_stack[idx]
                        break

    body = "\n".join(kept_raw).rstrip()
    if scope_stack:
        closers = []
        for _kind, nm in reversed(scope_stack):
            closers.append(f"end {nm}" if nm else "end")
        body = body + "\n" + "\n".join(closers)
    return body + "\n"


def main() -> None:
    in_path = Path(sys.argv[1])
    out_path = Path(sys.argv[2])
    rows = [json.loads(l) for l in in_path.open()]
    assert len(rows) == 226, f"Expected 226 rows, got {len(rows)}"
    with out_path.open("w") as f:
        for r in rows:
            pid = r["id"].rsplit("-", 1)[0]
            rec = {
                "sample_id": r["id"],
                "problem_id": pid,
                "part": r.get("part"),
                "candidate_from": r.get("candidate_from"),
                "header": "import Mathlib\n",
                "ref_stmt": clean_lean_body(r["reference"]),
                "pred_stmt": clean_lean_body(r["candidate"]),
                "dataset_correct": bool(r["correct"]),
            }
            f.write(json.dumps(rec, ensure_ascii=False) + "\n")
    print(f"Converted {len(rows)} SemantEq-Verif pairs -> {out_path}")


if __name__ == "__main__":
    main()
