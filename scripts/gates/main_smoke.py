"""Bounded native compareExprs and eval-jsonl smoke run. No offline evidence cache."""

import json
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

FRX = "frx_pair_formalrx_6132"
MIX = "minif2f_6306_vs_v2s_test_mathd_algebra_392"
REAL = [
    FRX,
    "test_1145",
    "test_1262",
    "test_0219",
    MIX,
    "test_0596",
    "test_1346",
    "test_0713",
    "minif2f_6306_vs_v2s_valid_mathd_numbertheory_136",
    "frx_pair_formalrx_3895",
]
CLOSED = {
    "closed_eq": ("∀ n : ℕ, n = n", "∀ m : ℕ, m = m"),
    "closed_divergent": ("(0 : ℕ) = 0", "(0 : ℕ) = 1"),
    "closed_false": ("∀ n : ℕ, n = 0", "∀ m : ℕ, m = 0"),
}
SPLIT = ["test_0219", MIX, "test_0713"]
PROFILES = {
    "default": ({}, REAL + list(CLOSED)),
    "basic": ({"LEANDIFF_TARGET": "B_BASIC"}, SPLIT),
    "on": ({"LEANDIFF_AUDIT_A": "1"}, [FRX, *CLOSED]),
    "off": ({"LEANDIFF_AUDIT_A": "0"}, [FRX, "test_1145", *CLOSED]),
}


def fixtures(fixed):
    data = {r["sample_id"]: r for r in map(json.loads, fixed.open()) if r["sample_id"] in REAL}
    assert set(data) == set(REAL)
    for n, (x, y) in CLOSED.items():
        data[n] = dict(
            sample_id=n,
            problem_id=n,
            header="import Mathlib",
            ref_stmt=f"theorem smokeA : {x} :=",
            pred_stmt=f"theorem smokeB : {y} :=",
        )
    keys = ("sample_id", "problem_id", "header", "ref_stmt", "pred_stmt", "nl_statement")
    return {n: {k: r[k] for k in keys if k in r} for n, r in data.items()}


def prop(src):
    # These fixed declarations have neither nested declarations nor local definitions.
    t = re.sub(r"\s*:=\s*(?:by\s*)?(?:sorry)?\s*$", "", src).strip()
    h = re.match(r"theorem\s+\w+\s*", t)
    assert h, t
    t = t[h.end() :]
    depth = 0
    for j, c in enumerate(t):
        if c == ":" and not depth:
            prefix = "∀ " + t[:j].strip() + ", " if j else ""
            return (prefix + t[j + 1 :].strip()).replace("(card G)", "(Fintype.card G)")
        depth += int(c in "({[") - int(c in ")}]")
    raise ValueError(src)


def main(fixed, out):
    out.mkdir(parents=True, exist_ok=True)
    data = fixtures(fixed)
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEANDIFF_")}
    env["LEAN_NUM_THREADS"] = "1"
    env["LEAN_PATH"] = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], env=env, text=True).strip()
    exe = ".lake/build/bin/stat-diff"
    jobs = []
    for name, (flags, ids) in PROFILES.items():
        path = out / name
        path.mkdir(exist_ok=True)
        inp = path / "inputs.jsonl"
        inp.write_text("".join(json.dumps(data[i], ensure_ascii=False) + "\n" for i in ids))
        jobs.append((name, "batch", ["eval-jsonl", str(inp), "--out", str(path / "batch.jsonl")]))
    for name in ("default", "basic"):
        for i in PROFILES[name][1]:
            r = data[i]
            jobs.append((name, i, ["compare", prop(r["ref_stmt"]), prop(r["pred_stmt"]), "--json"]))

    def run(job):
        name, i, args = job
        path = out / name
        flags = PROFILES[name][0]
        proc = subprocess.run(
            [exe, *args, "--full-mathlib"],
            env={**env, **flags},
            text=True,
            capture_output=True,
            timeout=1500 if i == "batch" else 360,
        )
        (path / (i + ".log")).write_text(proc.stderr + (proc.stdout if i == "batch" else ""))
        if i != "batch":
            (path / (i + ".json")).write_text(proc.stdout)
        print(name, i, proc.returncode, proc.stderr[-300:] if proc.returncode else "", flush=True)
        return proc.returncode

    with ThreadPoolExecutor(max_workers=3) as queue:
        errors = list(queue.map(run, jobs))
    if any(errors):
        raise RuntimeError("See logs of failed smoke runs")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
