#!/usr/bin/env python3
"""Run the frozen validation protocol with separate shard and worker counts."""

import argparse
import hashlib
import json
import os
import subprocess
import sys
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def get_lean_path(lake_dir: Path) -> str:
    proc = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=str(lake_dir),
        capture_output=True,
        text=True,
        check=True,
    )
    return proc.stdout.strip()


def percentile(vals: list[int], q: float) -> float:
    if not vals:
        return 0.0
    s = sorted(vals)
    idx = (len(s) - 1) * q
    lo = int(idx)
    hi = min(lo + 1, len(s) - 1)
    frac = idx - lo
    return s[lo] * (1.0 - frac) + s[hi] * frac


def run_shard(
    shard_idx: int,
    num_shards: int,
    bin_path: Path,
    in_path: Path,
    shard_out: Path,
    shard_log: Path,
    env: dict[str, str],
    full_mathlib: bool,
    eval_downstream: bool,
    max_restarts: int = 3,
) -> dict:
    crashes = []
    for attempt in range(max_restarts + 1):
        cmd = [
            str(bin_path),
            "eval-jsonl",
            str(in_path),
            "--out",
            str(shard_out),
            "--shard",
            f"{shard_idx}/{num_shards}",
        ]
        if full_mathlib:
            cmd.append("--full-mathlib")
        if eval_downstream:
            cmd.append("--eval-downstream")
        if attempt > 0:
            cmd.append("--resume")
        t0 = time.monotonic()
        with shard_log.open("a" if attempt > 0 else "w") as lf:
            proc = subprocess.run(cmd, env=env, stdout=lf, stderr=subprocess.STDOUT)
        dt = time.monotonic() - t0
        if proc.returncode == 0:
            return {"shard": shard_idx, "attempts": attempt + 1, "crashes": crashes, "wall_sec": round(dt, 2)}
        crashes.append({"attempt": attempt + 1, "returncode": proc.returncode, "elapsed_sec": round(dt, 2)})
    raise RuntimeError(f"Shard {shard_idx}/{num_shards} failed after {max_restarts + 1} attempts: {crashes}")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--bin", required=True, type=Path)
    ap.add_argument("--lake-dir", required=True, type=Path)
    ap.add_argument("--commit", required=True)
    ap.add_argument("--input", required=True, type=Path)
    ap.add_argument("--out", required=True, type=Path)
    ap.add_argument("--shards", type=int, default=6)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--full-mathlib", action="store_true", default=True)
    ap.add_argument("--eval-downstream", action="store_true", default=False)
    ap.add_argument("--env", action="append", default=[], help="KEY=VAL overrides")
    ap.add_argument("--label", default="")
    args = ap.parse_args()
    if args.shards < 1 or args.workers < 1:
        ap.error("shards and workers must be positive")
    if args.out.exists() or (args.out.parent / f"{args.out.stem}_shards").exists():
        ap.error("use a fresh output prefix for each run")

    in_rows = [json.loads(l) for l in args.input.read_text().splitlines() if l.strip()]
    id_order = [r["sample_id"] for r in in_rows]

    lean_path = get_lean_path(args.lake_dir)
    env = os.environ.copy()
    env["LEAN_PATH"] = lean_path
    overrides = {k: v for k, v in env.items() if k in ("LEANDIFF_PASS2_SINGLE", "LEANDIFF_PASS2_RESIDUAL", "LEANDIFF_PASS2_COMPONENT")}
    for kv in args.env:
        k, v = kv.split("=", 1)
        env[k] = v
        overrides[k] = v

    shard_dir = args.out.parent / f"{args.out.stem}_shards"
    shard_dir.mkdir(parents=True, exist_ok=True)
    args.out.parent.mkdir(parents=True, exist_ok=True)

    t0 = time.monotonic()
    shard_stats = []
    with ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = {}
        for k in range(args.shards):
            so = shard_dir / f"shard_{k:02d}.jsonl"
            sl = shard_dir / f"shard_{k:02d}.log"
            fut = ex.submit(
                run_shard,
                k,
                args.shards,
                args.bin,
                args.input,
                so,
                sl,
                env,
                args.full_mathlib,
                args.eval_downstream,
            )
            futs[fut] = k
        for fut in as_completed(futs):
            shard_stats.append(fut.result())
    wall_sec = round(time.monotonic() - t0, 2)

    merged_by_id = {}
    for k in range(args.shards):
        so = shard_dir / f"shard_{k:02d}.jsonl"
        for line in so.read_text().splitlines():
            if line.strip():
                obj = json.loads(line)
                obj["eval_commit"] = args.commit
                if obj["sample_id"] in merged_by_id:
                    raise RuntimeError(f"Duplicate result ID {obj['sample_id']}")
                merged_by_id[obj["sample_id"]] = obj

    missing = [sid for sid in id_order if sid not in merged_by_id]
    if len(set(id_order)) != len(id_order) or set(merged_by_id) - set(id_order):
        raise RuntimeError("Duplicate input or unexpected output IDs")
    if missing:
        raise RuntimeError(f"Missing {len(missing)} rows after merge: {missing[:10]}")

    ordered_rows = [merged_by_id[sid] for sid in id_order]
    with args.out.open("w") as f:
        for r in ordered_rows:
            f.write(json.dumps(r, ensure_ascii=False) + "\n")

    elapsed_all = [r["elapsed_ms"] for r in ordered_rows]
    elapsed_ok = [r["elapsed_ms"] for r in ordered_rows if r.get("status") == "OK"]
    status_counts = Counter(r.get("status") for r in ordered_rows)
    verdict_counts = Counter(r.get("verdict") for r in ordered_rows if r.get("status") == "OK")
    crash_events = [c for s in shard_stats for c in s["crashes"]]

    meta = {
        "label": args.label,
        "eval_commit": args.commit,
        "bin_path": str(args.bin),
        "bin_sha256": sha256_file(args.bin),
        "lake_dir": str(args.lake_dir),
        "input_path": str(args.input),
        "input_sha256": sha256_file(args.input),
        "output_path": str(args.out),
        "output_sha256": sha256_file(args.out),
        "env_overrides": overrides,
        "full_mathlib": args.full_mathlib,
        "eval_downstream": args.eval_downstream,
        "shards": args.shards,
        "workers": args.workers,
        "total_rows": len(ordered_rows),
        "status_counts": dict(status_counts),
        "verdict_counts_ok": dict(verdict_counts),
        "wall_clock_sec": wall_sec,
        "sum_elapsed_ms_all": sum(elapsed_all),
        "p50_ms_all": round(percentile(elapsed_all, 0.50), 1),
        "p95_ms_all": round(percentile(elapsed_all, 0.95), 1),
        "max_ms_all": max(elapsed_all) if elapsed_all else 0,
        "p50_ms_ok": round(percentile(elapsed_ok, 0.50), 1),
        "p95_ms_ok": round(percentile(elapsed_ok, 0.95), 1),
        "max_ms_ok": max(elapsed_ok) if elapsed_ok else 0,
        "crash_event_count": len(crash_events),
        "crash_events": crash_events,
    }
    meta_path = args.out.with_name(f"{args.out.stem}_meta.json")
    meta_path.write_text(json.dumps(meta, indent=2, ensure_ascii=False) + "\n")
    print(f"[DONE] {args.label} | rows={len(ordered_rows)} wall={wall_sec}s p50={meta['p50_ms_ok']}ms p95={meta['p95_ms_ok']}ms crashes={len(crash_events)}")
    print("  verdicts(OK):", dict(verdict_counts))


if __name__ == "__main__":
    main()
