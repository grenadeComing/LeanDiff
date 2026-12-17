#!/usr/bin/env python3
"""Isolated multi-worker watchdog runner for Experiment B (direct / split / residual).

Enforces an exact, uniform wall-clock cap per pair on the arm execution itself,
starting strictly at the `@@ARM_START <sample_id> <arm>` marker emitted after
Mathlib loading, elaboration, and alignment setup complete.
"""

import argparse
import hashlib
import json
import os
import pathlib
import signal
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor


def load_completed_ids(path: pathlib.Path) -> set[str]:
    done: set[str] = set()
    if not path.exists():
        return done
    for line in path.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            obj = json.loads(line)
            sid = obj.get("sample_id")
            if sid:
                done.add(sid)
        except json.JSONDecodeError:
            pass
    return done


def run_shard(
    shard_idx: int,
    shard_rows: list[tuple[str, str]],
    arm: str,
    repo_dir: pathlib.Path,
    bin_path: pathlib.Path,
    work_dir: pathlib.Path,
    arm_timeout: int,
    setup_timeout: int,
) -> pathlib.Path:
    shard_in = work_dir / f"shard_{shard_idx:02d}.jsonl"
    shard_out = work_dir / f"shard_{shard_idx:02d}_out.jsonl"
    shard_log = work_dir / f"shard_{shard_idx:02d}.log"
    shard_in.write_text("".join(raw for _, raw in shard_rows))
    ordered_ids = [sid for sid, _ in shard_rows]

    while True:
        done = load_completed_ids(shard_out)
        remaining = [sid for sid in ordered_ids if sid not in done]
        if not remaining:
            break

        cmd = [
            str(bin_path),
            "exp-b",
            str(shard_in),
            "--arm",
            arm,
            "--full-mathlib",
            "--resume",
            "--out",
            str(shard_out),
        ]
        proc = subprocess.Popen(
            cmd,
            cwd=str(repo_dir),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            bufsize=1,
            start_new_session=True,
        )

        state = {
            "phase": "setup",  # "setup" (Mathlib load + elab + align) or "arm"
            "active_sid": remaining[0],
            "phase_start": time.monotonic(),
            "done_count": len(done),
        }
        lock = threading.Lock()

        def reader() -> None:
            assert proc.stdout is not None
            with shard_log.open("a") as log_f:
                for line in proc.stdout:
                    log_f.write(line)
                    log_f.flush()
                    s = line.strip()
                    if s.startswith("@@ARM_START "):
                        parts = s.split()
                        with lock:
                            state["phase"] = "arm"
                            if len(parts) >= 2:
                                state["active_sid"] = parts[1]
                            state["phase_start"] = time.monotonic()
                    elif s.endswith(" done") and s.startswith("["):
                        with lock:
                            state["phase"] = "setup"
                            state["phase_start"] = time.monotonic()

        t_read = threading.Thread(target=reader, daemon=True)
        t_read.start()

        timed_out_phase: str | None = None
        last_count = len(done)
        prev_size = -1

        while proc.poll() is None:
            time.sleep(0.25)
            cur_size = shard_out.stat().st_size if shard_out.exists() else 0
            cur_done = load_completed_ids(shard_out) if cur_size != prev_size else done
            prev_size = cur_size
            if len(cur_done) > last_count:
                last_count = len(cur_done)
                with lock:
                    if state["phase"] != "arm":
                        state["phase_start"] = time.monotonic()
                continue
            with lock:
                phase = state["phase"]
                elapsed = time.monotonic() - state["phase_start"]
            limit = arm_timeout if phase == "arm" else setup_timeout
            if elapsed > limit:
                timed_out_phase = phase
                try:
                    os.killpg(proc.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                try:
                    proc.wait(timeout=3)
                except subprocess.TimeoutExpired:
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    proc.wait(timeout=3)
                break

        t_read.join(timeout=2)
        cur_done = load_completed_ids(shard_out)
        still_remaining = [sid for sid in ordered_ids if sid not in cur_done]
        if not still_remaining:
            break
        if timed_out_phase is not None or len(cur_done) == len(done):
            stuck_id = still_remaining[0]
            if timed_out_phase == "arm":
                status = f"ARM_TIMEOUT_{arm_timeout}S"
            elif timed_out_phase == "setup":
                status = f"SETUP_TIMEOUT_{setup_timeout}S"
            else:
                status = f"CRASH_RC_{proc.returncode}"
            if timed_out_phase is None: raise RuntimeError(f"worker failed: {shard_log}")
            rec = {
                "sample_id": stuck_id,
                "arm": arm,
                "status": status,
                "proved_neg_T": False,
                "in_domain": False,
                "has_concrete_witness": False,
                "arm_ms": arm_timeout * 1000 if timed_out_phase == "arm" else None,
            }
            with shard_out.open("a") as f:
                f.write(json.dumps(rec) + "\n")
                f.flush()
            print(f"[shard {shard_idx:02d}] {arm} {stuck_id} -> {status}", flush=True)

    return shard_out


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--input", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--arm", required=True, choices=["direct", "split", "residual", "logical", "evidence", "matrix"])
    ap.add_argument("--repo", default=str(pathlib.Path.cwd()))
    ap.add_argument("--workers", type=int, default=3)
    ap.add_argument("--timeout", type=int, default=120, help="Exact per-pair arm wall-clock budget in seconds")
    ap.add_argument("--setup-timeout", type=int, default=600, help="Startup/elaboration/setup guard in seconds")
    ap.add_argument("--balance-from", type=pathlib.Path,
                    help="Prior per-ID timings only, used to balance identical shards in every arm")
    args = ap.parse_args()

    in_path = pathlib.Path(args.input).resolve()
    out_path = pathlib.Path(args.out).resolve()
    repo_dir = pathlib.Path(args.repo).resolve()
    bin_path = repo_dir / ".lake/build/bin/stat-diff"
    if (repo_dir/"leanpath.txt").is_file():
        os.environ["LEAN_PATH"]=(repo_dir/"leanpath.txt").read_text().strip()
    elif not os.environ.get("LEAN_PATH"):
        os.environ["LEAN_PATH"]=subprocess.check_output(["lake","env","printenv","LEAN_PATH"],cwd=repo_dir,text=True).strip()
    os.environ["LEAN_NUM_THREADS"]="1"
    work_dir = out_path.parent / f"shards_{args.arm}"
    work_dir.mkdir(parents=True, exist_ok=True)

    rows: list[tuple[str, str]] = []
    for line in in_path.read_text().splitlines():
        if not line.strip():
            continue
        obj = json.loads(line)
        sid = obj.get("sample_id") or obj.get("sampleId")
        rows.append((sid, line + "\n"))

    n_workers = max(1, min(args.workers, len(rows)))
    shards: list[list[tuple[str, str]]] = [[] for _ in range(n_workers)]
    timing_hash = None
    if args.balance_from:
        data = args.balance_from.read_bytes()
        timing_hash = hashlib.sha256(data).hexdigest()
        costs = {r["sample_id"]: (r.get("arm_ms") or 0) + (r.get("setup_ms") or 0)
                 + (r.get("elab_ms") or 0) + (r.get("diagnostics") or {}).get("evidence_ms",0)
                 for r in map(json.loads,data.splitlines())}
        assert set(costs) == {i for i,_ in rows}
        loads = [0] * n_workers
        for item in sorted(rows,key=lambda v: -costs[v[0]]):
            idx = loads.index(min(loads))
            shards[idx].append(item)
            loads[idx] += costs[item[0]] + 50
        order = {s:i for i,(s,_) in enumerate(rows)}
        for shard in shards:
            shard.sort(key=lambda row:order[row[0]])
    else:
        for idx, item in enumerate(rows):
            shards[idx % n_workers].append(item)

    config = dict(input_sha256=hashlib.sha256(in_path.read_bytes()).hexdigest(),
                  binary=hashlib.sha256(bin_path.read_bytes()).hexdigest(), arm=args.arm,
                  env={k:v for k,v in os.environ.items() if k.startswith("LEANDIFF_")},
                  workers=n_workers, timeout=args.timeout, setup_timeout=args.setup_timeout)
    if timing_hash: config["timing_sha256"] = timing_hash
    cfg = work_dir/"config.json"
    if cfg.exists() and json.loads(cfg.read_text()) != config:
        raise RuntimeError("refusing mixed results with different build, input, flags or budget")
    cfg.write_text(json.dumps(config,sort_keys=True,indent=2))
    t0 = time.monotonic()
    print(f"Starting Experiment B arm={args.arm} on {len(rows)} pairs with {n_workers} workers (arm_timeout={args.timeout}s, setup_timeout={args.setup_timeout}s)...", flush=True)
    with ThreadPoolExecutor(max_workers=n_workers) as ex:
        futs = [
            ex.submit(run_shard, s_idx, s_rows, args.arm, repo_dir, bin_path, work_dir, args.timeout, args.setup_timeout)
            for s_idx, s_rows in enumerate(shards)
        ]
        shard_outs = [f.result() for f in futs]

    by_id: dict[str, str] = {}
    for so in shard_outs:
        for line in so.read_text().splitlines():
            if not line.strip():
                continue
            obj = json.loads(line)
            sid = obj.get("sample_id")
            if sid and sid not in by_id:
                by_id[sid] = line

    assert len(by_id)==len(rows) and set(by_id)=={i for i,_ in rows}
    merged_lines = [by_id[sid] for sid, _ in rows if sid in by_id]
    out_path.write_text("\n".join(merged_lines) + "\n")
    wall_s = time.monotonic() - t0

    objs = [json.loads(l) for l in merged_lines]
    proved = sum(1 for o in objs if o.get("proved_neg_T"))
    in_dom = sum(1 for o in objs if o.get("in_domain"))
    conc_wit = sum(1 for o in objs if o.get("has_concrete_witness"))
    statuses: dict[str, int] = {}
    for o in objs:
        st = o.get("status", "UNKNOWN")
        statuses[st] = statuses.get(st, 0) + 1

    meta = {
        "arm": args.arm,
        "bin_sha256": hashlib.sha256(bin_path.read_bytes()).hexdigest(),
        "env": {k:v for k,v in os.environ.items() if k.startswith("LEANDIFF_")},
        "input": str(in_path),
        "input_sha256": hashlib.sha256(in_path.read_bytes()).hexdigest(),
        "output": str(out_path),
        "output_sha256": hashlib.sha256(out_path.read_bytes()).hexdigest(),
        "count": len(objs),
        "workers": n_workers,
        "arm_timeout_sec": args.timeout,
        "setup_timeout_sec": args.setup_timeout,
        "wall_sec": round(wall_s, 2),
        "proved_neg_T": proved,
        "in_domain": in_dom,
        "has_concrete_witness": conc_wit,
        "status_counts": statuses,
    }
    if timing_hash: meta["timing_sha256"] = timing_hash
    meta_path = out_path.parent / f"meta_{args.arm}.json"
    meta_path.write_text(json.dumps(meta, indent=2) + "\n")
    print(json.dumps(meta, indent=2), flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
