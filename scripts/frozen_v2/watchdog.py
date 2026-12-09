#!/usr/bin/env python3
"""Supervisors for SemantEq-Verif (16 shards, 35m watchdog) and Sanity ablation (18 shards, 120s watchdog) on GCP VM."""
from __future__ import annotations

import argparse
import concurrent.futures
import json
import os
import signal
import subprocess
import time
from pathlib import Path


def count_lines(p: Path) -> int:
    if not p.exists():
        return 0
    with p.open("rb") as f:
        return sum(1 for _ in f)


def load_ids(p: Path, key: str = "sample_id") -> list[str]:
    if not p.exists():
        return []
    ids: list[str] = []
    with p.open() as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            try:
                ids.append(json.loads(line)[key])
            except Exception:
                pass
    return ids


def kill_proc_group(proc: subprocess.Popen) -> None:
    try:
        os.killpg(os.getpgid(proc.pid), signal.SIGKILL)
    except Exception:
        try:
            proc.kill()
        except Exception:
            pass
    try:
        proc.wait(timeout=5)
    except Exception:
        pass


def run_semanteq_verif_shard(
    shard_idx: int,
    shard_in: Path,
    shard_out: Path,
    log_dir: Path,
    bin_path: Path,
    cwd: Path,
    timeout_sec: int = 2100,
) -> dict:
    expected_rows = [json.loads(l) for l in shard_in.open() if l.strip()]
    expected_ids = [r["sample_id"] for r in expected_rows]
    row_by_id = {r["sample_id"]: r for r in expected_rows}
    log_path = log_dir / f"verif_shard_{shard_idx}.log"

    env = dict(os.environ)
    elan_bin = Path.home() / ".elan" / "bin"
    env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

    while True:
        timed_out = False
        done_ids = set(load_ids(shard_out, "sample_id"))
        remaining = [sid for sid in expected_ids if sid not in done_ids]
        if not remaining:
            break

        cmd = [
            "lake",
            "env",
            str(bin_path),
            "eval-jsonl",
            str(shard_in),
            "--out",
            str(shard_out),
            "--full-mathlib",
            "--eval-downstream",
            "--resume",
        ]
        log_f = log_path.open("a")
        proc = subprocess.Popen(
            cmd,
            cwd=str(cwd),
            env=env,
            stdout=log_f,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )
        last_count = count_lines(shard_out)
        # Allow extra 90s on the first item after process start for Mathlib import
        last_progress_at = time.monotonic()
        first_item = True

        while proc.poll() is None:
            time.sleep(2.0)
            cur_count = count_lines(shard_out)
            if cur_count > last_count:
                last_count = cur_count
                last_progress_at = time.monotonic()
                first_item = False
                continue
            limit = timeout_sec + (90 if first_item else 0)
            if time.monotonic() - last_progress_at > limit:
                timed_out = True
                kill_proc_group(proc)
                done_now = set(load_ids(shard_out, "sample_id"))
                rem_now = [sid for sid in expected_ids if sid not in done_now]
                if rem_now and len(done_now) == last_count:
                    stuck_sid = rem_now[0]
                    r0 = row_by_id[stuck_sid]
                    with shard_out.open("a") as out_f:
                        out_f.write(
                            json.dumps(
                                {
                                    "sample_id": stuck_sid,
                                    "problem_id": r0["problem_id"],
                                    "status": "WATCHDOG_TIMEOUT_35M" if timeout_sec == 2100 else f"TIMEOUT_{timeout_sec}S",
                                    "compile_error": f"Watchdog killed after {timeout_sec}s",
                                    "dataset_correct": r0.get("dataset_correct"),
                                    "verdict": "UNKNOWN",
                                    "method": "watchdog-timeout",
                                    "has_cert": False,
                                    "contract_rel": "none",
                                    "has_contract_cert": False,
                                    "witnesses": [],
                                    "elapsed_ms": timeout_sec * 1000,
                                },
                                ensure_ascii=False,
                            )
                            + "\n"
                        )
                break

        rc = proc.returncode
        log_f.close()
        done_after = set(load_ids(shard_out, "sample_id"))
        rem_after = [sid for sid in expected_ids if sid not in done_after]
        if rc == 0 and rem_after:
            raise RuntimeError(f"shard {shard_idx} returned success with missing rows")
        if rem_after and not timed_out and rc is not None and rc != 0:
            # Unexpected crash on rem_after[0]
            stuck_sid = rem_after[0]
            r0 = row_by_id[stuck_sid]
            with shard_out.open("a") as out_f:
                out_f.write(
                    json.dumps(
                        {
                            "sample_id": stuck_sid,
                            "problem_id": r0["problem_id"],
                            "status": f"CRASH_RC_{rc}",
                            "compile_error": f"Process exited with rc={rc}",
                            "dataset_correct": r0.get("dataset_correct"),
                            "verdict": "UNKNOWN",
                            "method": "process-crash",
                            "has_cert": False,
                            "contract_rel": "none",
                            "has_contract_cert": False,
                            "witnesses": [],
                            "elapsed_ms": 0,
                        },
                        ensure_ascii=False,
                    )
                    + "\n"
                )
    return {"shard": shard_idx, "total": len(expected_ids), "done": count_lines(shard_out)}


def run_sanity_shard(
    shard_idx: int,
    shard_in: Path,
    shard_done: Path,
    work_dir: Path,
    repo_dir: Path,
    lean_script: Path,
    elan_bin_dir: Path,
    timeout_sec: int = 120,
) -> dict:
    expected_rows = [json.loads(l) for l in shard_in.open() if l.strip()]
    expected_ids = [r["sample_id"] for r in expected_rows]
    row_by_id = {r["sample_id"]: r for r in expected_rows}
    log_path = work_dir / f"sanity_shard_{shard_idx}.log"
    tmp_in = work_dir / f"sanity_tmp_in_{shard_idx}.jsonl"
    tmp_out = work_dir / f"sanity_tmp_out_{shard_idx}.jsonl"
    env = dict(os.environ)
    env["PATH"] = f"{elan_bin_dir}:{env.get('PATH', '')}"

    def flush_tmp_to_done() -> set[str]:
        already = set(load_ids(shard_done, "sample_id"))
        if tmp_out.exists():
            with tmp_out.open() as tf, shard_done.open("a") as df:
                for line in tf:
                    line = line.strip()
                    if not line:
                        continue
                    try:
                        obj = json.loads(line)
                        sid = obj.get("sample_id")
                        if sid and sid not in already:
                            df.write(json.dumps(obj, ensure_ascii=False) + "\n")
                            already.add(sid)
                    except Exception:
                        pass
            tmp_out.unlink(missing_ok=True)
        return already

    while True:
        done_ids = flush_tmp_to_done()
        remaining = [r for r in expected_rows if r["sample_id"] not in done_ids]
        if not remaining:
            break

        with tmp_in.open("w") as f:
            for r in remaining:
                f.write(json.dumps(r, ensure_ascii=False) + "\n")
        tmp_out.unlink(missing_ok=True)

        cmd = ["lake", "env", "lean", "--run", str(lean_script), str(tmp_in), str(tmp_out), "0", "1"]
        log_f = log_path.open("a")
        proc = subprocess.Popen(
            cmd,
            cwd=str(repo_dir),
            env=env,
            stdout=log_f,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )
        last_count = 0
        last_progress_at = time.monotonic()
        first_item = True
        timed_out = False

        while proc.poll() is None:
            time.sleep(1.5)
            cur_count = count_lines(tmp_out)
            if cur_count > last_count:
                last_count = cur_count
                last_progress_at = time.monotonic()
                first_item = False
                continue
            limit = timeout_sec + (60 if first_item else 0)
            if time.monotonic() - last_progress_at > limit:
                timed_out = True
                kill_proc_group(proc)
                break

        rc = proc.returncode
        log_f.close()
        done_now = flush_tmp_to_done()
        rem_now = [r["sample_id"] for r in expected_rows if r["sample_id"] not in done_now]
        if rc == 0 and rem_now:
            raise RuntimeError(f"sanity shard {shard_idx} returned success with missing rows")
        after = len(done_now) - len(done_ids)
        if rem_now and ((timed_out and after == last_count) or (not timed_out and rc is not None and rc != 0)):
            stuck_sid = rem_now[0]
            r0 = row_by_id[stuck_sid]
            status_str = f"TIMEOUT_{timeout_sec}S" if timed_out else f"CRASH_RC_{rc}"
            with shard_done.open("a") as df:
                df.write(
                    json.dumps(
                        {
                            "sample_id": stuck_sid,
                            "problem_id": r0["problem_id"],
                            "index": r0["index"],
                            "name": r0["name"],
                            "compile_status": status_str,
                            "compile_error": f"Terminated by supervisor ({status_str})",
                            "has_false_cert": False,
                            "has_vacuous_cert": False,
                            "has_true_cert": False,
                            "elapsed_ms": timeout_sec * 1000 if timed_out else 0,
                        },
                        ensure_ascii=False,
                    )
                    + "\n"
                )

    tmp_in.unlink(missing_ok=True)
    tmp_out.unlink(missing_ok=True)
    return {"shard": shard_idx, "total": len(expected_ids), "done": count_lines(shard_done)}


def main() -> None:
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest="mode", required=True)

    p1 = sub.add_parser("pairs")
    p1.add_argument("--input", type=Path, required=True)
    p1.add_argument("--out", type=Path, required=True)
    p1.add_argument("--shards", type=int, default=16)
    p1.add_argument("--repo", type=Path, required=True)
    p1.add_argument("--timeout", type=int, default=2100)

    p2 = sub.add_parser("sanity")
    p2.add_argument("--input", type=Path, required=True)
    p2.add_argument("--out", type=Path, required=True)
    p2.add_argument("--shards", type=int, default=18)
    p2.add_argument("--repo", type=Path, required=True)
    p2.add_argument("--timeout", type=int, default=120)

    args = ap.parse_args()
    rows = [json.loads(l) for l in args.input.open() if l.strip()]
    args.repo = args.repo.resolve()
    args.out = args.out.resolve()
    if args.shards < 1 or args.timeout <= 0:
        ap.error("require positive shards and timeout")
    if len({r["sample_id"] for r in rows}) != len(rows):
        ap.error("duplicate input sample_id")
    work_dir = args.out.with_name(args.out.stem + "_shards")
    if args.out.exists() or work_dir.exists():
        ap.error("use a fresh output directory for this run")
    work_dir.mkdir(parents=True, exist_ok=True)

    # Split round-robin into N shard input files
    buckets: list[list[dict]] = [[] for _ in range(args.shards)]
    for i, r in enumerate(rows):
        buckets[i % args.shards].append(r)

    shard_ins: list[Path] = []
    shard_outs: list[Path] = []
    for k in range(args.shards):
        si = work_dir / f"in_{k}.jsonl"
        so = work_dir / f"out_{k}.jsonl"
        with si.open("w") as f:
            for r in buckets[k]:
                f.write(json.dumps(r, ensure_ascii=False) + "\n")
        shard_ins.append(si)
        shard_outs.append(so)

    t0 = time.monotonic()
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.shards) as ex:
        if args.mode == "pairs":
            bin_path = args.repo / ".lake" / "build" / "bin" / "stat-diff"
            futs = [
                ex.submit(run_semanteq_verif_shard, k, shard_ins[k], shard_outs[k], work_dir, bin_path, args.repo, args.timeout)
                for k in range(args.shards)
            ]
        else:
            lean_script = Path(__file__).with_name("sanity.lean")
            elan_bin = Path.home() / ".elan" / "bin"
            futs = [
                ex.submit(run_sanity_shard, k, shard_ins[k], shard_outs[k], work_dir, args.repo, lean_script, elan_bin, args.timeout)
                for k in range(args.shards)
            ]
        for fut in concurrent.futures.as_completed(futs):
            print("Shard finished:", fut.result(), flush=True)

    # Merge preserving input order
    merged: dict[str, dict] = {}
    for so in shard_outs:
        for line in so.open():
            line = line.strip()
            if not line:
                continue
            r = json.loads(line)
            merged[r["sample_id"]] = r

    if set(merged) != {r["sample_id"] for r in rows} or sum(count_lines(p) for p in shard_outs) != len(rows):
        raise RuntimeError("incomplete, unexpected or duplicate output IDs")
    with args.out.open("w") as f:
        for r in rows:
            sid = r["sample_id"]
            if sid in merged:
                f.write(json.dumps(merged[sid], ensure_ascii=False) + "\n")
    dt = time.monotonic() - t0
    print(f"MERGED {len(merged)}/{len(rows)} rows -> {args.out} in {dt:.1f}s", flush=True)


if __name__ == "__main__":
    main()
