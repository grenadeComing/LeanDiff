#!/usr/bin/env python3
"""
Process-crash-resilient supervisor for `stat-diff eval-jsonl` across N shards.

If a shard process terminates abnormally (e.g. C++ SIGABRT/SIGSEGV inside Lean runtime)
before finishing its assigned rows, this supervisor:
  1. Sanitizes any partially flushed trailing JSON line in `shard_<k>.jsonl`.
  2. Identifies the next unfinished row in shard `<k>` (the crashing sample).
  3. Appends a valid `PROCESS_CRASHED` record for that sample so `--resume` advances past it.
  4. Restarts the shard with `--resume` until all assigned rows complete cleanly.

Finally writes the canonical input-ordered merged JSONL + `_meta.json`.
"""

import argparse
import hashlib
import json
import os
import shutil
import signal
import subprocess
import sys
import threading
import time
from collections import Counter
from pathlib import Path


def parse_input_rows(input_path: Path) -> list[dict]:
    rows: list[dict] = []
    with open(input_path, "r", encoding="utf-8") as f:
        for line in f:
            t = line.strip()
            if not t:
                continue
            rows.append(json.loads(t))
    return rows


def load_and_sanitize_shard_jsonl(shard_jsonl: Path) -> dict[str, dict]:
    """Read valid JSON records from `shard_jsonl`, rewriting if a partial/corrupt trailing line exists."""
    if not shard_jsonl.exists():
        return {}
    records: list[dict] = []
    dirty = False
    with open(shard_jsonl, "r", encoding="utf-8", errors="replace") as f:
        for line in f:
            t = line.strip()
            if not t:
                continue
            try:
                rec = json.loads(t)
                if isinstance(rec, dict) and "sample_id" in rec:
                    records.append(rec)
                else:
                    dirty = True
            except json.JSONDecodeError:
                dirty = True
    done_map: dict[str, dict] = {}
    deduped: list[dict] = []
    for rec in records:
        sid = rec["sample_id"]
        if sid not in done_map:
            done_map[sid] = rec
            deduped.append(rec)
        else:
            dirty = True
    if dirty:
        with open(shard_jsonl, "w", encoding="utf-8") as f:
            for rec in deduped:
                f.write(json.dumps(rec, ensure_ascii=False) + "\n")
    return done_map


def make_crashed_record(row: dict, shard_idx: int, returncode: int) -> dict:
    return {
        "sample_id": row["sample_id"],
        "problem_id": row.get("problem_id", ""),
        "status": "PROCESS_CRASHED",
        "compile_error": f"shard_{shard_idx} exited unexpectedly with returncode={returncode}",
        "dataset_correct": row.get("dataset_correct"),
        "verdict": None,
        "method": "none",
        "has_cert": False,
        "cert_kind": None,
        "contract_rel": "NONE",
        "has_contract_cert": False,
        "alignment": None,
        "all_alignments_refuted": False,
        "witnesses": [],
        "junk_hazards_ref": [],
        "junk_hazards_pred": [],
        "elapsed_ms": 0,
        "residual_status": None,
        "residual_target": None,
        "residual_exactness": None,
        "residual_stmt": None,
        "raw_ast_nodes": None,
        "residual_ast_nodes": None,
        "has_residual_suff_cert": False,
        "has_residual_exact_cert": False,
        "residual_ops": [],
        "residual_refuted": False,
        "residual_refute_status": None,
        "has_residual_refute_cert": False,
        "residual_refute_witness": None,
        "residual_beq_lhs": None,
        "residual_beq_rhs": None,
        "downstream_direct_solved": None,
        "downstream_direct_tactic": None,
        "downstream_residual_solved": None,
        "downstream_residual_tactic": None,
        "compact_lossy_stmt": None,
        "compact_lossy_ast_nodes": None,
        "compact_lossy_ops": [],
        "has_compact_lossy_cert": False,
        "s1_proved": False,
        "s2_proved": False,
        "any_side_proved": False,
        "ref_decl_name": None,
        "pred_decl_name": None,
        "level_specialized_equiv": False,
        "has_level_specialized_equiv_cert": False,
        "level_specialized_equiv_cert_kind": None,
    }


def supervise_shard(
    shard_idx: int,
    num_shards: int,
    assigned_rows: list[dict],
    args: argparse.Namespace,
    shard_dir: Path,
    crash_events: list[dict],
    crash_lock: threading.Lock,
) -> dict[str, dict]:
    shard_jsonl = shard_dir / f"shard_{shard_idx}.jsonl"
    shard_log = shard_dir / f"shard_{shard_idx}.log"
    done_map = load_and_sanitize_shard_jsonl(shard_jsonl)
    crashes = 0
    max_crashes = args.max_crashes_per_shard

    while len(done_map) < len(assigned_rows):
        cmd = [
            "stdbuf",
            "-oL",
            args.bin,
            "eval-jsonl",
            str(args.input),
            "--out",
            str(shard_jsonl),
            "--shard",
            f"{shard_idx}/{num_shards}",
            "--resume",
        ]
        if args.full_mathlib:
            cmd.append("--full-mathlib")
        if args.eval_downstream:
            cmd.append("--eval-downstream")

        with open(shard_log, "a", encoding="utf-8") as log_f:
            log_f.write(
                f"\n[supervisor] shard {shard_idx}/{num_shards} launching (done={len(done_map)}/{len(assigned_rows)}): {' '.join(cmd)}\n"
            )
            log_f.flush()
            t_launch = time.time()
            proc = subprocess.run(
                cmd,
                stdout=log_f,
                stderr=subprocess.STDOUT,
                stdin=subprocess.DEVNULL,
                start_new_session=False,
            )
            run_elapsed = time.time() - t_launch

        done_before = len(done_map)
        done_map = load_and_sanitize_shard_jsonl(shard_jsonl)
        if len(done_map) >= len(assigned_rows):
            break

        next_row = next((r for r in assigned_rows if r["sample_id"] not in done_map), None)
        if next_row is None:
            break

        # Guard against environment/startup failures misclassified as per-row crashes.
        if len(done_map) == done_before and run_elapsed < 3.0:
            tail = ""
            if shard_log.exists():
                tail = shard_log.read_text(encoding="utf-8", errors="replace")[-1000:]
            if "could not execute external process" in tail or "No such file or directory" in tail or "error while loading shared libraries" in tail:
                raise RuntimeError(
                    f"Shard {shard_idx} failed immediately at startup (rc={proc.returncode}, elapsed={run_elapsed:.2f}s). Log tail:\n{tail}"
                )

        crashes += 1
        crash_rec = make_crashed_record(next_row, shard_idx, proc.returncode)
        with open(shard_jsonl, "a", encoding="utf-8") as sf:
            sf.write(json.dumps(crash_rec, ensure_ascii=False) + "\n")
        done_map[next_row["sample_id"]] = crash_rec

        event = {
            "shard": shard_idx,
            "sample_id": next_row["sample_id"],
            "problem_id": next_row.get("problem_id"),
            "returncode": proc.returncode,
            "timestamp": time.strftime("%Y-%m-%dT%H:%M:%S%z"),
        }
        with crash_lock:
            crash_events.append(event)
        with open(shard_log, "a", encoding="utf-8") as log_f:
            log_f.write(
                f"[supervisor] CRASH DETECTED on shard {shard_idx}: rc={proc.returncode}, marked {next_row['sample_id']} ({next_row.get('problem_id')}) as PROCESS_CRASHED\n"
            )
        print(
            f"[supervisor][CRASH] shard={shard_idx} sample={next_row['sample_id']} rc={proc.returncode} (crash #{crashes})",
            flush=True,
        )
        if crashes > max_crashes:
            raise RuntimeError(f"Shard {shard_idx} exceeded max crashes ({max_crashes}); aborting shard.")
        time.sleep(2.0)

    print(
        f"[supervisor] shard {shard_idx}/{num_shards} COMPLETE ({len(done_map)}/{len(assigned_rows)}, crashes={crashes})",
        flush=True,
    )
    return done_map


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def _ensure_elan_in_path() -> None:
    elan_bin = str(Path.home() / ".elan" / "bin")
    cur_path = os.environ.get("PATH", "")
    if elan_bin not in cur_path.split(os.pathsep) and Path(elan_bin).is_dir():
        os.environ["PATH"] = f"{elan_bin}{os.pathsep}{cur_path}"


def _preflight_check(bin_path: str) -> None:
    _ensure_elan_in_path()
    lean_bin = shutil.which("lean")
    if lean_bin is None:
        raise RuntimeError("`lean` executable not found in PATH even after checking ~/.elan/bin.")
    probe = subprocess.run([bin_path], capture_output=True, text=True, timeout=15)
    combined = (probe.stdout or "") + "\n" + (probe.stderr or "")
    if "lean-stat-diff" not in combined:
        raise RuntimeError(f"Binary preflight failed for `{bin_path}` (rc={probe.returncode}): {combined[-400:]}")
    print(f"[supervisor] Preflight OK: lean={lean_bin}, bin={bin_path}", flush=True)


def main() -> None:
    if hasattr(signal, "SIGHUP"):
        signal.signal(signal.SIGHUP, signal.SIG_IGN)

    ap = argparse.ArgumentParser()
    ap.add_argument("--input", required=True, help="Input JSONL dataset")
    ap.add_argument("--run-dir", required=True, help="Directory for per-shard logs/jsonls")
    ap.add_argument("--merged-out", required=True, help="Final canonical-ordered merged JSONL output")
    ap.add_argument("--shards", type=int, default=6)
    ap.add_argument("--bin", default=".lake/build/bin/stat-diff")
    ap.add_argument("--eval-commit", default="28c8bb4")
    ap.add_argument("--repo-commit", default="unknown")
    ap.add_argument("--full-mathlib", action="store_true")
    ap.add_argument("--eval-downstream", action="store_true")
    ap.add_argument("--max-crashes-per-shard", type=int, default=25)
    args = ap.parse_args()

    _preflight_check(args.bin)

    t_start = time.time()
    in_path = Path(args.input)
    shard_dir = Path(args.run_dir)
    merged_path = Path(args.merged_out)
    shard_dir.mkdir(parents=True, exist_ok=True)
    merged_path.parent.mkdir(parents=True, exist_ok=True)

    rows = parse_input_rows(in_path)
    num_shards = max(1, args.shards)
    shard_buckets: list[list[dict]] = [[] for _ in range(num_shards)]
    for idx, row in enumerate(rows):
        shard_buckets[idx % num_shards].append(row)

    print(
        f"[supervisor] Starting {num_shards} shards for {len(rows)} rows from {in_path} (eval_commit={args.eval_commit}, repo_commit={args.repo_commit})",
        flush=True,
    )

    crash_events: list[dict] = []
    crash_lock = threading.Lock()
    shard_results: dict[int, dict[str, dict]] = {}
    errors: list[Exception] = []

    def worker(k: int) -> None:
        try:
            shard_results[k] = supervise_shard(
                k, num_shards, shard_buckets[k], args, shard_dir, crash_events, crash_lock
            )
        except Exception as e:
            errors.append(e)

    threads = [threading.Thread(target=worker, args=(k,), daemon=False) for k in range(num_shards)]
    for t in threads:
        t.start()
    for t in threads:
        t.join()

    if errors:
        print(f"[supervisor] FATAL shard errors: {errors}", file=sys.stderr, flush=True)
        sys.exit(1)

    all_done: dict[str, dict] = {}
    for k in range(num_shards):
        all_done.update(shard_results.get(k, {}))

    ordered_records: list[dict] = []
    for row in rows:
        sid = row["sample_id"]
        rec = all_done[sid]
        rec_out = dict(rec)
        rec_out["eval_commit"] = args.eval_commit
        ordered_records.append(rec_out)

    with open(merged_path, "w", encoding="utf-8") as mf:
        for rec in ordered_records:
            mf.write(json.dumps(rec, ensure_ascii=False) + "\n")

    wall_sec = round(time.time() - t_start, 2)
    status_counts = dict(Counter(r.get("status") for r in ordered_records))
    meta = {
        "eval_commit": args.eval_commit,
        "repo_commit": args.repo_commit,
        "lean_version": "v4.36.0",
        "full_mathlib": bool(args.full_mathlib),
        "eval_downstream": bool(args.eval_downstream),
        "shards": num_shards,
        "input_path": str(in_path),
        "input_sha256": sha256_file(in_path),
        "bin_path": str(args.bin),
        "bin_sha256": sha256_file(Path(args.bin)) if Path(args.bin).exists() else None,
        "merged_output": str(merged_path),
        "total_rows": len(ordered_records),
        "status_counts": status_counts,
        "crash_event_count": len(crash_events),
        "crash_events": crash_events,
        "wall_clock_sec": wall_sec,
    }
    meta_path = merged_path.with_name(merged_path.stem + "_meta.json")
    with open(meta_path, "w", encoding="utf-8") as f:
        json.dump(meta, f, indent=2, ensure_ascii=False)

    print(
        f"[supervisor] Merged {len(ordered_records)} records -> {merged_path} (statuses={status_counts}, crashes={len(crash_events)}, wall={wall_sec}s)",
        flush=True,
    )


if __name__ == "__main__":
    main()
