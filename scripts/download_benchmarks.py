#!/usr/bin/env python3
"""
Fetch upstream benchmark datasets and reference baseline scripts at pinned revisions.

Third-party benchmark datasets and external comparison scripts are NOT redistributed inside
this repository so upstream licenses and textbook-copyright notices remain clear:
  1. PAug/ProofNetVerif (HuggingFace dataset card: MIT; contains textbook statements)
  2. marcusm117/ProofNet-Verified (GitHub repo: Apache-2.0; expert audits & corrected statements)
  3. augustepoiroux/LeanInteract `examples/beq_plus.py` (GitHub repo: MIT)
  4. hlxr89/SemantEq (GitHub repo: Apache-2.0; verdict files are NOT bundled or fetched here;
     use `--print-semanteq-info` to display upstream URL, pinned commit, and SHA256).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OUT = ROOT / "downloaded_benchmarks"

PROOFNET_VERIF_REV = "main"
PROOFNET_VERIF_FILES = {
    "proofnetverif_valid.parquet": f"https://huggingface.co/datasets/PAug/ProofNetVerif/resolve/{PROOFNET_VERIF_REV}/data/valid-00000-of-00001.parquet",
    "proofnetverif_test.parquet": f"https://huggingface.co/datasets/PAug/ProofNetVerif/resolve/{PROOFNET_VERIF_REV}/data/test-00000-of-00001.parquet",
}

PROOFNET_VERIFIED_COMMIT = "57c4e00534b242138713909050dcaf2162e34c4b"
PROOFNET_VERIFIED_FILES = {
    "proofnet_verified_latest.jsonl": f"https://raw.githubusercontent.com/marcusm117/ProofNet-Verified/{PROOFNET_VERIFIED_COMMIT}/data/proofnet-verified-latest.jsonl",
    "proofnet_sharp.jsonl": f"https://raw.githubusercontent.com/marcusm117/ProofNet-Verified/{PROOFNET_VERIFIED_COMMIT}/data/proofnet%23/proofnet%23.jsonl",
    "error_taxonomy_proofnet_orig.jsonl": f"https://raw.githubusercontent.com/marcusm117/ProofNet-Verified/{PROOFNET_VERIFIED_COMMIT}/error_taxonomy/proofnet/results.jsonl",
    "error_taxonomy_proofnet_sharp.jsonl": f"https://raw.githubusercontent.com/marcusm117/ProofNet-Verified/{PROOFNET_VERIFIED_COMMIT}/error_taxonomy/proofnet%23/results.jsonl",
}

LEAN_INTERACT_BEQ_PLUS_URL = (
    "https://raw.githubusercontent.com/augustepoiroux/LeanInteract/main/examples/beq_plus.py"
)

SEMANTEQ_COMMIT = "31947564"
SEMANTEQ_VERDICTS_URL = (
    f"https://raw.githubusercontent.com/hlxr89/SemantEq/{SEMANTEQ_COMMIT}/test/results/pnv_test_verdicts.jsonl"
)
SEMANTEQ_VERDICTS_SHA256 = "59361e37da90168e4ac6e8815aa0da8442849388355d781d23c0238abf2e5432"


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while chunk := f.read(1 << 20):
            h.update(chunk)
    return h.hexdigest()


def download(url: str, dst: Path, force: bool = False) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    if dst.exists() and not force:
        print(f"[skip] {dst} already exists (sha256={sha256_file(dst)[:16]}...)")
        return
    print(f"[fetch] {url} -> {dst}")
    req = urllib.request.Request(url, headers={"User-Agent": "lean-stat-diff-downloader/1.0"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        dst.write_bytes(resp.read())
    print(f"[ok]    {dst} ({dst.stat().st_size} bytes, sha256={sha256_file(dst)[:16]}...)")


def convert_parquet_if_available(out_dir: Path) -> None:
    try:
        import pyarrow.parquet as pq  # type: ignore
    except ImportError:
        print("[note] Install `pyarrow` (`pip install pyarrow`) if you want automatic Parquet -> JSONL conversion.")
        return
    for split in ("valid", "test"):
        pq_path = out_dir / "proofnetverif" / f"proofnetverif_{split}.parquet"
        jsonl_path = out_dir / "proofnetverif" / f"proofnetverif_{split}.jsonl"
        if pq_path.exists():
            table = pq.read_table(pq_path)
            with open(jsonl_path, "w", encoding="utf-8") as f:
                for idx, row in enumerate(table.to_pylist()):
                    rec = {
                        "sample_id": f"{split}_{idx:04d}",
                        "problem_id": row["id"],
                        "header": row["lean4_src_header"],
                        "ref_stmt": row["lean4_formalization"],
                        "pred_stmt": row["lean4_prediction"],
                        "dataset_correct": bool(row["correct"]),
                    }
                    f.write(json.dumps(rec, ensure_ascii=False) + "\n")
            print(f"[conv] wrote {jsonl_path} ({table.num_rows} rows)")


def main() -> None:
    ap = argparse.ArgumentParser(description="Download upstream benchmarks (not redistributed in repo).")
    ap.add_argument("--out-dir", type=Path, default=DEFAULT_OUT)
    ap.add_argument("--proofnetverif", action="store_true", help="Download PAug/ProofNetVerif parquet splits")
    ap.add_argument("--proofnet-verified", action="store_true", help="Download ProofNet-Verified & expert audits")
    ap.add_argument("--beq-plus-script", action="store_true", help="Download LeanInteract official beq_plus.py")
    ap.add_argument("--all", action="store_true", help="Download all three upstream artifacts above")
    ap.add_argument("--print-semanteq-info", action="store_true", help="Print SemantEq upstream URL and SHA256")
    ap.add_argument("--force", action="store_true", help="Re-download existing files")
    args = ap.parse_args()

    if not any([args.proofnetverif, args.proofnet_verified, args.beq_plus_script, args.all, args.print_semanteq_info]):
        ap.print_help()
        return

    if args.proofnetverif or args.all:
        for fname, url in PROOFNET_VERIF_FILES.items():
            download(url, args.out_dir / "proofnetverif" / fname, force=args.force)
        convert_parquet_if_available(args.out_dir)

    if args.proofnet_verified or args.all:
        for fname, url in PROOFNET_VERIFIED_FILES.items():
            download(url, args.out_dir / "proofnet_verified" / fname, force=args.force)

    if args.beq_plus_script or args.all:
        download(LEAN_INTERACT_BEQ_PLUS_URL, args.out_dir / "lean_interact" / "beq_plus.py", force=args.force)

    if args.print_semanteq_info:
        print("SemantEq published test verdicts (NOT bundled or redistributed here):")
        print(f"  Repo   : https://github.com/hlxr89/SemantEq (Apache-2.0, v1.4.2, commit {SEMANTEQ_COMMIT})")
        print(f"  URL    : {SEMANTEQ_VERDICTS_URL}")
        print(f"  SHA256 : {SEMANTEQ_VERDICTS_SHA256}")


if __name__ == "__main__":
    main()
