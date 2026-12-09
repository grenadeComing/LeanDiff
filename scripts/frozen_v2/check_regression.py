"""Check the input bytes, IDs and every semantic field against the accepted v2 run."""
import argparse
import hashlib
import json
from pathlib import Path

EXPECTED = Path(__file__).resolve().parents[2] / "docs/releases/frozen-v2/regression.json"


def digest(row):
    semantic = {k:v for k,v in row.items() if k not in ("eval_commit", "elapsed_ms")}
    encoded = json.dumps(semantic, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
    return hashlib.sha256(encoded).hexdigest()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("group", choices=("A", "B", "valid6"))
    p.add_argument("input", type=Path)
    p.add_argument("results", type=Path)
    args = p.parse_args()
    expected = json.loads(EXPECTED.read_text())[args.group]
    if hashlib.sha256(args.input.read_bytes()).hexdigest() != expected["input_sha256"]:
        p.exit(1, "Input SHA-256 differs from the accepted run.\n")
    actual = {}
    for line in args.results.read_text().splitlines():
        row = json.loads(line)
        sid = row["sample_id"]
        if sid in actual:
            p.exit(1, f"Duplicate output ID: {sid}\n")
        actual[sid] = digest(row)
    ids = sorted(actual.keys() | expected["rows"].keys())
    mismatches = [sid for sid in ids if actual.get(sid) != expected["rows"].get(sid)]
    if mismatches:
        p.exit(1, "Missing, unexpected or changed IDs: " + ", ".join(mismatches) + "\n")
    print(f"{args.group}: {len(actual)} IDs, zero semantic differences")


if __name__ == "__main__":
    main()
