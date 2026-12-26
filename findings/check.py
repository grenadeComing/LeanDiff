"""Check the v3.0 findings inventory and optionally compare it with the published Table 2."""

import argparse
import csv
import json
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERTIFICATES = {"FALSIFIED": "proved_false", "VACUOUS": "vacuous_assumptions"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def records(filename):
    with (HERE / filename).open(encoding="utf-8") as stream:
        for number, line in enumerate(stream, 1):
            yield f"{filename} line {number}", json.loads(line)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", nargs="?", type=Path, help="table2.csv from the v3.0 results ZIP")
    args = parser.parse_args()
    manifest = json.loads((HERE / "sources.json").read_text(encoding="utf-8"))
    sources = manifest["sources"]
    counts = {key: Counter() for key in sources}
    previous = {
        row["sample_id"]: row["verdict"]
        for _, row in records("archive/v2.0/catalog.jsonl")
        if row["kind"] == "single_statement"
    }
    seen = set()
    for filename, joint in [("catalog.jsonl", True), ("additional.jsonl", False)]:
        for pos, row in records(filename):
            sid, key = row["sample_id"], row["source_id"]
            require(sid not in seen, f"{pos} duplicates {sid}")
            seen.add(sid)
            require(row["kind"] == "single_statement" and key == row["corpus"], pos)
            require(row["frozen_input_sha256"] == sources[key]["frozen_input_sha256"], pos)
            require(row["verified_in"] == manifest["engine_tag"] and row["kernel_verified"] is True, pos)
            require(row["leandiff_evidence"] and row["cert_kind"] == CERTIFICATES[row["verdict"]], pos)
            require(row["jointly_checked_with_atp"] is joint, f"{pos} in wrong comparison set")
            if row["repro_file"]:
                require((HERE.parent / row["repro_file"]).is_file(), f"{pos} missing Lean example")
            if sid in previous:
                require(previous[sid] == row["verdict"] and row["detected_in"] == "v2.0", pos)
            require(row["first_catalog_version"] == ("v2.0" if sid in previous else "v3.0"), pos)
            if joint:
                require(isinstance(row["atp_flagged"], bool), pos)
                counts[key]["false" if row["verdict"] == "FALSIFIED" else "vacuous"] += 1
                counts[key]["leandiff"] += 1
                counts[key]["both"] += int(row["atp_flagged"])
            else:
                require(row["verdict"] == "FALSIFIED", pos)
                require(row["atp_flagged"] is None and row["atp_status"], pos)
                counts[key]["additional"] += 1

    require(len(previous) == 294 and previous.keys() <= seen, "Missing a single-statement record from v2.0")
    expected = {}
    for key, source in sources.items():
        recorded = source["counts"]
        for field in ("false", "vacuous", "leandiff", "both", "additional"):
            require(counts[key][field] == recorded[field], f"{key} has inconsistent {field} count")
        expected[source["dataset"]] = {
            "jointly_checked": recorded["jointly_checked"],
            "atp_checkers": recorded["atp_checkers"],
            "leandiff": counts[key]["leandiff"],
            "both": counts[key]["both"],
            "leandiff_only": counts[key]["leandiff"] - counts[key]["both"],
            "atp_only": recorded["atp_checkers"] - counts[key]["both"],
        }
    if args.table:
        with args.table.open(encoding="utf-8", newline="") as stream:
            table = list(csv.DictReader(stream))
        require(len(table) == len(expected), "Unexpected Table 2 row count")
        for row in table:
            dataset = row["dataset"]
            require(dataset in expected, f"Unknown or duplicate dataset {dataset}")
            for field, value in expected.pop(dataset).items():
                require(int(row[field]) == value, f"Table 2 mismatch in {dataset}, {field}")
        print("All seven benchmark rows match Table 2.")

    n = sum(source["counts"]["jointly_checked"] for source in sources.values())
    totals = sum(counts.values(), Counter())
    require((n, totals["false"], totals["vacuous"], totals["additional"]) == (8974, 454, 31, 7),
            "Unexpected v3.0 totals")
    print(f"{totals['leandiff']} of {n:,} jointly checked statements flagged "
          f"({totals['false']} false, {totals['vacuous']} vacuous).")
    print(f"{totals['additional']} further refutations outside Table 2.")


if __name__ == "__main__":
    main()
