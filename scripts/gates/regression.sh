#!/usr/bin/env bash
# Run from the candidate repository. All fixture files and outputs are external to the checkout.
set -euo pipefail
: "${1:?root}" "${2:?output subdirectory}" "${3:?FB=0 or 1}"
root=$1
out=$root/$2
mkdir -p "$out"
export LEAN_NUM_THREADS=1
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export LEANDIFF_PASS2_RESIDUAL=1 LEANDIFF_RESIDUAL_RECURSIVE=1 LEANDIFF_GROUND_RFL_FIX=1
export LEANDIFF_DEF_RECONSTRUCT=1 LEANDIFF_DOMAIN_RESEARCH=1 LEANDIFF_RESIDUAL_RAW_FALLBACK=$3
lean scripts/gates/Regression.lean >"$out/synthetic.log" 2>&1 & testpid=$!
.lake/build/bin/stat-diff exp-b "$root/fixtures/logical1.jsonl" --arm logical --full-mathlib --out "$out/logical1.jsonl" > "$out/logical1.log" 2>&1 & logpid=$!
.lake/build/bin/stat-diff exp-b "$root/fixtures/real15.jsonl" --arm residual --full-mathlib --out "$out/real15.jsonl" > "$out/real15.log" 2>&1 & realpid=$!
rc=0
for pid in "$testpid" "$logpid" "$realpid"; do wait "$pid" || rc=1; done
if [[ "$rc" -ne 0 ]]; then tail -20 "$out"/*.log; exit 1; fi
python3 -B scripts/gates/validate.py "$root" "$2" "${@:4}" | tee "$out/summary.json"
