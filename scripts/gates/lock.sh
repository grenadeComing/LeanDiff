#!/usr/bin/env bash
# Run the five dependent-instance inputs in both configurations, with both original suites.
set -euo pipefail
: "${1:?results root}" "${2:?output subdir}"
root=$1
dir="$root/$2"
mkdir -p "$dir"
export LEANDIFF_TARGET=A
export LEAN_NUM_THREADS=1 LEANDIFF_PASS2_RESIDUAL=1 LEANDIFF_PASS2_COMPONENT=1
export LEANDIFF_RESIDUAL_RECURSIVE=1 LEANDIFF_GROUND_RFL_FIX=1 LEANDIFF_DEF_RECONSTRUCT=1
export LEANDIFF_DOMAIN_RESEARCH=1 LEANDIFF_RESIDUAL_RAW_FALLBACK=0
export LEANDIFF_GATE_CACHE="${LEANDIFF_GATE_CACHE:-$root/cloud/cacheTyped}"
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
cat "$root/fixtures/herstein.jsonl" "$root/fixtures/real15.jsonl" > "$dir/real20.jsonl"
for name in default oneway; do
  mkdir -p "$dir/$name"
  unset LEANDIFF_REUSE LEANDIFF_ONEWAY
  if [[ "$name" = oneway ]]; then export LEANDIFF_REUSE=1 LEANDIFF_ONEWAY=1; fi
  .lake/build/bin/stat-diff exp-b "$dir/real20.jsonl" --arm residual --full-mathlib --out "$dir/$name/real20.jsonl" >"$dir/$name/real20.log" 2>&1 &
  if [[ "$name" = default ]]; then p1=$!; else p2=$!; fi
done
for name in default oneway; do
  if [[ "$name" = default ]]; then unset LEANDIFF_REUSE LEANDIFF_ONEWAY; else export LEANDIFF_REUSE=1 LEANDIFF_ONEWAY=1; fi
  lean scripts/gates/Regression.lean >"$dir/$name/synthetic.log" 2>&1
  .lake/build/bin/stat-diff exp-b "$root/fixtures/logical1.jsonl" --arm logical --full-mathlib --out "$dir/$name/logical1.jsonl" >"$dir/$name/logical1.log" 2>&1
done
wait "$p1"
wait "$p2"
python3 -B scripts/gates/lock.py "$root" "$dir" | tee "$dir/summary.json"
