#!/usr/bin/env bash
# [O6 fork] End-to-end benchmark, original vs fork (port-audit.md §13.3): openraft's benchmarks/minimal workload
# over the port's type configuration, each row REPS times alternating the two builds; the median op/ms.
# Usage: e2e.sh [reps=5] (after make_fork.py out && make_bench.py out and the two release builds)
set -euo pipefail
G="$(cd "$(dirname "$0")" && pwd)"; OUT="$G/out"; REPS="${1:-5}"
ORIG="$OUT/orig_ws/target/release/bench"; FORK="$OUT/ws/target/release/bench"
med() { sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}'; }
printf "%-30s %10s %10s %8s\n" "workload" "orig op/ms" "fork op/ms" "fork/orig"
row() {
  local c=$1 n=$2 b=$3; local o=() f=()
  for r in $(seq "$REPS"); do
    o+=("$(env CLIENTS=$c OPS=$n BATCH=$b "$ORIG" | grep -o 'op/ms: [0-9]*' | cut -d' ' -f2)")
    f+=("$(env CLIENTS=$c OPS=$n BATCH=$b "$FORK" | grep -o 'op/ms: [0-9]*' | cut -d' ' -f2)")
  done
  local om fm; om=$(printf "%s\n" "${o[@]}" | med); fm=$(printf "%s\n" "${f[@]}" | med)
  printf "%-30s %10s %10s %8s   (orig: %s; fork: %s)\n" "clients=$c batch=$b n=$n" "$om" "$fm" "$(awk "BEGIN{printf \"%.2f\", $fm/$om}")" "${o[*]}" "${f[*]}"
}
row 1 20000 1
row 64 300000 1
row 256 1000000 1
row 1024 2000000 1
row 1024 2000000 4
