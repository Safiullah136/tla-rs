#!/usr/bin/env bash
# [D5] End-to-end throughput of timely's examples, original vs fork (make_fork.sh), release builds,
# 1 / 2 / 4 workers, pinned to cores CORES (default 100-107), original and fork runs alternating,
# REPS repetitions (default 5), median wall time. Usage: perf.sh ORIG_TIMELY FORK_TIMELY
set -uo pipefail
ORIG="${1:?}"; FORK="${2:?}"; CORES="${CORES:-100-107}"; REPS="${REPS:-5}"
O="$ORIG/target/release/examples"; F="$FORK/target/release/examples"
RUNS="
barrier|1000000
exchange|1000000 200
pingpong|1000 300000
pagerank|50000 500000
bfs|1000000 10000000
hashjoin|100000 1000000 10000
unionfind|1000000 10000000 100000
"
t() { local s; s=$(date +%s.%N); taskset -c "$CORES" timeout 300 "$@" > /dev/null 2>&1; echo "$(date +%s.%N) - $s" | bc; }
med() { sort -n | awk '{a[NR]=$1} END {print a[int((NR+1)/2)]}'; }
printf "%-10s %2s %10s %10s %8s\n" example w original fork ratio
while IFS='|' read -r ex args; do
  [ -z "$ex" ] && continue
  for w in 1 2 4; do
    o=(); f=()
    for i in $(seq "$REPS"); do o+=("$(t "$O/$ex" $args -w$w)"); f+=("$(t "$F/$ex" $args -w$w)"); done
    mo=$(printf "%s\n" "${o[@]}" | med); mf=$(printf "%s\n" "${f[@]}" | med)
    printf "%-10s %2s %9.3fs %9.3fs %8.3f\n" "$ex" "$w" "$mo" "$mf" "$(echo "$mf / $mo" | bc -l)"
  done
done <<< "$RUNS"
