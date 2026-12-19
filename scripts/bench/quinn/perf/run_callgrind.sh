#!/usr/bin/env bash
# [Q6] G4: instruction counts (callgrind) of the original and the fork on three `bulk` workloads (perf.md §2): the
# whole process, and the stream core's functions inclusive (callgrind_annotate). Less noise than wall time; ACK and
# timer timing still vary a little between runs. Usage: run_callgrind.sh OUT [ROUNDS=3]
set -uo pipefail
G="$(cd "$(dirname "$0")" && pwd)"; B="$G/../out/bin"; OUT="$1"; ROUNDS="${2:-3}"
export LD_LIBRARY_PATH=/tmp/verus-test/rustup/toolchains/1.99.1-x86_64-unknown-linux-gnu/lib
mkdir -p "$OUT"
W=( "c1|--download-size 256M" "c2|--download-size 256M --unordered" "c3|--streams 20000 --max_streams 100 --download-size 1k --upload-size 1k" )
for r in $(seq 1 "$ROUNDS"); do
  for v in orig fork; do
    for c in "${W[@]}"; do n=${c%%|*}; a=${c#*|}
      taskset -c 64-67 valgrind --tool=callgrind --callgrind-out-file="$OUT/$n-$v-$r.cg" "$B/$v/bulk" $a > "$OUT/$n-$v-$r.log" 2>&1
    done
  done
  echo "round $r done $(date +%T)"
done
echo DONE
