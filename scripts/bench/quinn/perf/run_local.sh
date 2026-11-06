#!/usr/bin/env bash
# [Q6] Local performance comparison, original vs fork (docs/ghost-log/quinn/perf.md §2). Binaries in out/bin/{orig,fork}
# (release builds of the pin and of the fork, same toolchain). ROUNDS alternating rounds (orig first in odd rounds);
# raw output per run in OUT. Processes are pinned with taskset to CORES (4 cores: server on the first two, client on the
# last two for quinn-perf; the in-process benches get all four). Usage: run_local.sh OUT [ROUNDS=5] [CORES=64-67]
set -uo pipefail
G="$(cd "$(dirname "$0")" && pwd)"; B="$G/../out/bin"; OUT="$1"; ROUNDS="${2:-5}"; CORES="${3:-64-67}"
c0=${CORES%-*}; SRV="$c0-$((c0+1))"; CLI="$((c0+2))-$((c0+3))"
export LD_LIBRARY_PATH=/tmp/verus-test/rustup/toolchains/1.99.1-x86_64-unknown-linux-gnu/lib
mkdir -p "$OUT"; { lscpu | grep -E "Model name|^CPU\(s\)"; uname -r; date -Is; } > "$OUT/machine.txt"
BULK=( "b1|--download-size 2G" "b2|--download-size 2G --unordered" "b3|--streams 100 --max_streams 10 --download-size 20M"
       "b4|--streams 100000 --max_streams 100 --download-size 1k --upload-size 1k" "b5|--upload-size 2G --download-size 0" )
PERF=( "p1|--upload-size 0 --download-size 100M" "p2|--bi-requests 64 --upload-size 1k --download-size 1k"
       "p3|--upload-size 100M --download-size 0" )
one() {  # variant round
  local v=$1 r=$2
  for c in "${BULK[@]}"; do n=${c%%|*}; a=${c#*|}
    taskset -c "$CORES" "$B/$v/bulk" $a > "$OUT/$n-$v-$r.log" 2>&1; done
  for c in "${PERF[@]}"; do n=${c%%|*}; a=${c#*|}
    taskset -c "$SRV" "$B/$v/quinn-perf" server --no-protection --listen 127.0.0.1:4433 > "$OUT/$n-$v-$r.srv" 2>&1 & sp=$!
    sleep 1
    timeout 60 taskset -c "$CLI" "$B/$v/quinn-perf" client --no-protection $a --duration 15 --interval 15 127.0.0.1:4433 \
      > "$OUT/$n-$v-$r.log" 2>&1
    kill "$sp"; wait "$sp" 2>/dev/null; done
  taskset -c "$CORES" "$B/$v/quinn-bench" --bench > "$OUT/g1-$v-$r.log" 2>&1
}
for r in $(seq 1 "$ROUNDS"); do
  if [ $((r % 2)) -eq 1 ]; then one orig $r; one fork $r; else one fork $r; one orig $r; fi
  echo "round $r done $(date +%T)"
done
echo DONE
