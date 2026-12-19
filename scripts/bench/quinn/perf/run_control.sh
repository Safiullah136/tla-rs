#!/usr/bin/env bash
# [Q6] Control for G2's single-stream gap (perf.md §3): b1, b2, b5 on three builds, the original, the original with the
# fork's vstd dependency and spec module but not its core (`origq`), and the fork; ROUNDS rounds, the order rotating.
# Usage: run_control.sh OUT [ROUNDS=8] [CORES=64-67]
set -uo pipefail
G="$(cd "$(dirname "$0")" && pwd)"; B="$G/../out/bin"; OUT="$1"; ROUNDS="${2:-8}"; CORES="${3:-64-67}"
export LD_LIBRARY_PATH=/tmp/verus-test/rustup/toolchains/1.99.1-x86_64-unknown-linux-gnu/lib
mkdir -p "$OUT"
BULK=( "b1|--download-size 2G" "b2|--download-size 2G --unordered" "b5|--upload-size 2G --download-size 0" )
VS=(orig origq fork)
for r in $(seq 1 "$ROUNDS"); do
  for i in 0 1 2; do v=${VS[$(( (i + r) % 3 ))]}
    for c in "${BULK[@]}"; do n=${c%%|*}; a=${c#*|}
      taskset -c "$CORES" "$B/$v/bulk" $a > "$OUT/$n-$v-$r.log" 2>&1; done
  done
  echo "round $r done $(date +%T)"
done
echo DONE
