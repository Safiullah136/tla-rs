#!/usr/bin/env bash
# Differential test (port-audit §6): identical scenarios on the original timely
# progress module and on the port, traces must be byte-identical.
# Usage: diff.sh [seeds=8] [steps=200]
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
VERUS="${VERUS:-$HOME/.local/verus-shim/verus}"; CARGO="${CARGO:-cargo}"
OUT="$HERE/out/diff"; mkdir -p "$OUT"
SEEDS="${1:-8}"; STEPS="${2:-200}"
( cd "$HERE/origbench" && "$CARGO" build --release --quiet )
( cd "$HERE/out" && "$VERUS" "$HERE/vbench.rs" --compile --no-verify -C opt-level=3 >/dev/null )
fail=0; total=0
for cfg in ${DIFF_CFGS:-0 1 2 3 4 5 6}; do for seed in $(seq 1 "$SEEDS"); do
  total=$((total+1))
  env BENCH_MODE=diff DIFF_CFG=$cfg DIFF_SEED=$seed DIFF_STEPS=$STEPS "$HERE/origbench/target/release/origbench" > "$OUT/orig_c${cfg}_s${seed}.txt"
  env BENCH_MODE=diff DIFF_CFG=$cfg DIFF_SEED=$seed DIFF_STEPS=$STEPS "$HERE/out/vbench"                     > "$OUT/port_c${cfg}_s${seed}.txt"
  if cmp -s "$OUT/orig_c${cfg}_s${seed}.txt" "$OUT/port_c${cfg}_s${seed}.txt"; then
    echo "PASS cfg=$cfg seed=$seed ($(wc -l < "$OUT/orig_c${cfg}_s${seed}.txt") lines)"
  else
    fail=$((fail+1)); echo "FAIL cfg=$cfg seed=$seed"; diff "$OUT/orig_c${cfg}_s${seed}.txt" "$OUT/port_c${cfg}_s${seed}.txt" | head -8
  fi
done; done
echo "$((total-fail))/$total identical"
[ "$fail" -eq 0 ]
