#!/usr/bin/env bash
# Differential test (audit §6): identical scenarios on the original and the port,
# traces must be byte-identical. Usage: diff.sh [seeds=8] [steps=3000]
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
VERUS="${VERUS:-$HOME/.local/verus-shim/verus}"; CARGO="${CARGO:-cargo}"
OUT="$HERE/out/diff"; mkdir -p "$OUT"
SEEDS="${1:-8}"; STEPS="${2:-3000}"
( cd "$HERE/origbench" && "$CARGO" build --release --quiet )
( cd "$HERE/out" && "$VERUS" "$HERE/vbench.rs" --compile --no-verify -C opt-level=3 >/dev/null )
fail=0; total=0
for n in 3 5; do for cfg in 0 1 2 3 4 5 6 7 8 9 10 11; do for seed in $(seq 1 "$SEEDS"); do
  total=$((total+1))
  env BENCH_MODE=diff DIFF_N=$n DIFF_CFG=$cfg DIFF_SEED=$seed DIFF_STEPS=$STEPS "$HERE/origbench/target/release/origbench" > "$OUT/orig_n${n}_c${cfg}_s${seed}.txt"
  env BENCH_MODE=diff DIFF_N=$n DIFF_CFG=$cfg DIFF_SEED=$seed DIFF_STEPS=$STEPS "$HERE/out/vbench"                     > "$OUT/port_n${n}_c${cfg}_s${seed}.txt"
  if cmp -s "$OUT/orig_n${n}_c${cfg}_s${seed}.txt" "$OUT/port_n${n}_c${cfg}_s${seed}.txt"; then
    echo "PASS n=$n cfg=$cfg seed=$seed ($(wc -l < "$OUT/orig_n${n}_c${cfg}_s${seed}.txt") lines)"
  else
    fail=$((fail+1)); echo "FAIL n=$n cfg=$cfg seed=$seed"; diff "$OUT/orig_n${n}_c${cfg}_s${seed}.txt" "$OUT/port_n${n}_c${cfg}_s${seed}.txt" | head -8
  fi
done; done; done
echo "$((total-fail))/$total identical"
[ "$fail" -eq 0 ]
