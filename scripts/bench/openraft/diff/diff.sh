#!/usr/bin/env bash
# [O6] Differential test of the openraft port (port-audit.md §12): the same simulated cluster runs on the
# pinned original and on the port; the traces must be byte-identical.
# Usage: diff.sh [seeds=8] [steps=3000]
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
VERUS="${VERUS:-$HOME/.local/verus-shim/verus}"
CARGO="${CARGO:-/tmp/verus-test/rustup/toolchains/nightly-2026-03-01-x86_64-unknown-linux-gnu/bin/cargo}"   # openraft pins nightly-2026-03-01 (rust-toolchain)
OUT="$HERE/out"; mkdir -p "$OUT/traces"
SEEDS="${1:-8}"; STEPS="${2:-3000}"
python3 "$HERE/make_orig.py" "$OUT" >/dev/null
( cd "$OUT/ws" && PATH="$(dirname "$CARGO"):$PATH" "$CARGO" build --release --offline --quiet -p openraft --features bench --bin odiff )
python3 "$HERE/make_port.py" "$OUT" >/dev/null
( cd "$OUT" && "$VERUS" vdiff.rs --no-verify --compile -C opt-level=3 -o "$OUT/vdiff" > "$OUT/vbuild.log" 2>&1 ) || { echo "port build failed ($OUT/vbuild.log)"; exit 1; }
fail=0; total=0
for n in 3 5; do for cfg in 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17; do for seed in $(seq 1 "$SEEDS"); do
  total=$((total+1))
  t="n${n}_c${cfg}_s${seed}"
  env DIFF_N=$n DIFF_CFG=$cfg DIFF_SEED=$seed DIFF_STEPS=$STEPS "$OUT/ws/target/release/odiff" > "$OUT/traces/orig_$t.txt" 2>&1 || echo "orig exit $? on $t"
  env DIFF_N=$n DIFF_CFG=$cfg DIFF_SEED=$seed DIFF_STEPS=$STEPS "$OUT/vdiff" > "$OUT/traces/port_$t.txt" 2>&1 || echo "port exit $? on $t"
  if cmp -s "$OUT/traces/orig_$t.txt" "$OUT/traces/port_$t.txt"; then
    echo "PASS $t ($(wc -l < "$OUT/traces/orig_$t.txt") lines, $(tail -2 "$OUT/traces/orig_$t.txt" | head -1))"
  else
    fail=$((fail+1)); echo "FAIL $t"; { diff "$OUT/traces/orig_$t.txt" "$OUT/traces/port_$t.txt" || true; } | head -8 || true   # [OCH-8] `head` closing the pipe ended the script at the first difference (pipefail)
  fi
done; done; done
echo "$((total-fail))/$total identical"
[ "$fail" -eq 0 ]
