#!/usr/bin/env bash
# [O6] Cost of the port against the pinned original (port-audit.md §12.3). Both builds are the differential
# harness's (opt-level 3, the port's ghost code erased by `verus --compile`), in two modes:
#  - sim:   the simulated cluster without trace output; `protocol_ns` is the time spent inside the protocol
#           code (Engine + lifted RaftCore methods), the host simulation around it being the same code;
#  - micro: openraft's own `leader_append_entries` benchmark at the `write_entries` boundary.
# Usage: bench.sh [reps=5]
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
VERUS="${VERUS:-$HOME/.local/verus-shim/verus}"
CARGO="${CARGO:-/tmp/verus-test/rustup/toolchains/nightly-2026-03-01-x86_64-unknown-linux-gnu/bin/cargo}"
OUT="$HERE/out/bench"; mkdir -p "$OUT"
REPS="${1:-5}"
python3 "$HERE/make_orig.py" "$OUT" >/dev/null
( cd "$OUT/ws" && PATH="$(dirname "$CARGO"):$PATH" "$CARGO" build --release --offline --quiet -p openraft --features bench --bin odiff )
python3 "$HERE/make_port.py" "$OUT" >/dev/null
( cd "$OUT" && "$VERUS" vdiff.rs --no-verify --compile -C opt-level=3 -o "$OUT/vdiff" > "$OUT/vbuild.log" 2>&1 )
ORIG="$OUT/ws/target/release/odiff"; PORT="$OUT/vdiff"
med() { sort -n | awk '{a[NR]=$1} END{print a[int((NR+1)/2)]}'; }
field() { grep -o "$1=[0-9]*" | cut -d= -f2; }
printf "%-28s %14s %14s %8s\n" "scenario" "orig" "port" "port/orig"
for n in 3 5; do for cfg in 0 2 7 10; do
  o=$(for r in $(seq "$REPS"); do env DIFF_BENCH=1 DIFF_N=$n DIFF_CFG=$cfg DIFF_SEED=1 DIFF_STEPS=20000 "$ORIG" | field protocol_ns; done | med)
  p=$(for r in $(seq "$REPS"); do env DIFF_BENCH=1 DIFF_N=$n DIFF_CFG=$cfg DIFF_SEED=1 DIFF_STEPS=20000 "$PORT" | field protocol_ns; done | med)
  printf "%-28s %12sns %12sns %8s\n" "sim n=$n cfg=$cfg (protocol)" "$o" "$p" "$(awk "BEGIN{printf \"%.2f\", $p/$o}")"
done; done
for b in 1 16 256; do
  it=$((200000 / b))
  o=$(for r in $(seq "$REPS"); do env DIFF_MICRO=$it DIFF_BATCH=$b "$ORIG" | field ns_per_op; done | med)
  p=$(for r in $(seq "$REPS"); do env DIFF_MICRO=$it DIFF_BATCH=$b "$PORT" | field ns_per_op; done | med)
  printf "%-28s %12sns %12sns %8s\n" "leader_append batch=$b" "$o" "$p" "$(awk "BEGIN{printf \"%.2f\", $p/$o}")"
done
