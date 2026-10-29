#!/usr/bin/env bash
# T-E3 (historical-bugs.md, PR #360 re-injected): the original timely with a scope's
# `accept_frontier` moved after the children are scheduled (subgraph.patch), driven by the
# differential harness's scope scenarios (cfg 3: a scope with an input under a driver parent;
# cfg 5: a scope inside a scope). Witness: a toy operator inside the scope drops its capability
# while the parent's frontier at the scope input is still open (it was told an empty frontier),
# or timely's own "Operator prematurely shut down" check fires. The unpatched original is run
# on the same scenarios as the control (no witness expected).
# Usage: te3.sh [seeds=8] [steps=200]
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; BENCH="$(dirname "$HERE")"; ROOT="$(cd "$BENCH/../../.." && pwd)"
CARGO="${CARGO:-cargo}"; SEEDS="${1:-8}"; STEPS="${2:-200}"
W="$BENCH/out/te3"; rm -rf "$W"; mkdir -p "$W/bench/timely/origbench"
cp -r "$ROOT/third_party/timely" "$W/timely"; rm -rf "$W/timely/target"
( cd "$W/timely" && patch -p1 --quiet < "$HERE/subgraph.patch" )
cp "$BENCH/diff_common.rs" "$BENCH/bench_common.rs" "$W/bench/timely/"
cp -r "$BENCH/origbench/src" "$W/bench/timely/origbench/"
sed "s#path = \".*\"#path = \"$W/timely/timely\"#" "$BENCH/origbench/Cargo.toml" > "$W/bench/timely/origbench/Cargo.toml"
( cd "$BENCH/origbench" && "$CARGO" build --release --quiet )
( cd "$W/bench/timely/origbench" && "$CARGO" build --release --quiet )
early() { # capability drops before the parent closes the frontier, and runtime panics
  printf '%s drops, %s panics' "$(sed -n '1,/close parent frontier/p' "$1" | grep -c 'drops cap' || true)" "$(grep -c 'prematurely shut down' "$1" || true)"
}
hits=0; ctl=0
for cfg in 3 5; do for seed in $(seq 1 "$SEEDS"); do
  for side in orig te3; do
    bin="$BENCH/origbench/target/release/origbench"; [ "$side" = te3 ] && bin="$W/bench/timely/origbench/target/release/origbench"
    env BENCH_MODE=diff DIFF_CFG=$cfg DIFF_SEED=$seed DIFF_STEPS=$STEPS "$bin" > "$W/${side}_c${cfg}_s${seed}.txt" 2>&1 || true
  done
  o=$(early "$W/orig_c${cfg}_s${seed}.txt"); t=$(early "$W/te3_c${cfg}_s${seed}.txt")
  [ "$o" = "0 drops, 0 panics" ] || ctl=$((ctl+1))
  [ "$t" = "0 drops, 0 panics" ] || hits=$((hits+1))
  echo "cfg=$cfg seed=$seed  original: $o  re-injected: $t"
done; done
echo "witnessed in $hits of $((2*SEEDS)) runs; control (unpatched) $ctl"
[ "$ctl" -eq 0 ] && [ "$hits" -gt 0 ]
