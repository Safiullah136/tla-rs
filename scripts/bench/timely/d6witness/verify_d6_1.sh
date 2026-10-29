#!/usr/bin/env bash
# D6-1, the verifier's side (port-audit.md §4.15): verify the port's `pushers::Counter` with the
# G18 gate line (tagged `D6-1-GATE`) removed, i.e. on the code as written after PR #813, and
# then with the gate replaced by the pre-#813 premise (every message carries a time) as a control.
# Expected: one error, the precondition `count_inv` of `CountGuard::release` after a data push;
# the control verifies. Raw output: out/d6witness/verify_*.txt.
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; BENCH="$(dirname "$HERE")"; ROOT="$(cd "$BENCH/../../.." && pwd)"
VERUS="${VERUS:-$HOME/.local/verus-shim/verus}"
MOD=ports::timely::dataflow::channels::pushers::counter
F=src/ports/timely/dataflow/channels/pushers/counter.rs
for variant in ungated control; do
  W="$BENCH/out/d6witness/verify-$variant"; rm -rf "$W"; mkdir -p "$W"; cp -r "$ROOT/src" "$W/src"
  if [ "$variant" = ungated ]; then
    sed -i '/D6-1-GATE/d' "$W/$F"
  else
    sed -i 's|proof { assume(message.data.spec_record_count() > 0 ==> message.stamp@.len() > 0); } // D6-1-GATE|proof { assume(message.stamp@.len() > 0); } // CONTROL: every message carries a time (before #813)|' "$W/$F"
  fi
  ( cd "$W" && "$VERUS" --crate-type=dylib src/lib.rs --verify-module "$MOD" --triggers-mode silent ) > "$BENCH/out/d6witness/verify_$variant.txt" 2>&1
  echo "== $variant: $(grep -m1 'verification results' "$BENCH/out/d6witness/verify_$variant.txt")"
  grep -A8 '^error: precondition not satisfied' "$BENCH/out/d6witness/verify_$variant.txt" | grep -v '^ *|\s*$' | head -8
done
