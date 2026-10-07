#!/usr/bin/env bash
# D6-1 (port-audit.md §4.14): a message sent under an empty capability set (PR #813) through an
# exchange pact is never delivered. Runs empty_stamp_exchange.rs against the pinned original
# (expected: the two controls pass, the empty-stamp-through-exchange test fails with 0 of 3
# records delivered), then against the original with pushers::Counter forwarding every flush
# (counter_flush.patch; expected: all three pass). Usage: d6witness.sh
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; BENCH="$(dirname "$HERE")"; ROOT="$(cd "$BENCH/../../.." && pwd)"
CARGO="${CARGO:-cargo}"
for variant in original flush-always; do
  W="$BENCH/out/d6witness/$variant"; rm -rf "$W"; mkdir -p "$W"
  cp -r "$ROOT/third_party/timely" "$W/timely"; rm -rf "$W/timely/target"
  cp "$HERE/empty_stamp_exchange.rs" "$W/timely/timely/tests/"
  [ "$variant" = flush-always ] && ( cd "$W/timely" && patch -p1 --quiet < "$HERE/counter_flush.patch" )
  echo "== $variant"
  ( cd "$W/timely/timely" && timeout 900 "$CARGO" test --release --test empty_stamp_exchange -- --nocapture --test-threads=1 2>&1 ) \
    | grep -E "^mode|^worker|^records|^test |test result"
done
