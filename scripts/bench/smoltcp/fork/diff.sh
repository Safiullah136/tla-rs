#!/usr/bin/env bash
# [N6] Differential traces: build diff/ against the original smoltcp and against the fork
# (make_fork.sh), run the same seeds, compare per-seed trace hashes. On a mismatch, dump both traces.
# Usage: diff.sh [FIRST_SEED=0] [COUNT=2000] [STEPS=300]     (source env.sh first)
set -euo pipefail
G="$(cd "$(dirname "$0")" && pwd)"; OUT="$G/out"
FIRST="${1:-0}"; COUNT="${2:-2000}"; STEPS="${3:-300}"
FE="std alloc log medium-ethernet medium-ip medium-ieee802154 proto-ipv4 proto-ipv6 socket-tcp socket-tcp-reno socket-tcp-cubic socket-tcp-pause-synack"
for side in orig smoltcp; do
    D="$OUT/diff-$side"; mkdir -p "$D/src"; cp "$G/diff/src/main.rs" "$D/src/main.rs"
    feats=$(echo $FE | sed 's/ /", "/g')
    printf '[package]\nname = "diff_harness"\nversion = "0.1.0"\nedition = "2021"\n\n[dependencies]\nsmoltcp = { path = "%s", default-features = false, features = ["%s"] }\n\n[workspace]\n' "$OUT/$side" "$feats" > "$D/Cargo.toml"
    ( cd "$D" && cargo build --release --quiet 2>&1 | grep -E "^error" -A5 || true )
    "$D/target/release/diff_harness" "$FIRST" "$COUNT" "$STEPS" > "$OUT/hash-$side.txt"
done
echo "seeds: $COUNT, steps: $STEPS; panics (orig/fork): $(grep -c panic "$OUT/hash-orig.txt" || true)/$(grep -c panic "$OUT/hash-smoltcp.txt" || true)"
if diff -q "$OUT/hash-orig.txt" "$OUT/hash-smoltcp.txt" >/dev/null; then echo "all traces identical"; else
    s=$(diff "$OUT/hash-orig.txt" "$OUT/hash-smoltcp.txt" | grep '^<' | head -1 | awk '{print $2}')
    echo "MISMATCH, first at seed $s"
    for side in orig smoltcp; do TRACE=1 "$OUT/diff-$side/target/release/diff_harness" "$s" 1 "$STEPS" > "$OUT/trace-$side.txt"; done
    diff "$OUT/trace-orig.txt" "$OUT/trace-smoltcp.txt" | head -20
fi
