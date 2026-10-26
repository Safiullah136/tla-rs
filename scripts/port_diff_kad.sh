#!/usr/bin/env bash
# diff-1 ledger tool for the libp2p-kad port (K1): compare each ported file against its rust-libp2p
# original (protocols/kad/src at the pin of third_party/libp2p-kad.lock).
#
#   scripts/port_diff_kad.sh                    # summary table (added/removed/verbatim lines) per file
#   scripts/port_diff_kad.sh query/peers/fixed  # full unified diff for one file
#
# The mapping below IS the layout of src/ports/kad (1:1 with protocols/kad/src, lib.rs as mod.rs).
# The port's own files (shims.rs, shims/) have no original and are not listed; behaviour/test.rs is
# carried but `#![cfg(test)]`, so it is not measured.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
ORIG="$ROOT/third_party/rust-libp2p/protocols/kad/src"
PORT="$ROOT/src/ports/kad"
[ -d "$ORIG" ] || { echo "missing $ORIG -- run scripts/fetch_libp2p_kad.sh" >&2; exit 1; }

# port-relative path : original-relative path
MAP="
mod.rs:lib.rs
addresses.rs:addresses.rs
behaviour.rs:behaviour.rs
bootstrap.rs:bootstrap.rs
handler.rs:handler.rs
jobs.rs:jobs.rs
kbucket.rs:kbucket.rs
kbucket/bucket.rs:kbucket/bucket.rs
kbucket/entry.rs:kbucket/entry.rs
kbucket/key.rs:kbucket/key.rs
protocol.rs:protocol.rs
query.rs:query.rs
query/peers.rs:query/peers.rs
query/peers/closest.rs:query/peers/closest.rs
query/peers/closest/disjoint.rs:query/peers/closest/disjoint.rs
query/peers/fixed.rs:query/peers/fixed.rs
record.rs:record.rs
record/store.rs:record/store.rs
record/store/memory.rs:record/store/memory.rs
generated/mod.rs:generated/mod.rs
generated/dht.pb.rs:generated/dht.pb.rs
"

# Strip the port header (leading `//!` lines added by the seed script) so it does not count as a diff.
strip_header() { awk 'BEGIN{h=1} { if (h && ($0 ~ /^\/\/!/ || $0 ~ /^\/\/ (Port of|Seeded)/ || $0 == "")) next; h=0; print }' "$1"; }

if [ $# -ge 1 ]; then
    m="$1"; [[ "$m" == *.rs ]] || m="$m.rs"
    o=$(echo "$MAP" | awk -F: -v m="$m" '$1==m {print $2}')
    [ -n "$o" ] || { echo "unknown module $m" >&2; exit 1; }
    diff -u <(sed '1{/^\/\//!b};' "$ORIG/$o" | strip_header /dev/stdin) <(strip_header "$PORT/$m") || true
    exit 0
fi

printf "%-34s %8s %8s %8s %8s %9s\n" module orig port added removed verbatim%
tot_o=0; tot_v=0
for entry in $MAP; do
    m="${entry%%:*}"; o="${entry##*:}"
    [ -f "$PORT/$m" ] || { printf "%-34s %s\n" "$m" "(not seeded)"; continue; }
    tmp_o=$(mktemp); tmp_p=$(mktemp)
    strip_header "$ORIG/$o" > "$tmp_o"; strip_header "$PORT/$m" > "$tmp_p"
    no=$(wc -l < "$tmp_o"); np=$(wc -l < "$tmp_p")
    added=$(diff "$tmp_o" "$tmp_p" | grep -c '^>' || true)
    removed=$(diff "$tmp_o" "$tmp_p" | grep -c '^<' || true)
    verbatim=$((no - removed))
    pct=$(awk -v v="$verbatim" -v n="$no" 'BEGIN { if (n>0) printf "%.1f", 100*v/n; else print "n/a" }')
    printf "%-34s %8d %8d %8d %8d %9s\n" "$m" "$no" "$np" "$added" "$removed" "$pct"
    tot_o=$((tot_o + no)); tot_v=$((tot_v + verbatim))
    rm -f "$tmp_o" "$tmp_p"
done
awk -v v="$tot_v" -v n="$tot_o" 'BEGIN { printf "%-34s %8d %8s %8s %8s %9.1f\n", "TOTAL", n, "", "", "", 100*v/n }'
