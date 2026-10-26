#!/usr/bin/env bash
# diff-1 ledger tool for the Timely port: compare each ported module against
# its timely-dataflow original.
#
#   scripts/port_diff_timely.sh                 # summary table (added/removed/verbatim lines) per module
#   scripts/port_diff_timely.sh progress/subgraph # full unified diff for one module
#
# The mapping below IS the module layout of src/ports/timely (kept 1:1 with
# timely/src so that the port stays drop-in shaped). The port's own files
# (mod.rs, shims.rs) have no original and are not listed.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
ORIG="$ROOT/third_party/timely/timely/src"
PORT="$ROOT/src/ports/timely"
[ -d "$ORIG" ] || { echo "missing $ORIG -- run scripts/fetch_timely.sh" >&2; exit 1; }

# port-relative path : original-relative path
MAP="
order.rs:order.rs
progress/mod.rs:progress/mod.rs
progress/timestamp.rs:progress/timestamp.rs
progress/stamp.rs:progress/stamp.rs
progress/operate.rs:progress/operate.rs
progress/broadcast.rs:progress/broadcast.rs
progress/change_batch.rs:progress/change_batch.rs
progress/frontier.rs:progress/frontier.rs
progress/reachability.rs:progress/reachability.rs
progress/subgraph.rs:progress/subgraph.rs
dataflow/channels/mod.rs:dataflow/channels/mod.rs
dataflow/channels/pushers/counter.rs:dataflow/channels/pushers/counter.rs
dataflow/channels/pullers/counter.rs:dataflow/channels/pullers/counter.rs
dataflow/channels/pushers/progress.rs:dataflow/channels/pushers/progress.rs
dataflow/operators/capability.rs:dataflow/operators/capability.rs
dataflow/operators/generic/builder_rc.rs:dataflow/operators/generic/builder_rc.rs
dataflow/operators/generic/handles.rs:dataflow/operators/generic/handles.rs
dataflow/channels/pushers/mod.rs:dataflow/channels/pushers/mod.rs
dataflow/channels/pullers/mod.rs:dataflow/channels/pullers/mod.rs
dataflow/channels/pushers/tee.rs:dataflow/channels/pushers/tee.rs
dataflow/channels/pushers/exchange.rs:dataflow/channels/pushers/exchange.rs
dataflow/operators/generic/operator_info.rs:dataflow/operators/generic/operator_info.rs
dataflow/operators/generic/builder_raw.rs:dataflow/operators/generic/builder_raw.rs
"

# Strip the port header (leading `//!` lines added by the seed script) so it does not count as a diff.
strip_header() { awk 'BEGIN{h=1} { if (h && ($0 ~ /^\/\/!/ || $0 == "")) next; h=0; print }' "$1"; }

if [ $# -ge 1 ]; then
    m="$1"; [[ "$m" == *.rs ]] || m="$m.rs"
    o=$(echo "$MAP" | awk -F: -v m="$m" '$1==m {print $2}')
    [ -n "$o" ] || { echo "unknown module $m" >&2; exit 1; }
    diff -u <(sed '1{/^\/\//!b};' "$ORIG/$o" | strip_header /dev/stdin) <(strip_header "$PORT/$m") || true
    exit 0
fi

printf "%-28s %8s %8s %8s %8s %9s\n" module orig port added removed verbatim%
tot_o=0; tot_v=0
for entry in $MAP; do
    m="${entry%%:*}"; o="${entry##*:}"
    [ -f "$PORT/$m" ] || { printf "%-28s %s\n" "$m" "(not seeded)"; continue; }
    tmp_o=$(mktemp); tmp_p=$(mktemp)
    strip_header "$ORIG/$o" > "$tmp_o"; strip_header "$PORT/$m" > "$tmp_p"
    no=$(wc -l < "$tmp_o"); np=$(wc -l < "$tmp_p")
    added=$(diff "$tmp_o" "$tmp_p" | grep -c '^>' || true)
    removed=$(diff "$tmp_o" "$tmp_p" | grep -c '^<' || true)
    verbatim=$((no - removed))
    pct=$(awk -v v="$verbatim" -v n="$no" 'BEGIN { if (n>0) printf "%.1f", 100*v/n; else print "n/a" }')
    printf "%-28s %8d %8d %8d %8d %9s\n" "$m" "$no" "$np" "$added" "$removed" "$pct"
    tot_o=$((tot_o + no)); tot_v=$((tot_v + verbatim))
    rm -f "$tmp_o" "$tmp_p"
done
awk -v v="$tot_v" -v n="$tot_o" 'BEGIN { printf "%-28s %8d %8s %8s %8s %9.1f\n", "TOTAL", n, "", "", "", 100*v/n }'
