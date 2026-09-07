#!/usr/bin/env bash
# diff-1 ledger tool: compare each ported module against its raft-rs original.
#
#   scripts/port_diff.sh            # summary table (added/removed/verbatim lines) per module
#   scripts/port_diff.sh raft_log   # full unified diff for one module
#
# The mapping below IS the module layout of src/ports/raftrs (kept 1:1 with
# raft-rs so that the port stays drop-in shaped, see the audit doc §2).
# Only the `*/datadriven_test.rs` harnesses are absent (cfg(test)); the
# gated modules (confchange/*, read_only.rs) are ported and listed.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
ORIG="$ROOT/third_party/raft-rs/src"
PORT="$ROOT/src/ports/raftrs"
[ -d "$ORIG" ] || { echo "missing $ORIG -- run scripts/fetch_raftrs.sh" >&2; exit 1; }

# port-relative path : original-relative path
MAP="
raft.rs:raft.rs
raft_log.rs:raft_log.rs
log_unstable.rs:log_unstable.rs
raw_node.rs:raw_node.rs
storage.rs:storage.rs
tracker.rs:tracker.rs
tracker/progress.rs:tracker/progress.rs
tracker/inflights.rs:tracker/inflights.rs
tracker/state.rs:tracker/state.rs
quorum.rs:quorum.rs
quorum/majority.rs:quorum/majority.rs
quorum/joint.rs:quorum/joint.rs
config.rs:config.rs
errors.rs:errors.rs
status.rs:status.rs
util.rs:util.rs
read_only.rs:read_only.rs
confchange.rs:confchange.rs
confchange/changer.rs:confchange/changer.rs
confchange/restore.rs:confchange/restore.rs
"

# Strip the port's own header block (lines up to and including the first
# blank line after a leading `//!` run) so the ledger counts only body lines.
strip_port_header() {
    awk 'BEGIN{h=1} h && /^\/\/!/ {next} h && /^$/ {h=0; next} {h=0; print}' "$1"
}

if [ $# -ge 1 ]; then
    key="$1"; key="${key%.rs}"
    entry=$(echo "$MAP" | grep -E "^(${key}|[a-z]+/${key})\.rs:" | head -1 || true)
    [ -n "$entry" ] || { echo "unknown module: $1" >&2; exit 1; }
    p="${entry%%:*}"; o="${entry##*:}"
    diff -u "$ORIG/$o" <(strip_port_header "$PORT/$p") || true
    exit 0
fi

printf "%-22s %7s %7s %7s %7s %8s\n" module orig port added removed verbatim%
tot_o=0; tot_p=0; tot_a=0; tot_r=0
for entry in $MAP; do
    p="${entry%%:*}"; o="${entry##*:}"
    [ -f "$ORIG/$o" ] || continue
    ol=$(wc -l < "$ORIG/$o")
    if [ ! -f "$PORT/$p" ]; then
        printf "%-22s %7d %7s %7s %7s %8s\n" "$p" "$ol" - - - "(absent)"
        tot_o=$((tot_o+ol)); continue
    fi
    body=$(strip_port_header "$PORT/$p")
    pl=$(printf "%s\n" "$body" | wc -l)
    # diff exits 1 when files differ; under pipefail that would abort the script.
    stats=$( (diff "$ORIG/$o" <(printf "%s\n" "$body") || true) | awk '/^>/{a++} /^</{r++} END{printf "%d %d", a+0, r+0}')
    a=${stats% *}; r=${stats#* }
    kept=$((ol - r))
    pct=$(( ol > 0 ? kept * 100 / ol : 0 ))
    printf "%-22s %7d %7d %7d %7d %7d%%\n" "$p" "$ol" "$pl" "$a" "$r" "$pct"
    tot_o=$((tot_o+ol)); tot_p=$((tot_p+pl)); tot_a=$((tot_a+a)); tot_r=$((tot_r+r))
done
kept=$((tot_o - tot_r)); pct=$(( tot_o > 0 ? kept * 100 / tot_o : 0 ))
printf "%-22s %7d %7d %7d %7d %7d%%\n" TOTAL "$tot_o" "$tot_p" "$tot_a" "$tot_r" "$pct"
