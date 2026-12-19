#!/usr/bin/env bash
# diff-1 ledger tool for the openraft port: compare each ported module against
# its original (openraft at the pinned commit, quorum-set 0.2.0, openraft-rt, validit 0.2.6, display-more 0.2.6).
#
#   scripts/port_diff_openraft.sh                      # summary table (added/removed/verbatim lines) per module
#   scripts/port_diff_openraft.sh engine/engine_impl   # full unified diff for one module
#
# The module list is scripts/port_openraft_modules.txt (shared with the seed
# script). The port's own files (mod.rs, shims.rs, the shim mod.rs files of
# boundary directories, core_protocol.rs) have no original and are not listed.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
ORIG_OR="$ROOT/third_party/openraft/openraft/src"
ORIG_QS="$ROOT/third_party/quorum-set/src"
ORIG_RT="$ROOT/third_party/openraft/rt/src"
ORIG_VALIDIT="$ROOT/third_party/validit/src"
ORIG_DM="$ROOT/third_party/display-more/src"
PORT="$ROOT/src/ports/openraft"
LIST="$ROOT/scripts/port_openraft_modules.txt"
[ -d "$ORIG_OR" ] && [ -d "$ORIG_QS" ] && [ -d "$ORIG_VALIDIT" ] && [ -d "$ORIG_DM" ] || { echo "missing third_party checkouts -- run scripts/fetch_openraft.sh" >&2; exit 1; }

# Strip the port header (leading `//!` lines added by the seed script) so it does not count as a diff.
strip_header() { awk 'BEGIN{h=1} { if (h && ($0 ~ /^\/\/!/ || $0 == "")) next; h=0; print }' "$1"; }

orig_of() {   # <origin> <rel> -> path of the original
    case "$1" in openraft) echo "$ORIG_OR/$2";; quorum-set) echo "$ORIG_QS/$2";; openraft-rt) echo "$ORIG_RT/$2";;
                 validit) echo "$ORIG_VALIDIT/$2";; display-more) echo "$ORIG_DM/$2";; esac
}
port_of() {   # <origin> <rel> -> path in the port
    case "$1" in openraft) echo "$PORT/$2";; quorum-set) echo "$PORT/quorum_set/$2";; openraft-rt) echo "$PORT/shims/openraft_rt/$2";;
                 validit) echo "$PORT/shims/validit/$2";; display-more) echo "$PORT/shims/display_more/$2";; esac
}

entries() { grep -vE '^\s*(#|$)' "$LIST"; }

if [ $# -ge 1 ]; then
    m="$1"; [[ "$m" == *.rs ]] || m="$m.rs"
    e=$(entries | awk -F: -v m="$m" '$2==m {print; exit}')
    [ -n "$e" ] || { echo "unknown module $m" >&2; exit 1; }
    o="${e%%:*}"; r="${e#*:}"
    diff -u <(strip_header "$(orig_of "$o" "$r")") <(strip_header "$(port_of "$o" "$r")") || true
    exit 0
fi

printf "%-52s %8s %8s %8s %8s %9s\n" module orig port added removed verbatim%
tot_o=0; tot_v=0
while IFS=: read -r o r; do
    p=$(port_of "$o" "$r"); of=$(orig_of "$o" "$r")
    [ -f "$p" ] || { printf "%-52s %s\n" "$o:$r" "(not seeded)"; continue; }
    tmp_o=$(mktemp); tmp_p=$(mktemp)
    strip_header "$of" > "$tmp_o"; strip_header "$p" > "$tmp_p"
    no=$(wc -l < "$tmp_o"); np=$(wc -l < "$tmp_p")
    added=$(diff "$tmp_o" "$tmp_p" | grep -c '^>' || true)
    removed=$(diff "$tmp_o" "$tmp_p" | grep -c '^<' || true)
    verbatim=$((no - removed))
    pct=$(awk -v v="$verbatim" -v n="$no" 'BEGIN { if (n>0) printf "%.1f", 100*v/n; else print "n/a" }')
    printf "%-52s %8d %8d %8d %8d %9s\n" "$r" "$no" "$np" "$added" "$removed" "$pct"
    tot_o=$((tot_o + no)); tot_v=$((tot_v + verbatim))
    rm -f "$tmp_o" "$tmp_p"
done < <(entries)
awk -v v="$tot_v" -v n="$tot_o" 'BEGIN { printf "%-52s %8d %8s %8s %8s %9.1f\n", "TOTAL", n, "", "", "", 100*v/n }'
