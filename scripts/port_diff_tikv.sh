#!/usr/bin/env bash
# diff-1 ledger tool for the TiKV transaction-layer port (T1a, T-slice): compare each seeded file against its pinned
# original (third_party/tikv at the pin of third_party/tikv.lock, v8.5.8; the farmhash files against the
# crates.io 1.1.5 source in the cargo registry).
#
#   scripts/port_diff_tikv.sh                       # summary table (added/removed/verbatim lines) per file
#   scripts/port_diff_tikv.sh storage/mvcc/txn      # full unified diff for one file
#
# The mapping is scripts/port_seed_tikv.py's FILES. The port's hand-written files (shims/*.rs except the
# seeded codec/ and farmhash/, storage/kv/{mod,stats}.rs, storage/mvcc/metrics.rs, storage/mod.rs,
# surface/) have no original and are not listed.
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
ORIG="$ROOT/third_party/tikv"
PORT="$ROOT/src/ports/tikv"
FARM=$(ls -d ~/.cargo/registry/src/*/farmhash-1.1.5 2>/dev/null | head -1 || true)
FX=$(ls -d ~/.cargo/registry/src/*/fxhash-0.2.1 2>/dev/null | head -1 || true)
[ -d "$ORIG" ] || { echo "missing $ORIG -- run scripts/fetch_tikv.sh" >&2; exit 1; }

# port-relative path : original path (relative to third_party/tikv, or farmhash:<path> in the registry copy)
MAP="
txn_types/mod.rs:components/txn_types/src/lib.rs
txn_types/types.rs:components/txn_types/src/types.rs
txn_types/lock.rs:components/txn_types/src/lock.rs
txn_types/write.rs:components/txn_types/src/write.rs
txn_types/timestamp.rs:components/txn_types/src/timestamp.rs
storage/mvcc/mod.rs:src/storage/mvcc/mod.rs
storage/mvcc/txn.rs:src/storage/mvcc/txn.rs
storage/mvcc/reader/mod.rs:src/storage/mvcc/reader/mod.rs
storage/mvcc/reader/reader.rs:src/storage/mvcc/reader/reader.rs
storage/mvcc/reader/point_getter.rs:src/storage/mvcc/reader/point_getter.rs
storage/kv/cursor.rs:components/tikv_kv/src/cursor.rs
storage/txn/mod.rs:src/storage/txn/mod.rs
storage/txn/latch.rs:src/storage/txn/latch.rs
storage/txn/txn_status_cache.rs:src/storage/txn/txn_status_cache.rs
storage/txn/commands/mod.rs:src/storage/txn/commands/mod.rs
storage/txn/commands/macros.rs:src/storage/txn/commands/macros.rs
storage/txn/commands/prewrite.rs:src/storage/txn/commands/prewrite.rs
storage/txn/commands/commit.rs:src/storage/txn/commands/commit.rs
storage/txn/commands/rollback.rs:src/storage/txn/commands/rollback.rs
storage/txn/commands/cleanup.rs:src/storage/txn/commands/cleanup.rs
storage/txn/commands/check_txn_status.rs:src/storage/txn/commands/check_txn_status.rs
storage/txn/commands/resolve_lock.rs:src/storage/txn/commands/resolve_lock.rs
storage/txn/commands/resolve_lock_lite.rs:src/storage/txn/commands/resolve_lock_lite.rs
storage/txn/commands/resolve_lock_readphase.rs:src/storage/txn/commands/resolve_lock_readphase.rs
storage/txn/commands/check_secondary_locks.rs:src/storage/txn/commands/check_secondary_locks.rs
storage/txn/commands/acquire_pessimistic_lock.rs:src/storage/txn/commands/acquire_pessimistic_lock.rs
storage/txn/commands/pessimistic_rollback.rs:src/storage/txn/commands/pessimistic_rollback.rs
storage/txn/commands/pessimistic_rollback_read_phase.rs:src/storage/txn/commands/pessimistic_rollback_read_phase.rs
storage/txn/commands/txn_heart_beat.rs:src/storage/txn/commands/txn_heart_beat.rs
storage/txn/commands/acquire_pessimistic_lock_resumed.rs:src/storage/txn/commands/acquire_pessimistic_lock_resumed.rs
storage/txn/actions/cleanup.rs:src/storage/txn/actions/cleanup.rs
storage/txn/actions/check_txn_status.rs:src/storage/txn/actions/check_txn_status.rs
storage/txn/actions/mod.rs:src/storage/txn/actions/mod.rs
storage/txn/actions/prewrite.rs:src/storage/txn/actions/prewrite.rs
storage/txn/actions/commit.rs:src/storage/txn/actions/commit.rs
storage/txn/actions/common.rs:src/storage/txn/actions/common.rs
storage/txn/actions/check_data_constraint.rs:src/storage/txn/actions/check_data_constraint.rs
storage/txn/actions/acquire_pessimistic_lock.rs:src/storage/txn/actions/acquire_pessimistic_lock.rs
storage/types.rs:src/storage/types.rs
storage/errors.rs:src/storage/errors.rs
storage/lock_manager/mod.rs:src/storage/lock_manager/mod.rs
shims/tikv_util/deadline.rs:components/tikv_util/src/deadline.rs
shims/tikv_util/lru.rs:components/tikv_util/src/lru.rs
shims/fxhash/mod.rs:fxhash:lib.rs
shims/tikv_util/codec/mod.rs:components/tikv_util/src/codec/mod.rs
shims/tikv_util/codec/bytes.rs:components/tikv_util/src/codec/bytes.rs
shims/tikv_util/codec/number.rs:components/tikv_util/src/codec/number.rs
shims/tikv_util/keybuilder.rs:components/tikv_util/src/keybuilder.rs
shims/codec/mod.rs:components/codec/src/lib.rs
shims/codec/buffer.rs:components/codec/src/buffer.rs
shims/codec/number.rs:components/codec/src/number.rs
shims/codec/error.rs:components/codec/src/error.rs
shims/codec/convert.rs:components/codec/src/convert.rs
shims/farmhash/mod.rs:farmhash:src/lib.rs
shims/farmhash/platform.rs:farmhash:src/platform.rs
shims/farmhash/farmhashna.rs:farmhash:src/farmhashna.rs
shims/farmhash/farmhashmk.rs:farmhash:src/farmhashmk.rs
shims/farmhash/farmhashuo.rs:farmhash:src/farmhashuo.rs
shims/farmhash/farmhashxo.rs:farmhash:src/farmhashxo.rs
shims/farmhash/farmhashna_shared.rs:farmhash:src/farmhashna_shared.rs
shims/farmhash/farmhashcc_shared.rs:farmhash:src/farmhashcc_shared.rs
shims/farmhash/farmhashmk_shared.rs:farmhash:src/farmhashmk_shared.rs
"

orig_path() { case "$1" in farmhash:*) echo "$FARM/${1#farmhash:}";; fxhash:*) echo "$FX/${1#fxhash:}";; *) echo "$ORIG/$1";; esac; }
# Strip the port header (leading `//!` lines added by the seed script) so it does not count as a diff.
strip_header() { awk 'BEGIN{h=1} { if (h && ($0 ~ /^\/\/!/ || $0 ~ /^\/\/ (Port of|Seeded)/ || $0 == "")) next; h=0; print }' "$1"; }

if [ $# -ge 1 ]; then
    m="$1"; [[ "$m" == *.rs ]] || m="$m.rs"
    o=$(echo "$MAP" | awk -F: -v m="$m" '$1==m {sub(/^[^:]*:/, ""); print}')
    [ -n "$o" ] || { echo "unknown module $m" >&2; exit 1; }
    diff -u <(strip_header "$(orig_path "$o")") <(strip_header "$PORT/$m") || true
    exit 0
fi

printf "%-40s %8s %8s %8s %8s %9s\n" module orig port added removed verbatim%
tot_o=0; tot_v=0
for entry in $MAP; do
    m="${entry%%:*}"; o="${entry#*:}"
    op=$(orig_path "$o")
    [ -f "$PORT/$m" ] || { printf "%-40s %s\n" "$m" "(not seeded)"; continue; }
    [ -f "$op" ] || { printf "%-40s %s\n" "$m" "(original not on this machine)"; continue; }
    tmp_o=$(mktemp); tmp_p=$(mktemp)
    strip_header "$op" > "$tmp_o"; strip_header "$PORT/$m" > "$tmp_p"
    no=$(wc -l < "$tmp_o"); np=$(wc -l < "$tmp_p")
    added=$(diff "$tmp_o" "$tmp_p" | grep -c '^>' || true)
    removed=$(diff "$tmp_o" "$tmp_p" | grep -c '^<' || true)
    verbatim=$((no - removed))
    pct=$(awk -v v="$verbatim" -v n="$no" 'BEGIN { if (n>0) printf "%.1f", 100*v/n; else print "n/a" }')
    printf "%-40s %8d %8d %8d %8d %9s\n" "$m" "$no" "$np" "$added" "$removed" "$pct"
    tot_o=$((tot_o + no)); tot_v=$((tot_v + verbatim))
    rm -f "$tmp_o" "$tmp_p"
done
awk -v v="$tot_v" -v n="$tot_o" 'BEGIN { printf "%-40s %8d %8s %8s %8s %9.1f\n", "TOTAL", n, "", "", "", 100*v/n }'
