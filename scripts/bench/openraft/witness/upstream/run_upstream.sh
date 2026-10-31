#!/usr/bin/env bash
# Re-run the F-O1 or F-O3 witness on a checkout of upstream openraft `main` (the test fixtures changed after the pin,
# so these are the same tests written against main's fixtures). The library patches are the pinned ones, except
# F-O3's fix: main added `is_empty`, whose doc the fix changes (upstream/f_o3_fix.patch).
# Usage: scripts/bench/openraft/witness/upstream/run_upstream.sh f_o1|f_o3 UPSTREAM_SRC [WORK_DIR] [N]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../../../.." && pwd)"
HERE="$ROOT/scripts/bench/openraft/witness"
WHICH="$1"; SRC="$2"
WORK="${3:-${TMPDIR:-/tmp}/openraft_witness_upstream_$WHICH}"
N="${4:-20}"
TC="${TC:-/tmp/verus-test/rustup/toolchains/1.99.1-x86_64-unknown-linux-gnu/bin}"
export RUSTUP_HOME="${RUSTUP_HOME:-/tmp/verus-test/rustup}" RUSTUP_AUTO_INSTALL=0
export CARGO_HOME="${CARGO_HOME:-$WORK/cargohome}" RUSTC="$TC/rustc" RUSTDOC="$TC/rustdoc" PATH="$TC:$PATH"
rm -rf "$WORK/openraft" && mkdir -p "$WORK" && cp -r "$SRC" "$WORK/openraft"
cd "$WORK/openraft"
rm -rf target
echo "upstream at $(git rev-parse --short HEAD 2>/dev/null || echo unknown)"
echo "${TC##*/toolchains/}" | sed 's#-x86_64.*##; s#/bin##' > rust-toolchain
rm -f rust-toolchain.toml
t() { "$TC/cargo" test -p tests --test replication "$1" -- --exact --nocapture --test-threads=1 2>&1 || true; }
case "$WHICH" in
f_o1)
    patch -p1 < "$HERE/f_o1_stream_pause.patch"
    cp "$HERE/upstream/t90_f_o1_stream_commit_from_later_term.rs" tests/tests/replication/
    echo 'mod t90_f_o1_stream_commit_from_later_term;' >> tests/tests/replication/main.rs
    W=t90_f_o1_stream_commit_from_later_term::f_o1_stream_commit_from_later_term
    pass=0
    for i in $(seq 1 "$N"); do
        out=$(t "$W"); if grep -q 'test result: ok. 1 passed' <<<"$out"; then pass=$((pass + 1)); fi
        [ "$i" = 1 ] && grep -E 'F-O1|panicked|error(\[|:)|test result' <<<"$out"
    done
    echo "F-O1 witness on upstream: $pass/$N runs F applied the overwritten entry"
    t t90_f_o1_stream_commit_from_later_term::f_o1_control_no_pause | grep -E 'F-O1|test result'
    patch -p1 < "$HERE/f_o1_fix.patch"
    F_O1_FIXED=1 t "$W" | grep -E 'F-O1|test result'
    ;;
f_o3)
    patch -p1 < "$HERE/upstream/f_o3_pipelined_router.patch"
    cp "$HERE/upstream/t90_f_o3_ack_credited_with_later_sending_time.rs" tests/tests/replication/
    echo 'mod t90_f_o3_ack_credited_with_later_sending_time;' >> tests/tests/replication/main.rs
    W=t90_f_o3_ack_credited_with_later_sending_time::f_o3_ack_credited_with_later_sending_time
    pass=0
    for i in $(seq 1 "$N"); do
        out=$(t "$W"); if grep -q 'test result: ok. 1 passed' <<<"$out"; then pass=$((pass + 1)); fi
        [ "$i" = 1 ] && grep -E 'F-O3|panicked|error(\[|:)|test result' <<<"$out"
    done
    echo "F-O3 witness on upstream: $pass/$N runs answered the read on a credited later sending time"
    patch -p1 < "$HERE/upstream/f_o3_fix.patch"
    F_O3_FIXED=1 t "$W" | grep -E 'F-O3|test result'
    ;;
esac
