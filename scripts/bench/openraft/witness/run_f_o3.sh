#!/usr/bin/env bash
# [F-O3] Witness on upstream openraft (the pinned copy in third_party/openraft): over a pipelined replication stream,
# `InflightAppendQueue::drain_acked` credits a follower's acknowledgement of one request with the sending time of a
# later, entry-less request, so a ReadIndex read is answered without any acknowledgement of an RPC sent after it.
# Copies the pinned tree to a scratch directory, gives the test router a pipelined `stream_append` (the gRPC example's
# shape; f_o3_pipelined_router.patch, test-side only) and the test, runs the witness N times, then the same run on the
# fixed `drain_acked` (f_o3_fix.patch: a response answers the oldest unanswered request), where the read must wait and time out.
# Usage: scripts/bench/openraft/witness/run_f_o3.sh [WORK_DIR] [N]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../../.." && pwd)"
HERE="$ROOT/scripts/bench/openraft/witness"
WORK="${1:-${TMPDIR:-/tmp}/openraft_witness_f_o3}"
N="${2:-20}"
TC="${TC:-/tmp/verus-test/rustup/toolchains/1.98.1-x86_64-unknown-linux-gnu/bin}"
export RUSTUP_HOME="${RUSTUP_HOME:-/tmp/verus-test/rustup}" RUSTUP_AUTO_INSTALL=0
export CARGO_HOME="${CARGO_HOME:-$WORK/cargohome}" RUSTC="$TC/rustc" RUSTDOC="$TC/rustdoc" PATH="$TC:$PATH"
rm -rf "$WORK/openraft" && mkdir -p "$WORK" && cp -r "$ROOT/third_party/openraft" "$WORK/openraft"
cd "$WORK/openraft"
rm -rf target
echo "${TC##*/toolchains/}" | sed 's#-x86_64.*##; s#/bin##' > rust-toolchain
patch -p1 < "$HERE/f_o3_pipelined_router.patch"
cp "$HERE/t90_f_o3_ack_credited_with_later_sending_time.rs" tests/tests/replication/
echo 'mod t90_f_o3_ack_credited_with_later_sending_time;' >> tests/tests/replication/main.rs
t() { "$TC/cargo" test -p tests --test replication "$1" -- --exact --nocapture --test-threads=1 2>&1 || true; }
W=t90_f_o3_ack_credited_with_later_sending_time::f_o3_ack_credited_with_later_sending_time
pass=0
for i in $(seq 1 "$N"); do
    out=$(t "$W")
    if grep -q 'test result: ok. 1 passed' <<<"$out"; then pass=$((pass + 1)); fi
    [ "$i" = 1 ] && grep -E 'F-O3|panicked|error(\[|:)|test result' <<<"$out"
done
echo "F-O3 witness: $pass/$N runs answered the read on a credited later sending time"
patch -p1 < "$HERE/f_o3_fix.patch"
F_O3_FIXED=1 t "$W" | grep -E 'F-O3|panicked|error(\[|:)|test result'
