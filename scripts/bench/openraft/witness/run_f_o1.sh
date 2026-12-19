#!/usr/bin/env bash
# [F-O1] Witness on upstream openraft (the pinned copy in third_party/openraft): a replication stream that passed its
# leader check at term 1 sends a term-3 commit with term-1 entries, and the follower applies an entry the cluster
# overwrote. Copies the pinned tree to a scratch directory, adds the pause in the stream's window (the only
# scaffolding: f_o1_stream_pause.patch) and the test, and runs the witness N times, its control (no pause) once, and
# the witness once more on the fixed stream (f_o1_fix.patch: the commit read before the leader check).
# Usage: scripts/bench/openraft/witness/run_f_o1.sh [WORK_DIR] [N]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../../.." && pwd)"
HERE="$ROOT/scripts/bench/openraft/witness"
WORK="${1:-${TMPDIR:-/tmp}/openraft_witness_f_o1}"
N="${2:-20}"
TC="${TC:-/tmp/verus-test/rustup/toolchains/1.98.1-x86_64-unknown-linux-gnu/bin}"
export RUSTUP_HOME="${RUSTUP_HOME:-/tmp/verus-test/rustup}" RUSTUP_AUTO_INSTALL=0
export CARGO_HOME="${CARGO_HOME:-$WORK/cargohome}" RUSTC="$TC/rustc" RUSTDOC="$TC/rustdoc" PATH="$TC:$PATH"
rm -rf "$WORK/openraft" && mkdir -p "$WORK" && cp -r "$ROOT/third_party/openraft" "$WORK/openraft"
cd "$WORK/openraft"
rm -rf target
echo "${TC##*/toolchains/}" | sed 's#-x86_64.*##; s#/bin##' > rust-toolchain
patch -p1 < "$HERE/f_o1_stream_pause.patch"
cp "$HERE/t90_f_o1_stream_commit_from_later_term.rs" tests/tests/replication/
echo 'mod t90_f_o1_stream_commit_from_later_term;' >> tests/tests/replication/main.rs
# the pause is process-global: one test at a time
t() { "$TC/cargo" test -p tests --test replication "$1" -- --exact --nocapture --test-threads=1 2>&1; }
W=t90_f_o1_stream_commit_from_later_term::f_o1_stream_commit_from_later_term
pass=0
for i in $(seq 1 "$N"); do
    out=$(t "$W")
    if grep -q 'test result: ok. 1 passed' <<<"$out"; then pass=$((pass + 1)); fi
    [ "$i" = 1 ] && grep -E 'F-O1' <<<"$out"
done
echo "F-O1 witness: $pass/$N runs F applied the overwritten entry"
t t90_f_o1_stream_commit_from_later_term::f_o1_control_no_pause | grep -E 'F-O1|test result'
patch -p1 < "$HERE/f_o1_fix.patch"
F_O1_FIXED=1 t "$W" | grep -E 'F-O1|test result'
