#!/usr/bin/env bash
# [F-O4] Witness on upstream openraft (the pinned copy in third_party/openraft): from one committed joint parent
# [C1, C2], a term-1 leader proposes the child [C2] and a term-2 leader proposes the child [C1] through
# `change_membership`, which takes no own-term barrier; the two children do not intersect, both are committed, and one
# index is committed with two entries. Copies the pinned tree to a scratch directory, adds the test (no library
# scaffolding: the router's RPC hooks drive the partitions), runs the witness N times, then the same run on the fixed
# `change_membership` (f_o4_fix.patch: the barrier `append_membership` already takes), which must refuse the change.
# Usage: scripts/bench/openraft/witness/run_f_o4.sh [WORK_DIR] [N]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../../.." && pwd)"
HERE="$ROOT/scripts/bench/openraft/witness"
WORK="${1:-${TMPDIR:-/tmp}/openraft_witness_f_o4}"
N="${2:-20}"
TC="${TC:-/tmp/verus-test/rustup/toolchains/1.98.1-x86_64-unknown-linux-gnu/bin}"
export RUSTUP_HOME="${RUSTUP_HOME:-/tmp/verus-test/rustup}" RUSTUP_AUTO_INSTALL=0
export CARGO_HOME="${CARGO_HOME:-$WORK/cargohome}" RUSTC="$TC/rustc" RUSTDOC="$TC/rustdoc" PATH="$TC:$PATH"
rm -rf "$WORK/openraft" && mkdir -p "$WORK" && cp -r "$ROOT/third_party/openraft" "$WORK/openraft"
cd "$WORK/openraft"
rm -rf target
echo "${TC##*/toolchains/}" | sed 's#-x86_64.*##; s#/bin##' > rust-toolchain
cp "$HERE/t90_f_o4_two_children_of_a_joint_parent.rs" tests/tests/membership/
echo 'mod t90_f_o4_two_children_of_a_joint_parent;' >> tests/tests/membership/main.rs
t() { "$TC/cargo" test -p tests --test membership "$1" -- --exact --nocapture --test-threads=1 2>&1 || true; }
W=t90_f_o4_two_children_of_a_joint_parent::f_o4_two_children_of_a_joint_parent
pass=0
for i in $(seq 1 "$N"); do
    out=$(t "$W")
    if grep -q 'test result: ok. 1 passed' <<<"$out"; then pass=$((pass + 1)); fi
    [ "$i" = 1 ] && grep -E 'F-O4|panicked|test result' <<<"$out"
done
echo "F-O4 witness: $pass/$N runs committed two entries at one index"
patch -p1 < "$HERE/f_o4_fix.patch"
F_O4_FIXED=1 t "$W" | grep -E 'F-O4|panicked|test result'
