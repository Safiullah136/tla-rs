#!/usr/bin/env bash
# [F-O2] Witness on upstream openraft (the pinned copy in third_party/openraft): a restored leader reuses the log id
# of an entry it lost in the crash; the state machines diverge. Copies the pinned tree to a scratch directory, adds the
# memstore's lossy mode (the only scaffolding: a delayed flush and a crash that drops unflushed entries) and the test,
# and runs the witness and its control (leader restore off).
# Usage: scripts/bench/openraft/witness/run.sh [WORK_DIR]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../../.." && pwd)"
HERE="$ROOT/scripts/bench/openraft/witness"
WORK="${1:-${TMPDIR:-/tmp}/openraft_witness}"
TC="${TC:-/tmp/verus-test/rustup/toolchains/1.98.1-x86_64-unknown-linux-gnu/bin}"
export RUSTUP_HOME="${RUSTUP_HOME:-/tmp/verus-test/rustup}" RUSTUP_AUTO_INSTALL=0
export CARGO_HOME="${CARGO_HOME:-$WORK/cargohome}" RUSTC="$TC/rustc" RUSTDOC="$TC/rustdoc" PATH="$TC:$PATH"
rm -rf "$WORK/openraft" && mkdir -p "$WORK" && cp -r "$ROOT/third_party/openraft" "$WORK/openraft"
cd "$WORK/openraft"
rm -rf target
echo "${TC##*/toolchains/}" | sed 's#-x86_64.*##; s#/bin##' > rust-toolchain
patch -p1 < "$HERE/memstore_lossy.patch"
cp "$HERE/t90_f_o2_leader_restore_reuses_log_id.rs" tests/tests/life_cycle/
echo 'mod t90_f_o2_leader_restore_reuses_log_id;' >> tests/tests/life_cycle/main.rs
"$TC/cargo" test -p tests --test life_cycle f_o2 -- --nocapture 2>&1 | grep -E 'F-O2|test result|test .* \.\.\.'
