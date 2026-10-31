#!/usr/bin/env bash
# N1 (contract-audit.md §6.1): an Engine unit test on upstream openraft. A follower with an uncommitted
# higher-term tail installs a lower-term snapshot that reaches past its last index; LogIdList::purge's
# `debug_assert!(Some(upto) > self.last())` fails in debug builds. Runs the test in debug, then in release.
# Usage: scripts/bench/openraft/witness/upstream/run_n1.sh UPSTREAM_SRC [WORK_DIR]
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../../../../.." && pwd)"
HERE="$ROOT/scripts/bench/openraft/witness/upstream"
SRC="$1"
WORK="${2:-${TMPDIR:-/tmp}/openraft_witness_n1}"
TC="${TC:-/tmp/verus-test/rustup/toolchains/1.99.1-x86_64-unknown-linux-gnu/bin}"
export RUSTUP_HOME="${RUSTUP_HOME:-/tmp/verus-test/rustup}" RUSTUP_AUTO_INSTALL=0
export CARGO_HOME="${CARGO_HOME:-$WORK/cargohome}" RUSTC="$TC/rustc" RUSTDOC="$TC/rustdoc" PATH="$TC:$PATH"
rm -rf "$WORK/openraft" && mkdir -p "$WORK" && cp -r "$SRC" "$WORK/openraft"
cd "$WORK/openraft"
rm -rf target
echo "upstream at $(git rev-parse --short HEAD 2>/dev/null || echo unknown)"
echo "${TC##*/toolchains/}" | sed 's#-x86_64.*##; s#/bin##' > rust-toolchain
rm -f rust-toolchain.toml
patch -p1 < "$HERE/n1_install_snapshot_test.patch"
T=engine::handler::following_handler::install_snapshot_test::test_install_snapshot_beyond_higher_term_uncommitted_tail
echo "== debug"
"$TC/cargo" test -p openraft --lib "$T" -- --exact 2>&1 | grep -E 'panicked|assertion|test result|^error' || true
echo "== release"
"$TC/cargo" test --release -p openraft --lib "$T" -- --exact 2>&1 | grep -E 'panicked|assertion|test result|^error' || true
