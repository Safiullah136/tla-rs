#!/bin/bash
# TiKV witness for raft-rs Finding 9 (docs/ghost-log/raftrs/findings.md, "Exposure in TiKV").
#
# Clones TiKV at the analysed commit, registers test_read_index_ctx_reuse.rs as a module of TiKV's
# integration tests (tests/integrations/raftstore/), builds them and runs the witness and its control.
# Nothing in TiKV's own code is changed.
#
#   SRC   where the TiKV checkout goes        (default: $HOME/tikv-witness/tikv)
#   WORK  CARGO_HOME and the target directory (default: /dev/shm/tikv-witness; tmpfs, because cargo on
#         NFS is very slow; the build needs about 15 GB)
#   REPEAT how many times to run each test     (default: 3)
#
# Requirements found on our machine (Ubuntu 24.04): rustup (the toolchain TiKV pins is installed),
# cmake, protoc, gcc-11/g++-11. gcc 13 fails on the abseil bundled with grpcio-sys, and the C++
# dependencies must all be built with the same compiler (mixing gives undefined RocksDB symbols).
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
COMMIT=c61d92c26a4d96a575386f5e32179550556e2c29
TOOLCHAIN=nightly-2026-01-30
SRC="${SRC:-$HOME/tikv-witness/tikv}"
WORK="${WORK:-/dev/shm/tikv-witness}"
REPEAT="${REPEAT:-3}"

if [ ! -d "$SRC/.git" ]; then
  git init -q "$SRC"
  git -C "$SRC" remote add origin https://github.com/tikv/tikv.git
  git -C "$SRC" fetch -q --depth 1 origin "$COMMIT"
  git -C "$SRC" checkout -q FETCH_HEAD
fi
[ "$(git -C "$SRC" rev-parse HEAD)" = "$COMMIT" ] || { echo "SRC is not at $COMMIT" >&2; exit 1; }

cp "$HERE/test_read_index_ctx_reuse.rs" "$SRC/tests/integrations/raftstore/"
grep -q '^mod test_read_index_ctx_reuse;' "$SRC/tests/integrations/raftstore/mod.rs" ||
  sed -i 's/^mod test_prevote;$/mod test_prevote;\nmod test_read_index_ctx_reuse;/' \
    "$SRC/tests/integrations/raftstore/mod.rs"

export RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}"
# rustup can exit non-zero after installing (a self-update check); the directory test decides.
rustup toolchain install "$TOOLCHAIN" --profile minimal >/dev/null || true
TC_BIN="$RUSTUP_HOME/toolchains/$TOOLCHAIN-x86_64-unknown-linux-gnu/bin"
[ -x "$TC_BIN/cargo" ] || { echo "toolchain $TOOLCHAIN missing under $RUSTUP_HOME" >&2; exit 1; }
export CARGO_HOME="$WORK/cargo-home" CARGO_TARGET_DIR="$WORK/target"
export PATH="$TC_BIN:$PATH"
export CC=gcc-11 CXX=g++-11
mkdir -p "$CARGO_HOME"

(cd "$SRC" && cargo test -p tests --test integrations --no-run)
BIN=$(ls -t "$CARGO_TARGET_DIR"/debug/deps/integrations-* | grep -v '\.d$' | head -1)

cd "$SRC/tests"
for t in test_reused_read_index_context_answers_stale_read_at_deposed_leader \
         test_without_stale_echo_deposed_leader_answers_no_read; do
  for i in $(seq 1 "$REPEAT"); do
    out=$("$BIN" --exact "raftstore::test_read_index_ctx_reuse::$t" --nocapture 2>&1) || {
      echo "$out" >&2; echo "FAILED: $t (run $i)" >&2; exit 1; }
    echo "$t run $i:"
    echo "$out" | grep -E 'WITNESS|TIMING|CONTROL' | sed 's/^/  /'
  done
done
