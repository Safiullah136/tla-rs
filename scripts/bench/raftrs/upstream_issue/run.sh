#!/bin/bash
# Runs the tests of the raft-rs issue drafts (reports/upstream-drafts/raftrs/) on upstream raft-rs.
#
# Clones tikv/raft-rs at the commit below (master on 2026-11-01), copies each test file of this
# directory into the checkout's tests/ directory as an integration test of the `raft` crate, and runs
# it. Nothing in raft-rs's own code is changed. Each test's output goes to $WORK/<test>.log.
#
#   WORK  where the checkout, the target directory and the logs go (default: $HOME/raftrs-issue-tests)
#   TC    the rustup toolchain                                  (default: stable)
#
#   run.sh                 all tests
#   run.sh <name> ...      only these (file names without .rs)
set -uo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
COMMIT=ad13f3d90780f53aea2488c6a4b76c0d334bf136
WORK="${WORK:-$HOME/raftrs-issue-tests}"
TC="${TC:-stable}"
SRC="$WORK/raft-rs"

if [ ! -d "$SRC/.git" ]; then
  mkdir -p "$WORK"
  git init -q "$SRC"
  git -C "$SRC" remote add origin https://github.com/tikv/raft-rs.git
  git -C "$SRC" fetch -q --depth 1 origin "$COMMIT" || exit 1
  git -C "$SRC" checkout -q FETCH_HEAD || exit 1
fi
[ "$(git -C "$SRC" rev-parse HEAD)" = "$COMMIT" ] || { echo "$SRC is not at $COMMIT" >&2; exit 1; }

export RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}"
TC_BIN="$RUSTUP_HOME/toolchains/$TC-x86_64-unknown-linux-gnu/bin"
[ -x "$TC_BIN/cargo" ] || { echo "toolchain $TC missing under $RUSTUP_HOME" >&2; exit 1; }
export PATH="$TC_BIN:$PATH"
export CARGO_TARGET_DIR="$WORK/target"

if [ $# -gt 0 ]; then
  TESTS=("$@")
else
  TESTS=()
  for f in "$HERE"/*.rs; do TESTS+=("$(basename "$f" .rs)"); done
fi

mkdir -p "$SRC/tests"
status=0
summary=()
for t in "${TESTS[@]}"; do
  cp "$HERE/$t.rs" "$SRC/tests/$t.rs"
  echo "== $t"
  (cd "$SRC" && cargo test --test "$t" -- --nocapture --test-threads=1) >"$WORK/$t.log" 2>&1
  rc=$?
  grep -E "^test |panicked at|^panic: |read states|^control:|test result" "$WORK/$t.log" | sed 's/^/  /'
  if [ $rc -eq 0 ]; then summary+=("pass  $t"); else summary+=("FAIL  $t (see $WORK/$t.log)"); status=1; fi
done
echo
printf '%s\n' "${summary[@]}"
echo "commit $(git -C "$SRC" rev-parse --short HEAD), $(rustc --version)"
exit $status
