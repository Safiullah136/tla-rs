#!/bin/bash
# Checks a fix patch of the raft-rs issue drafts on upstream raft-rs.
#
# Uses the checkout run.sh made ($WORK/raft-rs, at the commit below), adds a worktree for the patch, applies
# it, and runs (1) raft-rs's own test suite, `cargo test --all`, and (2) the named issue tests, which assert
# the faulty behaviour and so are expected to FAIL once the fix is in. Logs go to $WORK/fix-<patch>/.
#
#   run_fix.sh <patch file> [issue test name ...]
set -uo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
COMMIT=ad13f3d90780f53aea2488c6a4b76c0d334bf136
WORK="${WORK:-$HOME/raftrs-issue-tests}"
TC="${TC:-stable}"
SRC="$WORK/raft-rs"
PATCH="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"; shift
NAME="$(basename "$PATCH" .patch)"
OUT="$WORK/fix-$NAME"
TREE="$OUT/raft-rs"

[ -d "$SRC/.git" ] || { echo "run run.sh first (it clones $SRC)" >&2; exit 1; }
export RUSTUP_HOME="${RUSTUP_HOME:-$HOME/.rustup}"
export PATH="$RUSTUP_HOME/toolchains/$TC-x86_64-unknown-linux-gnu/bin:$PATH"
export CARGO_TARGET_DIR="$OUT/target"

mkdir -p "$OUT"
if [ ! -d "$TREE" ]; then git -C "$SRC" worktree add -q --detach "$TREE" "$COMMIT" || exit 1; fi
git -C "$TREE" checkout -q -f "$COMMIT" && git -C "$TREE" clean -qfd
git -C "$TREE" apply "$PATCH" || { echo "patch does not apply" >&2; exit 1; }
echo "== $NAME applied on $(git -C "$TREE" rev-parse --short HEAD)"

(cd "$TREE" && cargo test --all) >"$OUT/suite.log" 2>&1
suite=$?
echo "raft-rs suite: $([ $suite -eq 0 ] && echo pass || echo FAIL) ($(grep -c '^test result: ok' "$OUT/suite.log") test binaries ok, $(grep -E '^test result' "$OUT/suite.log" | awk '{p+=$4; f+=$6} END {print p" passed, "f" failed"}'))"

mkdir -p "$TREE/tests"
for t in "$@"; do
  cp "$HERE/$t.rs" "$TREE/tests/$t.rs"
  (cd "$TREE" && cargo test --test "$t" -- --nocapture --test-threads=1) >"$OUT/$t.log" 2>&1
  echo "== issue test $t (expected to fail with the fix):"
  grep -E "^test |panicked at|^panic: |read states|^control:|test result|assertion|did not" "$OUT/$t.log" | sed 's/^/  /'
done
exit $suite
