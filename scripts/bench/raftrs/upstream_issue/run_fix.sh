#!/bin/bash
# Checks a fix patch of the raft-rs issue drafts on upstream raft-rs.
#
# Uses the checkout run.sh made ($WORK/raft-rs, at the commit below), adds a worktree for the patch, applies
# it, and runs (1) raft-rs's own test suite, `cargo test --all`, and (2) the named regression tests of
# fixed/, which assert the behaviour the fix is meant to give. The script fails when the patch does not
# apply, the suite fails, or any regression test fails (to build or to pass). Logs go to $WORK/fix-<patch>/.
#
#   run_fix.sh <patch file> [fixed/ test name ...]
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

status=$suite
mkdir -p "$TREE/tests"
for t in "$@"; do
  cp "$HERE/fixed/$t.rs" "$TREE/tests/$t.rs"
  (cd "$TREE" && cargo test --test "$t" -- --nocapture --test-threads=1) >"$OUT/$t.log" 2>&1
  rc=$?
  echo "== regression test $t: $([ $rc -eq 0 ] && echo pass || echo FAIL)"
  grep -E "^test |panicked at|read states|^control:|test result|error(\[|:)" "$OUT/$t.log" | sed 's/^/  /'
  [ $rc -eq 0 ] || status=1
done
echo "== $NAME: $([ $status -eq 0 ] && echo PASS || echo FAIL)"
exit $status
