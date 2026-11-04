#!/usr/bin/env bash
# D1/D2 witnesses (docs/ghost-log/delta-rs/findings.md): run commit_witness.rs against an UNMODIFIED
# delta-rs revision. The revision is exported with `git archive` into its own directory (kept, so a
# rerun reuses its build; one target directory per revision). The witness is copied in as a new
# integration test, crates/core/tests/commit_witness.rs; no existing file changes. delta-rs does not
# commit a Cargo.lock: if Cargo.lock.<sha8> exists here it is used, otherwise cargo resolves one and
# it is saved here for the next run.
# Usage: run.sh <delta-rs clone> <revision> [cargo test filter]
#   WORK_ROOT  where revisions are exported (default: $TMPDIR/delta-witness)
#   CARGO      cargo binary (default: the 1.96.0 rustup toolchain; delta-rs pins 1.95.0)
#   RAW=1      print cargo's whole output (compile errors included)
#   FIXED=1    assert the fixed behaviour (DELTA_WITNESS_FIXED): the regression tests of a fixed revision
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
SRC="${1:?delta-rs clone}"
REV="${2:?revision}"
FILTER="${3:-}"
CARGO="${CARGO:-$HOME/.rustup/toolchains/1.96.0-x86_64-unknown-linux-gnu/bin/cargo}"
export PATH="$(dirname "$CARGO"):$PATH"
SHA="$(git -C "$SRC" rev-parse --short=8 "$REV^{commit}")"
WORK="${WORK_ROOT:-${TMPDIR:-/tmp}/delta-witness}/$SHA"
if [ ! -d "$WORK/crates/core" ]; then
  mkdir -p "$WORK"
  git -C "$SRC" archive "$SHA" | tar -x -C "$WORK"
fi
[ -f "$HERE/Cargo.lock.$SHA" ] && cp "$HERE/Cargo.lock.$SHA" "$WORK/Cargo.lock"
cp "$HERE/commit_witness.rs" "$WORK/crates/core/tests/commit_witness.rs"
echo "delta-rs @ $SHA ($REV), $("$CARGO" --version)"
cd "$WORK"
[ -n "${FIXED:-}" ] && export DELTA_WITNESS_FIXED=1
CARGO_TARGET_DIR="$WORK/target" CARGO_PROFILE_DEV_DEBUG=0 \
  "$CARGO" test -p deltalake-core --test commit_witness $FILTER -- --nocapture --test-threads=1 2>&1 |
  if [ -n "${RAW:-}" ]; then cat; else grep -E "^test |WITNESS|\[store\]|writer A|committed at|log v|panicked|assert|test result|^error" || true; fi
[ -f "$HERE/Cargo.lock.$SHA" ] || cp "$WORK/Cargo.lock" "$HERE/Cargo.lock.$SHA"
