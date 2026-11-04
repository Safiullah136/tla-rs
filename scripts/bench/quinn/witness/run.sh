#!/usr/bin/env bash
# [quinn phase 1] Run one witness test against an unmodified quinn revision: a git worktree of third_party/quinn at REV,
# the test file's body appended to `connection/streams/state.rs`'s `mod tests` (the only change), then
# `cargo test -p quinn-proto --lib TEST -- --nocapture`. The revision's own Cargo.lock is used if it has one.
#   run.sh REV TESTFILE TESTNAME      (REV: a tag of third_party/quinn.lock, or the pin)
#   WITNESS_CARGO_FLAGS=--release run.sh ...   (a build without overflow checks)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$HERE/../../../.." && pwd)"
REV="$1"; TEST="$(cd "$(dirname "$2")" && pwd)/$(basename "$2")"; NAME="$3"
Q="$ROOT/third_party/quinn"; [ -d "$Q/.git" ] || "$ROOT/scripts/fetch_quinn.sh"
OUT="${WITNESS_OUT:-$HERE/../out}"; mkdir -p "$OUT"
W="$OUT/tree-$(git -C "$Q" rev-parse --short "$REV^{commit}")"
if [ ! -d "$W" ]; then git -C "$Q" worktree add -q --detach "$W" "$REV"; fi
git -C "$W" checkout -q -- quinn-proto/src/connection/streams/state.rs   # the revision's file, before appending
F="$W/quinn-proto/src/connection/streams/state.rs"
python3 - "$F" "$TEST" <<'PY'
import sys
f, t = sys.argv[1], sys.argv[2]
s = open(f).read().rstrip()
assert s.endswith("}"), "state.rs must end with the tests module"
open(f, "w").write(s[:-1] + "\n    // ---- witness (appended) ----\n" + open(t).read() + "}\n")
PY
export RUSTUP_HOME=/tmp/verus-test/rustup RUSTUP_TOOLCHAIN=1.98.1-x86_64-unknown-linux-gnu
export CARGO_HOME="${QUINN_CARGO_HOME:-$OUT/cargo-home}" CARGO_TARGET_DIR="$W/target"
export PATH="$RUSTUP_HOME/toolchains/$RUSTUP_TOOLCHAIN/bin:$PATH"
echo "== $REV ($(git -C "$W" rev-parse --short HEAD)) $NAME"
(cd "$W" && cargo test -q ${WITNESS_CARGO_FLAGS:-} -p quinn-proto --lib "$NAME" -- --nocapture 2>&1) | grep -vE "^\s*(Compiling|Downloaded|Downloading)" | tail -25
