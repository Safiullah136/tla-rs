#!/usr/bin/env bash
# A13 F2 acceptance check: the audit's deliberately wrong local read output
# (`read-output-mutation.patch`, ReadState.index set to 0) must FAIL to verify.
# The patch is applied to a temporary copy of `src/`; the repository is untouched.
# Usage: read_mutation.sh
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../../.." && pwd)"
VERUS="${VERUS:-$HOME/.local/verus-shim/verus-0927}"
TMP="$(mktemp -d "${TMPDIR:-/tmp}/read-mutation.XXXXXX")"
trap 'rm -rf "$TMP"' EXIT
cp -a "$ROOT/src" "$TMP/src"
patch -s -d "$TMP" -p1 < "$ROOT/scripts/bench/raftrs/audit_20260930/read-output-mutation.patch"
if "$VERUS" "$TMP/src/lib.rs" --crate-type=dylib --verify-only-module ports::raftrs::raft \
        --verify-function handle_ready_read_index --num-threads 4 > "$TMP/out.log" 2>&1; then
    echo "FAIL: the mutated read output still verifies"; exit 1
fi
if grep -q "postcondition not satisfied" "$TMP/out.log"; then
    echo "PASS: the mutated read output is rejected (postcondition not satisfied)"
else
    echo "FAIL: verification failed for another reason:"; grep -E "^error" "$TMP/out.log" | head; exit 1
fi
