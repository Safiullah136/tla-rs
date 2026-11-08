#!/usr/bin/env bash
# [QD1-6] Run one witness test against the pinned Qdrant: an experiment tree of third_party/qdrant at the pin, the
# test file appended to a CSM test module (the only change), then `cargo test -p storage --lib NAME --nocapture`.
#   run.sh TESTFILE NAME [MODULE]   (MODULE: a file under consensus_state_machine/tests/, default ops/update_collection.rs)
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$HERE/../../../.." && pwd)"
TEST="$(cd "$(dirname "$1")" && pwd)/$(basename "$1")"; NAME="$2"; MOD="${3:-ops/update_collection.rs}"
Q="$ROOT/third_party/qdrant"; [ -d "$Q/.git" ] || "$ROOT/scripts/fetch_qdrant.sh"
PIN="$(sed -n 's/^commit=//p' "$ROOT/third_party/qdrant.lock")"
T="${WITNESS_TREE:-/dev/shm/zihao-qdrant/tree-witness}"
[ -d "$T" ] || git -C "$Q" worktree add -q --detach "$T" "$PIN"
F="lib/storage/src/content_manager/consensus_state_machine/tests/$MOD"
git -C "$T" checkout -q -- lib/storage && cat "$TEST" >> "$T/$F"
source "$ROOT/scripts/bench/qdrant/env.sh"
echo "== qdrant $(git -C "$T" rev-parse --short HEAD) $NAME (appended to tests/$MOD)"
(cd "$T" && cargo test -q -p storage --lib "$NAME" -- --nocapture 2>&1) | grep -vE "^\s*(Compiling|Downloaded|Downloading)" | tail -25
