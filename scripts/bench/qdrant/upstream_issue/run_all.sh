#!/usr/bin/env bash
# [QD6 issue drafts] Run the drafts' tests on Qdrant `dev` (REV, default origin/dev) as it is, then with the E1c
# patch (fixes/e1c.patch). The tests are appended to tests/ops/transfer.rs, the only change besides the patch.
#   run_all.sh [REV]
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$HERE/../../../.." && pwd)"; REV="${1:-origin/dev}"
D=/dev/shm/zihao-qdrant; T="$D/tree-dev"; Q="$ROOT/third_party/qdrant"
git -C "$Q" fetch -q origin dev
[ -d "$T" ] || git -C "$Q" worktree add -q --detach "$T" "$REV"
git -C "$T" checkout -q --detach "$REV"; git -C "$T" checkout -q -- .
[ -d "$D/target-dev" ] || cp -r "$D/target-pin" "$D/target-dev"
source "$ROOT/scripts/bench/qdrant/env.sh"; export CARGO_TARGET_DIR="$D/target-dev"
F=lib/storage/src/content_manager/consensus_state_machine/tests/ops/transfer.rs
TESTS="deactivating_transfer_destination_is_replay_safe removing_transfer_source_keeps_an_active_replica deactivating_transfer_source_keeps_an_active_replica aborting_transfer_keeps_an_active_replica second_start_under_registered_name_is_one_record deactivating_transfer_source_is_replay_safe start_to_destination_in_transfer_state_is_replay_safe"
run() {
  echo "== $1 (qdrant $(git -C "$T" rev-parse --short HEAD))"
  for t in $TESTS; do
    r=$(cd "$T" && cargo test -q -p storage --lib "$t" -- --nocapture 2>&1 | grep -E "^test result" | head -1 || true)
    echo "$t: ${r:-no result}"
  done
}
cat "$HERE"/0*.rs >> "$T/$F"
run "dev"
(cd "$T" && git apply "$ROOT/scripts/bench/qdrant/fixes/e1c.patch")
run "dev + fixes/e1c.patch"
(cd "$T" && cargo test -q -p storage --lib consensus_state_machine 2>&1 | grep -E "^test result|FAILED" | head -12)
