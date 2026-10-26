#!/usr/bin/env bash
# [D5] PR #813's stamp scenarios (stamp_scenarios.rs) on the original and on the fork, 1/2/4 workers.
# Usage: stamps.sh ORIG_TIMELY FORK_TIMELY (timely workspaces, as for examples.sh)
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; ORIG="${1:?}"; FORK="${2:?}"
for side in "$ORIG" "$FORK"; do
  cp "$HERE/stamp_scenarios.rs" "$side/timely/tests/stamp_scenarios.rs"
  echo "== $side"
  ( cd "$side/timely" && timeout 1800 cargo test --release --test stamp_scenarios -- --nocapture 2>&1 ) | grep -E "^SCENARIO|^error|panicked|test result"
done
