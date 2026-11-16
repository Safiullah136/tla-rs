#!/usr/bin/env bash
# [QD1-1] E1 (#10894): run Qdrant's replay proptest with its exemptions switchable (replay-exemptions.patch, test
# code only), on an experiment tree of the pinned checkout. MODE: guard (the replica-guard exemption off),
# diverge (the non-idempotent-operation exemption off), both, none. CASES: proptest cases.
#   run.sh MODE CASES [TREE]
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"; ROOT="$(cd "$HERE/../../../.." && pwd)"
MODE="$1"; CASES="$2"; T="${3:-/dev/shm/zihao-qdrant/tree-e1}"
Q="$ROOT/third_party/qdrant"; [ -d "$Q/.git" ] || "$ROOT/scripts/fetch_qdrant.sh"
F=lib/storage/src/content_manager/consensus_state_machine/tests/replay.rs
[ -d "$T" ] || git -C "$Q" worktree add -q --detach "$T" "$(sed -n 's/^commit=//p' "$ROOT/third_party/qdrant.lock")"
git -C "$T" checkout -q -- "$F" && git -C "$T" apply "$HERE/replay-exemptions.patch"
source "$ROOT/scripts/bench/qdrant/env.sh"
case "$MODE" in
  guard)   unset E1_KEEP_GUARD_EXEMPTION; unset E1_NO_DIVERGE_EXEMPTION ;;
  diverge) export E1_KEEP_GUARD_EXEMPTION=1 E1_NO_DIVERGE_EXEMPTION=1 ;;
  both)    unset E1_KEEP_GUARD_EXEMPTION; export E1_NO_DIVERGE_EXEMPTION=1 ;;
  none)    export E1_KEEP_GUARD_EXEMPTION=1; unset E1_NO_DIVERGE_EXEMPTION ;;
esac
rm -rf "$T/lib/storage/proptest-regressions"
echo "== E1 mode=$MODE cases=$CASES tree=$(git -C "$T" rev-parse --short HEAD)"
(cd "$T" && PROPTEST_CASES="$CASES" cargo test -q -p storage --lib replay_after_crash_converges -- --nocapture 2>&1) \
  | grep -vE "^E1 guard exemption would apply" | grep -vE "^\s*(Compiling|Downloaded|Downloading)" | tail -40
ls "$T/lib/storage/proptest-regressions" 2>/dev/null && cat "$T"/lib/storage/proptest-regressions/*/*/*.txt 2>/dev/null | tail -5 || true
