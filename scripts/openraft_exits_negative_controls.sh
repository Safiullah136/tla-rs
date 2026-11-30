#!/usr/bin/env bash
# Negative controls for the exits of the replies in the OpenRaft port (docs/ghost-log/openraft/coupling.md 2.25,
# OCH-10 and OCH-11): each control changes the code, or a definition the proof reads, and verifies the one function
# that must fail.
#   scripts/openraft_exits_negative_controls.sh <verus>
# 1. The reply binding has no case for a Pre-Vote reply (as before OCH-11): `Node::pre_vote_request` must fail.
# 2. The vote reply is queued with no condition (not held for the vote's flush): `Node::vote_request` must fail
#    (the reply may still be owed by a ticket, not in the raw history).
# 3. [OCH-12] The invariant does not hold quietness (as before OCH-12): `Engine::theorem_respond_release`, which
#    says a taken reply is in the raw history in every state of the invariant, must fail.
# 4. Taking replies is said to keep the whole log-io queue: `Node::take_satisfied_responds` must fail.
set -uo pipefail
verus=$1
cd "$(dirname "$0")/.."
rc=0
control() {   # name, file, text to replace, replacement, function expected to fail, its module
    name=$1; f=$2; old=$3; new=$4; want=$5; mod=$6
    [ -z "$(git status --porcelain "$f")" ] || { echo "$f has changes: commit them first" >&2; exit 2; }
    python3 - "$f" "$old" "$new" <<'PY' || { echo "NOT APPLIED: $name"; rc=1; return; }
import sys
p, old, new = sys.argv[1:4]
s = open(p).read()
assert s.count(old) == 1, (old, s.count(old))
open(p, 'w').write(s.replace(old, new))
PY
    out=$(timeout 1500 "$verus" --crate-type=dylib src/lib.rs --triggers-mode silent --verify-only-module "$mod" --verify-function "$want" 2>&1); st=$?
    git checkout -q "$f"
    if [ $st -eq 124 ]; then
        echo "NO VERDICT (timeout): $name"; rc=1
    elif echo "$out" | grep -q "verification results::.* [1-9][0-9]* errors" \
        && echo "$out" | grep -qE "^error: (assertion failed|precondition not satisfied|postcondition not satisfied)"; then
        # a definite failure in the named function (a resource limit alone would be no verdict)
        echo "rejected: $name ($want fails)"
    else
        echo "ACCEPTED: $name"; echo "$out" | grep "verification results\|^error" | head; rc=1
    fi
}
V=src/ports/openraft/coupling/view.rs
N=src/ports/openraft/core/node.rs
control "the reply binding has no Pre-Vote case" $V \
    '                || (when is None && recorded(crate::ports::openraft::coupling::tickets::view(tl), prevote_resp_view(u, vs.value))),' \
    '                ,' \
    "Node::pre_vote_request" ports::openraft::core::node
control "the vote reply is queued with no condition" $N \
    '            when: condition,' '            when: None,' \
    "Node::vote_request" ports::openraft::core::node
control "the invariant does not hold quietness" src/ports/openraft/coupling/gstate.rs \
    '        &&& self.log_ok0()
        // [OCH-12] quiet: nothing closable is open, and what the flushed io releases is recorded. Every ticket
        // operation leaves it; here, so that every step carries it
        &&& self.quiet()' \
    '        &&& self.log_ok0()' \
    "Engine::theorem_respond_release" ports::openraft::coupling::view
control "taking replies keeps the whole queue" $N \
    '            self@.engine.output.pending_responds.on_log_io@ == old(self)@.engine.output.pending_responds.on_log_io@.skip(r.0@.len() as int),' \
    '            r.0@.len() > 0 ==> self@.engine.output.pending_responds.on_log_io@ == old(self)@.engine.output.pending_responds.on_log_io@,' \
    "Node::take_satisfied_responds" ports::openraft::core::node
exit $rc
