#!/usr/bin/env bash
# Negative controls for the storage channel's entries in the OpenRaft port (docs/ghost-log/openraft/coupling.md 2.20,
# OCH-5): each control changes the code, or a definition the proof reads, and verifies the one function that must fail.
#   scripts/openraft_store_entries_negative_controls.sh <verus>
# 1. A membership entry's view takes the payload's uninterpreted value again (`ent_view`), not the 0 the leader records:
#    `lemma_stored_held` must fail (the stored entry is not what the log holds).
# 2. The leader's handler does not keep that the entries carry the payloads handed in (loop invariant dropped):
#    `LeaderHandler::leader_append_entries` must fail (`batch_stored`).
# 3. The batch need not start right past the log (premise dropped from `lemma_stored_held`): it must fail.
# 4. The write step records a batch other than the one it stored (the spec entries of an empty batch):
#    `CoreProtocol::write_entries` must fail.
# The follower's side:
# 5. `lemma_follower_held` without the premise that the log holds the suffix: it must fail.
# 6. The follower's step does not use the handler's append (the lemma's call dropped): `Engine::append_entries` must fail.
# Not a control: "the accept holds every entry of the request, not only those from the first conflict on" was tried
# at the step (`Engine::ghost_ae_accept`) and at the lemma (`Engine::lemma_acc_held`); both runs ended at the resource
# limit, which is no verdict, so it is not listed.
# The application's requests (OCH-6, coupling.md 2.21):
# 7. `write_entries` does not record the payloads handed in: `CoreProtocol::write_entries` must fail.
# 8. `write_entries` claims the log grew by the payloads' entries at the next term: it must fail.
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
control "a membership entry's view takes the payload's value" src/ports/openraft/coupling/follow.rs \
    'value: if e.payload is Membership { 0int } else { payload_value(e.payload) }' \
    'value: payload_value(e.payload)' \
    "lemma_stored_held" ports::openraft::coupling::stream
control "the entries need not carry the payloads" src/ports/openraft/engine/handler/leader_handler/mod.rs \
    '                forall|k: int| 0 <= k < entries@.len() ==> (#[trigger] entries@[k]).payload == ps[k],   // [OCH-5] the entries carry the payloads
' '' "LeaderHandler::leader_append_entries" ports::openraft::engine::handler::leader_handler
control "the batch need not start right past the log" src/ports/openraft/coupling/stream.rs \
    '        first as int == log0.len() + 1,
' '' "lemma_stored_held" ports::openraft::coupling::stream
control "the step's lemma is told another batch" src/ports/openraft/core/protocol.rs \
    '                log_ids.committed_leader_id, log_ids.first, ps);' \
    '                log_ids.committed_leader_id, log_ids.first, ps.drop_last());' \
    "CoreProtocol::write_entries" ports::openraft::core::protocol
control "the log need not hold the suffix" src/ports/openraft/coupling/stream.rs \
    '        forall|i: int| #![trigger es[i]] fc <= i < es.len() ==> held_entry(st, es[i]),
' '' "lemma_follower_held" ports::openraft::coupling::stream
control "the follower's step does not use the handler's append" src/ports/openraft/engine/engine_impl.rs \
    '                crate::ports::openraft::coupling::stream::lemma_follower_held(self.state, g, es, fc);
' '' "Engine::append_entries" ports::openraft::engine::engine_impl
control "write_entries does not record the request" src/ports/openraft/core/protocol.rs \
    '        self.engine.output.take_requests(Ghost(payloads@));   // [port, OCH-6] the request wrapper: the write\'s payloads join the request record
' '' "CoreProtocol::write_entries" ports::openraft::core::protocol
control "the log grew by the payloads at another term" src/ports/openraft/core/protocol.rs \
    '+ crate::ports::openraft::coupling::leader::batch_entries(crate::protocol::RaftOR::ghost_log::replay(old(self).engine.state.glog()).current_term, old(self).engine.state.universe(), payloads@),' \
    '+ crate::ports::openraft::coupling::leader::batch_entries(crate::protocol::RaftOR::ghost_log::replay(old(self).engine.state.glog()).current_term + 1, old(self).engine.state.universe(), payloads@),' \
    "CoreProtocol::write_entries" ports::openraft::core::protocol
exit $rc
