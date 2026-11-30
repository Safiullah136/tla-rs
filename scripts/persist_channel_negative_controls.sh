#!/usr/bin/env bash
# Negative controls for the persistence channel of the raft-rs port (docs/ghost-log/raftrs/roadmap.md A26-3a): each
# control changes the code, or a fact about the code the proof reads, and verifies the one function that must fail.
#   scripts/persist_channel_negative_controls.sh <verus>
# 1. `ready` hands out the previous hard state instead of the current one: `RawNode::ready` must fail (the hard
#    state crossing is not the replay's).
# 2. `advance_append` hands out the previous commit index: `RawNode::advance_append` must fail.
# 3. The unstable window's entries need not sit at consecutive indices (clause dropped from `Unstable::wf`): what a
#    Ready hands out is then not known to be the log's tail, `lemma_ready_persist_reads` must fail.
# 4. The hard state's commit is read from the applied index (`spec_hard_state`): `lemma_ready_persist_reads` must fail.
# 5. (A26-3b) The store need not hold the handed-out entries' terms (clause dropped from `store_holds`):
#    `RawNode::lemma_storage_of_record` must fail.
# 6. (A26-3b) The pending window need not be the handed-out entries (clause dropped from `handed_window`):
#    `RawNode::lemma_storage_of_record` must fail.
# 7. (A26-3b) The certificate's state need not be the replay's (clause dropped from `handed_cert`):
#    `RawNode::lemma_restart_of_record` must fail.
# 8. (A26-3b) The store may end anywhere (the premise on its last index dropped from `lemma_restart_of_record`):
#    `RawNode::lemma_restart_of_record` must fail.
# 9. (A26-3b) A report may join the record with no `Persisted` mark of its number (premise dropped from
#    `report_in`): `RawNode::report_in` must fail.
# 10. (A26-3b) `on_persist_ready` does not record the report: `RawNode::on_persist_ready` must fail.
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
R=src/ports/raftrs/raw_node.rs
control "ready hands out the previous hard state" $R \
    '            rd.hs = Some(hs);' '            rd.hs = Some(self.prev_hs);' "RawNode::ready" ports::raftrs::raw_node
control "advance_append hands out the previous commit index" $R \
    '            light_rd.commit_index = Some(hard_state.commit);' '            light_rd.commit_index = Some(self.prev_hs.commit);' "RawNode::advance_append" ports::raftrs::raw_node
control "the unstable entries need not be consecutive" src/ports/raftrs/log_unstable.rs \
    '        &&& forall|i: int| 0 <= i < self.entries.len() ==> #[trigger] self.entries[i].index == self.offset + i
' '' "lemma_ready_persist_reads" ports::raftrs::raw_node
control "the hard state's commit is the applied index" src/ports/raftrs/raft.rs \
    '        HardState { term: self.r.term, vote: self.r.vote, commit: self.r.raft_log.committed }' \
    '        HardState { term: self.r.term, vote: self.r.vote, commit: self.r.raft_log.applied }' \
    "lemma_ready_persist_reads" ports::raftrs::raw_node
control "the store need not hold the handed-out terms" src/ports/raftrs/surface/bindings.rs \
    '            &&& store.spec_entry_term(e.index as int) == e.term as int
' '' "RawNode::lemma_storage_of_record" ports::raftrs::raw_node
control "the window need not be what was handed out" $R \
    '        &&& win == d.last().entries
' '' "RawNode::lemma_storage_of_record" ports::raftrs::raw_node
control "the certificate's state need not be the replay's" $R \
    '        &&& k.view == v
' '' "RawNode::lemma_restart_of_record" ports::raftrs::raw_node
control "the store may end anywhere" $R \
    '            self.stored@@.last().entries.len() > 0 ==>
                self.raft.r.raft_log.store.spec_last_index() == self.stored@@.last().entries.last().index,
        ensures
            Self::store_log_agrees' '        ensures
            Self::store_log_agrees' "RawNode::lemma_restart_of_record" ports::raftrs::raw_node
control "a report joins the record without its mark" $R \
    '            old(self).raft.log@@.last() == crate::ports::raftrs::certs::persisted_mark_of(n),
' '' "RawNode::report_in" ports::raftrs::raw_node
control "on_persist_ready does not record the report" $R \
    '        self.report_in(number); // [A26-3b] the report crosses, at its mark
' '' "RawNode::on_persist_ready" ports::raftrs::raw_node
exit $rc
