#!/usr/bin/env bash
# Negative controls for the compaction lemmas of the raft-rs port (src/ports/raftrs/compact.rs,
# src/protocol/Raft/committed_prefix.rs; docs/ghost-log/raftrs/roadmap.md A23): each control weakens one
# definition a lemma reads and verifies the module that holds the lemma; Verus must reject the named lemma.
#   scripts/compact_negative_controls.sh <verus>
# F2, the view does not move at a compaction (`lemma_compact_keeps_view`, `theorem_compact_keeps_wf`):
# 1. A compaction may change an entry it keeps: the "what is still stored reads as before" clause dropped from
#    `store_compacted`. The view above the new floor reads the store: the lemma must fail.
# 2. A compaction may change the term at the store's snapshot position: that clause dropped. The view reads that
#    one term from the store below the floor: the lemma must fail.
# 3. The host may compact one past its persisted commit index: `compact_host_ok`'s second bound loosened by one.
#    The commit's entry is then neither stored nor the snapshot's (`store_hs_core_ok`): the theorem must fail.
# 4. The host may compact past what it applied: `compact_host_ok`'s first bound dropped. A configuration entry
#    not yet applied may then sit below the window (the gate's confs-applied row): the theorem must fail.
# F3, no call rewrites a compacted position (`theorem_step_keeps_compacted`, `lemma_action_keeps_committed`):
# 5. The floor counts one position the node still holds (`compacted_floor` one higher). That position need not
#    be committed: the theorem must fail.
# 6. The follower's append may truncate below the commit index: `truncate_ok` made `true`. The action lemma
#    must fail (this is the local guard the whole of F3 rests on).
# A23-3, compaction in the run theorem (`lemma_host_then_call`, `theorem_exec_raftrs_compact`):
# 7. Between calls the host may compact with no bounds (`compact_host_ok` dropped from `rn_host`): the call after
#    it does not start from a node with the invariant, `lemma_host_then_call` must fail.
set -uo pipefail
verus=$1
cd "$(dirname "$0")/.."
rc=0
control() {   # name, file, text to replace, replacement, lemma expected to fail, its module
    name=$1; f=$2; old=$3; new=$4; want=$5; shift 5
    [ -z "$(git status --porcelain "$f")" ] || { echo "$f has changes: commit them first" >&2; exit 2; }
    python3 - "$f" "$old" "$new" <<'PY' || { echo "NOT APPLIED: $name"; rc=1; return; }
import sys
p, old, new = sys.argv[1:4]
s = open(p).read()
assert s.count(old) == 1, (old, s.count(old))
open(p, 'w').write(s.replace(old, new))
PY
    # only the named lemma is verified, so an error is an error in it
    out=$(timeout 1500 "$verus" --crate-type=dylib src/lib.rs --triggers-mode silent --verify-only-module "$1" --verify-function "$want" 2>&1); st=$?
    git checkout -q "$f"
    if [ $st -eq 124 ]; then
        echo "NO VERDICT (timeout): $name"; rc=1
    elif echo "$out" | grep -q "verification results:: 0 verified, 1 errors"; then
        echo "rejected: $name ($want fails)"
    else
        echo "ACCEPTED: $name"; echo "$out" | grep "verification results\|^error" | head; rc=1
    fi
}
control "a compaction may change a kept entry" src/ports/raftrs/storage.rs \
    '    &&& forall|idx: int| t.spec_first_index() <= idx <= t.spec_last_index() ==>
            #[trigger] t.spec_entry_term(idx) == s.spec_entry_term(idx)
            && t.spec_entry_data(idx) == s.spec_entry_data(idx)
            && t.spec_entry_type(idx) == s.spec_entry_type(idx)
' '' "lemma_compact_keeps_view" ports::raftrs::compact
control "a compaction may change the snapshot position's term" src/ports/raftrs/storage.rs \
    '    &&& t.spec_entry_term(t.spec_snapshot_index()) == s.spec_entry_term(s.spec_snapshot_index())
' '' "lemma_compact_keeps_view" ports::raftrs::compact
control "the host may compact one past the persisted commit index" src/ports/raftrs/compact.rs \
    '        &&& f <= a.r.raft_log.store.spec_hard_state().commit' \
    '        &&& f - 1 <= a.r.raft_log.store.spec_hard_state().commit' \
    "theorem_compact_keeps_wf" ports::raftrs::compact
control "the host may compact past what it applied" src/ports/raftrs/compact.rs \
    '        &&& f <= a.r.raft_log.applied
' '' "theorem_compact_keeps_wf" ports::raftrs::compact
control "the floor counts a held position" src/ports/raftrs/raft_log.rs \
    'if self.unstable.snapshot is Some { 0 } else { self.store.spec_first_index() - 1 }' \
    'if self.unstable.snapshot is Some { 0 } else { self.store.spec_first_index() }' \
    "theorem_step_keeps_compacted" ports::raftrs::compact
control "the follower may truncate below the commit index" src/protocol/Raft/raft.rs \
    '        (ae_has_entry && ae_prev_index < s.log.len()
            && s.log[ae_prev_index].term != ae_entry_term)
        ==> ae_prev_index >= s.commit_index' \
    '        true' \
    "lemma_action_keeps_committed" protocol::Raft::committed_prefix
control "the host may compact with no bounds between calls" src/ports/raftrs/compact.rs \
    '    b == a || (node_compacted(a, b) && compact_host_ok(a.raft, b.raft))' \
    '    b == a || node_compacted(a, b)' \
    "lemma_host_then_call" ports::raftrs::compact
exit $rc
