#!/usr/bin/env bash
# Negative controls for the application channel of the raft-rs port (docs/ghost-log/raftrs/roadmap.md A26-1): each
# control weakens one definition or contract and verifies the one function that must then fail.
#   scripts/app_channel_negative_controls.sh <verus>
# 1. A delivered entry need not be the replay's entry: the content clause dropped from `delivery_reads`. Two nodes'
#    deliveries then need not agree: `theorem_deliveries_agree` must fail.
# 2. A delivered entry need not be committed: the commit bound dropped from `delivery_reads` (entries). An
#    uncommitted entry is not stable across nodes: `theorem_deliveries_agree` must fail.
# 3. A delivery's mark need not sit at a boundary: `fully_closed` dropped from `delivery_at`. The replay there is
#    then no state of the composed behavior: `theorem_deliveries_agree` must fail.
# 4. The log's reader says nothing of what it returns: the content clause dropped from `next_entries_since`'s
#    contract. The entries handed out can then be anything: `gen_light_ready` must fail (the code's side of IOMatch).
# 5. A snapshot delivered need not be the replay's prefix: that clause dropped from `delivery_reads`.
#    `theorem_deliveries_agree` must fail.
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
    # only the named function is verified, so an error is an error in it
    out=$(timeout 1500 "$verus" --crate-type=dylib src/lib.rs --triggers-mode silent --verify-only-module "$mod" --verify-function "$want" 2>&1); st=$?
    git checkout -q "$f"
    if [ $st -eq 124 ]; then
        echo "NO VERDICT (timeout): $name"; rc=1
    elif echo "$out" | grep -q "verification results:: 0 verified, 1 errors"; then
        echo "rejected: $name ($want fails)"
    else
        echo "ACCEPTED: $name"; echo "$out" | grep "verification results\|^error" | head; rc=1
    fi
}
B=src/ports/raftrs/surface/bindings.rs
control "a delivered entry need not be the replay's" $B \
    '            &&& entry_view(u, es[i]) == s.log[es[i].index - 1]
' '' "theorem_deliveries_agree" ports::raftrs_app_bridge
control "a delivered entry need not be committed" $B \
    '            &&& 1 <= (#[trigger] es[i]).index && es[i].index as int <= s.commit_index && es[i].index as int <= s.log.len()' \
    '            &&& 1 <= (#[trigger] es[i]).index && es[i].index as int <= s.log.len()' \
    "theorem_deliveries_agree" ports::raftrs_app_bridge
control "a delivery's mark need not sit at a boundary" $B \
    '    &&& fully_closed(l.take(p)) // a boundary: the replay there is a state of the node'"'"'s run
' '' "theorem_deliveries_agree" ports::raftrs_app_bridge
control "next_entries_since says nothing of its contents" src/ports/raftrs/raft_log.rs \
    '            r is Some ==> forall|i: int| 0 <= i < r.unwrap().len() ==>
                (#[trigger] r.unwrap()@[i]).term as int == self.spec_term_at(r.unwrap()@[i].index as int)
                && r.unwrap()@[i].data@ == self.spec_data_at(r.unwrap()@[i].index as int)
                && r.unwrap()@[i].entry_type == self.spec_type_at(r.unwrap()@[i].index as int),
' '' "RawNode::gen_light_ready" ports::raftrs::raw_node
control "a delivered snapshot need not be the replay's prefix" $B \
    '            &&& sn.prefix@ == s.log.take(sn.spec_metadata().index as int)
' '' "theorem_deliveries_agree" ports::raftrs_app_bridge
exit $rc
