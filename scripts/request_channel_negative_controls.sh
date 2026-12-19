#!/usr/bin/env bash
# Negative controls for the application's request channel of the raft-rs port (docs/ghost-log/raftrs/roadmap.md
# A26-4): each control changes the code, or a definition the proof reads, and verifies the one function that must fail.
#   scripts/request_channel_negative_controls.sh <verus>
# 1. The action an appended entry closes is read from the entry's context, not its payload (`prop_label`):
#    `Raft::append_entry` must fail (the value it closes is the payload's).
# 2. `propose` does not record the payload: `RawNode::propose` must fail.
# 3. `read_index` records an empty context: `RawNode::read_index` must fail.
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
control "the closed action reads the entry's context" src/ports/raftrs/surface/bindings.rs \
    'ActionLabel::ClientRequest { value: crate::ports::raftrs::surface::views::entry_value_view(e.entry_type, e.data@) }' \
    'ActionLabel::ClientRequest { value: crate::ports::raftrs::surface::views::entry_value_view(e.entry_type, e.context@) }' \
    "Raft::append_entry" ports::raftrs::raft
control "propose does not record the payload" $R \
    '        self.request_in(Ghost(crate::ports::raftrs::surface::bindings::Request::Propose { data: e.data@ })); // [A26-4] the payload crosses
' '' "RawNode::propose" ports::raftrs::raw_node
control "read_index records an empty context" $R \
    '        self.request_in(Ghost(crate::ports::raftrs::surface::bindings::Request::Read { ctx: rctx@ })); // [A26-4] the context crosses' \
    '        self.request_in(Ghost(crate::ports::raftrs::surface::bindings::Request::Read { ctx: Seq::<u8>::empty() })); // [A26-4] the context crosses' \
    "RawNode::read_index" ports::raftrs::raw_node
exit $rc
