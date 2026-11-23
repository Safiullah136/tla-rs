#!/usr/bin/env bash
# Negative controls for Kademlia's I/O records (A24, KIO; src/protocol/ghost_log_io.rs, src/ports/kad/surface/io.rs,
# docs/ghost-log/libp2p/coupling.md §21): each control weakens one place where a record is written or stated and
# verifies the one function that must then fail; the last three check the lint that keeps the records' writers and
# the two ways out few.
#   scripts/kad_io_negative_controls.sh <verus>
# A mutation must leave the file well formed (a replacement that ends inside a line uses a block comment): a
# syntax error is reported as ACCEPTED, since no verification result is printed.
# Send:
# 1. The queue's wrapper queues a message without recording it: `hand_out` must fail (`sent_gains`).
# 2. The wrapper takes a message whose packet the log need not record (`send_rec` dropped from its premise):
#    `hand_out` must fail (`tx_ok`, the record against the log).
# 3. A parked request crosses with no entry: `park_recorded` must fail.
# 4. A poll says it handed nothing out (`sent_same` for `sent_some`): `poll_k3` must fail.
# 5. The invariant does not hold the send record against the log (`tx_ok` dropped): `lemma_exec_io`, what the run
#    model reads of the record, must fail.
# 6. A call of a run need not state its send record's gain (`kad_call` without `sent_some`): `lemma_kad_node_ok`,
#    the link from the records to the run theorem, must fail.
# Receive:
# 7. The entry does not record the event it was handed: `on_connection_handler_event_k3` must fail.
# 8. The entry says nothing was handed in (`recvd_same` for `recvd_gains`): `on_connection_handler_event_k3` must
#    fail.
# Lint:
# 9. A record extended outside the wrappers (in `poll_k3`): `scripts/io_boundary_lint.py` must report it.
# 10. A request parked for a dial outside `poll_k3`, where the parked request is recorded: the lint must report
#     it (`RAW`). Inside `poll_k3` the one parking site and its `park_recorded` are read together; no verified
#     statement ties them (coupling.md §21, what stays open).
# 11. A handler given an event outside `preload_new_handler`: the lint must report it (`RAW`).
set -uo pipefail
verus=$1
cd "$(dirname "$0")/.."
rc=0
K=src/ports/kad/behaviour.rs
C=src/ports/kad/surface/couple.rs
B=src/ports/kad/exec_bridge.rs
mutate() {   # file, text to replace (once), replacement
    python3 - "$1" "$2" "$3" <<'PY'
import sys
p, old, new = sys.argv[1:4]
s = open(p).read()
assert s.count(old) == 1, (old[:80], s.count(old))
open(p, 'w').write(s.replace(old, new))
PY
}
control() {   # name, file, text to replace, replacement, function expected to fail, its module
    name=$1; f=$2; old=$3; new=$4; want=$5; mod=$6
    [ -z "$(git status --porcelain "$f")" ] || { echo "$f has changes: commit them first" >&2; exit 2; }
    mutate "$f" "$old" "$new" || { echo "NOT APPLIED: $name"; rc=1; return; }
    out=$(timeout 2400 "$verus" --crate-type=dylib src/lib.rs --triggers-mode silent --verify-only-module "$mod" --verify-function "$want" 2>&1); st=$?
    git checkout -q "$f"
    if [ $st -eq 124 ]; then
        echo "NO VERDICT (timeout): $name"; rc=1
    elif echo "$out" | grep -qE "verification results:: [0-9]+ verified, [1-9][0-9]* errors"; then
        echo "rejected: $name ($want fails; $(echo "$out" | grep -E -A3 '^error' | grep -m1 -- '-->' | sed 's/^ *--> *//'))"
    else
        echo "ACCEPTED: $name"; echo "$out" | grep "verification results\|^error" | head; rc=1
    fi
}
control "the queue's wrapper records nothing" $K \
    "
        gsent.cross(seq![(peer, ev, p)]);" \
    "
        gsent.cross(Seq::empty()); // NEGATIVE CONTROL" \
    "hand_out" ports::kad::behaviour
control "the wrapper takes a message whose packet the log need not record" $K \
    "        x matches ToSwarm::NotifyHandler { peer_id, event, .. } && crate::ports::kad::surface::transport::is_message(event)
            && crate::ports::kad::surface::io::send_rec(id, glog@@, peer_id, event, p)," \
    "        x matches ToSwarm::NotifyHandler { peer_id, event, .. } && crate::ports::kad::surface::transport::is_message(event), // NEGATIVE CONTROL" \
    "hand_out" ports::kad::behaviour
control "a parked request crosses with no entry" $K \
    "
    gsent.cross(seq![(peer, ev, p)]);" \
    "
    gsent.cross(Seq::empty()); // NEGATIVE CONTROL" \
    "park_recorded" ports::kad::behaviour
control "a poll says it handed nothing out" $K \
    "            crate::ports::kad::surface::io::sent_some(old(self).sent_of(), self.sent_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            // [outputs] what the swarm sends" \
    "            crate::protocol::ghost_log_io::sent_same(old(self).sent_of(), self.sent_of()), // NEGATIVE CONTROL
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            // [outputs] what the swarm sends" \
    "poll_k3" ports::kad::behaviour
control "the invariant does not hold the send record against the log" $C \
    "        &&& crate::ports::kad::surface::io::tx_ok(self.gid(), self.gsent@@, self.glog@@)" \
    "        // NEGATIVE CONTROL: no tx_ok" \
    "lemma_exec_io" ports::kad::behaviour
control "a run's call need not state its send record's gain" $B \
    "    &&& kio::sent_some(a.sent_of(), b.sent_of())" \
    "    // NEGATIVE CONTROL: no sent_some" \
    "lemma_kad_node_ok" ports::kad_exec_bridge
control "the entry does not record the event it was handed" $K \
    "            self.grecvd.borrow_mut().cross(seq![tok]);" \
    "            self.grecvd.borrow_mut().cross(Seq::empty()); // NEGATIVE CONTROL" \
    "on_connection_handler_event_k3" ports::kad::behaviour
control "the entry says nothing was handed in" $K \
    "            crate::protocol::ghost_log_io::recvd_gains(old(self).recvd_of(), self.recvd_of(), seq![(source, event)])," \
    "            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()), // NEGATIVE CONTROL" \
    "on_connection_handler_event_k3" ports::kad::behaviour
lint_control() {   # name, text to replace, replacement
    [ -z "$(git status --porcelain $K)" ] || { echo "$K has changes: commit them first" >&2; exit 2; }
    mutate $K "$2" "$3" 2>/dev/null
    if [ -z "$(git status --porcelain $K)" ]; then
        echo "NOT APPLIED: $1"; rc=1
    elif python3 scripts/io_boundary_lint.py >/dev/null; then echo "ACCEPTED: $1"; rc=1
    else echo "rejected: $1 (io_boundary_lint.py reports it)"; fi
    git checkout -q $K
}
lint_control "a record extended outside the wrappers" \
    "        self.run_jobs_k3(cx, now); // [port, K3, T13-shell] the periodic jobs (KG24)" \
    "        proof { self.gsent.borrow_mut().cross(Seq::empty()); } // NEGATIVE CONTROL
        self.run_jobs_k3(cx, now); // [port, K3, T13-shell] the periodic jobs (KG24)"
lint_control "a request parked for a dial outside poll_k3" \
    "            self.connection_updated(peer_id, None, NodeStatus::Disconnected);
            self.connected_peers.remove(&peer_id);" \
    "            query.pending_rpcs.push((peer_id, event)); // NEGATIVE CONTROL
            self.connection_updated(peer_id, None, NodeStatus::Disconnected);
            self.connected_peers.remove(&peer_id);"
lint_control "a handler given an event outside preload_new_handler" \
    "        self.on_swarm_event_k3(event) // [port, K3-4b, T13-shell] the body is \`on_swarm_event_k3\`, in \`verus!\`" \
    "        handler.on_behaviour_event(event); // NEGATIVE CONTROL
        self.on_swarm_event_k3(event) // [port, K3-4b, T13-shell] the body is \`on_swarm_event_k3\`, in \`verus!\`"
exit $rc
