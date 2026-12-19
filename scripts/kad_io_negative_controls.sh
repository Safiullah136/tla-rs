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
# Against the log (theory/contract-framework.md §8.6):
# 12. The step's send half is claimed without the invariant's `tx_ok` (the record against the log):
#     `io::lemma_sent_step` must fail.
# 13. `rx_new` says nothing of the packets a call consumes: `inputs::lemma_rx_step`, the entry's receive half, must
#     fail.
# 14. A helper that has the log consume a packet does not state `rx_new` (`log_serve`): the entry must fail (it
#     cannot say what its call consumed, the event reads as).
# 15. A poll hands requests out and does not state them against the log (`poll_k3` without `sent_step`):
#     `scripts/locality/step_contracts.py --check` must report it (`missing-log`).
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
            // [contract-framework 8.6] against the log: every message handed out here is a \`Send\` the log holds
            crate::ports::kad::surface::io::sent_step(self.gid(), old(self).sent_of(), self.sent_of(), self.log_of()),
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
# against the log (theory/contract-framework.md 8.6)
I=src/ports/kad/surface/io.rs
N=src/ports/kad/surface/inputs.rs
control "the step's send half without the invariant's record against the log" $I \
    "    requires tx_ok(id, s1, log), sent_some(s0, s1)," \
    "    requires sent_some(s0, s1), // NEGATIVE CONTROL: no tx_ok" \
    "lemma_sent_step" ports::kad::surface::io
control "what a call consumes need not be what the event reads as" $N \
    "    forall|i: int| l0.len() <= i < l1.len() ==> (#[trigger] close_recv(l1[i]) matches Some(p) ==> reads(id, tok, p))
}

/// Quiet growth consumed nothing, so nothing to read." \
    "    forall|i: int| l0.len() <= i < l1.len() ==> (#[trigger] close_recv(l1[i]) matches Some(p) ==> true) // NEGATIVE CONTROL
}

/// Quiet growth consumed nothing, so nothing to read." \
    "lemma_rx_step" ports::kad::surface::inputs
control "a helper that consumes a packet does not say the event reads as it" $K \
    "            crate::ports::kad::surface::inputs::rx_new(self.gid(), tok, old(self).log_of(), self.log_of()), // [8.6] what it consumes, the event handed in reads as
            *self == (Behaviour { glog: self.glog, ..*old(self) }),
            gl::recorded(self.glog@@, snode::reply(old(self).node_view(), pkt, body, t))," \
    "            /* NEGATIVE CONTROL: no rx_new */
            *self == (Behaviour { glog: self.glog, ..*old(self) }),
            gl::recorded(self.glog@@, snode::reply(old(self).node_view(), pkt, body, t))," \
    "on_connection_handler_event_k3" ports::kad::behaviour
# the step check: a poll that hands requests out and does not state them against the log
[ -z "$(git status --porcelain $K)" ] || { echo "$K has changes: commit them first" >&2; exit 2; }
mutate $K "            // [contract-framework 8.6] against the log: every message handed out here is a \`Send\` the log holds
            crate::ports::kad::surface::io::sent_step(self.gid(), old(self).sent_of(), self.sent_of(), self.log_of()),
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            // [outputs] what the swarm sends" \
    "            /* NEGATIVE CONTROL: no sent_step */
            crate::protocol::ghost_log_io::recvd_same(old(self).recvd_of(), self.recvd_of()),
            // [outputs] what the swarm sends" 2>/dev/null
if [ -z "$(git status --porcelain $K)" ]; then
    echo "NOT APPLIED: step check"; rc=1
else
    d=$(mktemp -d "${TMPDIR:-/tmp}/kad-vir.XXXXXX")
    "$verus" --crate-type=dylib src/lib.rs --no-verify --log vir --log vir-option=no_type --log-dir "$d/vir" --triggers-mode silent >/dev/null 2>&1
    python3 scripts/locality/parse_vir.py "$d/vir/crate.vir" "$d/funcs.json" >/dev/null
    if python3 scripts/locality/step_contracts.py "$d/funcs.json" kad --check > "$d/steps.md"; then
        echo "ACCEPTED: a poll with no statement against the log"; rc=1
    elif grep -q "kad send .*poll_k3" "$d/steps.md"; then
        echo "rejected: a poll with no statement against the log (step_contracts.py reports poll_k3)"
    else echo "NO VERDICT: step check"; rc=1; fi
    rm -rf "$d"
fi
git checkout -q $K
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
