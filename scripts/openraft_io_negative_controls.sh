#!/usr/bin/env bash
# Negative controls for openraft's I/O records (A24; src/protocol/ghost_log_io.rs, docs/ghost-log/openraft/
# roadmap.md §0.10): each control weakens one place where a record is written or stated and verifies the one
# function that must then fail; the last two check the lint that keeps the records' writers few.
#   scripts/openraft_io_negative_controls.sh <verus>
# Send (phase 1, phase 2 step 1):
# 1. The queue's wrapper pushes a command without recording its message: `hand_out` must fail (`sent_gains`).
# 2. A returned vote reply is not recorded: `handle_vote_req` must fail.
# 3. The heartbeats are handed to the workers unrecorded: `hand_heartbeats` must fail. (First run, 2026-11-22: the
#    record was extended in `broadcast_heartbeat`, whose statement "some batch's wires were recorded" the empty batch
#    met, and this control was ACCEPTED; the wrapper now names the batch it hands over.)
# 4. A reply handed out with no destination (`ds` empty): `handle_append_entries` must fail (`hand_out` pins the
#    destinations by the command's kind).
# 5. A stream's request records its entry components only (the phase-1 record, no commit shares or read probes):
#    `next_request` must fail (`stream_menu`).
# 6. A step that may start an election says it handed nothing out (`sent_same` for `sent_step`):
#    `handle_tick_election` must fail.
# 7. A call of a run need not state its send record's gain (`or_rec_call` without `sent_step`): `lemma_rec_call`,
#    the link from the records to the run theorem, must fail.
# Receive (phase 2 step 2):
# 8. A vote request handed in is not recorded: `handle_vote_req` must fail.
# 9. A vote response is recorded narrower than the Engine reads it (always as a refusal): `handle_vote_resp` must
#    fail (`recv_step`: a granted vote's receipt is in no record).
# 10. An AppendEntries request handed in is not recorded: `append_entries` must fail.
# 11. The commit share a request taught is not recorded: `ghost_learn_commit` must fail.
# 12. A call of a run need not state its receive half (`or_rec_call` without `recv_step`): `lemma_rec_call` must fail.
# Lint:
# 13. A record extended outside the wrappers (in `postpone_command`): `scripts/io_boundary_lint.py` must report it.
# 14. The heartbeats handed to the workers past the wrapper: the lint must report it (`RAW`).
set -uo pipefail
verus=$1
cd "$(dirname "$0")/.."
rc=0
O=src/ports/openraft/engine/engine_output.rs
E=src/ports/openraft/engine/engine_impl.rs
P=src/ports/openraft/core/protocol.rs
T=src/ports/openraft/replication/stream_protocol.rs
B=src/ports/openraft/exec_bridge.rs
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
control "the queue's wrapper records nothing" $O \
    "        proof { self.gsent.borrow_mut().cross(crate::ports::openraft::coupling::view::to_each(ds, m)); } // [A24]" \
    "        proof { self.gsent.borrow_mut().cross(Seq::empty()); } // NEGATIVE CONTROL [A24]" \
    "hand_out" ports::openraft::engine::engine_output
control "a returned vote reply is not recorded" $E \
    "self.output.gsent.borrow_mut().cross(seq![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id))]); Engine::lemma_inv_gsent(e_io, *self); crate::ports::openraft::coupling::recv::lemma_recv_step_one(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_req_view(e_rx.state.universe(), req))); }   // [port, A24] the send wrapper for a returned reply: it joins the send record
        vr
    }" \
    "self.output.gsent.borrow_mut().cross(Seq::empty()); Engine::lemma_inv_gsent(e_io, *self); crate::ports::openraft::coupling::recv::lemma_recv_step_one(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_req_view(e_rx.state.universe(), req))); }   // NEGATIVE CONTROL: the reply is not recorded
        vr
    }" \
    "handle_vote_req" ports::openraft::engine::engine_impl
control "the heartbeats are not recorded" $P \
    "        proof { self.engine.output.gsent.borrow_mut().cross(crate::ports::openraft::coupling::heartbeat::hb_wires(e, events@)); }   // [A24]" \
    "        proof { self.engine.output.gsent.borrow_mut().cross(Seq::empty()); }   // NEGATIVE CONTROL" \
    "hand_heartbeats" ports::openraft::core::protocol
control "a reply is handed out to no one" $E \
    "        let ghost ds = seq![crate::ports::openraft::coupling::rank::rank(self.state.universe(), vote.leader_id.node_id)];   // [A24] to the leader
        self.output.hand_out(&self.state, Command::Respond {   // [port, O14] \`push_command\`
            when: condition," \
    "        let ghost ds = Seq::<int>::empty();   // NEGATIVE CONTROL
        self.output.hand_out(&self.state, Command::Respond {   // [port, O14] \`push_command\`
            when: condition," \
    "handle_append_entries" ports::openraft::engine::engine_impl
control "a stream's request is not recorded" $T \
    "            self.gsent.borrow_mut().cross(crate::ports::openraft::coupling::stream::stream_menu(e, payload.vote, target, seg, payload.leader_commit));" \
    "            self.gsent.borrow_mut().cross(crate::ports::openraft::coupling::stream::stream_wires(e.state.universe(), payload.vote, target, seg)); // NEGATIVE CONTROL: the entries only (the phase-1 record)" \
    "next_request" ports::openraft::replication::stream_protocol
control "an electing step says it handed nothing out" $P \
    "            Engine::sent_step(old(self).engine, self.engine),   // [A24] IOMatch at the step: what it handed out, if anything
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).engine.state, &self.engine.state), self.engine.inv(), self.engine.state.has_room()," \
    "            crate::protocol::ghost_log_io::sent_same(old(self).engine.output.gsent@@, self.engine.output.gsent@@),   // NEGATIVE CONTROL
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).engine.state, &self.engine.state), self.engine.inv(), self.engine.state.has_room()," \
    "handle_tick_election" ports::openraft::core::protocol
control "a run's call need not state its record's gain" $B \
    "    &&& Engine::sent_step(a, b)
    &&& outs_recorded(b.state.glog(), sw)" \
    "    &&& outs_recorded(b.state.glog(), sw)   // NEGATIVE CONTROL: no sent_step" \
    "lemma_rec_call" ports::openraft_exec_bridge
# receive (phase 2)
V=src/ports/openraft/coupling/recv.rs
control "a vote request handed in is not recorded" $E \
    "self.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::vote_req_rx(self.state.universe(), req));" \
    "self.output.grecvd.borrow_mut().cross(Seq::empty()); // NEGATIVE CONTROL" \
    "handle_vote_req" ports::openraft::engine::engine_impl
control "a vote response recorded narrower than it is read (always as a refusal)" $V \
    "    seq![(rank(u, target), vote_resp_view(u, resp, rank(u, target)))]
}" \
    "    seq![(rank(u, target), vote_resp_view(u, VoteResponse { vote_granted: false, ..resp }, rank(u, target)))]   // NEGATIVE CONTROL
}" \
    "handle_vote_resp" ports::openraft::engine::engine_impl
control "an AppendEntries request handed in is not recorded" $E \
    "self.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::ae_rx(self.state.universe(), *vote, segment));" \
    "self.output.grecvd.borrow_mut().cross(Seq::empty()); // NEGATIVE CONTROL" \
    "append_entries" ports::openraft::engine::engine_impl
F=src/ports/openraft/coupling/fcommit.rs
control "the commit share a request taught is not recorded" $F \
    "            self.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::learn_rx(pre, e1));" \
    "            self.output.grecvd.borrow_mut().cross(Seq::empty()); // NEGATIVE CONTROL" \
    "ghost_learn_commit" ports::openraft::coupling::fcommit
control "a run's call need not state its receive half" $B \
    "    &&& Engine::recv_step(a, b)
    &&& Engine::sent_step(a, b)" \
    "    &&& Engine::sent_step(a, b)   // NEGATIVE CONTROL: no recv_step" \
    "lemma_rec_call" ports::openraft_exec_bridge
# 13: the lint
[ -z "$(git status --porcelain $O)" ] || { echo "$O has changes: commit them first" >&2; exit 2; }
mutate $O "        crate::ports::openraft::shims::tracing::debug!(\"postpone command: {:?}\", cmd);" \
    "        proof { self.gsent.borrow_mut().cross(Seq::empty()); } // NEGATIVE CONTROL" 2>/dev/null
if [ -z "$(git status --porcelain $O)" ]; then
    echo "NOT APPLIED: lint"; rc=1
elif python3 scripts/io_boundary_lint.py >/dev/null; then echo "ACCEPTED: a record extended outside the wrappers"; rc=1
else echo "rejected: a record extended outside the wrappers (io_boundary_lint.py reports it)"; fi
git checkout -q $O
# 14: the lint, a raw hand-over past the wrapper (the heartbeats handed to the workers in `broadcast_heartbeat`)
[ -z "$(git status --porcelain $P)" ] || { echo "$P has changes: commit them first" >&2; exit 2; }
mutate $P "        self.hand_heartbeats(events, Ghost(e));" "        self.heartbeat_handle.broadcast(events, Ghost(e)); // NEGATIVE CONTROL" 2>/dev/null
if [ -z "$(git status --porcelain $P)" ]; then
    echo "NOT APPLIED: lint (raw)"; rc=1
elif python3 scripts/io_boundary_lint.py >/dev/null; then echo "ACCEPTED: heartbeats handed out past the wrapper"; rc=1
else echo "rejected: heartbeats handed out past the wrapper (io_boundary_lint.py reports it)"; fi
git checkout -q $P
exit $rc
