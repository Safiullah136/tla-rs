#!/usr/bin/env bash
# Negative controls for openraft's I/O records (A24; src/protocol/ghost_log_io.rs, src/ports/openraft/coupling/wire.rs,
# docs/ghost-log/openraft/roadmap.md §0.10): each control weakens one place where a record is written or stated and
# verifies the one function that must then fail; the last three check the lint that keeps the records' writers and
# the row-tagged readings few.
#   scripts/openraft_io_negative_controls.sh <verus>
# A mutation must leave the file well formed (a replacement that ends inside a line uses a block comment): a
# syntax error is reported as ACCEPTED, since no verification result is printed.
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
#    fail (`recv_step`: a granted vote's receipt is in no record; step 3: not a payload reading of the response).
# 10. An AppendEntries request handed in is not recorded: `append_entries` must fail.
# 11. The commit share a request taught is not recorded: `ghost_learn_commit` must fail.
# 12. A call of a run need not state its receive half (`or_rec_call` without `recv_step`): `lemma_rec_call` must fail.
# Agreement (phase 2 step 3):
# 13. A stream's request records no entry components: `lemma_stream_menu_closed` must fail (the follower's payload
#     readings of the request are not in its sender's gain).
# 14. A heartbeat records no entry-less component: `lemma_hb_twires` must fail (the same, for a heartbeat).
# 15. A run's streams need not hold their requests' readings (`or_rec_call` without `closed(sw)`): `lemma_ttx_closed`
#     must fail.
# 16. A receipt need not be a payload reading of its message (`recv_step` without `read_ok`): `lemma_trx_read` must
#     fail.
#     (Since the step predicates are the library's forms, contract-framework §8.6: the definition without `read_ok`
#     no longer equals the form the proofs work with, and `lemma_recv_step_parts` fails first.)
# Against the log (contract-framework §8.6):
# 20. `sent_step` without the library's `sent_among` (the gain need not be recorded in the log):
#     `lemma_sent_step_parts` must fail.
# 21. `recv_step` without the library's `recvd_among` (a receipt need not read a message handed in):
#     `lemma_recv_step_parts` must fail.
# 22. The library's `sent_among` does not ask that the gained messages are recorded: `lemma_sent_step_parts` must
#     fail (OpenRaft's step predicate would no longer give the form its run model reads).
# 23. A step hands a reply out and states the gain, but not how it stands to the log (`handle_vote_req` without
#     `sent_step`): `scripts/locality/step_contracts.py --check` must report it (`missing-log`).
# Lint:
# 17. A record extended outside the wrappers (in `postpone_command`): `scripts/io_boundary_lint.py` must report it.
# 18. The heartbeats handed to the workers past the wrapper: the lint must report it (`RAW`).
# 19. A payload reading tagged as a row's (an AppendEntries request's components as `Ann(39)`, which the agreement
#     theorem would take from the rows unproved): the lint must report it (`ANN`).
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
    "        proof { self.gsent.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(crate::ports::openraft::coupling::view::to_each(ds, m), crate::ports::openraft::coupling::wire::cmd_pmsg(cmd))); crate::ports::openraft::coupling::wire::lemma_cmd_closed(*state, cmd, m, ds); } // [A24]" \
    "        proof { self.gsent.borrow_mut().cross(Seq::empty()); crate::ports::openraft::coupling::wire::lemma_cmd_closed(*state, cmd, m, ds); } // NEGATIVE CONTROL [A24]" \
    "hand_out" ports::openraft::engine::engine_output
control "a returned vote reply is not recorded" $E \
    "        let ghost e_io = *self; proof { crate::ports::openraft::coupling::wire::lemma_closed_one(self.state.universe(), self.state.gc().my_id, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id)); self.output.gsent.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id))], crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr))); Engine::lemma_inv_gsent(e_io, *self); crate::ports::openraft::coupling::recv::lemma_recv_step_tg1(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_req_view(e_rx.state.universe(), req)), crate::ports::openraft::coupling::wire::PMsg::VoteReq(req)); }   // [port, A24] the send wrapper for a returned reply: it joins the send record
        proof { crate::ports::openraft_exec_bridge::lemma_sent_from_recorded(self.state.glog(), old(self).state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id)); Engine::lemma_sent_step_one(*old(self), *self, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id), crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr)); }   // [§8.6] the reply handed out is recorded
        vr
    }" \
    "        let ghost e_io = *self; proof { crate::ports::openraft::coupling::wire::lemma_closed_one(self.state.universe(), self.state.gc().my_id, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id)); self.output.gsent.borrow_mut().cross(Seq::empty()); Engine::lemma_inv_gsent(e_io, *self); crate::ports::openraft::coupling::recv::lemma_recv_step_tg1(e_rx, *self, (crate::ports::openraft::coupling::rank::rank(e_rx.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_req_view(e_rx.state.universe(), req)), crate::ports::openraft::coupling::wire::PMsg::VoteReq(req)); }   // NEGATIVE CONTROL: the reply is not recorded
        proof { crate::ports::openraft_exec_bridge::lemma_sent_from_recorded(self.state.glog(), old(self).state.glog().len() as int, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id)); Engine::lemma_sent_step_one(*old(self), *self, crate::ports::openraft::coupling::rank::rank(pre.state.universe(), req.vote.leader_id.node_id), crate::ports::openraft::coupling::view::vote_resp_view(self.state.universe(), vr, self.state.gc().my_id), crate::ports::openraft::coupling::wire::PMsg::VoteResp(vr)); }   // [§8.6] the reply handed out is recorded
        vr
    }" \
    "handle_vote_req" ports::openraft::engine::engine_impl
control "the heartbeats are not recorded" $P \
    "        proof { self.engine.output.gsent.borrow_mut().cross(crate::ports::openraft::coupling::heartbeat::hb_twires(e, events@)); }   // [A24]" \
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
control "a stream's request records its entry components only" $T \
    "            self.gsent.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(crate::ports::openraft::coupling::stream::stream_menu(e, payload.vote, target, seg, payload.leader_commit), crate::ports::openraft::coupling::stream::stream_pmsg(payload.vote, seg)));   // [A24, phase 2] the entry components, the commit shares, the read probes" \
    "            self.gsent.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(crate::ports::openraft::coupling::stream::stream_wires(e.state.universe(), payload.vote, target, seg), crate::ports::openraft::coupling::stream::stream_pmsg(payload.vote, seg))); // NEGATIVE CONTROL: the entries only (the phase-1 record)" \
    "next_request" ports::openraft::replication::stream_protocol
control "an electing step says it handed nothing out" $P \
    "            Engine::sent_step(old(self).engine, self.engine),   // [A24] IOMatch at the step: what it handed out, if anything
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).engine.state, &self.engine.state), self.engine.inv(), self.engine.state.has_room()," \
    "            crate::protocol::ghost_log_io::sent_same(old(self).engine.output.gsent@@, self.engine.output.gsent@@),   // NEGATIVE CONTROL
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).engine.state, &self.engine.state), self.engine.inv(), self.engine.state.has_room()," \
    "handle_tick_election" ports::openraft::core::protocol
control "a run's call need not state its record's gain" $B \
    "    &&& Engine::sent_step(a, b)
    &&& outs_recorded(b.state.glog(), crate::ports::openraft::coupling::wire::proj(sw))" \
    "    &&& outs_recorded(b.state.glog(), crate::ports::openraft::coupling::wire::proj(sw))   // NEGATIVE CONTROL: no sent_step" \
    "lemma_rec_call" ports::openraft_exec_bridge
# receive (phase 2)
V=src/ports/openraft/coupling/recv.rs
control "a vote request handed in is not recorded" $E \
    "self.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::vote_req_trx(self.state.universe(), req));" \
    "self.output.grecvd.borrow_mut().cross(Seq::empty()); /* NEGATIVE CONTROL */" \
    "handle_vote_req" ports::openraft::engine::engine_impl
control "a vote response recorded narrower than it is read (always as a refusal)" $V \
    "    seq![(rank(u, target), vote_resp_view(u, resp, rank(u, target)))]
}" \
    "    seq![(rank(u, target), vote_resp_view(u, VoteResponse { vote_granted: false, ..resp }, rank(u, target)))]   // NEGATIVE CONTROL
}" \
    "handle_vote_resp" ports::openraft::engine::engine_impl
control "an AppendEntries request handed in is not recorded" $E \
    "self.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::ae_trx(self.state.universe(), *vote, segment));" \
    "self.output.grecvd.borrow_mut().cross(Seq::empty()); /* NEGATIVE CONTROL */" \
    "*append_entries" ports::openraft::engine::engine_impl
F=src/ports/openraft/coupling/fcommit.rs
control "the commit share a request taught is not recorded" $F \
    "            self.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::learn_trx(pre, e1));" \
    "            self.output.grecvd.borrow_mut().cross(Seq::empty()); // NEGATIVE CONTROL" \
    "ghost_learn_commit" ports::openraft::coupling::fcommit
control "a run's call need not state its receive half" $B \
    "    &&& Engine::recv_step(a, b)
    &&& Engine::sent_step(a, b)" \
    "    &&& Engine::sent_step(a, b)   // NEGATIVE CONTROL: no recv_step" \
    "lemma_rec_call" ports::openraft_exec_bridge
# agreement (phase 2 step 3)
S=src/ports/openraft/coupling/stream.rs
H=src/ports/openraft/coupling/heartbeat.rs
control "a stream's request without its entry components" $S \
    "    stream_wires(e.state.universe(), v, target, seg) + share_wires(e, target, commit_top(c)) + probe_wires(e, target)" \
    "    share_wires(e, target, commit_top(c)) + probe_wires(e, target)   // NEGATIVE CONTROL" \
    "lemma_stream_menu_closed" ports::openraft::coupling::stream
control "a heartbeat without its entry-less component" $H \
    "        seq![(rank(u, target), comp_msg(u, st.vote.data, ev.matching, None))] + Seq::new(" \
    "        /* NEGATIVE CONTROL */ Seq::new(" \
    "lemma_hb_twires" ports::openraft::coupling::heartbeat
control "a run's streams need not hold their requests' readings" $B \
    "    &&& crate::ports::openraft::coupling::wire::closed(a.state.universe(), a.state.gc().my_id, sw)   // [step 3] the streams' requests, each with every payload reading (\`next_request\`)" \
    "    // NEGATIVE CONTROL: no closure of the streams' requests" \
    "lemma_ttx_closed" ports::openraft_exec_bridge
control "a receipt need not be a reading of its message" $V \
    "        &&& crate::protocol::ghost_log_io::recvd_among(pre.output.grecvd@@, post.output.grecvd@@, pre.state.glog().len() as int, post.state.glog(), rx_reads())
        &&& read_ok(pre.state.universe(), Engine::rx_of(pre, post))" \
    "        &&& crate::protocol::ghost_log_io::recvd_among(pre.output.grecvd@@, post.output.grecvd@@, pre.state.glog().len() as int, post.state.glog(), rx_reads())
        // NEGATIVE CONTROL: no read_ok" \
    "lemma_recv_step_parts" ports::openraft::coupling::recv
# against the log (contract-framework 8.6)
W=src/ports/openraft/coupling/view.rs
L=src/protocol/ghost_log_io.rs
control "sent_step without the library's sent_among" $W \
    "        &&& crate::protocol::ghost_log_io::sent_among(pre.output.gsent@@, post.output.gsent@@,
                |w: crate::ports::openraft::coupling::wire::TIo| crate::ports::openraft_exec_bridge::recorded_to(post.state.glog(), w.0, w.1))" \
    "        &&& pre.output.gsent@@.is_prefix_of(post.output.gsent@@)   // NEGATIVE CONTROL: the gain need not be recorded" \
    "lemma_sent_step_parts" ports::openraft::coupling::view
control "recv_step without the library's recvd_among" $V \
    "        &&& crate::protocol::ghost_log_io::recvd_among(pre.output.grecvd@@, post.output.grecvd@@, pre.state.glog().len() as int, post.state.glog(), rx_reads())
        &&& read_ok(pre.state.universe(), Engine::rx_of(pre, post))" \
    "        &&& pre.output.grecvd@@.is_prefix_of(post.output.grecvd@@)   // NEGATIVE CONTROL: a receipt need not read a message handed in
        &&& read_ok(pre.state.universe(), Engine::rx_of(pre, post))" \
    "lemma_recv_step_parts" ports::openraft::coupling::recv
control "the library's sent_among does not ask the gain to be recorded" $L \
    "    &&& forall|k: int| 0 <= k < gain(sent0, sent1).len() ==> rec(#[trigger] gain(sent0, sent1)[k])" \
    "    // NEGATIVE CONTROL: nothing of the gain" \
    "lemma_sent_step_parts" ports::openraft::coupling::view
# 17: the lint
[ -z "$(git status --porcelain $O)" ] || { echo "$O has changes: commit them first" >&2; exit 2; }
mutate $O "        crate::ports::openraft::shims::tracing::debug!(\"postpone command: {:?}\", cmd);" \
    "        proof { self.gsent.borrow_mut().cross(Seq::empty()); } // NEGATIVE CONTROL" 2>/dev/null
if [ -z "$(git status --porcelain $O)" ]; then
    echo "NOT APPLIED: lint"; rc=1
elif python3 scripts/io_boundary_lint.py >/dev/null; then echo "ACCEPTED: a record extended outside the wrappers"; rc=1
else echo "rejected: a record extended outside the wrappers (io_boundary_lint.py reports it)"; fi
git checkout -q $O
# 18: the lint, a raw hand-over past the wrapper (the heartbeats handed to the workers in `broadcast_heartbeat`)
[ -z "$(git status --porcelain $P)" ] || { echo "$P has changes: commit them first" >&2; exit 2; }
mutate $P "        self.hand_heartbeats(events, Ghost(e));" "        self.heartbeat_handle.broadcast(events, Ghost(e)); // NEGATIVE CONTROL" 2>/dev/null
if [ -z "$(git status --porcelain $P)" ]; then
    echo "NOT APPLIED: lint (raw)"; rc=1
elif python3 scripts/io_boundary_lint.py >/dev/null; then echo "ACCEPTED: heartbeats handed out past the wrapper"; rc=1
else echo "rejected: heartbeats handed out past the wrapper (io_boundary_lint.py reports it)"; fi
git checkout -q $P
# 19: the lint, a payload reading tagged as a row's (the agreement theorem would take it from the rows unproved)
[ -z "$(git status --porcelain $V)" ] || { echo "$V has changes: commit them first" >&2; exit 2; }
mutate $V "pub open spec fn ae_trx(u: Set<u64>, v: VoteOf, seg: LogSegment) -> Seq<TIo> { tg(ae_rx(u, v, seg), ae_pmsg(v, seg)) }" \
    "pub open spec fn ae_trx(u: Set<u64>, v: VoteOf, seg: LogSegment) -> Seq<TIo> { tg(ae_rx(u, v, seg), PMsg::Ann(39)) } // NEGATIVE CONTROL" 2>/dev/null
if [ -z "$(git status --porcelain $V)" ]; then
    echo "NOT APPLIED: lint (row tag)"; rc=1
elif python3 scripts/io_boundary_lint.py >/dev/null; then echo "ACCEPTED: a payload reading tagged as a row's"; rc=1
else echo "rejected: a payload reading tagged as a row's (io_boundary_lint.py reports it)"; fi
git checkout -q $V
# 23: the step check, a step that hands a reply out without stating it against the log
[ -z "$(git status --porcelain $E)" ] || { echo "$E has changes: commit them first" >&2; exit 2; }
mutate $E "            Engine::sent_step(*old(self), *self),   // [§8.6] IOMatch at the step against the log, in the library's form
            crate::protocol::ghost_log_io::sent_gains(old(self).output.gsent@@, self.output.gsent@@, crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(old(self).state.universe(), req.vote.leader_id.node_id)" \
    "            /* NEGATIVE CONTROL: no sent_step */
            crate::protocol::ghost_log_io::sent_gains(old(self).output.gsent@@, self.output.gsent@@, crate::ports::openraft::coupling::wire::tg(seq![(crate::ports::openraft::coupling::rank::rank(old(self).state.universe(), req.vote.leader_id.node_id)" 2>/dev/null
if [ -z "$(git status --porcelain $E)" ]; then
    echo "NOT APPLIED: step check"; rc=1
else
    d=$(mktemp -d "${TMPDIR:-/tmp}/orio-vir.XXXXXX")
    "$verus" --crate-type=dylib src/lib.rs --no-verify --log vir --log vir-option=no_type --log-dir "$d/vir" --triggers-mode silent >/dev/null 2>&1
    python3 scripts/locality/parse_vir.py "$d/vir/crate.vir" "$d/funcs.json" >/dev/null
    if python3 scripts/locality/step_contracts.py "$d/funcs.json" openraft --check > "$d/steps.md"; then
        echo "ACCEPTED: a reply handed out with no statement against the log"; rc=1
    elif grep -q "openraft send .*handle_vote_req" "$d/steps.md"; then
        echo "rejected: a reply handed out with no statement against the log (step_contracts.py reports handle_vote_req)"
    else echo "NO VERDICT: step check"; rc=1; fi
    rm -rf "$d"
fi
git checkout -q $E
exit $rc
