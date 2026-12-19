//! [O4-7] The leader's reads (S7; coupling.md §2.11): the leader's blank entry, which floors the read index, and a
//! queued read as `LReadRequest`.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::read_index::{LReadRequest, LReadAnswer, read_index_ok, read_ctxs, lemma_read_ctxs_contains, read_responses};
use crate::protocol::RaftOR::raft::quorum_ok;
use crate::protocol::RaftOR::raft::LFollowerHeartbeat;
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay, boundaries, is_close, fully_closed, last_boundary, lemma_boundaries_basic, lemma_boundaries_no_close_ext};
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::coupling::segment::*;
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::quorum_set::{VecProgressEntry, QuorumSet};
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::type_config::alias::{LogIdOf, VoteOf, InstantOf};

verus! {

broadcast use crate::ports::openraft::coupling::grows::group_log_grows; // [O11] the step contract's growth, chained


/// Segment `k0` of `l` answered the leader's own read `(ctx, index)`: the read was pending at the segment's start and
/// its context is served at its end (`ghost_read_answer`'s `LReadAnswer`; the carrier hands the read's linearizer,
/// built on the read log id whose index is `index`, to the client: K row 50).
pub open spec fn local_read_seg(l: Seq<Entry>, k0: int, ctx: int, index: int) -> bool {
    let b = boundaries(l);
    &&& 0 <= k0 < b.len() - 1
    &&& ({
        let pre = replay(l.take(b[k0]));
        let post = replay(l.take(b[k0 + 1]));
        &&& pre.role is Leader
        &&& exists|j: int| 0 <= j < pre.pending_reads.len() && (#[trigger] pre.pending_reads[j]).ctx == ctx
                && pre.pending_reads[j].read_index == index && !pre.pending_reads[j].has_origin
        &&& post.served_ctxs.contains(ctx)
    })
}

/// [O5] `push_sets` appends `Set` entries only.
pub proof fn lemma_push_sets_shape(l: Seq<Entry>, sets: Seq<(LogField, LogValue)>)
    ensures
        push_sets(l, sets).len() == l.len() + sets.len(),
        push_sets(l, sets).take(l.len() as int) == l,
        forall|k: int| l.len() <= k < push_sets(l, sets).len() ==> !is_close(#[trigger] push_sets(l, sets)[k]),
    decreases sets.len(),
{
    if sets.len() > 0 {
        lemma_push_sets_shape(l, sets.drop_last());
        let p = push_sets(l, sets.drop_last());
        assert(p.push(Entry::Set(sets.last().0, sets.last().1)).take(l.len() as int) =~= p.take(l.len() as int));
        assert forall|k: int| l.len() <= k < push_sets(l, sets).len() implies !is_close(#[trigger] push_sets(l, sets)[k]) by {
            if k < p.len() { assert(push_sets(l, sets)[k] == p[k]); }
        }
    } else {
        assert(l.take(l.len() as int) =~= l);
    }
}

/// [O5] `push_sends` appends `Send` entries only.
pub proof fn lemma_push_sends_shape(l: Seq<Entry>, sends: Seq<(int, LRaftMessage)>)
    ensures
        push_sends(l, sends).len() == l.len() + sends.len(),
        push_sends(l, sends).take(l.len() as int) == l,
        forall|k: int| l.len() <= k < push_sends(l, sends).len() ==> !is_close(#[trigger] push_sends(l, sends)[k]),
    decreases sends.len(),
{
    if sends.len() > 0 {
        lemma_push_sends_shape(l, sends.drop_last());
        let p = push_sends(l, sends.drop_last());
        assert(p.push(Entry::Send(sends.last().0, sends.last().1)).take(l.len() as int) =~= p.take(l.len() as int));
        assert forall|k: int| l.len() <= k < push_sends(l, sends).len() implies !is_close(#[trigger] push_sends(l, sends)[k]) by {
            if k < p.len() { assert(push_sends(l, sends)[k] == p[k]); }
        }
    } else {
        assert(l.take(l.len() as int) =~= l);
    }
}

/// A suffix of passive entries (no `Set`) leaves the replay of the prefix as it is.
pub proof fn lemma_replay_take_passive(log: Seq<Entry>, m: int, n: int)
    requires 0 <= m <= n <= log.len(), forall|k: int| m <= k < n ==> !((#[trigger] log[k]) is Set),
    ensures replay(log.take(n)) == replay(log.take(m)),
    decreases n - m,
{
    if m < n {
        lemma_replay_take_passive(log, m, n - 1);
        assert(log.take(n).drop_last() =~= log.take(n - 1));
        assert(log.take(n).last() == log[n - 1]);
    }
}

/// [O5] A closed segment appended to a closed log is the log's last segment: it starts at the last counted boundary
/// of `l0` (the log's end, or before trailing marks, which replay to the same state: the library's `boundaries` does
/// not count marks after the last `Close`) and ends at the new end.
pub proof fn lemma_segment_bounds(l0: Seq<Entry>, opener: Entry, sets: Seq<(LogField, LogValue)>, sends: Seq<(int, LRaftMessage)>, label: ActionLabel)
    requires fully_closed(l0), !is_close(opener),
    ensures ({
        let l = segment(l0, opener, sets, sends, label);
        let k0 = boundaries(l0).len() - 1;
        &&& boundaries(l).len() == boundaries(l0).len() + 1
        &&& boundaries(l)[k0] == boundaries(l0).last()
        &&& 0 <= boundaries(l)[k0] <= l0.len()
        &&& replay(l.take(boundaries(l)[k0])) == replay(l0)
        &&& boundaries(l)[k0 + 1] == l.len()
        &&& l.take(l0.len() as int) == l0
        &&& l.take(l.len() as int) == l
    }),
{
    let l1 = l0.push(opener);
    let l2 = push_sets(l1, sets);
    let l3 = push_sends(l2, sends);
    let l = l3.push(Entry::Close(label));
    lemma_push_sets_shape(l1, sets);
    lemma_push_sends_shape(l2, sends);
    assert(l3.take(l0.len() as int) == l0) by {
        assert(l3.take(l0.len() as int) =~= l2.take(l1.len() as int).take(l0.len() as int));
        assert(l1.take(l0.len() as int) =~= l0);
    }
    assert forall|k: int| l0.len() <= k < l3.len() implies !is_close(#[trigger] l3[k]) by {
        if k < l2.len() {
            assert(l3[k] == l2.take(l2.len() as int)[k]);
            assert(l3[k] == l2[k]);
            if k < l1.len() { assert(l2[k] == l1.take(l1.len() as int)[k]); assert(l2[k] == l1[k]); }
        }
    }
    lemma_boundaries_no_close_ext(l0, l3);
    lemma_boundaries_basic(l0);
    assert(l.drop_last() == l3);
    assert(boundaries(l) == boundaries(l0).push(l.len() as int));
    assert(l.take(l0.len() as int) =~= l3.take(l0.len() as int));
    assert(l.take(l.len() as int) =~= l);
    // the counted boundary of l0 may sit before trailing marks: passive, so the replay is l0's
    let bl = boundaries(l0).last();
    assert(bl <= last_boundary(l0) && last_boundary(l0) == l0.len());
    assert forall|k: int| bl <= k < l0.len() implies !((#[trigger] l0[k]) is Set) by { assert(crate::protocol::ghost_log_core::is_mark(l0[k])); }
    lemma_replay_take_passive(l0, bl, l0.len() as int);
    assert(l0.take(l0.len() as int) =~= l0);
    assert(l.take(bl) =~= l0.take(bl));
}

/// [O5] A segment witness is a fact about a prefix: it survives any growth of the log.
pub proof fn lemma_boundaries_grow(l: Seq<Entry>, l2: Seq<Entry>)
    requires l.is_prefix_of(l2),
    ensures
        boundaries(l2).len() >= boundaries(l).len(),
        forall|k: int| 0 <= k < boundaries(l).len() ==> #[trigger] boundaries(l2)[k] == boundaries(l)[k],
    decreases l2.len() - l.len(),
{
    if l2.len() == l.len() {
        assert(l2 =~= l);
    } else {
        let l1 = l2.drop_last();
        assert(l.is_prefix_of(l1)) by { assert(l1.take(l.len() as int) =~= l2.take(l.len() as int)); }
        lemma_boundaries_grow(l, l1);
        if is_close(l2.last()) {
            assert forall|k: int| 0 <= k < boundaries(l).len() implies #[trigger] boundaries(l2)[k] == boundaries(l)[k] by {
                assert(boundaries(l1).push(l2.len() as int)[k] == boundaries(l1)[k]);
            }
        }
    }
}

pub proof fn lemma_local_read_seg_grow(l: Seq<Entry>, l2: Seq<Entry>, k0: int, ctx: int, index: int)
    requires local_read_seg(l, k0, ctx, index), l.is_prefix_of(l2),
    ensures local_read_seg(l2, k0, ctx, index),
{
    lemma_boundaries_grow(l, l2);
    lemma_boundaries_basic(l);
    let b = boundaries(l);
    assert(boundaries(l2)[k0] == b[k0] && boundaries(l2)[k0 + 1] == b[k0 + 1]);
    assert(l2.take(b[k0]) =~= l.take(b[k0]));
    assert(l2.take(b[k0 + 1]) =~= l.take(b[k0 + 1]));
}

/// [O4-7] The leader's clock progress.
pub type ClockProgress = crate::ports::openraft::progress::VecProgress<crate::ports::openraft::progress::IdVal<u64, Option<crate::ports::openraft::type_config::alias::InstantOf>>, crate::ports::openraft::proposer::LeaderQuorumSet>;

/// [O4-7] A new leader's blank entry as `new_leader` and `into_leader` choose it: an id of the vote's leader, either
/// this log's id at its index (the leader proposed before) or the index past the last.
pub open spec fn noop_new(st: RaftState, n: LogIdOf) -> bool {
    &&& n.leader_id == st.vote.data.leader_id
    &&& st.log_ids.at_view(n.index as int) == Some(n)
        || (st.log_ids.last_spec() matches Some(x) && n.index == crate::ports::openraft::shims::verus_glue::succ_spec(x.index))
}

/// [O4-7] A blank entry chosen by `noop_new` is in the shadow log at the current term, or at the next index.
pub proof fn lemma_noop_new(st: RaftState, n: LogIdOf)
    requires
        st.log_ids.wf(),
        st.has_room(),
        st.log_ids_agree(st.gview()),
        st.gate_log(st.gview()),
        noop_new(st, n),
        st.vote.data.leader_id.term > 0,
    ensures ({
        let g = replay(st.glog()).log;
        &&& 1 <= n.index as int <= g.len() + 1
        &&& (n.index as int) <= g.len() ==> g[n.index as int - 1].term == st.term_view()
        &&& st.log_ids.at_view(n.index as int) == Some(n) ==> (n.index as int) <= g.len()
    }),
{
    reveal(crate::ports::openraft::engine::LogIdList::wf);
    let l = st.log_ids;
    let g = replay(st.glog()).log;
    let i = n.index as int;
    assert(keys_ascend(l.key_log_ids@));
    lemma_at_view_beyond(l);
    if l.at_view(i) == Some(n) {
        if i == 0 {
            assert(log_id_wf(st.universe(), l.at_view(0)));
        } else {
            lemma_at_view_holds(l, i);
            assert(g[i - 1].term == enc(st.universe(), l.leader_at(i).term, l.leader_at(i).node_id));
        }
    }
}

/// [O4-7] The index past the last id, at a leader at least the last id's, lies above the last id (so `become_leader`
/// appends its blank entry exactly when the blank entry is past the last id).
pub proof fn lemma_noop_past(x: LogIdOf, n: LogIdOf)
    requires
        <crate::ports::openraft::type_config::alias::LeaderIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&n.leader_id, &x.leader_id) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),
        n.index == crate::ports::openraft::shims::verus_glue::succ_spec(x.index),
        x.index < u64::MAX,
    ensures
        <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&x, &n) == Some(core::cmp::Ordering::Less),
        <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&Some(x), &Some(n)) == Some(core::cmp::Ordering::Less),
{
    broadcast use vstd::laws_cmp::group_laws_cmp;
    assert(vstd::laws_cmp::obeys_cmp::<u64>());
    crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
}

/// [O4-7] The read log id `max(noop, committed)` (`get_read_log_id`, `ReadLogId::new`).
pub open spec fn read_lid(n: LogIdOf, committed: Option<LogIdOf>) -> LogIdOf {
    match committed {
        None => n,
        Some(c) => if <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&n, &c) == Some(core::cmp::Ordering::Greater) { n } else { c },
    }
}

/// [O4-7] A request's heartbeat component carrying its read context `x` (K row 36: the context of a read pending at
/// the sender when it sent the request, or 0): prev 0, no entry, commit 0.
pub open spec fn echo_msg(u: Set<u64>, v: VoteOf, x: int) -> LRaftMessage {
    LRaftMessage::AppendEntries {
        term: enc(u, v.leader_id.term, v.leader_id.node_id),
        leader: rank(u, v.leader_id.node_id),
        prev_index: 0int, prev_term: 0int, entry_term: 0int, value: 0int, entry_change: LConfChange::NoChange,
        has_entry: false, leader_commit: 0int, read_ctx: x,
    }
}

/// [O4-7] The echo: a success at the receiver's term, no match claimed, the context returned.
pub open spec fn echo_resp(s: LState, c: LConstants, x: int) -> LRaftMessage {
    LRaftMessage::AppendResponse { term: s.current_term, success: true, match_index: 0int, follower: c.my_id, read_ctx: x }
}

/// [A24] The read acknowledgement a follower hands out with its append reply (`ghost_ae_echo`): to the request's
/// leader, when the request carries a read context and this node follows at the request's vote; else nothing.
pub(crate) open spec fn echo_out(e: Engine, v: VoteOf, x: int) -> Seq<(int, LRaftMessage)> {
    let u = e.state.universe();
    if x != 0 && e.state.vote.data == v && v.committed && v.leader_id.node_id != e.config.id {
        seq![(rank(u, v.leader_id.node_id), echo_resp(replay(e.state.glog()), e.state.gc(), x))]
    } else {
        Seq::empty()
    }
}

/// [O4-7] `LFollowerHeartbeat`'s writes at the receiver's own term.
pub open spec fn echo_sets() -> Seq<(LogField, LogValue)> {
    seq![
        (LogField::SentLen, LogValue::VInt(0int)),
        (LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())),
        (LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())),
    ]
}

pub proof fn lemma_echo_sets(s: LState)
    ensures apply_sets(s, echo_sets()) == (LState { sent_len: 0int, pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), ..s }),
{
    let q = echo_sets();
    assert(q.take(3) =~= q);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 0);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 1);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 3);
}

impl Engine {
    /// [O4-7] After a request at vote `v` carrying the read context `x` (§2.11): a follower standing at `v` answers the
    /// request's heartbeat component, `LFollowerHeartbeat`, which echoes `x` (openraft acknowledges the leader's read
    /// clock on any reply at the leader's vote, a success or a conflict). Nothing is recorded for `x == 0` or when this
    /// node stands at another vote (a higher one: the reply is a refusal).
    #[verifier::rlimit(30)]   // [O12] at the default's edge: `log_ok` gained an opaque clause (`ahead_ok`)
    pub(crate) fn ghost_ae_echo(&mut self, Ghost(v): Ghost<VoteOf>, Ghost(x): Ghost<int>)
        requires
            old(self).inv(),
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![(rank(old(self).state.universe(), v.leader_id.node_id), echo_msg(old(self).state.universe(), v, x))]), // [O11] the log only grows; [A20-7] its receipt reads the message
            self.inv(),
            !crate::ports::openraft::coupling::recv::echoes(*old(self), v, x) ==> crate::ports::openraft::coupling::segment::recvs_in(self.state.glog(), old(self).state.glog().len() as int, Set::empty()),   // [A24, phase 2] no receipt when it does not echo
            // [A24] the acknowledgement rides the append reply: the send wrapper records it to the leader
            crate::protocol::ghost_log_io::sent_gains(old(self).output.gsent@@, self.output.gsent@@, crate::ports::openraft::coupling::wire::tg(echo_out(*old(self), v, x), crate::ports::openraft::coupling::wire::PMsg::Other)),   // [step 3] it rides the reply, which the leader reads through host rows
            crate::ports::openraft::coupling::wire::closed(old(self).state.universe(), old(self).state.gc().my_id, crate::ports::openraft::coupling::wire::tg(echo_out(*old(self), v, x), crate::ports::openraft::coupling::wire::PMsg::Other)),
            crate::ports::openraft_exec_bridge::outs_recorded(self.state.glog(), echo_out(*old(self), v, x)),
            // [A24, phase 2] the receive wrapper: the request's read probe joins the receive record when echoed
            crate::protocol::ghost_log_io::recvd_gains(old(self).output.grecvd@@, self.output.grecvd@@, crate::ports::openraft::coupling::recv::echo_trx(*old(self), v, x)),
            Engine::recv_step(*old(self), *self),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, output: crate::ports::openraft::engine::EngineOutput { gsent: self.output.gsent, grecvd: self.output.grecvd, ..old(self).output }, ..*old(self) }),
            self.state.gs.universe == old(self).state.gs.universe,   // [A20-7] the index space stays
    {
        let ghost pre = *self;
        let ghost u = self.state.universe();
        let ghost c = self.state.gc();
        let ghost s = replay(self.state.glog());
        let ghost echo = x != 0 && self.state.vote.data == v && v.committed && v.leader_id.node_id != self.config.id;
        let ghost src = rank(u, v.leader_id.node_id);
        let ghost m = echo_msg(u, v, x);
        let ghost sets = echo_sets();
        let ghost sends = seq![(src, echo_resp(s, c, x))];
        let ghost label = ActionLabel::FollowerHeartbeat { ae_term: s.current_term, ae_leader_commit: 0int, ae_read_ctx: x };
        proof {
            if echo {
                reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf);
                assert(s == pre.alpha());
                assert(pre.leader is None);
                assert(pre.candidate is None);
                assert(s.role is Follower);
                lemma_echo_sets(s);
                crate::ports::openraft::coupling::vote::lemma_send_one((src, echo_resp(s, c, x)));
                lemma_rank_bounds(u, v.leader_id.node_id);
                assert(LFollowerHeartbeat(s, apply_sets(s, sets), c, s.current_term, 0int, x, send_msgs(sends)));
                assert(segment_ok(s, c, Entry::Recv(src, m), sets, sends, label));
            }
        }
        self.state.record_segment_if(Ghost(echo), Ghost(Entry::Recv(src, m)), Ghost(sets), Ghost(sends), Ghost(label), Ghost(self.state.dep_now()));   // [O10-13] the echo rides the append reply: held until the accepted io flushes
        proof { let ghost xs = set![(src, m)]; crate::ports::openraft::coupling::grows::lemma_opener_reads_sub(echo, Entry::Recv(src, m), xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(pre.state, self.state, crate::ports::openraft::coupling::segment::opener_reads(echo, Entry::Recv(src, m)), xs); }   // [A20-7]
        let ghost s1 = self.state;   // [O10-13]
        let ghost g0 = self.state.gs;
        proof {
            Engine::lemma_wf_ghost_only(&pre, self);
            assert(self.alpha() == replay(self.state.glog()));
            Engine::lemma_out_frame_refl(pre.output);
            Engine::lemma_wire_ok_frame(pre, *self);
            RaftState::lemma_tick_grows(pre.state, s1); RaftState::lemma_moved_same(s1, self.state); RaftState::lemma_moved_trans(pre.state, s1, self.state);   // [O10-13]
            Engine::lemma_resp_ok_kept(pre, *self);
            crate::ports::openraft::coupling::sends::lemma_sends_frame(pre.state.glog(), self.state.glog(), c);
        }
        let ghost e_io = *self;
        proof {   // [port, A24] the send wrapper for the read acknowledgement: it joins the send record
            self.output.gsent.borrow_mut().cross(crate::ports::openraft::coupling::wire::tg(echo_out(pre, v, x), crate::ports::openraft::coupling::wire::PMsg::Other));
            crate::ports::openraft::coupling::wire::lemma_closed_none(pre.state.universe(), pre.state.gc().my_id, echo_out(pre, v, x), crate::ports::openraft::coupling::wire::PMsg::Other);
            crate::ports::openraft::coupling::wire::lemma_proj_tg(echo_out(pre, v, x), crate::ports::openraft::coupling::wire::PMsg::Other);
            Engine::lemma_inv_gsent(e_io, *self);
            if echo {
                assert(crate::ports::openraft::coupling::sends::sent_to(self.state.glog(), src, echo_resp(s, c, x)));
                crate::ports::openraft_exec_bridge::lemma_sent_to_recorded(self.state.glog(), src, echo_resp(s, c, x));
            }
            assert(echo_out(pre, v, x) =~= (if echo { seq![(src, echo_resp(s, c, x))] } else { Seq::empty() }));
        }
        let ghost e_s = *self;
        proof {   // [port, A24, phase 2] the receive wrapper for the read probe the request carried: it joins the receive record when echoed
            self.output.grecvd.borrow_mut().cross(crate::ports::openraft::coupling::recv::echo_trx(pre, v, x));
            Engine::lemma_inv_grecvd(e_s, *self);
            assert(crate::ports::openraft::coupling::recv::echo_trx(pre, v, x) =~= (if echo { seq![(src, m, crate::ports::openraft::coupling::wire::PMsg::Ann(36))] } else { Seq::empty() }));
            crate::ports::openraft::coupling::recv::lemma_recv_step_if(pre, *self, echo, (src, m, crate::ports::openraft::coupling::wire::PMsg::Ann(36)));
        }
    }

    /// [O4-7] A committed id above the leader's blank entry is of the leader's own vote: its leader is at most the
    /// current term's (it is a log id of the log) and at least the blank entry's, which is the vote's. (Discharges the
    /// boundary row `handle_get_linearizer` carried since O3.)
    pub(crate) proof fn lemma_committed_above_noop(&self)
        requires self.inv(), self.leader is Some,
        ensures match self.state.io_state.apply_progress.accepted {
            None => true,
            Some(c) => <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c, &self.leader.unwrap().noop_log_id) == Some(core::cmp::Ordering::Greater)
                ==> c.leader_id == self.leader.unwrap().noop_log_id.leader_id,
        },
    {
        broadcast use vstd::laws_cmp::group_laws_cmp;
        assert(vstd::laws_cmp::obeys_cmp::<u64>());
        let n = self.leader.unwrap().noop_log_id;
        let u = self.state.universe();
        if let Some(c) = self.state.io_state.apply_progress.accepted {
            if <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c, &n) == Some(core::cmp::Ordering::Greater) && c.leader_id != n.leader_id {
                assert(self.state.lid_in(c));
                lemma_enc_order(u, n.leader_id.term, n.leader_id.node_id, c.leader_id.term, c.leader_id.node_id);
                assert(false);
            }
        }
    }

    /// [O8-3d] The own-term barrier (`ensure_leader_log_committed`): a cluster commit at or above the leader's blank
    /// entry is of this leader's vote (its leader is at least the blank entry's, at most the committed vote's, which is
    /// at most this vote: `cc_lid_le`, `cc_le`), so it is at most the local commit (`lead_cc_e`), which then lies at or
    /// above the blank entry: the entry there is of the current term (S9's `committed_at_current_term_of`).
    pub(crate) proof fn lemma_barrier(&self)
        requires
            self.inv(), self.leader is Some,
            self.state.cc_lid() matches Some(y) && crate::ports::openraft::coupling::quorum::p_ge(Some(y), Some(self.leader.unwrap().noop_log_id)),
        ensures crate::ports::openraft::coupling::member::committed_at_current_term(self.state),
    {
        broadcast use vstd::laws_cmp::group_laws_cmp;
        assert(vstd::laws_cmp::obeys_cmp::<u64>());
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
        crate::ports::openraft::coupling::quorum::lemma_vp_facts_log_id();
        let st = self.state;
        let u = st.universe();
        let g = replay(st.glog()).log;
        let n = self.leader.unwrap().noop_log_id;
        let v = st.vote.data.leader_id;
        let cc = st.io_state.cluster_committed.value.unwrap();
        let y = cc.log_id.unwrap();
        let cv = cc.committed_vote.leader_id;
        // y's leader is at least the blank entry's, this vote's
        assert(n.leader_id == v && 1 <= n.index as int <= g.len());
        assert(log_id_wf(u, Some(y)));
        assert(log_id_wf(u, Some(n)));
        crate::ports::openraft::coupling::vote::lemma_log_id_ge(u, Some(y), Some(n));
        assert(enc(u, y.leader_id.term, y.leader_id.node_id) >= st.term_view());
        // at most the committed vote's leader, at most this vote's: so the committed vote is this vote
        assert(enc(u, y.leader_id.term, y.leader_id.node_id) <= enc(u, cv.term, cv.node_id) && u.contains(cv.node_id));
        crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(cv, true, v, st.vote.data.committed);
        crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(v, st.vote.data.committed, cv, true);
        lemma_enc_order(u, cv.term, cv.node_id, v.term, v.node_id);
        lemma_enc_order(u, v.term, v.node_id, cv.term, cv.node_id);
        assert(enc(u, cv.term, cv.node_id) <= st.term_view());
        assert(cv.term > 0) by { if cv.term == 0 { assert(enc(u, cv.term, cv.node_id) == 0); lemma_rank_bounds(u, v.node_id); } }
        assert(cv == v);
        // so the cluster commit is at most the local commit, which is then at or above the blank entry
        assert(!crate::ports::openraft::coupling::quorum::p_gt(Some(y), st.io_state.apply_progress.accepted));
        assert(st.io_state.apply_progress.accepted is Some);
        let c = st.io_state.apply_progress.accepted.unwrap();
        crate::ports::openraft::coupling::quorum::lemma_order(Some(c), Some(y), Some(n));
        assert(crate::ports::openraft::coupling::quorum::p_ge(Some(c), Some(n)));
        assert(st.lid_in(c));
        crate::ports::openraft::coupling::commit::lemma_ge_index(st, c, n);
        // the entry at the commit is of the current term: at or above the blank entry's, at most the term
        assert(c.index as int <= g.len());
        assert(g[n.index as int - 1].term == st.term_view());
        if n.index < c.index { assert(g[n.index as int - 1].term <= g[c.index as int - 1].term); }
        assert(g[c.index as int - 1].term <= st.term_view());
    }

    /// [O4-7] The read log id names a read index S7 accepts: at least the commit, in the log, at the current term.
    pub(crate) proof fn lemma_read_index(&self)
        requires self.inv(), self.leader is Some,
        ensures read_index_ok(self.alpha(), read_lid(self.leader.unwrap().noop_log_id, self.state.io_state.apply_progress.accepted).index as int),
    {
        broadcast use vstd::laws_cmp::group_laws_cmp;
        assert(vstd::laws_cmp::obeys_cmp::<u64>());
        reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
        self.lemma_committed_above_noop();
        let n = self.leader.unwrap().noop_log_id;
        let st = self.state;
        let u = st.universe();
        let g = replay(st.glog()).log;
        let s = self.alpha();
        assert(s.log == g && s.current_term == st.term_view() && s.commit_index == st.commit_view());
        if let Some(c) = st.io_state.apply_progress.accepted {
            let ci = c.index as int;
            assert(st.lid_in(c));
            if <LogIdOf as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&n, &c) == Some(core::cmp::Ordering::Greater) {
                // the blank entry: the commit lies at or below it
                if ci > n.index as int {
                    assert(st.log_ids.holds_index(ci));
                    assert(g[ci - 1].term == enc(u, c.leader_id.term, c.leader_id.node_id));
                    assert(g[n.index as int - 1].term <= g[ci - 1].term);
                    lemma_enc_order(u, c.leader_id.term, c.leader_id.node_id, n.leader_id.term, n.leader_id.node_id);
                    assert(c.leader_id == n.leader_id);
                    assert(false);
                }
            } else {
                // the committed id: the blank entry's or above it, so the leader's own
                crate::ports::openraft::shims::verus_glue::lemma_log_id_order(n, c);
                if c != n {
                    assert(c.leader_id == n.leader_id);
                    assert(ci >= 1);
                    assert(st.log_ids.holds_index(ci));
                    assert(g[ci - 1].term == enc(u, c.leader_id.term, c.leader_id.node_id));
                }
            }
        }
    }

    /// [O4-7] A candidate's blank entry (`establish`'s `into_leader`): its vote's, and the candidate's last log id when
    /// that is of the same leader, else the index past it.
    pub(crate) proof fn lemma_noop_of_candidate(&self, n: LogIdOf)
        requires
            self.wf(),
            self.candidate is Some,
            self.state.log_ids.last_spec() is Some,
            n.leader_id == self.candidate.unwrap().vote.leader_id,
            match self.candidate.unwrap().last_log_id {
                None => true,
                Some(x) => if x.leader_id == self.candidate.unwrap().vote.leader_id { n == x }
                    else { n.index == crate::ports::openraft::shims::verus_glue::succ_spec(x.index) },
            },
        ensures
            noop_new(self.state, n),
    {
        reveal(Engine::wf); reveal(Engine::candidate_wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        assert(keys_ascend(self.state.log_ids.key_log_ids@));
        lemma_at_view_last(self.state.log_ids);
    }

    /// [O4-7] A linearizable read at the leader (`handle_get_linearizer`): `LReadRequest` with the counter as its
    /// fresh context, the read index `ri`, local (no origin), and the leader's own acknowledgement.
    #[verifier::rlimit(120)]   // [O10-15] the leader invariant grew a clause
    #[verifier::spinoff_prover]
    pub(crate) fn ghost_read_request(&mut self, Ghost(ri): Ghost<int>, Ghost(key): Ghost<InstantOf>)
        requires
            old(self).inv(),
            old(self).leader is Some,
            read_index_ok(old(self).alpha(), ri),
            old(self).k48(key, old(self).state.gview()),   // [O4-7, K row 48] no clock entry is past the key
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), // [O11] the log only grows
            self.inv(),
            replay(self.state.glog()).pending_reads.len() == replay(old(self).state.glog()).pending_reads.len() + 1,
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        hide(crate::protocol::RaftOR::raft::LRestart); // [B45, M1b/M1c] the widened restart is not read here and tipped this over its limit
        let ghost pre = *self;
        let ghost s = replay(self.state.glog());
        let ghost c = self.state.gc();
        let ghost ctx = self.state.gs.next_ctx_g@;
        let ghost req = LReadReq { ctx: ctx, tag: ctx, read_index: ri, has_origin: false, origin: 0int, acks: Set::<int>::empty().insert(c.my_id) };   // [F9] a local read: its tag is its context
        let ghost reads = s.pending_reads.push(req);
        let ghost sets = seq![(LogField::PendingReads, LogValue::VReads(reads))];
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::ReadRequest { ctx: ctx, tag: ctx, read_index: ri, has_origin: false, origin: 0int };
        proof {
            assert(s == pre.alpha());
            lemma_read_ctxs_contains(s.pending_reads, ctx);
            assert(!read_ctxs(s.pending_reads).contains(ctx)) by {
                if read_ctxs(s.pending_reads).contains(ctx) {
                    let j = choose|j: int| 0 <= j < s.pending_reads.len() && (#[trigger] s.pending_reads[j]).ctx == ctx;
                    assert(replay(pre.state.glog()).pending_reads[j].ctx < ctx);
                }
            }
            assert(!s.served_ctxs.contains(ctx));
            assert(sets == Seq::<(LogField, LogValue)>::empty().push((LogField::PendingReads, LogValue::VReads(reads))));
            lemma_apply_sets_empty(s);
            lemma_apply_sets_push(s, Seq::<(LogField, LogValue)>::empty(), (LogField::PendingReads, LogValue::VReads(reads)));
            assert(apply_sets(s, sets) == LState { pending_reads: reads, ..s });
            assert(LReadRequest(s, apply_sets(s, sets), c, ctx, ctx, ri, false, 0int, send_msgs(no_sends)));
            assert(segment_ok(s, c, Entry::Tick, sets, no_sends, label));
        }
        self.state.record_segment_if(Ghost(true), Ghost(Entry::Tick), Ghost(sets), Ghost(no_sends), Ghost(label), Ghost(None));
        let ghost s1 = self.state;   // [O10-13]
        self.state.gs.next_ctx_g = Ghost(ctx + 1);
        self.state.gs.rkeys_g = Ghost(pre.state.gs.rkeys_g@.insert(ctx, key));
        let ghost mid = *self;
        proof {   // [A20-7] the growth so far, stated (the recording, then ghost fields only)
            assert(crate::ports::openraft::raft_state::RaftState::log_grows(&pre.state, &s1));
            assert(mid.state.gs.tl == s1.gs.tl);
            assert(crate::ports::openraft::raft_state::RaftState::log_grows(&pre.state, &mid.state));
        }
        proof {
            Engine::lemma_wf_ghost_only(&pre, self);
            assert(self.alpha() == replay(self.state.glog()));
            lemma_rank_bounds(self.state.universe(), self.config.id);
            let rs = replay(self.state.glog());
            assert(rs.log == replay(self.state.glog()).log);
            assert(rs.commit_index == self.state.commit_view());
            if let Some(x) = self.state.io_state.apply_progress.accepted { assert(self.state.lid_in(x)); }
        }
        self.state.ghost_send_all();   // [O4-7] the eager sends again: the new read's probes (§2.11)
        proof {
            crate::ports::openraft::coupling::grows::lemma_log_grows_trans(pre.state, mid.state, self.state);   // [A20-7]
            Engine::lemma_wf_ghost_only(&mid, self);
            assert(self.alpha() == replay(self.state.glog()));
            lemma_prefix_trans(pre.state.glog(), mid.state.glog(), self.state.glog());
            Engine::lemma_out_frame_refl(pre.output);
            Engine::lemma_wire_ok_frame(pre, *self);
            RaftState::lemma_tick_grows(pre.state, s1); RaftState::lemma_moved_same(s1, mid.state); RaftState::lemma_moved_trans(pre.state, s1, mid.state); RaftState::lemma_moved_trans(pre.state, mid.state, self.state);   // [O10-13]
            Engine::lemma_resp_ok_kept(pre, *self);
            let ks = self.state.gs.rkeys_g@;
            assert forall|j: int| #![trigger reads[j]] 0 <= j < reads.len() implies 1 <= reads[j].ctx < ctx + 1
                && reads[j].acks.contains(c.my_id) && ks.contains_key(reads[j].ctx) by {
                if j < s.pending_reads.len() { assert(reads[j] == replay(pre.state.glog()).pending_reads[j]); }
            }
            assert forall|a: int, b: int| #![trigger reads[a], reads[b]] 0 <= a < b < reads.len() implies reads[a].ctx < reads[b].ctx
                && !ilt(ks[reads[b].ctx], ks[reads[a].ctx]) by {
                assert(reads[a] == replay(pre.state.glog()).pending_reads[a]);
                assert(ks[reads[a].ctx] == pre.state.gs.rkeys_g@[reads[a].ctx]);
                if b < s.pending_reads.len() {
                    assert(reads[b] == replay(pre.state.glog()).pending_reads[b]);
                    assert(ks[reads[b].ctx] == pre.state.gs.rkeys_g@[reads[b].ctx]);
                }
            }
            // the read clock: no clock entry is past the new read's key (K row 48); the others' keys are kept
            let cp = self.leader.unwrap().clock_progress;
            assert forall|p: int, t: int| #![trigger reads[p], cp.entries@[t]]
                0 <= p < reads.len() && 0 <= t < cp.entries@.len() && cp.entries@[t].val is Some && ilt(ks[reads[p].ctx], cp.entries@[t].val.unwrap())
                implies reads[p].acks.contains(rank(self.state.universe(), cp.entries@[t].id)) by {
                if p < s.pending_reads.len() {
                    assert(reads[p] == replay(pre.state.glog()).pending_reads[p]);
                    assert(ks[reads[p].ctx] == pre.state.gs.rkeys_g@[reads[p].ctx]);
                } else {
                    assert(ks[reads[p].ctx] == key);
                }
            }
        }
    }

    /// [O4-7, K row 48] ReadIndex with a monotone clock: no voter's clock (an instant the leader recorded, at most
    /// `now`) lies past `key` (`now - 0`).
    pub(crate) open spec fn k48(&self, key: InstantOf, s: LState) -> bool {
        &&& self.leader matches Some(l) ==> forall|t: int| 0 <= t < l.clock_progress.entries@.len() && (#[trigger] l.clock_progress.entries@[t]).val is Some ==> !ilt(key, l.clock_progress.entries@[t].val.unwrap())   // [O8-3d] per entry
        &&& forall|p: int| #![trigger s.pending_reads[p]] 0 <= p < s.pending_reads.len() ==> !ilt(key, self.state.gs.rkeys_g@[s.pending_reads[p].ctx])   // the earlier keys are at most it
    }
}

/// [O4-7] The last pending read (of the first `n`) keyed before `t`, or -1.
pub open spec fn last_below(rs: Seq<LReadReq>, ks: Map<int, InstantOf>, t: InstantOf, n: int) -> int
    decreases n,
{
    if n <= 0 { -1 } else if ilt(ks[rs[n - 1].ctx], t) { n - 1 } else { last_below(rs, ks, t, n - 1) }
}

pub proof fn lemma_last_below(rs: Seq<LReadReq>, ks: Map<int, InstantOf>, t: InstantOf, n: int)
    requires 0 <= n <= rs.len(),
    ensures
        -1 <= last_below(rs, ks, t, n) < n,
        last_below(rs, ks, t, n) >= 0 ==> ilt(ks[rs[last_below(rs, ks, t, n)].ctx], t),
        forall|p: int| #![trigger rs[p]] last_below(rs, ks, t, n) < p < n ==> !ilt(ks[rs[p].ctx], t),
    decreases n,
{
    if n > 0 { lemma_last_below(rs, ks, t, n - 1); }
}

/// [O4-7] Queues with the same context at each position have the same contexts.
pub proof fn lemma_read_ctxs_same(a: Seq<LReadReq>, b: Seq<LReadReq>)
    requires a.len() == b.len(), forall|p: int| #![trigger a[p]] 0 <= p < a.len() ==> a[p].ctx == b[p].ctx,
    ensures read_ctxs(a) == read_ctxs(b),
{
    assert forall|x: int| read_ctxs(a).contains(x) == read_ctxs(b).contains(x) by {
        lemma_read_ctxs_contains(a, x);
        lemma_read_ctxs_contains(b, x);
        if read_ctxs(a).contains(x) { let j = choose|j: int| 0 <= j < a.len() && (#[trigger] a[j]).ctx == x; assert(b[j].ctx == x); }
        if read_ctxs(b).contains(x) { let j = choose|j: int| 0 <= j < b.len() && (#[trigger] b[j]).ctx == x; assert(a[j].ctx == x); }
    }
    assert(read_ctxs(a) =~= read_ctxs(b));
}

/// [O4-7] Before, then at most: before.
pub proof fn lemma_ilt_le(a: InstantOf, b: InstantOf, c: InstantOf)
    requires ilt(a, b), crate::ports::openraft::coupling::quorum::p_ge(Some(c), Some(b)),
    ensures ilt(a, c),
{
    crate::ports::openraft::shims::verus_glue::lemma_instant_order(a, b, c);
    crate::ports::openraft::shims::verus_glue::lemma_instant_order(b, c, a);
    crate::ports::openraft::shims::verus_glue::lemma_instant_order(c, b, a);
    crate::ports::openraft::shims::verus_glue::lemma_instant_order(a, c, b);
}

/// [O4-7] The acknowledgement: the voter acknowledged the reads at `0..=k`.
pub open spec fn ack_resp(term: int, voter: int, x: int) -> LRaftMessage {
    LRaftMessage::AppendResponse { term: term, success: true, match_index: 0int, follower: voter, read_ctx: x }
}

/// [A20-7] What `ghost_read_ack` reads: the acknowledgement of the newest read the stream's instant covers.
pub(crate) open spec fn ack_recv(pre: Engine, target: u64, t: InstantOf) -> (int, LRaftMessage) {
    let u = pre.state.universe();
    let s = replay(pre.state.glog());
    let rs = replay(pre.state.glog()).pending_reads;
    let ks = pre.state.gs.rkeys_g@;
    let k = last_below(rs, ks, t, rs.len() as int);
    let voter = rank(u, target);
    let x = if k >= 0 { rs[k].ctx } else { 0int };
    (voter, ack_resp(s.current_term, voter, x))
}

impl Engine {
    /// [O4-7] A `HeartbeatProgress(target, t)` that moved the leader's clock (§2.11; K row 49: `target` answered, at this
    /// leader's vote, the RPC this leader sent at `t`, whose read context was that of the last read queued before `t`):
    /// `LReadRecvAck` on the echo, for that read and every earlier one.
    pub(crate) fn ghost_read_ack(&mut self, Ghost(pre): Ghost<Engine>, Ghost(target): Ghost<u64>, Ghost(t): Ghost<InstantOf>)
        requires
            pre.inv(),
            pre.leader is Some,
            *old(self) == (Engine { leader: old(self).leader, ..pre }),
            old(self).leader matches Some(l2) && (*l2).wf()
                && (*l2).progress == (*pre.leader.unwrap()).progress
                && (*l2).committed_vote == (*pre.leader.unwrap()).committed_vote
                && (*l2).last_log_id == (*pre.leader.unwrap()).last_log_id
                && (*l2).noop_log_id == (*pre.leader.unwrap()).noop_log_id
                && (*l2).transfer_to == (*pre.leader.unwrap()).transfer_to
                && (*l2).clock_progress.quorum_set == (*pre.leader.unwrap()).clock_progress.quorum_set
                && (forall|i: int| 0 <= i < (*l2).clock_progress.entries@.len() ==> (*pre.leader.unwrap()).clock_progress.entries@.contains(#[trigger] (*l2).clock_progress.entries@[i])
                    || (((*l2).clock_progress.entries@[i].id == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&(*l2).committed_vote.leader_id) || (*l2).clock_progress.entries@[i].id == target)
                        && (*l2).clock_progress.entries@[i].val == Some(t))),   // [O8-3d] `update_clock`'s per-entry clause
            pre.state.universe().contains(target),   // [K row 49] a node of the universe
            target != pre.config.id,
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![ack_recv(pre, target, t)]), // [O11] the log only grows; [A20-7] its receipt reads the message
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        let ghost e1 = *self;
        let ghost u = pre.state.universe();
        let ghost c = pre.state.gc();
        let ghost s = replay(pre.state.glog());
        let ghost rs = replay(pre.state.glog()).pending_reads;
        let ghost ks = pre.state.gs.rkeys_g@;
        let ghost l1 = *pre.leader.unwrap();
        let ghost l2 = *e1.leader.unwrap();
        let ghost moved = l2.clock_progress != l1.clock_progress;
        let ghost k = last_below(rs, ks, t, rs.len() as int);
        let ghost rec = moved && k >= 0;
        let ghost voter = rank(u, target);
        let ghost x = if k >= 0 { rs[k].ctx } else { 0int };
        let ghost reads2 = crate::protocol::RaftOR::read_index::read_acked_range(rs, 0, k, voter);
        let ghost sets = seq![(LogField::PendingReads, LogValue::VReads(reads2))];
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::ReadRecvAck { ack_term: s.current_term, ctx: x, voter: voter, lo: 0int };
        let ghost opener = Entry::Recv(voter, ack_resp(s.current_term, voter, x));
        proof {
            reveal(Engine::wf); reveal(Engine::leader_wf);
            assert(s == pre.alpha());
            lemma_last_below(rs, ks, t, rs.len() as int);
            lemma_rank_bounds(u, target);
            if rec {
                lemma_read_ctxs_contains(rs, x);
                // the contexts ascend: the read with context `x` is the one at `k`
                let j = crate::protocol::RaftOR::read_index::read_pos(rs, x);
                assert(0 <= j < rs.len() && rs[j].ctx == x);
                if j < k { assert(rs[j].ctx < rs[k].ctx); } else if j > k { assert(rs[k].ctx < rs[j].ctx); }
                assert(j == k);
                lemma_apply_sets_empty(s);
                lemma_apply_sets_push(s, Seq::<(LogField, LogValue)>::empty(), (LogField::PendingReads, LogValue::VReads(reads2)));
                assert(sets == Seq::<(LogField, LogValue)>::empty().push((LogField::PendingReads, LogValue::VReads(reads2))));
                assert(apply_sets(s, sets) == LState { pending_reads: reads2, ..s });
                assert(crate::protocol::RaftOR::read_index::LReadRecvAck(s, apply_sets(s, sets), c, s.current_term, x, voter, 0int, send_msgs(no_sends)));
                assert(segment_ok(s, c, opener, sets, no_sends, label));
            }
        }
        self.state.record_segment_if(Ghost(rec), Ghost(opener), Ghost(sets), Ghost(no_sends), Ghost(label), Ghost(None));
        proof { let ghost xs = set![(voter, ack_resp(s.current_term, voter, x))]; crate::ports::openraft::coupling::grows::lemma_opener_reads_sub(rec, opener, xs); crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(e1.state, self.state, crate::ports::openraft::coupling::segment::opener_reads(rec, opener), xs); }   // [A20-7]
        let ghost s1 = self.state;   // [O10-13]
        proof {
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
            Engine::lemma_wf_ghost_only(&e1, self);
            assert(self.alpha() == replay(self.state.glog()));
            Engine::lemma_out_frame_refl(pre.output);
            Engine::lemma_wire_ok_frame(pre, *self);
            RaftState::lemma_moved_same(pre.state, e1.state); RaftState::lemma_tick_grows(e1.state, s1); RaftState::lemma_moved_same(s1, self.state);   // [O10-13]
            RaftState::lemma_moved_trans(pre.state, e1.state, s1); RaftState::lemma_moved_trans(pre.state, s1, self.state);
            Engine::lemma_resp_ok_kept(pre, *self);
            let rs2 = replay(self.state.glog()).pending_reads;
            assert(rs2.len() == rs.len());
            assert forall|p: int| #![trigger rs2[p]] 0 <= p < rs2.len() implies rs2[p].ctx == rs[p].ctx
                && rs[p].acks.subset_of(rs2[p].acks) && (rec && p <= k ==> rs2[p].acks.contains(voter)) by {}
            lemma_read_ctxs_same(rs, rs2);
            crate::ports::openraft::coupling::sends::lemma_sends_frame(pre.state.glog(), self.state.glog(), c);
            assert forall|a: int, b: int| #![trigger rs2[a], rs2[b]] 0 <= a < b < rs2.len() implies rs2[a].ctx < rs2[b].ctx
                && !ilt(ks[rs2[b].ctx], ks[rs2[a].ctx]) by {
                assert(rs2[a].ctx == rs[a].ctx && rs2[b].ctx == rs[b].ctx);
            }
            // the read clock
            let cp = l2.clock_progress;
            assert forall|p: int, i: int| #![trigger rs2[p], cp.entries@[i]]
                0 <= p < rs2.len() && 0 <= i < cp.entries@.len() && cp.entries@[i].val is Some && ilt(ks[rs2[p].ctx], cp.entries@[i].val.unwrap())
                implies rs2[p].acks.contains(rank(u, cp.entries@[i].id)) by {
                assert(rs2[p].ctx == rs[p].ctx);
                let e = cp.entries@[i];
                if l1.clock_progress.entries@.contains(e) {
                    let i0 = choose|i0: int| 0 <= i0 < l1.clock_progress.entries@.len() && l1.clock_progress.entries@[i0] == e;
                    assert(rs[p].acks.contains(rank(u, l1.clock_progress.entries@[i0].id)));
                } else if e.id == target {
                    assert(e.val == Some(t));
                    assert(p <= k);
                } else {
                    assert(rs[p].acks.contains(c.my_id));
                }
            }
            assert(self.wf());
        }
    }
}

/// [O4-7] Local reads answer with no message.
pub proof fn lemma_read_responses_local(term: int, rs: Seq<LReadReq>)
    requires forall|j: int| #![trigger rs[j]] 0 <= j < rs.len() ==> !rs[j].has_origin,
    ensures read_responses(term, rs) == Seq::<LRaftMessage>::empty(),
    decreases rs.len(),
{
    if rs.len() > 0 {
        assert forall|j: int| #![trigger rs.drop_last()[j]] 0 <= j < rs.drop_last().len() implies !rs.drop_last()[j].has_origin by {
            assert(rs.drop_last()[j] == rs[j]);
        }
        lemma_read_responses_local(term, rs.drop_last());
    }
}

/// [O4-7] The contexts of a suffix are contexts of the queue.
pub proof fn lemma_read_ctxs_skip(rs: Seq<LReadReq>, n: int)
    requires 0 <= n <= rs.len(),
    ensures forall|x: int| #[trigger] read_ctxs(rs.skip(n)).contains(x) ==> read_ctxs(rs).contains(x),
{
    assert forall|x: int| #[trigger] read_ctxs(rs.skip(n)).contains(x) implies read_ctxs(rs).contains(x) by {
        lemma_read_ctxs_contains(rs.skip(n), x);
        lemma_read_ctxs_contains(rs, x);
        let j = choose|j: int| 0 <= j < rs.skip(n).len() && (#[trigger] rs.skip(n)[j]).ctx == x;
        assert(rs[j + n].ctx == x);
    }
}

/// [O4-7] `LReadAnswer`'s writes: the queue past `k`, the contexts up to `k` retired.
pub open spec fn answer_sets(rs: Seq<LReadReq>, served: Set<int>, k: int) -> Seq<(LogField, LogValue)> {
    seq![
        (LogField::PendingReads, LogValue::VReads(rs.skip(k + 1))),
        (LogField::ServedCtxs, LogValue::VIntSet(served.union(read_ctxs(rs.take(k + 1))))),
    ]
}

impl Engine {
    /// [O4-7] The read clock's quorum: the last pending read keyed before the clock's quorum value is acknowledged by a
    /// majority. The voters whose clock is at least that value form a quorum of the leader's membership (O4-Q), one of
    /// whose view is the active configuration ([O8-3c]), and each acknowledged that read (`clock_ok`).
    pub(crate) proof fn lemma_clock_quorum(&self, qv: InstantOf, k: int)
        requires
            self.inv(),
            self.leader is Some,
            self.leader.unwrap().clock_progress.quorum_accepted == Some(qv),
            0 <= k < replay(self.state.glog()).pending_reads.len(),
            ilt(self.state.gs.rkeys_g@[replay(self.state.glog()).pending_reads[k].ctx], qv),
        ensures
            quorum_ok(replay(self.state.glog()).pending_reads[k].acks, self.alpha().config, self.alpha().outgoing),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf);
        broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
        crate::ports::openraft::coupling::quorum::lemma_vp_facts_instant();
        let l = *self.leader.unwrap();
        let cp = l.clock_progress;
        let u = self.state.universe();
        let acks = replay(self.state.glog()).pending_reads[k].acks;
        let servers = self.state.gc().servers;
        let qa = Some(qv);
        assert(l.wf());
        // sound, and `Some(qv)` is not the bottom
        assert(!crate::ports::openraft::coupling::quorum::p_ge(None::<InstantOf>, qa));
        let a = cp.at_least(qa);
        assert(cp.voters_ge_with(-1, qa, qa) =~= a) by {
            assert(Set::<int>::range(0, cp.voter_count as int).filter(|j: int| crate::ports::openraft::coupling::quorum::p_ge(cp.pw(-1, qa, j), qa))
                =~= Set::<int>::range(0, cp.voter_count as int).filter(|j: int| crate::ports::openraft::coupling::quorum::p_ge(cp.entries[j].progress_spec(), qa)));
        }
        assert(cp.quorum_set.is_quorum_spec(a));
        // [O8-3c] a quorum of the effective membership (the clock counts the progress's quorum set): in ranks a
        // quorum of the active configuration
        crate::ports::openraft::coupling::member::lemma_mem_same_trans(crate::ports::openraft::coupling::member::qs_mem(cp.quorum_set), crate::ports::openraft::coupling::member::qs_mem(l.progress.quorum_set), crate::ports::openraft::coupling::member::eff_mem(self.state));   // [O8-3d] a copy of the progress's quorum set
        self.state.lemma_qs_conf(cp.quorum_set, self.state.gview());
        crate::ports::openraft::coupling::member::lemma_mem_quorum_any(u, crate::ports::openraft::coupling::member::qs_mem(cp.quorum_set), a);
        crate::ports::openraft::coupling::member::lemma_mem_view_finite(u, crate::ports::openraft::coupling::member::qs_mem(cp.quorum_set));
        let b = a.intersect(u);
        // the ranks of those voters acknowledged the read
        let iv = idx_view(u, b);
        assert(iv.subset_of(acks)) by {
            assert forall|r: int| #[trigger] iv.contains(r) implies acks.contains(r) by {
                let n = choose|n: u64| #[trigger] b.contains(n) && r == rank(u, n);
                assert(cp.at_least(Some(qv)).contains(n));
                // [O8-3d] the voter's clock entry: past the read's key, so it acknowledged the read
                let ix = Set::<int>::range(0, cp.voter_count as int).filter(|j: int| crate::ports::openraft::coupling::quorum::p_ge(cp.entries[j].progress_spec(), qa));
                let j = choose|j: int| #[trigger] ix.contains(j) && cp.entries[j].id_spec() == n;
                assert(crate::ports::openraft::coupling::quorum::p_ge(cp.entries@[j].val, qa));
                lemma_ilt_le(self.state.gs.rkeys_g@[replay(self.state.glog()).pending_reads[k].ctx], qv, cp.entries@[j].val.unwrap());
                assert(acks.contains(rank(u, cp.entries@[j].id)));
            }
        }
        crate::ports::openraft::coupling::member::lemma_quorum_mono(iv, acks, self.state.active_conf().0, self.state.active_conf().1);
    }

    /// [O4-7] The reads up to `k` answered (`drain_satisfied`, or a single voter's read at once): `LReadAnswer`. They
    /// are local, so nothing is sent; their contexts retire.
    #[verifier::rlimit(500)]   // [O12] 60 before `log_ok` gained `ahead_ok`
    #[verifier::spinoff_prover]
    pub(crate) fn ghost_read_answer(&mut self, Ghost(k): Ghost<int>)
        requires
            old(self).inv(),
            k < replay(old(self).state.glog()).pending_reads.len(),
            k >= 0 ==> old(self).leader is Some && quorum_ok(replay(old(self).state.glog()).pending_reads[k].acks, old(self).alpha().config, old(self).alpha().outgoing),
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), // [O11] the log only grows
            self.inv(),
            // [O5] each answered read is witnessed by the log's last segment (`theorem_openraft_read_output`)
            k >= 0 ==> forall|j: int| #![trigger replay(old(self).state.glog()).pending_reads[j]] 0 <= j <= k ==>
                local_read_seg(self.state.glog(), boundaries(old(self).state.glog()).len() - 1, replay(old(self).state.glog()).pending_reads[j].ctx, replay(old(self).state.glog()).pending_reads[j].read_index),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        let ghost pre = *self;
        let ghost s = replay(self.state.glog());
        let ghost c = self.state.gc();
        let ghost rs = s.pending_reads;
        let ghost ans = k >= 0;
        let ghost x = if ans { rs[k].ctx } else { 0int };
        let ghost sets = answer_sets(rs, s.served_ctxs, k);
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::ReadAnswer { ctx: x };
        proof { if ans {
            assert(s == pre.alpha());
            lemma_read_ctxs_contains(rs, x);
            let j = crate::protocol::RaftOR::read_index::read_pos(rs, x);
            assert(0 <= j < rs.len() && rs[j].ctx == x);
            if j < k { assert(rs[j].ctx < rs[k].ctx); } else if j > k { assert(rs[k].ctx < rs[j].ctx); }
            assert(j == k);
            let q = sets;
            assert(q.take(2) =~= q);
            crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 0);
            crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 1);
            crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
            assert(apply_sets(s, sets) == (LState { pending_reads: rs.skip(k + 1), served_ctxs: s.served_ctxs.union(read_ctxs(rs.take(k + 1))), ..s }));
            lemma_apply_sets_empty(s);
            assert forall|j: int| #![trigger rs.take(k + 1)[j]] 0 <= j < rs.take(k + 1).len() implies !rs.take(k + 1)[j].has_origin by {
                assert(rs.take(k + 1)[j] == rs[j]);
            }
            lemma_read_responses_local(s.current_term, rs.take(k + 1));
            assert(LReadAnswer(s, apply_sets(s, sets), c, x, send_msgs(no_sends)));
            assert(segment_ok(s, c, Entry::Tick, sets, no_sends, label));
        } }
        self.state.record_segment_if(Ghost(ans), Ghost(Entry::Tick), Ghost(sets), Ghost(no_sends), Ghost(label), Ghost(None));
        let ghost s1 = self.state;   // [O10-13]
        let ghost g0 = self.state.gs;
        proof { RaftState::lemma_tick_grows(pre.state, s1); RaftState::lemma_moved_same(s1, self.state); RaftState::lemma_moved_trans(pre.state, s1, self.state); }   // [O10-13]
        proof { if !ans {
            Engine::lemma_wf_ghost_only(&pre, self);
            Engine::lemma_out_frame_refl(pre.output);
            Engine::lemma_wire_ok_frame(pre, *self);
            Engine::lemma_resp_ok_kept(pre, *self);
        } else {
            Engine::lemma_wf_ghost_only(&pre, self);
            assert(self.alpha() == replay(self.state.glog()));
            Engine::lemma_out_frame_refl(pre.output);
            Engine::lemma_wire_ok_frame(pre, *self);
            Engine::lemma_resp_ok_kept(pre, *self);
            lemma_read_ctxs_skip(rs, k + 1);
            crate::ports::openraft::coupling::sends::lemma_sends_frame(pre.state.glog(), self.state.glog(), c);
            let rs2 = rs.skip(k + 1);
            let ks = self.state.gs.rkeys_g@;
            assert forall|j: int| #![trigger rs2[j]] 0 <= j < rs2.len() implies rs2[j] == rs[j + k + 1] by {}
            assert forall|a: int, b: int| #![trigger rs2[a], rs2[b]] 0 <= a < b < rs2.len() implies rs2[a].ctx < rs2[b].ctx
                && !ilt(ks[rs2[b].ctx], ks[rs2[a].ctx]) by {
                assert(rs2[a] == rs[a + k + 1] && rs2[b] == rs[b + k + 1]);
            }
            assert forall|y: int| #[trigger] replay(self.state.glog()).served_ctxs.contains(y) implies 1 <= y < self.state.gs.next_ctx_g@ by {
                if !s.served_ctxs.contains(y) {
                    lemma_read_ctxs_contains(rs.take(k + 1), y);
                    let j = choose|j: int| 0 <= j < rs.take(k + 1).len() && (#[trigger] rs.take(k + 1)[j]).ctx == y;
                    assert(rs.take(k + 1)[j] == rs[j]);
                }
            }
            let cp = self.leader.unwrap().clock_progress;
            assert forall|p: int, i: int| #![trigger rs2[p], cp.entries@[i]]
                0 <= p < rs2.len() && 0 <= i < cp.entries@.len() && cp.entries@[i].val is Some && ilt(ks[rs2[p].ctx], cp.entries@[i].val.unwrap())
                implies rs2[p].acks.contains(rank(self.state.universe(), cp.entries@[i].id)) by {
                assert(rs2[p] == rs[p + k + 1]);
            }
            // [O5] the witnesses
            let l0 = pre.state.glog();
            lemma_segment_bounds(l0, Entry::Tick, sets, no_sends, label);
            let l = self.state.glog();
            assert(l == segment(l0, Entry::Tick, sets, no_sends, label));
            let k0 = boundaries(l0).len() - 1;
            lemma_boundaries_basic(l0);
            assert(0 <= k0 < boundaries(l).len() - 1);
            assert(replay(l.take(boundaries(l)[k0])) == replay(l0) && l.take(l0.len() as int) == l0);
            assert(boundaries(l)[k0 + 1] == l.len() && l.take(l.len() as int) == l);
            assert forall|j: int| #![trigger replay(pre.state.glog()).pending_reads[j]] 0 <= j <= k implies
                local_read_seg(l, k0, replay(pre.state.glog()).pending_reads[j].ctx, replay(pre.state.glog()).pending_reads[j].read_index) by {
                assert(s == pre.alpha());
                assert(s.role is Leader);
                assert(replay(l.take(boundaries(l)[k0])) == s);
                assert(replay(l.take(boundaries(l)[k0 + 1])) == replay(l));
                assert(s.pending_reads[j] == replay(pre.state.glog()).pending_reads[j]);
                assert(!s.pending_reads[j].has_origin);
                lemma_read_ctxs_contains(rs.take(k + 1), rs[j].ctx);
                assert(rs.take(k + 1)[j] == rs[j]);
                assert(read_ctxs(rs.take(k + 1)).contains(rs[j].ctx));
                assert(replay(l).served_ctxs == replay(self.state.glog()).served_ctxs);
                assert(replay(l).served_ctxs.contains(rs[j].ctx));
                let pr = replay(l.take(boundaries(l)[k0]));
                assert(pr.pending_reads[j].ctx == rs[j].ctx && pr.pending_reads[j].read_index == rs[j].read_index && !pr.pending_reads[j].has_origin);
                assert(0 <= j < pr.pending_reads.len());
            }
        } }
    }

    /// [B row 51, restated 2026-10-31] The active configuration is this node alone, and the outgoing one is empty or
    /// this node alone. This is what upstream's `is_self_quorum` (the read clock has one voter, the leader) means: the
    /// clock counts the effective membership's voters (`qs_inv`), and a joint membership's halves are non-empty. The
    /// row first said the universe is this node alone, which is false once a membership change leaves one voter.
    pub(crate) open spec fn self_conf(&self) -> bool {
        let one = Set::<int>::empty().insert(self.state.gc().my_id);
        &&& self.alpha().config =~= one
        &&& (self.alpha().outgoing =~= Set::<int>::empty() || self.alpha().outgoing =~= one)
    }

    /// [contract audit, B row 51] `is_self_quorum` in the spec: the read clock has one voter, this leader. The clock's
    /// voter prefix holds its quorum set's voters (`voters_ok`, in `Leader::wf`), a copy of the effective membership
    /// (`qs_inv`) whose configurations are not empty (`mem_wf`): each of them is this node alone, so the active
    /// configuration is, and the outgoing one is empty or this node alone.
    pub(crate) proof fn lemma_self_conf(&self)
        requires
            self.inv(),
            self.leader is Some,
            (*self.leader.unwrap()).clock_progress.voter_count == 1,
            VecProgressEntry::id_spec(&(*self.leader.unwrap()).clock_progress.entries@[0])
                == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&(*self.leader.unwrap()).committed_vote.leader_id),
        ensures self.self_conf(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf);
        broadcast use vstd::laws_cmp::group_laws_cmp;
        crate::ports::openraft::coupling::quorum::lemma_vp_facts_instant();
        let l = *self.leader.unwrap();
        let cp = l.clock_progress;
        let u = self.state.universe();
        let me = self.config.id;
        let one_id = Set::<u64>::empty().insert(me);
        let one = Set::<int>::empty().insert(self.state.gc().my_id);
        assert(l.wf());
        assert(<crate::ports::openraft::proposer::LeaderQuorumSet as QuorumSet>::ids_cond());
        assert(cp.voters_ok());
        // the clock's one voter is this node
        assert(cp.entries@[0].id == me);
        let ids = crate::ports::openraft::coupling::quorum::ids_upto(cp.entries@, 1);
        assert(ids =~= one_id) by {
            assert(Set::<int>::range(0, 1).contains(0));
            assert forall|x: u64| ids.contains(x) implies x == me by {
                let j = choose|j: int| #[trigger] Set::<int>::range(0, 1).contains(j) && cp.entries@[j].id_spec() == x;
                assert(j == 0);
            }
        }
        // the quorum set's voters: the union of its configurations
        let qc = crate::ports::openraft::coupling::member::qs_mem(cp.quorum_set);
        assert(crate::ports::openraft::coupling::quorum::union_upto(qc.configs@, qc.configs@.len() as int) == one_id);
        crate::ports::openraft::coupling::member::lemma_mem_same_trans(qc, crate::ports::openraft::coupling::member::qs_mem(l.progress.quorum_set), crate::ports::openraft::coupling::member::eff_mem(self.state));
        self.state.lemma_qs_conf(cp.quorum_set, self.state.gview());
        // every configuration is this node alone (it lies in the union and is not empty)
        assert forall|i: int| 0 <= i < qc.configs.len() implies #[trigger] qc.configs[i]@ == one_id by {
            assert forall|x: u64| qc.configs[i]@.contains(x) implies x == me by {
                crate::ports::openraft::coupling::quorum::lemma_union_contains(qc.configs@, qc.configs@.len() as int, x);
                assert(qc.configs@[i]@.contains(x));
            }
            assert(qc.configs[i]@.len() >= 1);
            let y = qc.configs[i]@.choose();
            if !qc.configs[i]@.contains(y) { assert(qc.configs[i]@ =~= Set::<u64>::empty()); }
            assert(qc.configs[i]@ =~= one_id);
        }
        // in ranks: this node's rank, its spec id
        assert(idx_view(u, one_id) =~= one) by {
            broadcast use vstd::set::Set::lemma_map_contains;
            assert forall|r: int| idx_view(u, one_id).contains(r) implies r == self.state.gc().my_id by {
                let x = choose|x: u64| one_id.contains(x) && #[trigger] rank(u, x) == r;
            }
            assert(one_id.contains(me));
        }
        if qc.configs.len() >= 2 {
            assert(qc.configs[1]@ == one_id && qc.configs[0]@ == one_id);
        } else {
            assert(qc.configs[0]@ == one_id);
        }
    }

    /// [O4-7, B row 51] A self quorum: the active configuration is this node alone (and so is the outgoing one, if
    /// any), so its own acknowledgement is a majority of each.
    pub(crate) proof fn lemma_self_quorum(&self, k: int)
        requires
            self.inv(),
            0 <= k < replay(self.state.glog()).pending_reads.len(),
            self.self_conf(),
        ensures
            quorum_ok(replay(self.state.glog()).pending_reads[k].acks, self.alpha().config, self.alpha().outgoing),
    {
        let u = self.state.universe();
        let acks = replay(self.state.glog()).pending_reads[k].acks;
        let me = self.state.gc().my_id;
        let one = Set::<int>::empty().insert(me);
        lemma_rank_bounds(u, self.config.id);
        assert(acks.contains(me));
        assert(acks.intersect(one) =~= one);
        assert(one.len() == 1) by { broadcast use vstd::set::lemma_set_empty_len; vstd::set::lemma_set_insert_len(Set::<int>::empty(), me); }
    }
}

} // verus!
