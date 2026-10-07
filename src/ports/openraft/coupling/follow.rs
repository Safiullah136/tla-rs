//! [O4-4] The follower's side of an AppendEntries request (coupling.md §2.8): the vote adopted (`LStepDown` when the
//! term rises), a refusal (`LRejectAppendEntries`, with S3's cut), the accept one component per entry
//! (`LFollowerAppendEntries`).

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay, apply_set, fully_closed};
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::coupling::segment::*;
use crate::ports::openraft::coupling::vote::{sets_step_down, lemma_sets_step_down, step_down_post};
use crate::ports::openraft::coupling::leader::payload_value;
use crate::ports::openraft::engine::{Engine, EngineOutput};
use crate::ports::openraft::raft_state::RaftState;
use crate::ports::openraft::coupling::gstate::GhostState;
use crate::protocol::RaftOR::raft::{LRejectAppendEntries, durable_after_cut};
use crate::ports::openraft::raft::message::LogSegment;
use crate::ports::openraft::type_config::alias::{LogIdOf, VoteOf};

verus! {

pub type EntryT = <crate::ports::openraft::type_config_impl::C as crate::ports::openraft::RaftTypeConfig>::Entry;

/// An entry as the spec reads it: its leader's encoded term, its payload's value, no configuration change (gate).
pub open spec fn ent_view(u: Set<u64>, e: EntryT) -> LLogEntry {
    LLogEntry { term: enc(u, e.log_id.leader_id.term, e.log_id.leader_id.node_id), value: payload_value(e.payload), change: LConfChange::NoChange }
}

/// A component of a request at vote `v`: prev `p`, and the entry `e` if any; commit 0 (§2.8).
pub open spec fn comp_msg(u: Set<u64>, v: VoteOf, p: Option<LogIdOf>, e: Option<EntryT>) -> LRaftMessage {
    LRaftMessage::AppendEntries {
        term: enc(u, v.leader_id.term, v.leader_id.node_id),
        leader: rank(u, v.leader_id.node_id),
        prev_index: log_id_index(p),
        prev_term: log_id_term(u, p),
        entry_term: match e { Some(x) => ent_view(u, x).term, None => 0 },
        value: match e { Some(x) => ent_view(u, x).value, None => 0 },
        entry_change: LConfChange::NoChange,
        has_entry: e is Some,
        leader_commit: 0,
        read_ctx: 0,
    }
}

/// The request's first component (the one a refusal answers).
pub open spec fn first_comp(u: Set<u64>, v: VoteOf, seg: LogSegment) -> LRaftMessage {
    comp_msg(u, v, seg.prev_log_id, if seg.entries.len() > 0 && seg.entries@[0].log_id.index > 0 { Some(seg.entries@[0]) } else { None })
}

impl Engine {
    /// [O4-4, K row 36] A request from the network is well formed: a committed vote above term 0 of another node of the
    /// universe, its log ids well formed and at most the vote's leader, no membership entry (the static gate).
    pub(crate) open spec fn ae_req_ok(&self, v: VoteOf, seg: LogSegment) -> bool {
        let u = self.state.universe();
        &&& v.committed
        &&& v.leader_id.term > 0
        &&& u.contains(v.leader_id.node_id)
        &&& v.leader_id.node_id != self.config.id
        &&& log_id_wf(u, seg.prev_log_id)
        &&& forall|i: int| #![trigger seg.entries@[i]] 0 <= i < seg.entries.len() ==> log_id_wf(u, Some(seg.entries@[i].log_id))
                && enc(u, seg.entries@[i].log_id.leader_id.term, seg.entries@[i].log_id.leader_id.node_id) <= enc(u, v.leader_id.term, v.leader_id.node_id)
                && !(seg.entries@[i].payload is Membership)
    }

    /// [O4-4] The vote of a request adopted (`update_vote` succeeded): `LStepDown` to its term when it rises; the same
    /// ballot changes nothing in the view (the node was already following it).
    pub(crate) fn ghost_ae_vote(&mut self, Ghost(pre): Ghost<Engine>, Ghost(v): Ghost<VoteOf>, Ghost(m): Ghost<LRaftMessage>)
        requires
            pre.inv(),
            v.committed, v.leader_id.term > 0,
            pre.state.universe().contains(v.leader_id.node_id),
            v.leader_id.node_id != pre.config.id,
            m is AppendEntries,
            crate::protocol::RaftOR::ghost_log::msg_term(m) == enc(pre.state.universe(), v.leader_id.term, v.leader_id.node_id),
            old(self).wf(),
            old(self).config.id == pre.config.id,
            old(self).state.gs == pre.state.gs,
            out_frame(pre.output, old(self).output),
            // `update_vote`'s outcome
            crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(v.leader_id, v.committed, pre.state.vote.data.leader_id, pre.state.vote.data.committed)),
            old(self).state.vote.data == v,
            old(self).leader is None, old(self).candidate is None,
            old(self).state.log_ids == pre.state.log_ids,
            old(self).state.io_state.apply_progress == pre.state.io_state.apply_progress,
        ensures
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
            pre.state.glog().is_prefix_of(self.state.glog()),
            replay(self.state.glog()).current_term == enc(pre.state.universe(), v.leader_id.term, v.leader_id.node_id),
            replay(self.state.glog()).role is Follower,
    {
        let ghost u = pre.state.universe();
        let ghost c = pre.state.gc();
        let ghost s = replay(pre.state.glog());
        let ghost w = pre.state.vote.data.leader_id;
        let ghost r = v.leader_id;
        let ghost src = rank(u, r.node_id);
        let ghost t = enc(u, r.term, r.node_id);
        let ghost down = t > s.current_term;
        let ghost opener = Entry::Recv(src, m);
        let ghost down_sets = sets_step_down(t);
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::StepDown { new_term: t };
        let ghost old_self = *self;
        proof {
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf);
            lemma_sets_step_down(s, t);
            lemma_apply_sets_empty(s);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(r, v.committed, w, pre.state.vote.data.committed);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(r, v.committed, w, pre.state.vote.data.committed);
            lemma_enc_order(u, w.term, w.node_id, r.term, r.node_id);
            lemma_enc_order(u, r.term, r.node_id, w.term, w.node_id);
            assert(s == pre.alpha());
            assert(t >= s.current_term);
            if !down {
                // the same ballot: the node already followed it (a leader's or a candidate's ballot names this node)
                assert(t == s.current_term);
                assert(r == w);
                assert(pre.leader is None && pre.candidate is None);
            }
            if down {
                assert(segment_ok(s, c, opener, down_sets, no_sends, label));
            }
        }
        self.state.record_segment_if(Ghost(down), Ghost(opener), Ghost(down_sets), Ghost(no_sends), Ghost(label));
        let ghost g0 = self.state.gs;
        self.state.gs.voted_g = Ghost(if down { false } else { g0.voted_g@ });
        self.state.gs.voted_for_g = Ghost(if down { 0int } else { g0.voted_for_g@ });
        self.state.gs.votes_g = Ghost(if down { Set::<int>::empty() } else { g0.votes_g@ });
        self.state.gs.reads_g = Ghost(if down { Seq::<LReadReq>::empty() } else { g0.reads_g@ });
        self.state.gs.served_g = Ghost(if down { Set::<int>::empty() } else { g0.served_g@ });
        self.state.gs.accepted_g = Ghost(if down { 0int } else { g0.accepted_g@ });
        self.state.gs.sent_g = Ghost(if down { 0int } else { g0.sent_g@ });
        proof {
            Engine::lemma_wf_ghost_only(&old_self, self);
            let a = self.alpha();
            let rp = replay(self.state.glog());
            if down {
                assert(rp == step_down_post(s, t));
            } else {
                assert(rp == s);
            }
            assert(a.current_term == rp.current_term);
            assert(a.role == rp.role);
            assert(a.has_voted == rp.has_voted);
            assert(a.voted_for == rp.voted_for);
            assert(a.log == rp.log);
            assert(a.commit_index == rp.commit_index);
            assert(a.votes_granted == rp.votes_granted);
            assert(a.match_index == rp.match_index);
            assert(a.next_index == rp.next_index);
            assert(a.pending_reads == rp.pending_reads);
            assert(a.served_ctxs == rp.served_ctxs);
            assert(a.config == rp.config);
            assert(a.outgoing == rp.outgoing);
            assert(a.conf_index == rp.conf_index);
            assert(a.accepted == rp.accepted);
            assert(a.durable_len == rp.durable_len);
            assert(a.sent_len == rp.sent_len);
            assert(self.alpha() == replay(self.state.glog()));
            Engine::lemma_wire_ok_frame(pre, *self);
            if !down { crate::ports::openraft::coupling::sends::lemma_sends_frame(pre.state.glog(), self.state.glog(), c); }
        }
    }
}


/// A refusal's reply.
pub open spec fn reject_resp(s: LState, c: LConstants) -> LRaftMessage {
    LRaftMessage::AppendResponse { term: s.current_term, success: false, match_index: 0, follower: c.my_id, read_ctx: 0 }
}

pub open spec fn reject_label(m: LRaftMessage) -> ActionLabel {
    ActionLabel::RejectAppendEntries {
        ae_term: m->AppendEntries_term, ae_prev_index: m->AppendEntries_prev_index, ae_prev_term: m->AppendEntries_prev_term,
        ae_has_entry: m->AppendEntries_has_entry, ae_read_ctx: m->AppendEntries_read_ctx, reply_ctx: 0,
    }
}

/// A refusal's writes: the cut at `n` (S3), or none.
pub open spec fn cut_sets(s: LState, cut: Option<int>) -> Seq<(LogField, LogValue)> {
    match cut {
        Some(n) => seq![(LogField::RaftLog, LogValue::VLog(s.log.take(n))), (LogField::DurableLen, LogValue::VInt(durable_after_cut(s, n)))],
        None => Seq::<(LogField, LogValue)>::empty(),
    }
}

pub open spec fn reject_post(s: LState, cut: Option<int>) -> LState {
    match cut { Some(n) => LState { log: s.log.take(n), durable_len: durable_after_cut(s, n), ..s }, None => s }
}

pub proof fn lemma_cut_sets(s: LState, cut: Option<int>)
    ensures apply_sets(s, cut_sets(s, cut)) == reject_post(s, cut),
{
    lemma_apply_sets_empty(s);
    if let Some(n) = cut {
        let q = cut_sets(s, cut);
        assert(q.take(2) =~= q);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 0);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 1);
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
    }
}

impl RaftState {
    /// [O4-4] A refusal of the component `m` from `src`, with S3's cut at `n` if `cut` is `Some(n)`:
    /// `LRejectAppendEntries` (the caller shows its guard).
    pub fn ghost_reject(&mut self, Ghost(src): Ghost<int>, Ghost(m): Ghost<LRaftMessage>, Ghost(cut): Ghost<Option<int>>)
        requires
            old(self).log_ok(),
            fully_closed(old(self).glog()),
            m is AppendEntries,
            LRejectAppendEntries(replay(old(self).glog()), reject_post(replay(old(self).glog()), cut), old(self).gc(),
                m->AppendEntries_term, m->AppendEntries_prev_index, m->AppendEntries_prev_term, m->AppendEntries_has_entry,
                m->AppendEntries_read_ctx, 0, seq![reject_resp(replay(old(self).glog()), old(self).gc())]),
        ensures
            self.log_ok(),
            fully_closed(self.glog()),
            old(self).glog().is_prefix_of(self.glog()),
            replay(self.glog()) == reject_post(replay(old(self).glog()), cut),
            *self == (RaftState { gs: GhostState {
                log: self.gs.log,
                log_g: Ghost(match cut { Some(n) => old(self).gs.log_g@.take(n), None => old(self).gs.log_g@ }),
                durable_g: Ghost(match cut { Some(n) => durable_after_cut(replay(old(self).glog()), n), None => old(self).gs.durable_g@ }),
                ..old(self).gs }, ..*old(self) }),
    {
        let ghost s = replay(self.glog());
        let ghost c = self.gc();
        let ghost sets = cut_sets(s, cut);
        let ghost sends = seq![(src, reject_resp(s, c))];
        let ghost label = reject_label(m);
        proof {
            lemma_cut_sets(s, cut);
            crate::ports::openraft::coupling::vote::lemma_send_one((src, reject_resp(s, c)));
            assert(segment_ok(s, c, Entry::Recv(src, m), sets, sends, label));
        }
        self.record_segment_if(Ghost(true), Ghost(Entry::Recv(src, m)), Ghost(sets), Ghost(sends), Ghost(label));
        let ghost g0 = self.gs;
        self.gs.log_g = Ghost(match cut { Some(n) => g0.log_g@.take(n), None => g0.log_g@ });
        self.gs.durable_g = Ghost(match cut { Some(n) => durable_after_cut(s, n), None => g0.durable_g@ });
    }
}


impl Engine {
    /// [O4-4] A request whose vote is lower than this node's (`update_vote` refused it): `LRejectAppendEntries` on its
    /// first component, the term being lower. Nothing else changes.
    pub(crate) fn ghost_ae_low_vote(&mut self, Ghost(pre): Ghost<Engine>, Ghost(v): Ghost<VoteOf>, Ghost(seg): Ghost<LogSegment>)
        requires
            pre.inv(),
            pre.ae_req_ok(v, seg),
            *old(self) == (Engine { output: old(self).output, ..pre }),
            out_frame(pre.output, old(self).output),
            !crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(v.leader_id, v.committed, pre.state.vote.data.leader_id, pre.state.vote.data.committed)),
        ensures
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        let ghost u = pre.state.universe();
        let ghost c = pre.state.gc();
        let ghost s = replay(pre.state.glog());
        let ghost w = pre.state.vote.data.leader_id;
        let ghost r = v.leader_id;
        let ghost m = first_comp(u, v, seg);
        proof {
            reveal(Engine::wf);
            broadcast use vstd::laws_cmp::group_laws_cmp;
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(r, v.committed, w, pre.state.vote.data.committed);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(w, pre.state.vote.data.committed, r, v.committed);
            lemma_enc_order(u, r.term, r.node_id, w.term, w.node_id);
            assert(s == pre.alpha());
            assert(m->AppendEntries_term < s.current_term);
            assert(LRejectAppendEntries(s, reject_post(s, None), c, m->AppendEntries_term, m->AppendEntries_prev_index, m->AppendEntries_prev_term,
                m->AppendEntries_has_entry, m->AppendEntries_read_ctx, 0, seq![reject_resp(s, c)]));
        }
        let ghost old_self = *self;
        self.state.ghost_reject(Ghost(rank(u, r.node_id)), Ghost(m), Ghost(None));
        proof {
            Engine::lemma_wf_ghost_only(&old_self, self);
            assert(self.alpha() == replay(self.state.glog()));
            Engine::lemma_wire_ok_frame(pre, *self);
            crate::ports::openraft::coupling::sends::lemma_sends_frame(pre.state.glog(), self.state.glog(), c);
        }
    }
}

} // verus!
