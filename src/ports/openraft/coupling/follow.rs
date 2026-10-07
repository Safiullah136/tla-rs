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
use crate::protocol::RaftOR::raft::{LRejectAppendEntries, durable_after_cut, LFollowerAppendEntries, ae_log_after, ae_accepted_after, ae_entry_count, prev_log_ok, truncate_ok};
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
        // [K2] index 0 holds the one initialization entry; [B row 37] what the request says at or below this node's
        // commit is this node's log (the committed prefix is in every leader's log)
        &&& seg.prev_log_id matches Some(p) ==> self.state.ids_agree_at(p)
        &&& forall|i: int| #![trigger seg.entries@[i]] 0 <= i < seg.entries.len() ==> self.state.ids_agree_at(seg.entries@[i].log_id)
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


impl RaftState {
    /// [O4-4] A log id of a request agrees with this node's log where this node knows it must: at index 0 (if it holds
    /// one) and at or below the commit index.
    pub open spec fn ids_agree_at(&self, x: LogIdOf) -> bool {
        &&& (x.index == 0 && self.log_ids.at_view(0) is Some) ==> self.log_ids.at_view(0) == Some(x)
        &&& (x.index >= 1 && (x.index as int) <= self.commit_view()) ==> self.log_ids.at_view(x.index as int) == Some(x)
    }
}

impl Engine {
    /// [O4-4] A request whose prev conflicts (`ensure_log_consecutive` refused it after cutting the log at the prev):
    /// `LRejectAppendEntries` on its first component, with S3's cut when there was an entry at the prev's index.
    pub(crate) fn ghost_ae_conflict(&mut self, Ghost(mid): Ghost<Engine>, Ghost(v): Ghost<VoteOf>, Ghost(seg): Ghost<LogSegment>)
        requires
            mid.inv(),
            mid.ae_req_ok(v, seg),
            mid.state.vote.data == v, mid.leader is None, mid.candidate is None,
            mid.state.has_room(),
            seg.prev_log_id is Some,
            ({
                let p = seg.prev_log_id.unwrap();
                &&& p.index as int > mid.state.commit_view() || (p.index == 0 && mid.state.io_state.apply_progress.accepted is None)
                &&& mid.state.log_ids.at_view(p.index as int) != Some(p)
                &&& old(self).state.log_ids.purged == mid.state.log_ids.purged
                &&& forall|j: int| #![trigger old(self).state.log_ids.at_view(j)] j < p.index ==> old(self).state.log_ids.at_view(j) == mid.state.log_ids.at_view(j)
                &&& forall|j: int| #![trigger old(self).state.log_ids.at_view(j)] j >= p.index ==> old(self).state.log_ids.at_view(j) is None
                &&& (p.index >= 1 && p.index as int <= mid.state.log_ids.last_index_view()) ==> old(self).state.log_ids.last_index_view() == p.index - 1
                &&& mid.state.log_ids.at_view(p.index as int) is None ==> old(self).state.log_ids == mid.state.log_ids
            }),
            old(self).state.wf(),
            old(self).state.vote == mid.state.vote,
            old(self).state.io_state == mid.state.io_state,
            old(self).state.gs == mid.state.gs,
            old(self).config == mid.config, old(self).leader == mid.leader, old(self).candidate == mid.candidate,
            old(self).pre_candidate == mid.pre_candidate,
            out_frame(mid.output, old(self).output),
        ensures
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        let ghost u = mid.state.universe();
        let ghost c = mid.state.gc();
        let ghost s = replay(mid.state.glog());
        let ghost p = seg.prev_log_id.unwrap();
        let ghost pi = p.index as int;
        let ghost m = first_comp(u, v, seg);
        let ghost pre_ids = mid.state.log_ids;
        let ghost cut: Option<int> = if pre_ids.at_view(pi) is Some { Some(pi - 1) } else { None };
        proof {
            reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
            assert(s == mid.alpha());
            assert(s.role is Follower && s.current_term == enc(u, v.leader_id.term, v.leader_id.node_id));
            lemma_at_view_beyond(pre_ids);
            if pi >= 1 {
                lemma_at_view_holds(pre_ids, pi);
                if let Some(l) = pre_ids.at_view(pi) {
                    // another log id at the prev's index: another leader, so another spec term
                    assert(l.index == p.index && l != p);
                    assert(l.leader_id != p.leader_id);
                    assert(s.log[pi - 1].term == enc(u, l.leader_id.term, l.leader_id.node_id));
                    lemma_enc_order(u, l.leader_id.term, l.leader_id.node_id, p.leader_id.term, p.leader_id.node_id);
                    lemma_enc_order(u, p.leader_id.term, p.leader_id.node_id, l.leader_id.term, l.leader_id.node_id);
                    assert(s.log[pi - 1].term != m->AppendEntries_prev_term);
                } else {
                    assert(pi > s.log.len());
                }
            }
            assert(LRejectAppendEntries(s, reject_post(s, cut), c, m->AppendEntries_term, m->AppendEntries_prev_index, m->AppendEntries_prev_term,
                m->AppendEntries_has_entry, m->AppendEntries_read_ctx, 0, seq![reject_resp(s, c)]));
        }
        let ghost old_self = *self;
        self.state.ghost_reject(Ghost(rank(u, v.leader_id.node_id)), Ghost(m), Ghost(cut));
        proof {
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
            reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
            let st = self.state;
            let g2 = st.gs.log_g@;
            let ids = st.log_ids;
            lemma_at_view_beyond(ids);
            lemma_at_view_last(ids);
            lemma_at_view_last(pre_ids);
            // the shadow log is the log ids' prefix below the cut
            if cut is Some {
                assert(pi >= 1) by { if pi == 0 { assert(pre_ids.at_view(0) is Some); } }
                assert(pi <= pre_ids.last_index_view());
                assert(g2.len() == pi - 1);
            }
            assert(g2.len() == ids.last_index_view());
            assert forall|q: int| #![trigger g2[q]] 0 <= q < g2.len() && ids.holds_index(q + 1) implies
                g2[q].term == enc(u, ids.leader_at(q + 1).term, ids.leader_at(q + 1).node_id)
                && u.contains(ids.leader_at(q + 1).node_id) && ids.leader_at(q + 1).term > 0 by {
                lemma_at_view_holds(ids, q + 1);
                lemma_at_view_holds(pre_ids, q + 1);
                assert(q + 1 < pi);
                assert(g2[q] == mid.state.gs.log_g@[q]);
            }
            assert(self.alpha() == replay(self.state.glog()));
            Engine::lemma_wire_ok_frame(mid, *self);
            if cut is Some {
                // the new last id is the old one at `pi - 1`: well formed (a held entry's, or the initialization entry's)
                let q = pi - 1;
                assert(ids.at_view(q) == pre_ids.at_view(q));
                if q >= 1 {
                    lemma_at_view_holds(pre_ids, q);
                    assert(pre_ids.holds_index(q));
                    assert(mid.state.gs.log_g@[q - 1].term == enc(u, pre_ids.leader_at(q).term, pre_ids.leader_at(q).node_id));
                }
                assert(ids.at_view(0) == pre_ids.at_view(0));
                // the committed id lies below the cut
                if let Some(cm) = st.io_state.apply_progress.accepted {
                    assert(mid.state.lid_in(cm));
                    assert((cm.index as int) < pi);
                    assert(ids.at_view(cm.index as int) == pre_ids.at_view(cm.index as int));
                    if cm.index >= 1 {
                        lemma_at_view_holds(ids, cm.index as int);
                        lemma_at_view_holds(pre_ids, cm.index as int);
                    }
                }
            }
            assert(self.state.gate_log());
            assert(self.state.commit_in());
        }
    }
}


/// [O4-4] `has_log_id`'s answer for a request's id: below the commit, or the id at its index.
pub open spec fn present_at(st: RaftState, x: LogIdOf) -> bool {
    (x.index as int) < <Option<LogIdOf> as crate::ports::openraft::log_id::LogIdOptionExt>::next_index_spec(&st.io_state.apply_progress.accepted) as int
        || st.log_ids.at_view(x.index as int) == Some(x)
}

/// [O4-4] The first entry of `es` from position `t` on whose id is not present (`es.len()` if none).
pub open spec fn first_conflict(st: RaftState, es: Seq<EntryT>, t: int) -> int
    decreases es.len() - t,
{
    if t >= es.len() || t < 0 { es.len() as int }
    else if !present_at(st, es[t].log_id) { t }
    else { first_conflict(st, es, t + 1) }
}

pub proof fn lemma_first_conflict(st: RaftState, es: Seq<EntryT>, t: int)
    requires 0 <= t <= es.len(),
    ensures
        t <= first_conflict(st, es, t) <= es.len(),
        forall|j: int| t <= j < first_conflict(st, es, t) ==> present_at(st, (#[trigger] es[j]).log_id),
        first_conflict(st, es, t) < es.len() ==> !present_at(st, es[first_conflict(st, es, t)].log_id),
    decreases es.len() - t,
{
    if t < es.len() && present_at(st, es[t].log_id) { lemma_first_conflict(st, es, t + 1); }
}


/// [O4-4] `first_conflicting_index`'s answer is `first_conflict`.
pub proof fn lemma_first_conflict_eq(st: RaftState, es: Seq<EntryT>, r: int, t: int)
    requires
        0 <= t <= r <= es.len(),
        forall|j: int| 0 <= j < r ==> present_at(st, (#[trigger] es[j]).log_id),
        r < es.len() ==> !present_at(st, es[r].log_id),
    ensures first_conflict(st, es, t) == r,
    decreases es.len() - t,
{
    if t < r { lemma_first_conflict_eq(st, es, r, t + 1); }
}

/// [O4-4] What an accept that conflicts at position `sc` does to the log ids: kept below the conflicting entry's
/// index, the request's ids from there on, none beyond its last.
#[verifier::opaque]
pub open spec fn accepted_ids(pre: crate::ports::openraft::engine::LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>,
    post: crate::ports::openraft::engine::LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>, es: Seq<EntryT>, sc: int) -> bool {
    let k = es.len() as int;
    &&& 0 <= sc < k
    &&& forall|j: int| #![trigger post.at_view(j)] j < es[sc].log_id.index ==> post.at_view(j) == pre.at_view(j)
    &&& forall|t: int| #![trigger es[t]] sc <= t < k ==> post.at_view(es[t].log_id.index as int) == Some(es[t].log_id)
    &&& forall|j: int| #![trigger post.at_view(j)] (j < 0 || j > es[k - 1].log_id.index) ==> post.at_view(j) is None
    &&& post.last_spec() == Some(es[k - 1].log_id)
}

/// [O4-4] The truncation at the conflicting entry, then the extension by the rest.
pub proof fn lemma_accepted_ids(
    pre: crate::ports::openraft::engine::LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>,
    mid: crate::ports::openraft::engine::LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>,
    post: crate::ports::openraft::engine::LogIdList<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>,
    es: Seq<EntryT>, sc: int)
    requires
        0 <= sc < es.len(),
        forall|j: int| #![trigger mid.at_view(j)] j < es[sc].log_id.index ==> mid.at_view(j) == pre.at_view(j),
        consecutive_after(mid, es.subrange(sc, es.len() as int).map_values(|e: EntryT| e.log_id)),
        extended_view(mid, post, es.subrange(sc, es.len() as int).map_values(|e: EntryT| e.log_id)),
    ensures
        accepted_ids(pre, post, es, sc),
{
    reveal(accepted_ids); reveal(extended_view); reveal(consecutive_after);
    let k = es.len() as int;
    let ids = es.subrange(sc, k).map_values(|e: EntryT| e.log_id);
    assert(ids[0] == es[sc].log_id);
    assert(ids.last() == es[k - 1].log_id);
    assert forall|j: int| #![trigger post.at_view(j)] j < es[sc].log_id.index implies post.at_view(j) == pre.at_view(j) by {
        if j >= 0 { assert(mid.last_spec() matches Some(l) && j <= l.index as int) by {
            if mid.last_spec() is None { assert(ids[0].index == 0); } } }
        else { assert(post.at_view(j) is None); }
    }
    assert forall|t: int| #![trigger es[t]] sc <= t < k implies post.at_view(es[t].log_id.index as int) == Some(es[t].log_id) by {
        assert(ids[t - sc] == es[t].log_id);
    }
}


/// [O4-4] An accepted component `m` (same term, a follower): the log after it, the accepted prefix to its end, the log
/// durable when the reply leaves (S8), nothing sent yet, no pending read.
pub open spec fn fae_post(s: LState, m: LRaftMessage) -> LState {
    let prev = m->AppendEntries_prev_index;
    let h = m->AppendEntries_has_entry;
    let lg = ae_log_after(s, prev, m->AppendEntries_entry_term, m->AppendEntries_value, m->AppendEntries_entry_change, h);
    LState {
        log: lg, accepted: ae_accepted_after(s, m->AppendEntries_term, prev + ae_entry_count(h)), durable_len: lg.len() as int, sent_len: 0int,
        pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), ..s
    }
}

pub open spec fn fae_sets(s: LState, m: LRaftMessage) -> Seq<(LogField, LogValue)> {
    let t = fae_post(s, m);
    seq![
        (LogField::RaftLog, LogValue::VLog(t.log)),
        (LogField::Accepted, LogValue::VInt(t.accepted)),
        (LogField::DurableLen, LogValue::VInt(t.durable_len)),
        (LogField::SentLen, LogValue::VInt(0int)),
        (LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())),
        (LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())),
    ]
}

pub open spec fn fae_resp(c: LConstants, m: LRaftMessage) -> LRaftMessage {
    LRaftMessage::AppendResponse { term: m->AppendEntries_term, success: true,
        match_index: m->AppendEntries_prev_index + ae_entry_count(m->AppendEntries_has_entry), follower: c.my_id, read_ctx: 0 }
}

pub open spec fn fae_label(m: LRaftMessage) -> ActionLabel {
    ActionLabel::FollowerAppendEntries {
        ae_term: m->AppendEntries_term, ae_leader: m->AppendEntries_leader, ae_prev_index: m->AppendEntries_prev_index,
        ae_prev_term: m->AppendEntries_prev_term, ae_entry_term: m->AppendEntries_entry_term, ae_value: m->AppendEntries_value,
        ae_change: m->AppendEntries_entry_change, ae_has_entry: m->AppendEntries_has_entry, ae_leader_commit: m->AppendEntries_leader_commit,
    }
}

pub open spec fn fae_seg(l: Seq<Entry>, c: LConstants, src: int, m: LRaftMessage) -> Seq<Entry> {
    segment(l, Entry::Recv(src, m), fae_sets(replay(l), m), seq![(src, fae_resp(c, m))], fae_label(m))
}

/// [O4-4] The guard of an accepted component, on the state it applies to.
pub open spec fn fae_ok(s: LState, m: LRaftMessage) -> bool {
    let prev = m->AppendEntries_prev_index;
    let h = m->AppendEntries_has_entry;
    &&& m is AppendEntries
    &&& s.role is Follower
    &&& m->AppendEntries_term == s.current_term
    &&& m->AppendEntries_leader_commit == 0
    &&& m->AppendEntries_entry_change is NoChange
    &&& 0 <= prev
    &&& (prev_log_ok(s, prev, m->AppendEntries_prev_term) || prev < s.commit_index)
    &&& truncate_ok(s, prev, m->AppendEntries_entry_term, h)
    &&& (h ==> prev <= s.log.len())
    &&& 0 <= s.commit_index
}

pub proof fn lemma_fae_seg(l: Seq<Entry>, c: LConstants, src: int, m: LRaftMessage)
    requires
        crate::ports::openraft::coupling::sends::layer_ok(l, c),
        fae_ok(replay(l), m),
    ensures
        crate::ports::openraft::coupling::sends::layer_ok(fae_seg(l, c, src, m), c),
        replay(fae_seg(l, c, src, m)) == fae_post(replay(l), m),
        l.is_prefix_of(fae_seg(l, c, src, m)),
{
    let s = replay(l);
    let sets = fae_sets(s, m);
    let sends = seq![(src, fae_resp(c, m))];
    let label = fae_label(m);
    assert(sets.take(6) =~= sets);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 0);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 1);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 2);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 3);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 4);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 5);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 6);
    lemma_apply_sets_empty(s);
    crate::ports::openraft::coupling::vote::lemma_send_one((src, fae_resp(c, m)));
    assert(apply_sets(s, sets) == fae_post(s, m));
    assert(LFollowerAppendEntries(s, apply_sets(s, sets), c, m->AppendEntries_term, m->AppendEntries_leader, m->AppendEntries_prev_index,
        m->AppendEntries_prev_term, m->AppendEntries_entry_term, m->AppendEntries_value, m->AppendEntries_entry_change,
        m->AppendEntries_has_entry, m->AppendEntries_leader_commit, send_msgs(sends)));
    assert(segment_ok(s, c, Entry::Recv(src, m), sets, sends, label));
    lemma_segment(l, Entry::Recv(src, m), sets, sends, label, c);
}


/// [O4-4] The prev of the `t`-th entry's component: the request's prev, or the entry before.
pub open spec fn comp_prev(seg: LogSegment, t: int) -> Option<LogIdOf> {
    if t == 0 { seg.prev_log_id } else { Some(seg.entries@[t - 1].log_id) }
}

pub open spec fn ent_comp(u: Set<u64>, v: VoteOf, seg: LogSegment, t: int) -> LRaftMessage {
    comp_msg(u, v, comp_prev(seg, t), Some(seg.entries@[t]))
}

/// [O4-4] The components of entries `t0..t`, one segment each.
pub open spec fn comps_log(l: Seq<Entry>, c: LConstants, src: int, u: Set<u64>, v: VoteOf, seg: LogSegment, t0: int, t: int) -> Seq<Entry>
    decreases t - t0,
{
    if t <= t0 { l } else { fae_seg(comps_log(l, c, src, u, v, seg, t0, t - 1), c, src, ent_comp(u, v, seg, t - 1)) }
}

/// [O4-4] The spec log after the components up to `t`: the base log until the conflict at `sc`, then cut there and
/// the request's entries from `sc` on.
pub open spec fn log_upto(base: Seq<LLogEntry>, u: Set<u64>, es: Seq<EntryT>, sc: int, t: int) -> Seq<LLogEntry> {
    if t <= sc { base } else { base.take(es[sc].log_id.index - 1) + es.subrange(sc, t).map_values(|e: EntryT| ent_view(u, e)) }
}

/// [O4-4] What the components need of the request and the base state (F1–F5 of the design).
pub open spec fn comps_ok(s0: LState, u: Set<u64>, v: VoteOf, seg: LogSegment, sc: int, t0: int) -> bool {
    let es = seg.entries@;
    let k = es.len() as int;
    let base = s0.log;
    &&& 0 <= t0 <= 1 && t0 <= k && (t0 == 1 <==> (k > 0 && es[0].log_id.index == 0))
    &&& t0 <= sc <= k
    &&& s0.role is Follower
    &&& s0.current_term == enc(u, v.leader_id.term, v.leader_id.node_id)
    &&& 0 <= s0.commit_index
    // F1: consecutive entries after the prev
    &&& forall|i: int, j: int| #![trigger es[i], es[j]] 0 < i < k && j == i - 1 ==> es[i].log_id.index == es[j].log_id.index + 1
    &&& k > 0 ==> es[0].log_id.index as int == log_id_index(seg.prev_log_id) + (if seg.prev_log_id is Some { 1int } else { 0int })
    &&& forall|i: int| #![trigger es[i]] 0 <= i < k ==> es[i].log_id.index < u64::MAX && (es[i].log_id.index >= 1 ==> ent_view(u, es[i]).term >= 1)
    // F2: the entries before the conflict are in the base log, at their terms
    &&& forall|i: int| #![trigger es[i]] t0 <= i < sc ==> es[i].log_id.index <= base.len() && base[es[i].log_id.index - 1].term == ent_view(u, es[i]).term
    // F3: the conflicting entry lies above the commit, at most one past the base log, at another term
    &&& sc < k ==> {
        &&& es[sc].log_id.index - 1 <= base.len()
        &&& es[sc].log_id.index - 1 >= s0.commit_index
        &&& (es[sc].log_id.index - 1 < base.len() ==> base[es[sc].log_id.index - 1].term != ent_view(u, es[sc]).term)
    }
    // F4: the prev matches (or lies below the commit)
    &&& t0 == 0 ==> (prev_log_ok(s0, log_id_index(seg.prev_log_id), log_id_term(u, seg.prev_log_id)) || log_id_index(seg.prev_log_id) < s0.commit_index)
    &&& log_id_index(seg.prev_log_id) <= base.len()
}

} // verus!
