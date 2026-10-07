//! [O4-2] The vote path's coupling proofs (coupling.md §5 O4-2): the campaign (LFlush, LTimeout), the vote request
//! (LStepDown, LGrantVote, LRejectVote).

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::{voters_of, conf_entry_at};
use crate::protocol::RaftOR::membership::{timeout_ok, committed_confs_applied, no_conf_entry_in};
use crate::protocol::RaftOR::ghost_log::{replay, fully_closed};
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::gstate::{GhostState, timeout_post, request_vote_of, recorded, lemma_recorded_prefix, last_term};
use crate::ports::openraft::engine::{EngineOutput, Command};
use crate::ports::openraft::raft::message::{VoteRequest, VoteResponse};
use crate::ports::openraft::type_config::alias::LogIdOf;
use crate::ports::openraft::coupling::segment::*;
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, apply_set};
use crate::protocol::RaftOR::raft::{candidate_log_ok, accepted_after_step_down, LStepDown, LGrantVote, LRejectVote};
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::engine::Engine;
use crate::ports::openraft::raft_state::RaftState;

verus! {

impl Engine {
    /// The campaign's guards hold on the replayed state of a coupled node that is not leading: a follower or a
    /// candidate, the new ballot above the current one, a voter of the static configuration with no
    /// configuration entry anywhere (the gate).
    pub(crate) proof fn lemma_campaign_guards(&self, t_new: u64)
        requires
            self.inv(),
            self.leader is None,
            t_new as int == self.state.vote.data.leader_id.term as int + 1,
        ensures
            replay(self.state.glog()).role is Follower || replay(self.state.glog()).role is Candidate,
            replay(self.state.glog()).durable_len <= replay(self.state.glog()).log.len(),
            enc(self.state.universe(), t_new, self.config.id) > replay(self.state.glog()).current_term,
            timeout_ok(LState { durable_len: replay(self.state.glog()).log.len() as int, ..replay(self.state.glog()) }, self.state.gc()),
    {
        let u = self.state.universe();
        let s = replay(self.state.glog());
        let s1 = LState { durable_len: s.log.len() as int, ..s };
        let v = self.state.vote.data.leader_id;
        lemma_enc_order(u, v.term, v.node_id, t_new, self.config.id);
        lemma_rank_bounds(u, self.config.id);
        assert(voters_of(s1).contains(self.state.gc().my_id));
        assert(no_conf_entry_in(s1, s1.conf_index, s1.commit_index)) by {
            assert forall|i: int| s1.conf_index < i <= s1.commit_index && i <= s1.log.len() implies !#[trigger] conf_entry_at(s1, i) by {
                assert(self.state.gs.log_g@[i - 1].change is NoChange);
            }
        }
    }

    /// After the campaign's code and its recording, the node is coupled again.
    pub(crate) proof fn lemma_campaign_coupled(&self, post: Engine, t_new: u64, out_mid: EngineOutput, req: VoteRequest)
        requires
            self.inv(),
            self.leader is None,
            t_new as int == self.state.vote.data.leader_id.term as int + 1,
            post.wf(),
            post.config.id == self.config.id,
            post.leader is None,
            post.candidate is Some,
            post.state.vote.data.leader_id.term == t_new,
            post.state.vote.data.leader_id.node_id == self.config.id,
            post.state.log_ids == self.state.log_ids,
            post.state.io_state.apply_progress == self.state.io_state.apply_progress,
            post.state.log_ok(),
            fully_closed(post.state.glog()),
            post.state.gs == (GhostState {
                log: post.state.gs.log,
                voted_g: Ghost(true), voted_for_g: Ghost(self.state.gc().my_id), votes_g: Ghost(Set::<int>::empty().insert(self.state.gc().my_id)),
                reads_g: Ghost(Seq::<LReadReq>::empty()), served_g: Ghost(Set::<int>::empty()), sent_g: Ghost(0int), accepted_g: Ghost(0int),
                durable_g: Ghost(self.state.gs.log_g@.len() as int),
                ..self.state.gs
            }),
            replay(post.state.glog()) == timeout_post(
                LState { durable_len: replay(self.state.glog()).log.len() as int, ..replay(self.state.glog()) },
                self.state.gc(), enc(self.state.universe(), t_new, self.config.id)),
            // E1: the vote request pushed is the one recorded
            out_frame(self.output, out_mid),
            post.output.commands@ == out_mid.commands@.push(Command::SendVote { vote_req: req }),
            req.vote.leader_id == post.state.vote.data.leader_id,
            req.last_log_id == self.state.log_ids.last_spec(),
            self.state.glog().is_prefix_of(post.state.glog()),
            recorded(post.state.glog(), request_vote_of(
                LState { durable_len: replay(self.state.glog()).log.len() as int, ..replay(self.state.glog()) },
                self.state.gc(), enc(self.state.universe(), t_new, self.config.id))),
        ensures
            post.inv(),
    {
        assert(post.alpha() == replay(post.state.glog()));
        let u = self.state.universe();
        let c = self.state.gc();
        let s1 = LState { durable_len: replay(self.state.glog()).log.len() as int, ..replay(self.state.glog()) };
        // the request's view is the recorded one
        assert(self.state.log_ids.wf()) by { reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); }
        if self.state.log_ids.last_spec() is Some { self.state.log_ids.lemma_last_leader(); }
        let n = self.state.gs.log_g@.len();
        if n > 0 {
            assert(self.state.log_ids.holds_index(n as int));
            assert(self.state.gs.log_g@[n - 1].term == enc(u, self.state.log_ids.leader_at(n as int).term, self.state.log_ids.leader_at(n as int).node_id));
        }
        assert(vote_req_view(u, req) == request_vote_of(s1, c, enc(u, t_new, self.config.id)));
        assert forall|i: int| 0 <= i < post.output.commands@.len() implies
            cmd_ok(u, post.state.glog(), #[trigger] post.output.commands@[i]) by {
            let cm = post.output.commands@[i];
            if i < out_mid.commands@.len() {
                assert(cm == out_mid.commands@[i]);
                if is_msg_cmd(cm) {
                    let j = choose|j: int| #![trigger self.output.commands@[j]] 0 <= j < self.output.commands@.len() && self.output.commands@[j] == out_mid.commands@[i];
                    assert(cmd_ok(u, self.state.glog(), self.output.commands@[j]));
                    match cm { Command::SendVote { vote_req } => { lemma_recorded_prefix(self.state.glog(), post.state.glog(), vote_req_view(u, vote_req)); }, _ => {} }
                }
            }
        }
    }
}


/// The code's log-id order is the spec's up-to-date order on well-formed log ids.
pub proof fn lemma_log_id_ge(u: Set<u64>, a: Option<LogIdOf>, b: Option<LogIdOf>)
    requires
        u.finite(),
        log_id_wf(u, a),
        log_id_wf(u, b),
        <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal),
    ensures
        log_id_term(u, a) > log_id_term(u, b) || (log_id_term(u, a) == log_id_term(u, b) && log_id_index(a) >= log_id_index(b)),
{
    if let (Some(x), Some(y)) = (a, b) {
        lemma_enc_order(u, x.leader_id.term, x.leader_id.node_id, y.leader_id.term, y.leader_id.node_id);
        lemma_enc_order(u, y.leader_id.term, y.leader_id.node_id, x.leader_id.term, x.leader_id.node_id);
    } else if let Some(x) = a {
        lemma_enc_order(u, x.leader_id.term, x.leader_id.node_id, x.leader_id.term, x.leader_id.node_id);
    }
}

/// LStepDown's writes.
pub open spec fn sets_step_down(t: int) -> Seq<(LogField, LogValue)> {
    seq![
        (LogField::CurrentTerm, LogValue::VInt(t)),
        (LogField::Role, LogValue::VRole(LServerRole::Follower)),
        (LogField::HasVoted, LogValue::VBool(false)),
        (LogField::VotedFor, LogValue::VInt(0int)),
        (LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())),
        (LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())),
        (LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())),
        (LogField::Accepted, LogValue::VInt(0int)),
        (LogField::SentLen, LogValue::VInt(0int)),
    ]
}

/// LGrantVote's writes.
pub open spec fn sets_grant(t: int, cand: int, acc: int) -> Seq<(LogField, LogValue)> {
    seq![
        (LogField::CurrentTerm, LogValue::VInt(t)),
        (LogField::Role, LogValue::VRole(LServerRole::Follower)),
        (LogField::HasVoted, LogValue::VBool(true)),
        (LogField::VotedFor, LogValue::VInt(cand)),
        (LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())),
        (LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())),
        (LogField::Accepted, LogValue::VInt(acc)),
        (LogField::SentLen, LogValue::VInt(0int)),
    ]
}

/// `apply_sets` over a literal list, one write at a time.
pub proof fn lemma_apply_sets_seq(s: LState, sets: Seq<(LogField, LogValue)>, k: int)
    requires 0 <= k <= sets.len(),
    ensures apply_sets(s, sets.take(k)) == if k == 0 { s } else { apply_set(apply_sets(s, sets.take(k - 1)), sets[k - 1].0, sets[k - 1].1) },
{
    if k > 0 { assert(sets.take(k).drop_last() =~= sets.take(k - 1)); }
}

/// LStepDown's post-state.
pub open spec fn step_down_post(s: LState, t: int) -> LState {
    LState {
        current_term: t, role: LServerRole::Follower, has_voted: false, voted_for: 0int,
        votes_granted: Set::<int>::empty(), pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(),
        accepted: 0int, sent_len: 0int, ..s
    }
}

/// LGrantVote's post-state.
pub open spec fn grant_post(s: LState, t: int, cand: int, acc: int) -> LState {
    LState {
        current_term: t, role: LServerRole::Follower, has_voted: true, voted_for: cand,
        pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), accepted: acc, sent_len: 0int, ..s
    }
}

pub proof fn lemma_sets_step_down(s: LState, t: int)
    ensures apply_sets(s, sets_step_down(t)) == step_down_post(s, t),
{
    let q = sets_step_down(t);
    assert(q.take(9) =~= q);
    lemma_apply_sets_seq(s, q, 0); lemma_apply_sets_seq(s, q, 1); lemma_apply_sets_seq(s, q, 2);
    lemma_apply_sets_seq(s, q, 3); lemma_apply_sets_seq(s, q, 4); lemma_apply_sets_seq(s, q, 5);
    lemma_apply_sets_seq(s, q, 6); lemma_apply_sets_seq(s, q, 7); lemma_apply_sets_seq(s, q, 8);
    lemma_apply_sets_seq(s, q, 9);
}

pub proof fn lemma_sets_grant(s: LState, t: int, cand: int, acc: int)
    ensures apply_sets(s, sets_grant(t, cand, acc)) == grant_post(s, t, cand, acc),
{
    let q = sets_grant(t, cand, acc);
    assert(q.take(8) =~= q);
    lemma_apply_sets_seq(s, q, 0); lemma_apply_sets_seq(s, q, 1); lemma_apply_sets_seq(s, q, 2);
    lemma_apply_sets_seq(s, q, 3); lemma_apply_sets_seq(s, q, 4); lemma_apply_sets_seq(s, q, 5);
    lemma_apply_sets_seq(s, q, 6); lemma_apply_sets_seq(s, q, 7); lemma_apply_sets_seq(s, q, 8);
}

pub proof fn lemma_send_one(p: (int, LRaftMessage))
    ensures send_msgs(seq![p]) == seq![p.1],
{
    let q = seq![p];
    assert(q.drop_last() =~= Seq::<(int, LRaftMessage)>::empty());
    assert(q.last() == p);
    assert(send_msgs(Seq::<(int, LRaftMessage)>::empty()) == Seq::<LRaftMessage>::empty());
    assert(send_msgs(q) == send_msgs(q.drop_last()).push(q.last().1));
    assert(seq![p.1] =~= Seq::<LRaftMessage>::empty().push(p.1));
}

impl Engine {
    /// The spec log's last entry is the last log id's view.
    pub(crate) proof fn lemma_last_view(&self)
        requires self.inv(),
        ensures
            self.state.gs.log_g@.len() == log_id_index(self.state.log_ids.last_spec()),
            last_term(self.state.gs.log_g@) == log_id_term(self.state.universe(), self.state.log_ids.last_spec()),
    {
        let u = self.state.universe();
        assert(self.state.log_ids.wf()) by { reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); }
        let n = self.state.gs.log_g@.len();
        if let Some(l) = self.state.log_ids.last_spec() {
            if l.index > 0 {
                self.state.log_ids.lemma_last_leader();
                assert(self.state.log_ids.holds_index(n as int));
                assert(self.state.gs.log_g@[n - 1].term == enc(u, self.state.log_ids.leader_at(n as int).term, self.state.log_ids.leader_at(n as int).node_id));
            }
        }
    }

    /// [O4-2] The vote request's recording, at every return of `handle_vote_req`: a refusal is `LRejectVote`; a grant
    /// is `LGrantVote`, after an `LStepDown` to the request's term when that term is higher (raft-rs's two-step
    /// refinement of a grant at a higher term; the request is received again for the grant).
    pub(crate) fn ghost_vote_req(&mut self, Ghost(pre): Ghost<Engine>, Ghost(req): Ghost<VoteRequest>, granted: bool)
        requires
            pre.inv(),
            pre.vote_req_ok(req),
            old(self).wf(),
            old(self).config.id == pre.config.id,
            old(self).state.gs == pre.state.gs,
            out_frame(pre.output, old(self).output),
            !granted ==> old(self).state == pre.state && old(self).leader == pre.leader && old(self).candidate == pre.candidate,
            granted ==> {
                &&& old(self).state.vote.data == req.vote
                &&& old(self).leader is None
                &&& old(self).candidate is None
                &&& old(self).state.log_ids == pre.state.log_ids
                &&& old(self).state.io_state.apply_progress == pre.state.io_state.apply_progress
                &&& crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(req.vote.leader_id, req.vote.committed, pre.state.vote.data.leader_id, pre.state.vote.data.committed))
                &&& <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&req.last_log_id, &pre.state.log_ids.last_spec()) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)
            },
        ensures
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
            recorded(self.state.glog(), vote_resp_view(self.state.universe(), VoteResponse { vote: self.state.vote.data, vote_granted: granted, last_log_id: arbitrary() }, self.state.gc().my_id)),
    {
        let ghost u = pre.state.universe();
        let ghost c = pre.state.gc();
        let ghost s = replay(pre.state.glog());
        let ghost src = rank(u, req.vote.leader_id.node_id);
        let ghost m = vote_req_view(u, req);
        let ghost t = enc(u, req.vote.leader_id.term, req.vote.leader_id.node_id);
        let ghost cand = src;
        let ghost llt = log_id_term(u, req.last_log_id);
        let ghost lli = log_id_index(req.last_log_id);
        let ghost down = granted && t > s.current_term;
        let ghost s1 = if down { apply_sets(s, sets_step_down(t)) } else { s };
        let ghost acc = accepted_after_step_down(s1, t);
        let ghost me = c.my_id;
        let ghost grant_resp = LRaftMessage::VoteResponse { term: t, granted: true, voter: me };
        let ghost reject_resp = LRaftMessage::VoteResponse { term: s.current_term, granted: false, voter: me };
        let ghost opener = Entry::Recv(src, m);
        let ghost no_sets = Seq::<(LogField, LogValue)>::empty();
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost grant_sends = seq![(src, grant_resp)];
        let ghost reject_sends = seq![(src, reject_resp)];
        let ghost down_sets = sets_step_down(t);
        let ghost grant_sets = sets_grant(t, cand, acc);
        let ghost down_label = ActionLabel::StepDown { new_term: t };
        let ghost grant_label = ActionLabel::GrantVote { candidate_term: t, candidate_last_log_term: llt, candidate_last_log_index: lli, candidate_id: cand };
        let ghost reject_label = ActionLabel::RejectVote { candidate_term: t, candidate_last_log_term: llt, candidate_last_log_index: lli, candidate_id: cand };
        let ghost old_self = *self;
        proof {
            lemma_apply_sets_empty(s);
            lemma_sets_step_down(s, t);
            lemma_sets_grant(s1, t, cand, acc);
            lemma_send_one((src, grant_resp));
            lemma_send_one((src, reject_resp));
            assert(s == pre.alpha());
            if granted {
                let v = pre.state.vote.data.leader_id;
                let r = req.vote.leader_id;
                crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(r, req.vote.committed, v, pre.state.vote.data.committed);
                lemma_enc_order(u, v.term, v.node_id, r.term, r.node_id);
                lemma_enc_order(u, r.term, r.node_id, v.term, v.node_id);
                assert(t >= s.current_term);
                pre.lemma_last_view();
                lemma_log_id_ge(u, req.last_log_id, pre.state.log_ids.last_spec());
                assert(s1.log == s.log);
                assert(candidate_log_ok(s1, llt, lli));
                if !down {
                    assert(t == s.current_term);
                    assert(v.term > 0);
                    assert(v == r);
                }
                assert(!s1.has_voted || s1.voted_for == cand);
                assert(segment_ok(s1, c, opener, sets_grant(t, cand, acc), seq![(src, grant_resp)],
                    ActionLabel::GrantVote { candidate_term: t, candidate_last_log_term: llt, candidate_last_log_index: lli, candidate_id: cand }));
            }
            if down {
                assert(segment_ok(s, c, opener, sets_step_down(t), Seq::<(int, LRaftMessage)>::empty(), ActionLabel::StepDown { new_term: t }));
            }
            if !granted {
                assert(segment_ok(s, c, opener, Seq::<(LogField, LogValue)>::empty(), seq![(src, reject_resp)],
                    ActionLabel::RejectVote { candidate_term: t, candidate_last_log_term: llt, candidate_last_log_index: lli, candidate_id: cand }));
            }
        }
        let ghost l0 = self.state.glog();
        // the step down, when the request's term is higher
        self.state.record_segment_if(Ghost(down), Ghost(opener), Ghost(down_sets), Ghost(no_sends), Ghost(down_label));
        let ghost l1 = self.state.glog();
        // the grant
        self.state.record_segment_if(Ghost(granted), Ghost(opener), Ghost(grant_sets), Ghost(grant_sends), Ghost(grant_label));
        let ghost l2 = self.state.glog();
        // the refusal
        self.state.record_segment_if(Ghost(!granted), Ghost(opener), Ghost(no_sets), Ghost(reject_sends), Ghost(reject_label));
        // the spec's records
        let ghost g0 = self.state.gs;
        self.state.gs.votes_g = Ghost(if down { Set::<int>::empty() } else { g0.votes_g@ });
        self.state.gs.voted_g = Ghost(if granted { true } else { g0.voted_g@ });
        self.state.gs.voted_for_g = Ghost(if granted { cand } else { g0.voted_for_g@ });
        self.state.gs.reads_g = Ghost(if granted { Seq::<LReadReq>::empty() } else { g0.reads_g@ });
        self.state.gs.served_g = Ghost(if granted { Set::<int>::empty() } else { g0.served_g@ });
        self.state.gs.accepted_g = Ghost(if granted { acc } else { g0.accepted_g@ });
        self.state.gs.sent_g = Ghost(if granted { 0int } else { g0.sent_g@ });
        proof {
            lemma_prefix_trans(l0, l1, l2);
            lemma_prefix_trans(l0, l2, self.state.glog());
            Engine::lemma_wf_ghost_only(&old_self, self);
            assert(self.alpha() == replay(self.state.glog()));
            Engine::lemma_wire_ok_frame(pre, *self);
            if granted {
                lemma_recorded_prefix(l2, self.state.glog(), grant_resp);
            }
        }
    }
}

} // verus!
