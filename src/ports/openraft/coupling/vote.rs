//! [O4-2] The vote path's coupling proofs (coupling.md §5 O4-2): the campaign (LFlush, LTimeout), the vote request
//! (LStepDown, LGrantVote, LRejectVote).

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::{voters_of, conf_entry_at};
use crate::protocol::RaftOR::membership::{timeout_ok, committed_confs_applied, no_conf_entry_in};
use crate::protocol::RaftOR::ghost_log::{replay, fully_closed};
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::quorum::{p_ge, lemma_vp_facts_bool};
use crate::ports::openraft::quorum_set::{VecProgressEntry, QuorumSet};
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

broadcast use {crate::ports::openraft::coupling::grows::group_log_grows, crate::ports::openraft::coupling::gstate::lemma_gview}; // [O11] the step contract's growth, chained; [StateMatch 1a] gview's fields


impl Engine {
    /// The campaign's guards hold on the replayed state of a coupled node that is not leading: a follower or a
    /// candidate, the new ballot above the current one, and [O8-3c] no configuration entry past the active one.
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
        assert(self.state.gc().conf_eager);   // [O8-3c] eager: a campaigner need not be a voter of the active configuration
        assert(no_conf_entry_in(s1, s1.conf_index, s1.commit_index)) by {
            assert forall|i: int| s1.conf_index < i <= s1.commit_index && i <= s1.log.len() implies !#[trigger] conf_entry_at(s1, i) by {
                assert(self.state.gs.log_g@[i - 1].change is NoChange);   // `mem_ok`: none past the effective entry
            }
        }
    }

    /// [O14] The campaign's vote request reads as the `RequestVote` its segment records: what `hand_out` is given
    /// before the request enters the queue.
    pub(crate) proof fn lemma_campaign_req(&self, t_new: u64, req: VoteRequest)
        requires
            self.inv(),
            self.leader is None,
            t_new as int == self.state.vote.data.leader_id.term as int + 1,
            req.vote.leader_id.term == t_new,
            req.vote.leader_id.node_id == self.config.id,
            req.last_log_id == self.state.log_ids.last_spec(),
        ensures
            vote_req_view(self.state.universe(), req) == request_vote_of(
                LState { durable_len: replay(self.state.glog()).log.len() as int, ..replay(self.state.glog()) },
                self.state.gc(), enc(self.state.universe(), t_new, self.config.id)),
    {
        let u = self.state.universe();
        assert(self.alpha() == replay(self.state.glog()));
        assert(self.state.log_ids.wf()) by { reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); }
        if self.state.log_ids.last_spec() is Some && self.state.log_ids.last_spec().unwrap().index > 0 { self.state.log_ids.lemma_last_leader(); }
        let n = self.state.gs.log_g@.len();
        if n > 0 {
            assert(self.state.log_ids.holds_index(n as int));
            assert(self.state.gs.log_g@[n - 1].term == enc(u, self.state.log_ids.leader_at(n as int).term, self.state.log_ids.leader_at(n as int).node_id));
        }
    }

    /// After the campaign's code and its recording, the node is coupled again.
    #[verifier::rlimit(200)]
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_campaign_coupled(&self, post: Engine, t_new: u64, out_mid: EngineOutput, req: VoteRequest)
        requires
            self.inv(),
            self.leader is None,
            t_new as int == self.state.vote.data.leader_id.term as int + 1,
            post.wf(),
            post.config.id == self.config.id,
            post.state.snapshot_meta == self.state.snapshot_meta, post.state.purge_upto == self.state.purge_upto,   // [O4-5]
            post.leader is None,
            post.candidate is Some,
            post.candidate.unwrap().progress.at_least(true) == Set::<u64>::empty(),
            post.state.vote.data.leader_id.term == t_new,
            post.state.vote.data.leader_id.node_id == self.config.id,
            !post.state.vote.data.committed,   // [O4-6] a campaign's vote is not committed
            post.state.log_ids == self.state.log_ids,
            post.state.membership_state == self.state.membership_state,   // [O8-3]
            post.state.io_state.apply_progress == self.state.io_state.apply_progress,
            post.state.io_state.log_progress.accepted == Some(crate::ports::openraft::raft_state::IOId::of_vote_spec(post.state.vote.data)),   // [O4-4] the new vote's io
            post.state.io_state.cluster_committed == self.state.io_state.cluster_committed,   // [O4-4 (d)]
            post.state.log_ok(),
            fully_closed(post.state.glog()),
            post.state.gs == (GhostState {
                tl: post.state.gs.tl,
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
            post.output.pending_responds == out_mid.pending_responds,   // [O10-13]
            RaftState::raw_grows(&self.state, &post.state), RaftState::bounds_kept(&self.state, &post.state),   // [O10-13] the reply binding's transport
            req.vote.leader_id == post.state.vote.data.leader_id,
            req.last_log_id == self.state.log_ids.last_spec(),
            self.state.glog().is_prefix_of(post.state.glog()),
            recorded(post.state.glog(), request_vote_of(
                LState { durable_len: replay(self.state.glog()).log.len() as int, ..replay(self.state.glog()) },
                self.state.gc(), enc(self.state.universe(), t_new, self.config.id))),
            // [O8-3c] the candidate counts the effective membership (`new_candidate`); the campaigner is a member (B row)
            crate::ports::openraft::coupling::member::mem_same(*post.candidate.unwrap().progress.quorum_set, crate::ports::openraft::coupling::member::eff_mem(post.state)),
            self.state.membership_state.contains_spec(self.config.id) || (*self.state.membership_state.committed).membership.is_voter_spec(self.config.id),
            post.candidate.unwrap().quorum_set == post.candidate.unwrap().progress.quorum_set,
        ensures
            post.inv(),
    {
        RaftState::lemma_mem_keep(self.state, post.state);   // [O8-3]
        self.state.lemma_member_eff_some(self.config.id);   // [O8-3c] the effective membership is an entry's
        assert(post.alpha() == replay(post.state.glog()));
        let u = self.state.universe();
        let c = self.state.gc();
        let s1 = LState { durable_len: replay(self.state.glog()).log.len() as int, ..replay(self.state.glog()) };
        // [O4-3] the term only grows: the log's terms and the committed id stay below it
        self.lemma_campaign_guards(t_new);
        assert(post.state.term_view() > self.state.term_view());
        assert(post.state.log_mono(post.state.gview()));
        assert(post.state.commit_in());
        // the request's view is the recorded one
        assert(self.state.log_ids.wf()) by { reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); }
        if self.state.log_ids.last_spec() is Some && self.state.log_ids.last_spec().unwrap().index > 0 { self.state.log_ids.lemma_last_leader(); }
        let n = self.state.gs.log_g@.len();
        if n > 0 {
            assert(self.state.log_ids.holds_index(n as int));
            assert(self.state.gs.log_g@[n - 1].term == enc(u, self.state.log_ids.leader_at(n as int).term, self.state.log_ids.leader_at(n as int).node_id));
        }
        assert(vote_req_view(u, req) == request_vote_of(s1, c, enc(u, t_new, self.config.id)));
        // [O10-13] the replies queued before stay bound
        assert forall|i: int| #![trigger post.output.commands@[i]] 0 <= i < post.output.commands@.len() - 1 && post.output.commands@[i] is Respond implies
            exists|j: int| #![trigger self.output.commands@[j]] 0 <= j < self.output.commands@.len() && self.output.commands@[j] == post.output.commands@[i] by {
            assert(post.output.commands@[i] == out_mid.commands@[i]);
        }
        Engine::lemma_resp_ok_kept_but_last_cmd(*self, post);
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
    #[verifier::spinoff_prover]
    #[verifier::rlimit(200)]
    #[verifier::spinoff_prover]
    pub(crate) fn ghost_vote_req(&mut self, Ghost(pre): Ghost<Engine>, Ghost(req): Ghost<VoteRequest>, granted: bool)
        requires
            pre.inv(),
            pre.vote_req_ok(req),
            old(self).wf(),
            old(self).config.id == pre.config.id,
            old(self).state.gs == pre.state.gs,
            old(self).state.membership_state == pre.state.membership_state,   // [O8-3]
            old(self).state.snapshot_meta == pre.state.snapshot_meta, old(self).state.purge_upto == pre.state.purge_upto,   // [O4-5]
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
                &&& old(self).state.io_state.cluster_committed == pre.state.io_state.cluster_committed   // [O4-4 (d)]
                &&& old(self).state.io_state.log_progress.accepted == (if crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(req.vote.leader_id, req.vote.committed, pre.state.vote.data.leader_id, pre.state.vote.data.committed) == Some(core::cmp::Ordering::Greater) { Some(crate::ports::openraft::raft_state::IOId::of_vote_spec(req.vote)) } else { pre.state.io_state.log_progress.accepted })   // [O4-4] `update_vote`'s reset
            },
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![(rank(pre.state.universe(), req.vote.leader_id.node_id), vote_req_view(pre.state.universe(), req))]), // [O11] the log only grows; [A20-7] its receipts read the message
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
            recorded(self.state.glog(), vote_resp_view(self.state.universe(), VoteResponse { vote: self.state.vote.data, vote_granted: granted, last_log_id: arbitrary() }, self.state.gc().my_id)),
            crate::ports::openraft::coupling::sends::sent_from(self.state.glog(), old(self).state.glog().len() as int, rank(pre.state.universe(), req.vote.leader_id.node_id), vote_resp_view(self.state.universe(), VoteResponse { vote: self.state.vote.data, vote_granted: granted, last_log_id: arbitrary() }, self.state.gc().my_id)),   // [A20-7] ... to the candidate
            self.state.reply_bound(Some(crate::ports::openraft::raft_state::IOId::of_vote_spec(self.state.vote.data)), vote_resp_view(self.state.universe(), VoteResponse { vote: self.state.vote.data, vote_granted: granted, last_log_id: arbitrary() }, self.state.gc().my_id)),   // [O10-13]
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
        proof {   // [O12-2] the log invariant at the vote `update_vote` left; a strictly greater vote leaves the state raised
            crate::ports::openraft::raft_state::RaftState::lemma_vote_moved(pre.state, self.state);
            if down {   // a higher term is a strictly greater vote
                crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(req.vote.leader_id, req.vote.committed, pre.state.vote.data.leader_id, pre.state.vote.data.committed);
                assert(self.state.raised());
            }
        }
        self.state.record_segment_if(Ghost(down), Ghost(opener), Ghost(down_sets), Ghost(no_sends), Ghost(down_label), Ghost(None));
        let ghost l1 = self.state.glog();
        // the grant
        proof { if granted { assert(replay(l1) == s1); assert(apply_sets(s1, grant_sets).current_term == s1.current_term); } }   // [O12-2] the grant keeps the term (the step down raised it)
        let ghost st_a = self.state;
        let ghost hold = Some(crate::ports::openraft::raft_state::IOId::of_vote_spec(self.state.vote.data));
        self.state.record_segment_if(Ghost(granted), Ghost(opener), Ghost(grant_sets), Ghost(grant_sends), Ghost(grant_label), Ghost(hold));   // [O10-13] the host holds the reply until the vote's io flushes (`IOId::new(vote)`)
        let ghost l2 = self.state.glog();
        let ghost st_b = self.state;
        // the refusal
        self.state.record_segment_if(Ghost(!granted), Ghost(opener), Ghost(no_sets), Ghost(reject_sends), Ghost(reject_label), Ghost(hold));   // [O10-13] the host holds the refusal until the current vote's io flushes, not until the pending appends do (the io it names differs from the ticket's dependency)
        let ghost st_c = self.state;
        proof {   // [O11] the growth across the three recordings, stated step by step (left to the broadcast it ran out)
            let ghost xs = set![(src, m)]; crate::ports::openraft::coupling::grows::lemma_opener_reads_sub(down, opener, xs); crate::ports::openraft::coupling::grows::lemma_opener_reads_sub(granted, opener, xs); crate::ports::openraft::coupling::grows::lemma_opener_reads_sub(!granted, opener, xs);
            crate::ports::openraft::coupling::grows::lemma_log_grows_in2(old_self.state, st_a, st_b, crate::ports::openraft::coupling::segment::opener_reads(down, opener), crate::ports::openraft::coupling::segment::opener_reads(granted, opener), xs);
            crate::ports::openraft::coupling::grows::lemma_log_grows_in2(old_self.state, st_b, st_c, xs, crate::ports::openraft::coupling::segment::opener_reads(!granted, opener), xs);
        }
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
            // [O10-13] the reply is raw-recorded or owed by its ticket on the vote's io; the settle after it keeps that
            assert(grant_sends[0] == (src, grant_resp));
            assert(reject_sends[0] == (src, reject_resp));
            if granted {
                RaftState::lemma_bound_of_segment(st_a, st_b, granted, hold, grant_sends, 0);
                RaftState::lemma_bound_kept(st_b, st_c, hold, grant_resp);
            } else {
                RaftState::lemma_bound_of_segment(st_b, st_c, !granted, hold, reject_sends, 0);
            }
            assert(self.state.gs.tl == st_c.gs.tl);
            lemma_prefix_trans(l0, l1, l2);
            lemma_prefix_trans(l0, l2, self.state.glog());
            Engine::lemma_wf_ghost_only(&old_self, self);
            RaftState::lemma_mem_keep(pre.state, self.state);   // [O8-3]
            assert(self.state.snap_in() == pre.state.snap_in());   // [contract audit] the snapshot, the purge target, the log ids and the commit stay
            assert(self.alpha() == replay(self.state.glog()));
            Engine::lemma_wire_ok_frame(pre, *self);
            RaftState::lemma_moved_same(pre.state, old_self.state); RaftState::lemma_tick_grows(old_self.state, st_a); RaftState::lemma_tick_grows(st_a, st_b); RaftState::lemma_tick_grows(st_b, st_c); RaftState::lemma_moved_same(st_c, self.state);   // [O10-13] the reply binding's transport
            RaftState::lemma_moved_trans(pre.state, old_self.state, st_a); RaftState::lemma_moved_trans(pre.state, st_a, st_b); RaftState::lemma_moved_trans(pre.state, st_b, st_c); RaftState::lemma_moved_trans(pre.state, st_c, self.state);
            Engine::lemma_resp_ok_kept(pre, *self);
            if !granted { crate::ports::openraft::coupling::sends::lemma_sends_frame(l0, self.state.glog(), c); }   // [O4-3]
            if granted {
                lemma_recorded_prefix(l2, self.state.glog(), grant_resp);
                // [O4-4] the accepted io: reset to the (uncommitted) vote with a greater vote, else kept at the same one
                crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(req.vote.leader_id, req.vote.committed, pre.state.vote.data.leader_id, pre.state.vote.data.committed);
                crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(req.vote.leader_id, req.vote.committed, pre.state.vote.data.leader_id, pre.state.vote.data.committed);
                lemma_enc_order(u, req.vote.leader_id.term, req.vote.leader_id.node_id, pre.state.vote.data.leader_id.term, pre.state.vote.data.leader_id.node_id);
                lemma_enc_order(u, pre.state.vote.data.leader_id.term, pre.state.vote.data.leader_id.node_id, req.vote.leader_id.term, req.vote.leader_id.node_id);
                assert(s == pre.alpha());
                if crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(req.vote.leader_id, req.vote.committed, pre.state.vote.data.leader_id, pre.state.vote.data.committed) == Some(core::cmp::Ordering::Greater) {
                    assert(acc == 0);
                } else {
                    assert(req.vote == pre.state.vote.data);
                    assert(!down && acc == s.accepted);
                }
                assert(self.state.acc_ok(self.state.gview()));
            }
        }
        proof {   // [O11] the spec records written after the recordings leave the ticket log as it was
            assert(self.state.gs.tl == st_c.gs.tl);
            crate::ports::openraft::coupling::segment::lemma_prefix_refl(st_c.gcert());
            assert(crate::ports::openraft::raft_state::RaftState::log_grows(&st_c, &self.state));
            crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(st_c, self.state, set![(src, m)]); crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(old_self.state, st_c, self.state, set![(src, m)]);
        }
    }
}


/// LBecomeLeader's writes on a log of `n` entries.
pub open spec fn sets_become_leader(n: int) -> Seq<(LogField, LogValue)> {
    seq![
        (LogField::Role, LogValue::VRole(LServerRole::Leader)),
        (LogField::MatchIndex, LogValue::VU64Map(Map::<u64, u64>::empty())),
        (LogField::NextIndex, LogValue::VU64Map(Map::<u64, u64>::empty())),
        (LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())),
        (LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())),
        (LogField::Accepted, LogValue::VInt(n)),
        (LogField::SentLen, LogValue::VInt(0int)),
    ]
}

pub proof fn lemma_sets_become_leader(s: LState, n: int)
    ensures apply_sets(s, sets_become_leader(n)) == (LState {
        role: LServerRole::Leader, match_index: Map::<u64, u64>::empty(), next_index: Map::<u64, u64>::empty(),
        pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), accepted: n, sent_len: 0int, ..s }),
{
    let q = sets_become_leader(n);
    assert(q.take(7) =~= q);
    lemma_apply_sets_seq(s, q, 0); lemma_apply_sets_seq(s, q, 1); lemma_apply_sets_seq(s, q, 2);
    lemma_apply_sets_seq(s, q, 3); lemma_apply_sets_seq(s, q, 4); lemma_apply_sets_seq(s, q, 5);
    lemma_apply_sets_seq(s, q, 6); lemma_apply_sets_seq(s, q, 7);
}

impl Engine {
    /// [O4-2] The election is won: `LBecomeLeader`. Called by `establish_leader` once the candidate has become the
    /// leader (its vote not committed yet: the invariant's ghost part holds, `wf` returns with the committed vote).
    #[verifier::rlimit(400)]   // [A20-7] 150 before the growth stated the receipts
    #[verifier::spinoff_prover]
    pub(crate) fn ghost_become_leader(&mut self, Ghost(pre): Ghost<Engine>)
        requires
            pre.inv(),
            pre.candidate is Some,
            pre.leader is None,
            old(self).state == pre.state,
            old(self).config.id == pre.config.id,
            old(self).output == pre.output,
            old(self).leader is Some,
            old(self).candidate is None,
            // [O4, boundary row 30] the candidate's tally is a quorum of the voters (`grant_by`'s answer; O4-Q)
            crate::protocol::RaftOR::raft::election_quorum_ok(replay(pre.state.glog())),
            // [O4, boundary row 31] the winner holds a log (its membership came from one)
            pre.state.log_ids.last_spec() is Some,
            // [O4-3] the leader's quorum set is the candidate's, and its voters match nothing
            old(self).leader.unwrap().progress.quorum_set == pre.candidate.unwrap().quorum_set,
            crate::ports::openraft::coupling::member::mem_same(*old(self).leader.unwrap().clock_progress.quorum_set, *old(self).leader.unwrap().progress.quorum_set),   // [O4-7]
            old(self).leader.unwrap().wf(),
            forall|j: int| 0 <= j < old(self).leader.unwrap().progress.entries@.len() ==> (#[trigger] old(self).leader.unwrap().progress.entries@[j]).matching is None,   // [O8-3d] the learners too
            pre.state.has_room(),   // [O4-7]
            crate::ports::openraft::coupling::read::noop_new(pre.state, old(self).leader.unwrap().noop_log_id),   // [O4-7] the blank entry
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), // [O11] the log only grows
            self.inv_g(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
            pre.state.glog().is_prefix_of(self.state.glog()),
    {
        proof { reveal(crate::ports::openraft::shims::verus_glue::io_demoted); }   // [fix, F-O2] the demoted vote's accepted io names no log id
        let ghost s = replay(pre.state.glog());
        let ghost c = pre.state.gc();
        let ghost n = s.log.len() as int;
        let ghost sets = sets_become_leader(n);
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::BecomeLeader;
        proof {
            lemma_sets_become_leader(s, n);
            lemma_apply_sets_empty(s);
            assert(segment_ok(s, c, Entry::Tick, sets, no_sends, label));
            // [O4-4] the new leader leads its own ballot: the candidate's
            assert(pre.state.vote.data.leader_id.node_id == pre.config.id) by { reveal(Engine::wf); reveal(Engine::candidate_wf); }
        }
        self.state.record_segment_if(Ghost(true), Ghost(Entry::Tick), Ghost(sets), Ghost(no_sends), Ghost(label), Ghost(None));
        let ghost s1 = self.state;   // [O10-13]
        self.state.gs.match_g = Ghost(Map::<u64, u64>::empty());
        self.state.gs.next_g = Ghost(Map::<u64, u64>::empty());
        self.state.gs.reads_g = Ghost(Seq::<LReadReq>::empty());
        self.state.gs.served_g = Ghost(Set::<int>::empty());
        self.state.gs.accepted_g = Ghost(n);
        self.state.gs.sent_g = Ghost(0int);
        proof {
            assert(self.alpha() == replay(self.state.glog()));
            lemma_rank_bounds(self.state.universe(), self.config.id);
        }
        proof {   // [O4-4 (d)] the cluster commit is of an earlier vote than the candidate's (uncommitted) one: not the leader's own
            reveal(Engine::wf); reveal(Engine::candidate_wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
            assert(!pre.state.vote.data.committed);
            if let Some(cc) = self.state.io_state.cluster_committed.value {
                assert(pre.state.cc_le());
                crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(cc.committed_vote.leader_id, true, pre.state.vote.data.leader_id, false);
                crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(pre.state.vote.data.leader_id, true);
            }
        }
        proof {   // [O4-7] the blank entry: held at the current term, or the next index
            reveal(crate::ports::openraft::raft_state::RaftState::wf);
            crate::ports::openraft::coupling::read::lemma_noop_new(pre.state, self.leader.unwrap().noop_log_id);
        }
        let ghost mid = *self;
        proof {   // [A20-7] the growth so far, stated (the recording, then ghost fields only)
            assert(crate::ports::openraft::raft_state::RaftState::log_grows(&pre.state, &s1));
            assert(mid.state.gs.tl == s1.gs.tl);
            assert(crate::ports::openraft::raft_state::RaftState::log_grows(&pre.state, &mid.state));
        }
        proof { self.lemma_fresh_leader_ok(); }   // [O4-3] V2 for the new leader
        // [O4-3] the new leader's eager sends (§2.7)
        self.state.ghost_send_all();
        proof {
            crate::ports::openraft::coupling::grows::lemma_log_grows_trans(pre.state, mid.state, self.state);   // [A20-7]
            assert(self.alpha() == replay(self.state.glog()));
            lemma_prefix_trans(pre.state.glog(), mid.state.glog(), self.state.glog());
            Engine::lemma_out_frame_refl(pre.output);
            Engine::lemma_wire_ok_frame(pre, *self);
            RaftState::lemma_tick_grows(pre.state, s1); RaftState::lemma_moved_same(s1, mid.state); RaftState::lemma_moved_trans(pre.state, s1, mid.state); RaftState::lemma_moved_trans(pre.state, mid.state, self.state);   // [O10-13] the reply binding's transport
            Engine::lemma_resp_ok_kept(pre, *self);
        }
    }
}


impl Engine {
    /// [O4-2] A granted vote for the current candidacy: `LReceiveVoteGranted` (the tally is `grant_by`'s). The
    /// candidate's own vote (a reply from itself, sent by the host once its vote is saved) is a stutter: the spec counted
    /// it at the campaign (`LTimeout` sets `votes_granted` to `{my_id}`).
    #[verifier::rlimit(100)]
    #[verifier::spinoff_prover]
    pub(crate) fn ghost_vote_granted(&mut self, Ghost(pre): Ghost<Engine>, Ghost(target): Ghost<u64>, Ghost(resp): Ghost<VoteResponse>)
        requires
            pre.inv(),
            pre.vote_resp_ok(target, resp),
            pre.candidate is Some,
            resp.vote_granted,
            resp.vote == pre.candidate.unwrap().vote,
            *old(self) == (Engine { candidate: old(self).candidate, ..pre }),
            old(self).candidate is Some,
            old(self).candidate.unwrap().progress.at_least(true).subset_of(pre.candidate.unwrap().progress.at_least(true).insert(target)),
            old(self).candidate.unwrap().progress.quorum_set == pre.candidate.unwrap().progress.quorum_set,   // [O4-3]
            old(self).candidate.unwrap().quorum_set == pre.candidate.unwrap().quorum_set,
            old(self).wf(),
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![(rank(pre.state.universe(), target), LRaftMessage::VoteResponse { term: enc(pre.state.universe(), resp.vote.leader_id.term, resp.vote.leader_id.node_id), granted: true, voter: rank(pre.state.universe(), target) })]), // [O11] the log only grows; [A20-7] its receipts read the message
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        let ghost u = pre.state.universe();
        let ghost c = pre.state.gc();
        let ghost s = replay(pre.state.glog());
        let ghost src = rank(u, target);
        let ghost t = enc(u, resp.vote.leader_id.term, resp.vote.leader_id.node_id);
        let ghost m = LRaftMessage::VoteResponse { term: t, granted: true, voter: src };
        let ghost opener = Entry::Recv(src, m);
        let ghost votes = s.votes_granted.insert(src);
        let ghost sets = seq![(LogField::VotesGranted, LogValue::VIntSet(votes))];
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::ReceiveVoteGranted { vote_term: t, vote_granted: true, voter: src };
        let ghost old_self = *self;
        proof {
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf);
            lemma_rank_bounds(u, target);
            lemma_apply_sets_seq(s, sets, 0);
            lemma_apply_sets_seq(s, sets, 1);
            assert(sets.take(1) =~= sets);
            lemma_apply_sets_empty(s);
            assert(segment_ok(s, c, opener, sets, no_sends, label));
        }
        let ghost own = target == pre.config.id;
        self.state.record_segment_if(Ghost(!own), Ghost(opener), Ghost(sets), Ghost(no_sends), Ghost(label), Ghost(None));
        proof { crate::ports::openraft::coupling::grows::lemma_opener_reads_sub(!own, opener, set![(src, m)]); crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(old_self.state, self.state, crate::ports::openraft::coupling::segment::opener_reads(!own, opener), set![(src, m)]); }   // [A20-7]
        let ghost s1 = self.state;   // [O10-13]
        self.state.gs.votes_g = Ghost(if own { s.votes_granted } else { votes });
        proof {
            Engine::lemma_wf_ghost_only(&old_self, self);
            RaftState::lemma_moved_same(pre.state, old_self.state); RaftState::lemma_tick_grows(old_self.state, s1); RaftState::lemma_moved_same(s1, self.state); RaftState::lemma_moved_trans(pre.state, old_self.state, s1); RaftState::lemma_moved_trans(pre.state, s1, self.state);   // [O10-13] the reply binding's transport
            assert forall|n: u64| #[trigger] self.candidate.unwrap().progress.at_least(true).contains(n)
                implies self.state.universe().contains(n) && self.state.gs.votes_g@.contains(rank(self.state.universe(), n)) by {
                if n != target { assert(pre.candidate.unwrap().progress.at_least(true).contains(n)); }
            }
            let a = self.alpha();
            let rp = replay(self.state.glog());
            if own { assert(rp == s); } else { assert(rp == (LState { votes_granted: votes, ..s })); }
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
                assert(a.conf_committed == rp.conf_committed);   // [S9 §4f]
            assert(a.accepted == rp.accepted);
            assert(a.durable_len == rp.durable_len);
            assert(a.sent_len == rp.sent_len);
            assert(self.alpha() == replay(self.state.glog()));
            Engine::lemma_out_frame_refl(pre.output);
            Engine::lemma_wire_ok_frame(pre, *self);
            Engine::lemma_resp_ok_kept(pre, *self);   // [O10-13]
        }
    }

    /// [O4-2] A vote response that is not a grant for the current candidacy: the code adopts the response's vote
    /// (uncommitted) when it is greater, which the spec reads as `LStepDown` to its term; an equal or lower vote changes
    /// nothing in the view.
    #[verifier::rlimit(30)]   // [O12] at the default's edge: `log_ok` gained a clause (`ahead_ok`, one opaque atom) and the query tipped over
    pub(crate) fn ghost_vote_resp_reject(&mut self, Ghost(pre): Ghost<Engine>, Ghost(target): Ghost<u64>, Ghost(resp): Ghost<VoteResponse>)
        requires
            pre.inv(),
            pre.vote_resp_ok(target, resp),
            pre.candidate is Some,
            old(self).wf(),
            old(self).config.id == pre.config.id,
            old(self).state.gs == pre.state.gs,
            old(self).state.membership_state == pre.state.membership_state,   // [O8-3]
            old(self).state.snapshot_meta == pre.state.snapshot_meta, old(self).state.purge_upto == pre.state.purge_upto,   // [O4-5]
            out_frame(pre.output, old(self).output),
            // the vote update's outcome, by the vote order (`update_vote`'s contract)
            !crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(resp.vote.leader_id, false, pre.state.vote.data.leader_id, pre.state.vote.data.committed))
                ==> old(self).state == pre.state && old(self).leader == pre.leader && old(self).candidate == pre.candidate,
            crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(resp.vote.leader_id, false, pre.state.vote.data.leader_id, pre.state.vote.data.committed)) ==> {
                &&& old(self).state.vote.data.leader_id == resp.vote.leader_id
                &&& !old(self).state.vote.data.committed   // [O4-4] the reply's vote, uncommitted
                &&& old(self).state.io_state.cluster_committed == pre.state.io_state.cluster_committed   // [O4-4 (d)]
                &&& old(self).state.log_ids == pre.state.log_ids
                &&& old(self).state.io_state.apply_progress == pre.state.io_state.apply_progress
                &&& resp.vote.leader_id.node_id != pre.config.id ==> old(self).leader is None && old(self).candidate is None
                &&& resp.vote.leader_id.node_id == pre.config.id ==> old(self).leader == pre.leader && old(self).candidate == pre.candidate
                &&& old(self).state.io_state.log_progress.accepted == (if crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(resp.vote.leader_id, false, pre.state.vote.data.leader_id, pre.state.vote.data.committed) == Some(core::cmp::Ordering::Greater) { Some(crate::ports::openraft::raft_state::IOId::of_vote_spec(crate::ports::openraft::vote::Vote { leader_id: resp.vote.leader_id, committed: false })) } else { pre.state.io_state.log_progress.accepted })   // [O4-4] `update_vote`'s reset
            },
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![(rank(pre.state.universe(), target), vote_resp_view(pre.state.universe(), resp, rank(pre.state.universe(), target)))]), // [O11] the log only grows; [A20-7] its receipts read the message
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        let ghost u = pre.state.universe();
        let ghost c = pre.state.gc();
        let ghost s = replay(pre.state.glog());
        let ghost v = pre.state.vote.data.leader_id;
        let ghost r = resp.vote.leader_id;
        let ghost ok = crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(r, false, v, pre.state.vote.data.committed));
        let ghost src = rank(u, target);
        let ghost t = enc(u, r.term, r.node_id);
        let ghost down = ok && t > s.current_term;
        let ghost m = vote_resp_view(u, resp, src);
        let ghost opener = Entry::Recv(src, m);
        let ghost down_sets = sets_step_down(t);
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::StepDown { new_term: t };
        let ghost old_self = *self;
        proof {
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf);
            lemma_sets_step_down(s, t);
            lemma_apply_sets_empty(s);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(r, false, v, pre.state.vote.data.committed);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(r, false, v, pre.state.vote.data.committed);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(r, resp.vote.committed, v, pre.state.vote.data.committed);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(v, pre.state.vote.data.committed, r, resp.vote.committed);
            lemma_enc_order(u, v.term, v.node_id, r.term, r.node_id);
            lemma_enc_order(u, r.term, r.node_id, v.term, v.node_id);
            if ok && !down {
                // the same ballot: the code changed nothing the view reads
                assert(t == s.current_term);
                assert(r == v);
            }
            if down {
                assert(r.node_id != pre.config.id);
                assert(segment_ok(s, c, opener, down_sets, no_sends, label));
            }
        }
        proof { crate::ports::openraft::raft_state::RaftState::lemma_vote_moved(pre.state, self.state); }   // [O12-2] the log invariant at the vote `update_vote` left; a strictly greater vote leaves the state raised
        self.state.record_segment_if(Ghost(down), Ghost(opener), Ghost(down_sets), Ghost(no_sends), Ghost(label), Ghost(None));
        let ghost st_r = self.state;   // [O11]
        let ghost s1 = self.state;   // [O10-13]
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
            RaftState::lemma_tick_grows(old_self.state, s1); RaftState::lemma_moved_same(pre.state, old_self.state); RaftState::lemma_moved_same(s1, self.state);   // [O10-13] the reply binding's transport
            RaftState::lemma_moved_trans(pre.state, old_self.state, s1); RaftState::lemma_moved_trans(pre.state, s1, self.state);
            Engine::lemma_resp_ok_kept(pre, *self);
            RaftState::lemma_mem_keep(pre.state, self.state);   // [O8-3]
            let a = self.alpha();
            let rp = replay(self.state.glog());
            if down {
                assert(rp == step_down_post(s, t));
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
                assert(a.conf_committed == rp.conf_committed);   // [S9 §4f]
                assert(a.accepted == rp.accepted);
                assert(a.durable_len == rp.durable_len);
                assert(a.sent_len == rp.sent_len);
            } else if ok {
                assert(rp == s);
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
                assert(a.conf_committed == rp.conf_committed);   // [S9 §4f]
                assert(a.accepted == rp.accepted);
                assert(a.durable_len == rp.durable_len);
                assert(a.sent_len == rp.sent_len);
            } else {
                assert(rp == s);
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
                assert(a.conf_committed == rp.conf_committed);   // [S9 §4f]
                assert(a.accepted == rp.accepted);
                assert(a.durable_len == rp.durable_len);
                assert(a.sent_len == rp.sent_len);
            }
            assert(self.alpha() == replay(self.state.glog()));
            // [O4-4] the accepted io: reset by a greater vote, kept by the same one
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(r, false);
            if ok && !down {
                assert(self.state.vote.data == pre.state.vote.data);
                assert(self.state.io_state.log_progress.accepted == pre.state.io_state.log_progress.accepted);
            }
            assert(self.acc_ok_e(self.state.gview()));
            Engine::lemma_wire_ok_frame(pre, *self);
        }
        proof {   // [O11] the recording grew the log; the spec records written after it leave the ticket log as it was
            assert(self.state.gs.tl == st_r.gs.tl);
            crate::ports::openraft::coupling::segment::lemma_prefix_refl(st_r.gcert());
            assert(crate::ports::openraft::raft_state::RaftState::log_grows(&st_r, &self.state));
            crate::ports::openraft::coupling::grows::lemma_opener_reads_sub(down, opener, set![(src, m)]); crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(old_self.state, st_r, crate::ports::openraft::coupling::segment::opener_reads(down, opener), set![(src, m)]); crate::ports::openraft::coupling::grows::lemma_log_grows_is_in(st_r, self.state, set![(src, m)]); crate::ports::openraft::coupling::grows::lemma_log_grows_in_trans(old_self.state, st_r, self.state, set![(src, m)]);
        }
    }
}


impl Engine {
    /// [O4-2] A Pre-Vote reply: the spec's commit share at 0/0 (`LShareCommit`), so that a requester adopting the
    /// responder's term receives a message that was sent. Nothing else changes.
    #[verifier::rlimit(150)]
    #[verifier::spinoff_prover]
    pub(crate) fn ghost_share(&mut self, Ghost(pre): Ghost<Engine>)
        requires
            pre.inv(),
            *old(self) == pre,
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows(&old(self).state, &self.state), // [O11] the log only grows
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
            recorded(self.state.glog(), LRaftMessage::CommitInfo { term: self.state.term_view(), commit: 0, commit_term: 0 }),
    {
        let ghost s = replay(pre.state.glog());
        let ghost c = pre.state.gc();
        let ghost m = LRaftMessage::CommitInfo { term: s.current_term, commit: 0, commit_term: 0 };
        let ghost sends = seq![(0int, m)];
        let ghost no_sets = Seq::<(LogField, LogValue)>::empty();
        let ghost label = ActionLabel::ShareCommit { commit: 0, commit_term: 0 };
        let ghost old_self = *self;
        proof {
            lemma_apply_sets_empty(s);
            lemma_send_one((0int, m));
            assert(segment_ok(s, c, Entry::Tick, no_sets, sends, label));
        }
        self.state.record_segment_if(Ghost(true), Ghost(Entry::Tick), Ghost(no_sets), Ghost(sends), Ghost(label), Ghost(None));
        proof {
            Engine::lemma_wf_ghost_only(&old_self, self);
            assert(self.alpha() == replay(self.state.glog()));
            assert(s.current_term == pre.state.term_view());
            Engine::lemma_out_frame_refl(pre.output);
            Engine::lemma_wire_ok_frame(pre, *self);
            RaftState::lemma_moved_same(pre.state, old_self.state); RaftState::lemma_tick_grows(old_self.state, self.state); RaftState::lemma_moved_trans(pre.state, old_self.state, self.state);   // [O10-13] the reply binding's transport
            Engine::lemma_resp_ok_kept(pre, *self);
            crate::ports::openraft::coupling::sends::lemma_sends_frame(pre.state.glog(), self.state.glog(), c);   // [O4-3]
        }
    }

    /// [O4-2] Adopting a reply's vote (uncommitted), in any role: a greater ballot is `LStepDown` to its term; the same
    /// ballot (or the same spec term: the term-0 ballots) changes nothing in the view. The message received is
    /// `m`, whose term is the reply's.
    #[verifier::rlimit(100)]
    #[verifier::spinoff_prover]
    pub(crate) fn ghost_adopt_vote(&mut self, Ghost(pre): Ghost<Engine>, Ghost(target): Ghost<u64>, Ghost(resp): Ghost<VoteResponse>, Ghost(m): Ghost<LRaftMessage>)
        requires
            pre.inv(),
            pre.vote_resp_ok(target, resp),
            crate::protocol::RaftOR::ghost_log::msg_term(m) == enc(pre.state.universe(), resp.vote.leader_id.term, resp.vote.leader_id.node_id),
            old(self).wf(),
            old(self).config.id == pre.config.id,
            old(self).state.gs == pre.state.gs,
            old(self).state.membership_state == pre.state.membership_state,   // [O8-3]
            old(self).state.snapshot_meta == pre.state.snapshot_meta, old(self).state.purge_upto == pre.state.purge_upto,   // [O4-5]
            out_frame(pre.output, old(self).output),
            !crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(resp.vote.leader_id, false, pre.state.vote.data.leader_id, pre.state.vote.data.committed))
                ==> old(self).state == pre.state && old(self).leader == pre.leader && old(self).candidate == pre.candidate,
            crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(resp.vote.leader_id, false, pre.state.vote.data.leader_id, pre.state.vote.data.committed)) ==> {
                &&& old(self).state.vote.data.leader_id == resp.vote.leader_id
                &&& !old(self).state.vote.data.committed   // [O4-4] the reply's vote, uncommitted
                &&& old(self).state.io_state.cluster_committed == pre.state.io_state.cluster_committed   // [O4-4 (d)]
                &&& old(self).state.log_ids == pre.state.log_ids
                &&& old(self).state.io_state.apply_progress == pre.state.io_state.apply_progress
                &&& resp.vote.leader_id.node_id != pre.config.id ==> old(self).leader is None && old(self).candidate is None
                &&& resp.vote.leader_id.node_id == pre.config.id ==> old(self).leader == pre.leader && old(self).candidate == pre.candidate
                &&& old(self).state.io_state.log_progress.accepted == (if crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(resp.vote.leader_id, false, pre.state.vote.data.leader_id, pre.state.vote.data.committed) == Some(core::cmp::Ordering::Greater) { Some(crate::ports::openraft::raft_state::IOId::of_vote_spec(crate::ports::openraft::vote::Vote { leader_id: resp.vote.leader_id, committed: false })) } else { pre.state.io_state.log_progress.accepted })   // [O4-4] `update_vote`'s reset
            },
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![(rank(pre.state.universe(), target), m)]), // [O11] the log only grows; [A20-7] its receipts read the message
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        let ghost u = pre.state.universe();
        let ghost c = pre.state.gc();
        let ghost s = replay(pre.state.glog());
        let ghost v = pre.state.vote.data.leader_id;
        let ghost r = resp.vote.leader_id;
        let ghost ok = crate::ports::openraft::shims::verus_glue::is_ge(crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(r, false, v, pre.state.vote.data.committed));
        let ghost src = rank(u, target);
        let ghost t = enc(u, r.term, r.node_id);
        let ghost down = ok && t > s.current_term;
        let ghost opener = Entry::Recv(src, m);
        let ghost down_sets = sets_step_down(t);
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::StepDown { new_term: t };
        let ghost old_self = *self;
        proof {
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf);
            lemma_sets_step_down(s, t);
            lemma_apply_sets_empty(s);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(r, false, v, pre.state.vote.data.committed);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(r, false, v, pre.state.vote.data.committed);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(r, resp.vote.committed, v, pre.state.vote.data.committed);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(v, pre.state.vote.data.committed, r, resp.vote.committed);
            lemma_enc_order(u, v.term, v.node_id, r.term, r.node_id);
            lemma_enc_order(u, r.term, r.node_id, v.term, v.node_id);
            if ok && !down {
                assert(t == s.current_term);
                if v.term > 0 { assert(r == v); }
            }
            if down {
                assert(r.node_id != pre.config.id);
                assert(segment_ok(s, c, opener, down_sets, no_sends, label));
            }
        }
        proof { crate::ports::openraft::raft_state::RaftState::lemma_vote_moved(pre.state, self.state); }   // [O12-2] the log invariant at the vote `update_vote` left; a strictly greater vote leaves the state raised
        self.state.record_segment_if(Ghost(down), Ghost(opener), Ghost(down_sets), Ghost(no_sends), Ghost(label), Ghost(None));
        proof { crate::ports::openraft::coupling::grows::lemma_opener_reads_sub(down, opener, set![(src, m)]); crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(old_self.state, self.state, crate::ports::openraft::coupling::segment::opener_reads(down, opener), set![(src, m)]); }   // [A20-7]
        let ghost s1 = self.state;   // [O10-13]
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
            RaftState::lemma_moved_same(pre.state, old_self.state); RaftState::lemma_tick_grows(old_self.state, s1); RaftState::lemma_moved_same(s1, self.state); RaftState::lemma_moved_trans(pre.state, old_self.state, s1); RaftState::lemma_moved_trans(pre.state, s1, self.state);   // [O10-13] the reply binding's transport
            Engine::lemma_resp_ok_kept(pre, *self);
            RaftState::lemma_mem_keep(pre.state, self.state);   // [O8-3]
            let a = self.alpha();
            let rp = replay(self.state.glog());
            if down {
                assert(rp == step_down_post(s, t));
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
                assert(a.conf_committed == rp.conf_committed);   // [S9 §4f]
                assert(a.accepted == rp.accepted);
                assert(a.durable_len == rp.durable_len);
                assert(a.sent_len == rp.sent_len);
            } else {
                assert(rp == s);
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
                assert(a.conf_committed == rp.conf_committed);   // [S9 §4f]
                assert(a.accepted == rp.accepted);
                assert(a.durable_len == rp.durable_len);
                assert(a.sent_len == rp.sent_len);
            }
            assert(self.alpha() == replay(self.state.glog()));
            // [O4-4] the accepted io: reset by a greater vote, kept by the same one
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(r, false);
            if ok && !down {
                if crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(r, false, v, pre.state.vote.data.committed) == Some(core::cmp::Ordering::Greater) {
                    // the term-0 ballots: at term 0 nothing is accepted but the initialization entry (index 0)
                    assert(r.term == 0 && v.term == 0);
                    assert(pre.state.term_view() == 0);
                    if let Some(io) = pre.state.io_state.log_progress.accepted {
                        if let Some(a) = io.last_log_id_spec() {
                            assert(pre.state.lid_in(a));
                            lemma_enc_order(u, a.leader_id.term, a.leader_id.node_id, a.leader_id.term, a.leader_id.node_id);
                            if a.index >= 1 { assert(pre.state.gs.log_g@[a.index - 1].term >= 1); }
                        }
                    }
                    assert(pre.state.gs.accepted_g@ == 0);
                } else {
                    assert(self.state.vote.data == pre.state.vote.data);
                    assert(self.state.io_state.log_progress.accepted == pre.state.io_state.log_progress.accepted);
                }
            }
            assert(self.acc_ok_e(self.state.gview()));
            Engine::lemma_wire_ok_frame(pre, *self);
        }
    }
}


/// [O4-7] The refusal a replication stream reports as `HigherVote`: the target's `AppendResponse` at its vote's term
/// (`ghost_ae_low_vote` records it as `reject_resp`).
/// [A20-7] What a vote response from `target` is read as: its view, which for a grant of this candidacy is the
/// granted response at the vote's term.
pub open spec fn vote_resp_reads(u: Set<u64>, target: u64, resp: VoteResponse) -> Set<(int, LRaftMessage)> {
    set![(rank(u, target), vote_resp_view(u, resp, rank(u, target))),
         (rank(u, target), LRaftMessage::VoteResponse { term: enc(u, resp.vote.leader_id.term, resp.vote.leader_id.node_id), granted: true, voter: rank(u, target) })]
}

pub open spec fn higher_msg(u: Set<u64>, target: u64, higher: crate::ports::openraft::type_config::alias::VoteOf) -> LRaftMessage {
    LRaftMessage::AppendResponse { term: enc(u, higher.leader_id.term, higher.leader_id.node_id), success: false, match_index: 0, follower: rank(u, target), read_ctx: 0 }
}

impl Engine {
    /// [O4-7, K row 44] A `HigherVote` is well formed: from another node of the universe, its vote greater than this
    /// node's (the stream's leader vote, which the carrier matched to this leader's) and naming another node of the
    /// universe (only this node makes votes naming itself, and its vote is this leader's).
    pub(crate) open spec fn higher_vote_ok(&self, target: u64, higher: crate::ports::openraft::type_config::alias::VoteOf) -> bool {
        let u = self.state.universe();
        &&& u.contains(target) && target != self.config.id
        &&& u.contains(higher.leader_id.node_id) && higher.leader_id.node_id != self.config.id
        &&& crate::ports::openraft::vote::ref_vote::ref_vote_cmp_spec(higher.leader_id, higher.committed, self.state.vote.data.leader_id, self.state.vote.data.committed) == Some(core::cmp::Ordering::Greater)
    }

    /// [O4-7] A leader adopts the higher vote of a refusal (the carrier's `HigherVote`): `LStepDown` on the refusal's
    /// `AppendResponse`.
    pub(crate) fn ghost_higher_vote(&mut self, Ghost(pre): Ghost<Engine>, Ghost(target): Ghost<u64>, Ghost(higher): Ghost<crate::ports::openraft::type_config::alias::VoteOf>)
        requires
            pre.inv(),
            pre.leader is Some,
            pre.higher_vote_ok(target, higher),
            old(self).wf(),
            old(self).config == pre.config,
            old(self).state.gs == pre.state.gs,
            old(self).state.membership_state == pre.state.membership_state,   // [O8-3]
            old(self).state.snapshot_meta == pre.state.snapshot_meta, old(self).state.purge_upto == pre.state.purge_upto,   // [O4-5]
            out_frame(pre.output, old(self).output),
            old(self).state.vote.data == higher,
            old(self).leader is None && old(self).candidate is None,
            old(self).state.log_ids == pre.state.log_ids,
            old(self).state.io_state.apply_progress == pre.state.io_state.apply_progress,
            old(self).state.io_state.cluster_committed == pre.state.io_state.cluster_committed,
            old(self).state.io_state.log_progress.accepted == Some(crate::ports::openraft::raft_state::IOId::of_vote_spec(higher)),
        ensures
            crate::ports::openraft::raft_state::RaftState::log_grows_in(&old(self).state, &self.state, set![(rank(pre.state.universe(), target), higher_msg(pre.state.universe(), target, higher))]), // [O11] the log only grows; [A20-7] its receipts read the message
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        let ghost u = pre.state.universe();
        let ghost c = pre.state.gc();
        let ghost s = replay(pre.state.glog());
        let ghost v = pre.state.vote.data.leader_id;
        let ghost r = higher.leader_id;
        let ghost src = rank(u, target);
        let ghost t = enc(u, r.term, r.node_id);
        let ghost m = higher_msg(u, target, higher);
        let ghost opener = Entry::Recv(src, m);
        let ghost down_sets = sets_step_down(t);
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::StepDown { new_term: t };
        let ghost old_self = *self;
        proof {
            reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf);
            lemma_sets_step_down(s, t);
            lemma_apply_sets_empty(s);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_order(r, higher.committed, v, pre.state.vote.data.committed);
            crate::ports::openraft::shims::verus_glue::lemma_ref_vote_ge_leader(v, pre.state.vote.data.committed, r, higher.committed);
            lemma_enc_order(u, v.term, v.node_id, r.term, r.node_id);
            lemma_enc_order(u, r.term, r.node_id, v.term, v.node_id);
            crate::ports::openraft::coupling::rank::lemma_rank_bounds(u, target);
            assert(s == pre.alpha());
            assert(t > s.current_term);
            assert(segment_ok(s, c, opener, down_sets, no_sends, label));
        }
        proof { crate::ports::openraft::raft_state::RaftState::lemma_vote_moved(pre.state, self.state); }   // [O12-2] the log invariant at the vote `update_vote` left; a strictly greater vote leaves the state raised
        self.state.record_segment_if(Ghost(true), Ghost(opener), Ghost(down_sets), Ghost(no_sends), Ghost(label), Ghost(None));
        proof { crate::ports::openraft::coupling::grows::lemma_opener_reads_sub(true, opener, set![(src, m)]); crate::ports::openraft::coupling::grows::lemma_log_grows_in_widen(old_self.state, self.state, crate::ports::openraft::coupling::segment::opener_reads(true, opener), set![(src, m)]); }   // [A20-7]
        let ghost s1 = self.state;   // [O10-13]
        let ghost g0 = self.state.gs;
        self.state.gs.voted_g = Ghost(false);
        self.state.gs.voted_for_g = Ghost(0int);
        self.state.gs.votes_g = Ghost(Set::<int>::empty());
        self.state.gs.reads_g = Ghost(Seq::<LReadReq>::empty());
        self.state.gs.served_g = Ghost(Set::<int>::empty());
        self.state.gs.accepted_g = Ghost(0int);
        self.state.gs.sent_g = Ghost(0int);
        proof {
            Engine::lemma_wf_ghost_only(&old_self, self);
            RaftState::lemma_tick_grows(old_self.state, s1); RaftState::lemma_moved_same(pre.state, old_self.state); RaftState::lemma_moved_same(s1, self.state);   // [O10-13] the reply binding's transport
            RaftState::lemma_moved_trans(pre.state, old_self.state, s1); RaftState::lemma_moved_trans(pre.state, s1, self.state);
            Engine::lemma_resp_ok_kept(pre, *self);
            RaftState::lemma_mem_keep(pre.state, self.state);   // [O8-3]
            let a = self.alpha();
            let rp = replay(self.state.glog());
            assert(rp == step_down_post(s, t));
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
                assert(a.conf_committed == rp.conf_committed);   // [S9 §4f]
            assert(a.accepted == rp.accepted);
            assert(a.durable_len == rp.durable_len);
            assert(a.sent_len == rp.sent_len);
            assert(self.alpha() == replay(self.state.glog()));
            assert(self.acc_ok_e(self.state.gview()));
            Engine::lemma_wire_ok_frame(pre, *self);
        }
    }
}

impl Engine {
    /// [O4-Q] The tally's quorum is the spec's majority: the voters the candidate's progress marks granted form a quorum
    /// of its membership (`VecProgress`'s invariant, the value being `true`), one of the membership's configs is the
    /// universe (the static-voters gate: boundary row 30), and their ranks are in `votes_granted` (V1).
    pub(crate) proof fn lemma_tally_quorum(&self)
        requires
            self.inv(),
            self.candidate is Some,
            self.candidate.unwrap().progress.quorum_accepted == true,
        ensures
            crate::protocol::RaftOR::raft::election_quorum_ok(replay(self.state.glog())),
    {
        reveal(Engine::wf); reveal(Engine::candidate_wf);
        broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
        lemma_vp_facts_bool();
        crate::ports::openraft::shims::verus_glue::lemma_bool_order();
        let c = self.candidate.unwrap();
        let vp = c.progress;
        let u = self.state.universe();
        let votes = self.state.gs.votes_g@;
        let servers = self.state.gc().servers;
        let a = vp.at_least(true);
        assert(c.wf());
        // sound, and `true` is not the bottom
        assert(!p_ge(false, true));
        assert(vp.voters_ge_with(-1, true, true) =~= a) by {
            assert(Set::<int>::range(0, vp.voter_count as int).filter(|j: int| p_ge(vp.pw(-1, true, j), true))
                =~= Set::<int>::range(0, vp.voter_count as int).filter(|j: int| p_ge(vp.entries[j].progress_spec(), true)));
        }
        assert(vp.quorum_set.is_quorum_spec(a));
        // [O8-3c] a quorum of the effective membership is, in ranks, a quorum of the active configuration
        assert(a.subset_of(u));
        self.state.lemma_qs_conf(vp.quorum_set);
        crate::ports::openraft::coupling::member::lemma_mem_quorum(u, crate::ports::openraft::coupling::member::qs_mem(vp.quorum_set), a);
        crate::ports::openraft::coupling::member::lemma_mem_view_finite(u, crate::ports::openraft::coupling::member::qs_mem(vp.quorum_set));
        // the ranks of the granted voters are granted votes
        assert(idx_view(u, a).subset_of(votes)) by {
            assert forall|r: int| #[trigger] idx_view(u, a).contains(r) implies votes.contains(r) by {
                let n = choose|n: u64| #[trigger] a.contains(n) && r == rank(u, n);
            }
        }
        crate::ports::openraft::coupling::member::lemma_quorum_mono(idx_view(u, a), votes, self.state.active_conf().0, self.state.active_conf().1);
    }
}

} // verus!
