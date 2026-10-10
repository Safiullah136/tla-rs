//! [O4-6] Restart and leader restore (coupling.md §2.10): the Engine rebuilt from storage after a crash records
//! `LRestart`, the resume decision being `startup`'s.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::{LRestart, last_conf_index, conf_after_cut, second_last_conf_index};
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay, apply_set, fully_closed};
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::coupling::segment::*;
use crate::ports::openraft::coupling::gstate::GhostState;
use crate::ports::openraft::engine::{Engine, Command};
use crate::ports::openraft::raft_state::{RaftState, IOId};
use crate::ports::openraft::coupling::sends::sends_ok;
use crate::ports::openraft::quorum_set::VecProgressEntry;

verus! {

/// The writes of a restart as a follower: the role, the durable log, the commit, the forgotten records.
pub open spec fn sets_restart_follower(c: LConstants, dlog: Seq<LLogEntry>, new_commit: int) -> Seq<(LogField, LogValue)> {
    seq![
        (LogField::Role, LogValue::VRole(LServerRole::Follower)),
        (LogField::RaftLog, LogValue::VLog(dlog)),
        (LogField::CommitIndex, LogValue::VInt(new_commit)),
        (LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())),
        (LogField::MatchIndex, LogValue::VU64Map(Map::<u64, u64>::empty())),
        (LogField::NextIndex, LogValue::VU64Map(Map::<u64, u64>::empty())),
        (LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())),
        (LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())),
        (LogField::Accepted, LogValue::VInt(0int)),
        (LogField::SentLen, LogValue::VInt(0int)),
        (LogField::Config, LogValue::VIntSet(crate::ports::openraft::coupling::member::log_conf(c, dlog).0)),   // [O8-3d, S9] the durable log's last configuration entry
        (LogField::Outgoing, LogValue::VIntSet(crate::ports::openraft::coupling::member::log_conf(c, dlog).1)),
        (LogField::ConfIndex, LogValue::VInt(crate::ports::openraft::coupling::member::log_conf(c, dlog).2)),
        (LogField::ConfCommitted, LogValue::VInt(second_last_conf_index(dlog))),   // [S9 §4f] `get_membership`'s committed one
    ]
}

/// The writes of a restart as leader (resume): the role, the durable log, the leader's records forgotten.
pub open spec fn sets_restart_leader(c: LConstants, s: LState, dlog: Seq<LLogEntry>) -> Seq<(LogField, LogValue)> {
    seq![
        (LogField::Role, LogValue::VRole(LServerRole::Leader)),
        (LogField::RaftLog, LogValue::VLog(dlog)),
        (LogField::MatchIndex, LogValue::VU64Map(Map::<u64, u64>::empty())),
        (LogField::NextIndex, LogValue::VU64Map(Map::<u64, u64>::empty())),
        (LogField::Accepted, LogValue::VInt(s.durable_len)),
        (LogField::Config, LogValue::VIntSet(conf_after_cut(c, s, s.durable_len).0)),   // [O8-3d, S9] the configuration, cut to the durable log
        (LogField::Outgoing, LogValue::VIntSet(conf_after_cut(c, s, s.durable_len).1)),
        (LogField::ConfIndex, LogValue::VInt(conf_after_cut(c, s, s.durable_len).2)),
        (LogField::ConfCommitted, LogValue::VInt(second_last_conf_index(dlog))),   // [S9 §4f]
    ]
}

pub open spec fn restart_follower_post(c: LConstants, s: LState, dlog: Seq<LLogEntry>, nc: int) -> LState {
    LState {
        role: LServerRole::Follower, log: dlog, commit_index: nc, votes_granted: Set::<int>::empty(),
        match_index: Map::<u64, u64>::empty(), next_index: Map::<u64, u64>::empty(),
        pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), accepted: 0int, sent_len: 0int,
        config: crate::ports::openraft::coupling::member::log_conf(c, dlog).0, outgoing: crate::ports::openraft::coupling::member::log_conf(c, dlog).1, conf_index: crate::ports::openraft::coupling::member::log_conf(c, dlog).2,
        conf_committed: second_last_conf_index(dlog), ..s
    }
}

pub open spec fn restart_leader_post(c: LConstants, s: LState, dlog: Seq<LLogEntry>) -> LState {
    LState {
        role: LServerRole::Leader, log: dlog, match_index: Map::<u64, u64>::empty(), next_index: Map::<u64, u64>::empty(),
        accepted: s.durable_len,
        config: conf_after_cut(c, s, s.durable_len).0, outgoing: conf_after_cut(c, s, s.durable_len).1, conf_index: conf_after_cut(c, s, s.durable_len).2,
        conf_committed: second_last_conf_index(dlog), ..s
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_apply_restart_follower(c: LConstants, s: LState, dlog: Seq<LLogEntry>, nc: int)
    ensures apply_sets(s, sets_restart_follower(c, dlog, nc)) == restart_follower_post(c, s, dlog, nc),
{
    let q = sets_restart_follower(c, dlog, nc);
    assert(q.take(14) =~= q);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 11);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 12);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 13);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 14);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 0);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 1);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 3);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 4);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 5);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 6);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 7);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 8);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 9);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 10);
    lemma_apply_sets_empty(s);
    let a1 = apply_sets(s, q.take(1));
    let a2 = apply_sets(s, q.take(2));
    let a3 = apply_sets(s, q.take(3));
    let a4 = apply_sets(s, q.take(4));
    let a5 = apply_sets(s, q.take(5));
    let a6 = apply_sets(s, q.take(6));
    let a7 = apply_sets(s, q.take(7));
    let a8 = apply_sets(s, q.take(8));
    let a9 = apply_sets(s, q.take(9));
    let a10 = apply_sets(s, q.take(10));
    assert(a1 == LState { role: LServerRole::Follower, ..s });
    assert(a2 == LState { log: dlog, ..a1 });
    assert(a3 == LState { commit_index: nc, ..a2 });
    assert(a4 == LState { votes_granted: Set::<int>::empty(), ..a3 });
    assert(a5 == LState { match_index: Map::<u64, u64>::empty(), ..a4 });
    assert(a6 == LState { next_index: Map::<u64, u64>::empty(), ..a5 });
    assert(a7 == LState { pending_reads: Seq::<LReadReq>::empty(), ..a6 });
    assert(a8 == LState { served_ctxs: Set::<int>::empty(), ..a7 });
    assert(a9 == LState { accepted: 0int, ..a8 });
    assert(a10 == LState { sent_len: 0int, ..a9 });
    let a11 = apply_sets(s, q.take(11));
    let a12 = apply_sets(s, q.take(12));
    let a13 = apply_sets(s, q.take(13));
    assert(a11 == LState { config: crate::ports::openraft::coupling::member::log_conf(c, dlog).0, ..a10 });
    assert(a12 == LState { outgoing: crate::ports::openraft::coupling::member::log_conf(c, dlog).1, ..a11 });
    assert(a13 == LState { conf_index: crate::ports::openraft::coupling::member::log_conf(c, dlog).2, ..a12 });
    let a14 = apply_sets(s, q.take(14));
    assert(a14 == LState { conf_committed: second_last_conf_index(dlog), ..a13 });
}

#[verifier::spinoff_prover]
pub proof fn lemma_apply_restart_leader(c: LConstants, s: LState, dlog: Seq<LLogEntry>)
    ensures apply_sets(s, sets_restart_leader(c, s, dlog)) == restart_leader_post(c, s, dlog),
{
    let q = sets_restart_leader(c, s, dlog);
    assert(q.take(9) =~= q);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 6);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 7);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 8);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 9);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 0);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 1);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 2);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 3);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 4);
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, q, 5);
    lemma_apply_sets_empty(s);
    let a1 = apply_sets(s, q.take(1));
    let a2 = apply_sets(s, q.take(2));
    let a3 = apply_sets(s, q.take(3));
    let a4 = apply_sets(s, q.take(4));
    let a5 = apply_sets(s, q.take(5));
    assert(a1 == LState { role: LServerRole::Leader, ..s });
    assert(a2 == LState { log: dlog, ..a1 });
    assert(a3 == LState { match_index: Map::<u64, u64>::empty(), ..a2 });
    assert(a4 == LState { next_index: Map::<u64, u64>::empty(), ..a3 });
    assert(a5 == LState { accepted: s.durable_len, ..a4 });
}

impl Engine {
    /// [O4-6, K row 41] The host's restart: this Engine is rebuilt from storage after `prev` crashed. The persisted
    /// log is `prev`'s durable prefix (the log ids up to the durable index, the purged id kept), the persisted vote
    /// is `prev`'s (it is durable before it is acted on: K11, K28), the commit is a persisted committed id of `prev`'s
    /// log at most its commit, within the durable prefix (K13), the accepted io is the vote's with no log id and
    /// there is no cluster commit (`IOState::new`); no role, nothing queued; the ghost state carries over.
    pub(crate) open spec fn restart_ok(&self, prev: Engine) -> bool {
        let p = prev.state;
        let st = self.state;
        let d = p.gs.durable_g@;
        &&& self.config == prev.config
        &&& self.leader is None && self.candidate is None && self.pre_candidate is None
        &&& self.output.commands@ == Seq::<Command>::empty()
        &&& st.gs == p.gs
        &&& st.vote.data == p.vote.data
        &&& st.wf() && st.has_room()
        &&& st.log_ids.purged == p.log_ids.purged
        &&& forall|j: int| #![trigger st.log_ids.at_view(j)] j <= d ==> st.log_ids.at_view(j) == p.log_ids.at_view(j)
        &&& forall|j: int| #![trigger st.log_ids.at_view(j)] j > d ==> st.log_ids.at_view(j) is None
        &&& st.log_ids.last_index_view() == d
        &&& st.io_state.log_progress.accepted == Some(IOId::of_vote_spec(st.vote.data))
        &&& st.io_state.cluster_committed.value is None
        &&& !crate::ports::openraft::coupling::quorum::p_gt(st.io_state.apply_progress.accepted, p.io_state.apply_progress.accepted)
        &&& match st.io_state.apply_progress.accepted {
                Some(cm) => (cm.index as int) <= d && (cm.index as int) <= p.commit_view() && p.lid_in(cm),
                None => true,
            }
        &&& match st.log_ids.purged { Some(pp) => (pp.index as int) <= st.commit_view(), None => true }
        // [O4-5] the rebuilt snapshot and purge target: within the new commit, of the crashed log (or purged there)
        &&& match st.snapshot_meta.last_log_id { Some(x) => (x.index as int) <= st.commit_view() && p.low_in(x), None => true }
        &&& match st.purge_upto { Some(x) => (x.index as int) <= st.commit_view() && p.low_in(x), None => true }
    }

    /// [O4-6] `startup`'s decision: restore as leader (the persisted vote is committed and names this node, a voter,
    /// and `enable_leader_restore` is on).
    pub(crate) open spec fn resumes(&self) -> bool {
        self.state.is_leader_spec(self.config.id) && self.config.enable_leader_restore
    }
}


impl Engine {
    /// [O4-6] The restart: `LRestart` with `startup`'s decision. Called by the host once, between rebuilding the
    /// Engine from storage and `startup`, with the crashed incarnation as a ghost. As a follower the invariant holds
    /// at once; as a leader `startup`'s `become_leader` is still to come (O4-6 part 2).
    pub(crate) fn ghost_restart(&mut self, Ghost(prev): Ghost<Engine>)
        requires
            prev.inv(),
            old(self).restart_ok(prev),
            old(self).config.enable_leader_restore,   // [K7] the gate: leader restore on (the default)
            // [K row 42] the rebuilt membership has this node as a voter (static voters, as boundary row 30), and the
            // restored vote is not `initialize`'s term-0 ballot (coupling.md §7)
            old(self).state.membership_state.contains_spec(old(self).config.id) || (*old(self).state.membership_state.committed).membership.is_voter_spec(old(self).config.id),
            old(self).resumes() ==> old(self).state.vote.data.leader_id.term > 0,
            old(self).state.mem_ok_log(prev.state.gs.log_g@.take(prev.state.gs.durable_g@)),   // [O8-3, K row 54] `get_membership`: the last two membership entries of the durable log
            old(self).state.com_index() < old(self).state.eff_index() || old(self).state.eff_index() == 0,   // [S9 §4f, K row 54] the committed one is the earlier of the two
        ensures
            !old(self).resumes() ==> self.inv(),
            old(self).resumes() ==> self.inv_resume(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        let ghost st = self.state;
        let ghost p = prev.state;
        let ghost c = st.gc();
        let ghost s = replay(st.glog());
        let ghost d = p.gs.durable_g@;
        let ghost dlog = s.log.take(d);
        let ghost nc = st.commit_view();
        let ghost resume = self.resumes();
        let ghost sets = if resume { sets_restart_leader(c, s, dlog) } else { sets_restart_follower(c, dlog, nc) };
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::Restart { resume, new_commit: nc };
        proof {
            reveal(Engine::wf);
            assert(s == prev.alpha());
            // [S9, O8-3d] an eager restart takes the last configuration entry of the durable log (`log_conf`)
            assert(crate::protocol::RaftOR::raft::restart_conf_index(c, dlog, nc) == last_conf_index(dlog));
            assert(nc <= p.commit_view());
            if resume {
                // [O4-6, findings.md] the resume guard: what `startup` does not check
                crate::ports::openraft::shims::verus_glue::finding_row(1, s.sent_len <= s.durable_len);   // K7: every entry sent under this leader id is durable
                crate::ports::openraft::shims::verus_glue::finding_row(2, nc == s.commit_index);   // K7: the rebuilt commit is the old one (with K13 it puts every committed entry in the durable prefix)
                assert(prev.leader is Some);   // a committed vote of this node above term 0 is a leader's (`roles_ok`)
            }
            if resume { lemma_apply_restart_leader(c, s, dlog); } else { lemma_apply_restart_follower(c, s, dlog, nc); }
            assert(send_msgs(no_sends) =~= Seq::<LRaftMessage>::empty());
            assert(s.durable_len == d);
            assert(LRestart(s, apply_sets(s, sets), c, resume, nc, send_msgs(no_sends)));
            assert(segment_ok(s, c, Entry::Tick, sets, no_sends, label));
        }
        self.state.record_segment_if(Ghost(true), Ghost(Entry::Tick), Ghost(sets), Ghost(no_sends), Ghost(label));
        let ghost g0 = self.state.gs;
        self.state.gs.log_g = Ghost(dlog);
        self.state.gs.match_g = Ghost(Map::<u64, u64>::empty());
        self.state.gs.next_g = Ghost(Map::<u64, u64>::empty());
        self.state.gs.accepted_g = Ghost(if resume { d } else { 0int });
        self.state.gs.sent_g = Ghost(if resume { g0.sent_g@ } else { 0int });
        self.state.gs.votes_g = Ghost(if resume { g0.votes_g@ } else { Set::<int>::empty() });
        self.state.gs.reads_g = Ghost(if resume { g0.reads_g@ } else { Seq::<LReadReq>::empty() });
        self.state.gs.served_g = Ghost(if resume { g0.served_g@ } else { Set::<int>::empty() });
        proof {
            if !resume {
                assert(!(st.vote.data.committed && st.vote.data.leader_id.node_id == self.config.id && st.vote.data.leader_id.term > 0));
                Engine::lemma_restart_follower(prev, st, *self);
            } else { Engine::lemma_restart_leader(prev, st, *self); }
        }
    }

    /// [O4-6] A restart as leader: the invariant at the spec's role, before `startup` makes the leader.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_restart_leader(prev: Engine, st: RaftState, post: Engine)
        requires
            prev.inv(),
            prev.leader is Some,
            (Engine { state: st, ..post }).restart_ok(prev),
            (Engine { state: st, ..post }).resumes(),
            st.vote.data.leader_id.term > 0,
            post.state == (RaftState { gs: post.state.gs, ..st }),
            post.leader is None && post.candidate is None && post.pre_candidate is None,
            post.state.log_ok(), fully_closed(post.state.glog()),
            post.state.gs == (GhostState {
                log: post.state.gs.log, log_g: Ghost(replay(st.glog()).log.take(prev.state.gs.durable_g@)),
                match_g: Ghost(Map::<u64, u64>::empty()), next_g: Ghost(Map::<u64, u64>::empty()),
                accepted_g: Ghost(prev.state.gs.durable_g@),
                ..st.gs }),
            replay(post.state.glog()) == restart_leader_post(st.gc(), replay(st.glog()), replay(st.glog()).log.take(prev.state.gs.durable_g@)),
            replay(st.glog()).commit_index == st.commit_view(),
            st.glog().is_prefix_of(post.state.glog()),
            st.mem_ok_log(prev.state.gs.log_g@.take(prev.state.gs.durable_g@)),   // [O8-3, K row 54]
            st.com_index() < st.eff_index() || st.eff_index() == 0,   // [S9 §4f, K row 54]
            st.membership_state.contains_spec(post.config.id) || (*st.membership_state.committed).membership.is_voter_spec(post.config.id),   // [K row 42]
        ensures
            post.inv_resume(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        let p = prev.state;
        let q = post.state;
        let s = replay(st.glog());
        assert(s == prev.alpha());
        Engine::lemma_restart_logs(prev, Engine { state: st, ..post }, q);
        assert(q.gs.log_g@ == p.gs.log_g@.take(p.gs.durable_g@));   // [O8-3] the durable prefix
        assert(q.mem_ok());
        q.lemma_conf_of_log();   // [O8-3d] the configuration cut to the durable log is the durable log's last configuration entry
        RaftState::lemma_conf_after_cut_log(p, s, p.gs.durable_g@);
        q.lemma_mem_ok_second_last();   // [S9 §4f] the committed one is the second-to-last configuration entry of the durable log
        q.lemma_member_eff_some(post.config.id);   // [O8-3c]
        assert(replay(q.glog()) == view_with_role(q, LServerRole::Leader));
        Engine::lemma_wire_ok_frame(post, post);
        // the durable prefix holds a log id: the crashed leader held one, and the rebuilt list keeps index 0
        assert(p.log_ids.last_spec() is Some);
        if q.log_ids.last_spec() is None {
            assert(q.log_ids.at_view(0) == p.log_ids.at_view(0));
            assert(p.log_ids.at_view(0) is Some);
        }
        crate::ports::openraft::shims::verus_glue::lemma_ref_vote_refl(q.vote.data.leader_id, true);
        assert(prev.inv_g());
        crate::ports::openraft::coupling::sends::lemma_sends_prefix(st.glog(), q.glog(), q.gc());
    }

    /// [O4-6] Between a restart that resumes as leader and `startup`'s `become_leader`: the spec is the leader of the
    /// durable log already, the Engine has no leader yet. Every clause of the invariant that does not read the
    /// leader holds, and what a new leader's clauses need: no cluster commit, the accepted prefix is the log, the
    /// accepted io is of the vote, a committed vote of this node above term 0, a last log id.
    pub(crate) open spec fn inv_resume(&self) -> bool {
        &&& self.wf()
        &&& self.state.has_room()
        &&& self.resumes()
        &&& self.leader is None && self.candidate is None && self.pre_candidate is None
        &&& self.universe_ok()
        &&& self.state.log_ok()
        &&& fully_closed(self.state.glog())
        &&& replay(self.state.glog()) == view_with_role(self.state, LServerRole::Leader)
        &&& self.state.log_ids_agree()
        &&& self.state.gate_log()
        &&& self.state.mem_ok()   // [O8-3]
        &&& (*self.state.membership_state.effective).log_id is Some   // [O8-3c] a member (K row 42) has a membership entry
        &&& self.state.grant_ok()
        &&& self.wire_ok()
        &&& self.state.log_mono()
        &&& self.state.commit_in()
        &&& self.state.snap_in()
        &&& self.state.ctx_ok()   // [O4-7]
        &&& self.state.gs.accepted_g@ == self.state.gs.log_g@.len()
        &&& self.state.lead_io_ok()
        &&& self.state.io_state.cluster_committed.value is None
        &&& self.state.vote.data.leader_id.term > 0
        &&& self.state.log_ids.last_spec() is Some
        &&& crate::ports::openraft::coupling::sends::sends_ok(self.state.glog(), self.state.gc())
    }

    /// [O4-6] An Engine with a new leader on a resumed state: the invariant's ghost part (the leader's clauses from
    /// its fresh progress; the state as at the resume, but the accepted io (the leader's) and the eager sends).
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_resume_inv(pre: Engine, e: Engine)
        requires
            pre.inv_resume(),
            e.config == pre.config,
            e.candidate is None && e.pre_candidate is None,
            e.leader matches Some(l) && l.progress.inv()
                && (forall|j: int| 0 <= j < l.progress.entries@.len() ==> (#[trigger] l.progress.entries@[j]).matching is None)
                && crate::ports::openraft::coupling::member::mem_same(*l.progress.quorum_set, crate::ports::openraft::coupling::member::eff_mem(e.state))   // [O8-3c]
                && crate::ports::openraft::coupling::member::mem_same(*l.clock_progress.quorum_set, *l.progress.quorum_set)   // [O4-7]
                && crate::ports::openraft::coupling::read::noop_new(pre.state, l.noop_log_id)   // [O4-7]
                && (forall|t: int| 0 <= t < l.clock_progress.entries@.len() ==> (#[trigger] l.clock_progress.entries@[t]).val is None
                    || l.clock_progress.entries@[t].id == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&pre.state.vote.data.leader_id)),   // [O4-7] a new clock ([O8-3d] per entry)
            e.state.log_ids == pre.state.log_ids,
            e.state.snapshot_meta == pre.state.snapshot_meta, e.state.purge_upto == pre.state.purge_upto,   // [O4-5]
            e.state.vote == pre.state.vote,
            e.state.io_state.apply_progress == pre.state.io_state.apply_progress,
            e.state.io_state.cluster_committed == pre.state.io_state.cluster_committed,
            e.state.lead_io_ok(),
            e.state.gs == (GhostState { log: e.state.gs.log, sent_g: e.state.gs.sent_g, ..pre.state.gs }),
            e.state.log_ok(), fully_closed(e.state.glog()),
            replay(e.state.glog()) == (LState { sent_len: e.state.gs.sent_g@, ..replay(pre.state.glog()) }),
            pre.state.glog().is_prefix_of(e.state.glog()),
            crate::ports::openraft::coupling::sends::sends_ok(e.state.glog(), e.state.gc()),
            out_frame(pre.output, e.output),
            e.state.membership_state == pre.state.membership_state,   // [O8-3]
        ensures
            e.inv_g(),
    {
        e.lemma_fresh_leader_ok();
        RaftState::lemma_mem_keep(pre.state, e.state);   // [O8-3]
        e.state.lemma_qs_conf(e.leader.unwrap().progress.quorum_set);   // [O8-3c]
        assert(e.alpha() == replay(e.state.glog()));
        Engine::lemma_wire_ok_frame(pre, e);
        reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf);
        crate::ports::openraft::coupling::read::lemma_noop_new(pre.state, e.leader.unwrap().noop_log_id);   // [O4-7] the blank entry
    }
}

/// [O4-6] The blank entry's growth of the log ids (`leader_append_entries` of one entry at the leader's id).
pub open spec fn blank_ext(st0: RaftState, st1: RaftState) -> bool {
    let w = st0.vote.data.leader_id;
    &&& st1.log_ids.purged == st0.log_ids.purged
    &&& st1.log_ids.last_index_view() == st0.log_ids.last_index_view() + 1
    &&& st1.log_ids.keeps_leaders(st0.log_ids)
    &&& st1.log_ids.at_view(0) == st0.log_ids.at_view(0)
    &&& st1.log_ids.new_range_at(st0.log_ids.last_index_view(), st1.log_ids.last_index_view(), w)
    &&& st1.log_ids.last_spec() is Some && st1.log_ids.last_spec().unwrap().leader_id == w
}

/// [O4-6] `become_leader`'s new leader (none of this vote before): its voters match nothing and its quorum set has
/// the universe; the state keeps the vote, the commits and the ghost state, the accepted io stays the leader's, and
/// the log ids are kept or grown by the blank entry.
pub open spec fn fresh_lead(st0: RaftState, st1: RaftState, leader: Option<Box<crate::ports::openraft::proposer::Leader<crate::ports::openraft::proposer::LeaderQuorumSet>>>) -> bool {
    &&& leader matches Some(l) && (forall|j: int| 0 <= j < l.progress.entries@.len() ==> (#[trigger] l.progress.entries@[j]).matching is None)
            && crate::ports::openraft::coupling::member::mem_same(*l.progress.quorum_set, crate::ports::openraft::coupling::member::eff_mem(st1))   // [O8-3c] the effective membership
            && crate::ports::openraft::coupling::member::mem_same(*l.clock_progress.quorum_set, *l.progress.quorum_set)   // [O4-7]
    &&& st1.gs == st0.gs
    &&& st1.vote == st0.vote
    &&& st1.membership_state == st0.membership_state   // [O8-3]
    &&& st1.snapshot_meta == st0.snapshot_meta && st1.purge_upto == st0.purge_upto   // [O4-5]
    &&& st1.io_state.apply_progress == st0.io_state.apply_progress
    &&& st1.io_state.cluster_committed == st0.io_state.cluster_committed
    &&& (st0.lead_io_ok() && st0.log_ids.last_spec() is Some) ==> st1.lead_io_ok()
    &&& st1.log_ids == st0.log_ids || (st0.log_ids.last_spec() is Some ==> blank_ext(st0, st1))
    &&& st0.log_ids.last_spec() is Some ==> (leader matches Some(l) && crate::ports::openraft::coupling::read::noop_new(st0, l.noop_log_id)   // [O4-7] the blank entry: held, or the one appended
            && (st1.log_ids == st0.log_ids ==> st0.log_ids.at_view(l.noop_log_id.index as int) == Some(l.noop_log_id)))
    &&& leader matches Some(l) ==> forall|t: int| 0 <= t < l.clock_progress.entries@.len() ==> (#[trigger] l.clock_progress.entries@[t]).val is None
            || l.clock_progress.entries@[t].id == crate::ports::openraft::vote::RaftLeaderId::node_id_spec(&st0.vote.data.leader_id)   // [O4-7] a new clock: only the leader's own ([O8-3d] per entry)
}

/// [O4-6] Progress values kept keep a fresh leader fresh.
pub proof fn lemma_fresh_kept(
    p0: crate::ports::openraft::progress::VecProgress<crate::ports::openraft::progress::entry::ProgressEntry, crate::ports::openraft::proposer::LeaderQuorumSet>,
    p1: crate::ports::openraft::progress::VecProgress<crate::ports::openraft::progress::entry::ProgressEntry, crate::ports::openraft::proposer::LeaderQuorumSet>,
)
    requires
        p0.wf(),
        p1.same_values(p0),
        forall|j: int| 0 <= j < p0.entries@.len() ==> (#[trigger] p0.entries@[j]).matching is None,
    ensures
        forall|j: int| 0 <= j < p1.entries@.len() ==> (#[trigger] p1.entries@[j]).matching is None,
        p1.quorum_set == p0.quorum_set,
{
    assert forall|j: int| 0 <= j < p1.entries@.len() implies (#[trigger] p1.entries@[j]).matching is None by {
        assert(p1.entries@[j].progress_spec() == p0.entries@[j].progress_spec());
        assert(p0.entries@[j].matching is None);
    }
}

impl Engine {
    /// [O4-6] `startup`'s resume, recorded: the new leader's blank entry (`LClientRequest`, when `become_leader`
    /// appended one; else nothing) and its eager sends (§2.7).
    pub(crate) fn ghost_resume(&mut self, Ghost(pre): Ghost<Engine>)
        requires
            pre.inv_resume(),
            old(self).wf(),
            old(self).config == pre.config,
            old(self).candidate is None && old(self).pre_candidate is None,
            fresh_lead(pre.state, old(self).state, old(self).leader),
            out_frame(pre.output, old(self).output),
        ensures
            self.inv(),
            *self == (Engine { state: RaftState { gs: self.state.gs, ..old(self).state }, ..*old(self) }),
    {
        let ghost e0 = *self;
        let ghost blank = self.state.log_ids != pre.state.log_ids;
        let ghost mid = Engine { leader: self.leader, ..pre };
        let ghost es = if blank {
            seq![LLogEntry { term: replay(self.state.glog()).current_term, value: crate::ports::openraft::coupling::leader::payload_value(<crate::ports::openraft::type_config::alias::PayloadOf as crate::ports::openraft::entry::RaftPayload>::blank_spec()), change: LConfChange::NoChange }]
        } else { Seq::<LLogEntry>::empty() };
        proof {
            reveal(Engine::wf); reveal(Engine::leader_wf);
            Engine::lemma_out_frame_refl(pre.output);
            Engine::lemma_resume_inv(pre, mid);
            assert(replay(self.state.glog()).role is Leader);
        }
        self.state.record_batch(Ghost(es), Ghost(None));
        proof { crate::ports::openraft::coupling::rank::lemma_rank_bounds(self.state.universe(), self.config.id); }
        self.state.ghost_send_all();   // [O4-3] the eager sends (coupling.md §2.7)
        proof {
            Engine::lemma_wf_ghost_only(&e0, self);
            if blank {
                reveal(crate::ports::openraft::raft_state::RaftState::wf);
                mid.lemma_append_coupled(*self, es, None);
            } else {
                Engine::lemma_resume_inv(pre, *self);
                reveal(crate::ports::openraft::raft_state::RaftState::wf);
                crate::ports::openraft::coupling::read::lemma_noop_new(pre.state, self.leader.unwrap().noop_log_id);   // [O4-7] the blank entry was held
            }
        }
    }

    /// [O4-6] A restart as a follower keeps the invariant: the durable prefix of a coupled log is coupled.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_restart_follower(prev: Engine, st: RaftState, post: Engine)
        requires
            prev.inv(),
            (Engine { state: st, ..post }).restart_ok(prev),
            post.state == (RaftState { gs: post.state.gs, ..st }),
            post.leader is None && post.candidate is None,
            !(st.vote.data.committed && st.vote.data.leader_id.node_id == post.config.id && st.vote.data.leader_id.term > 0),   // [O4-6] no resume: no committed vote of this node above term 0
            post.state.log_ok(), fully_closed(post.state.glog()),
            post.state.gs == (GhostState {
                log: post.state.gs.log, log_g: Ghost(replay(st.glog()).log.take(prev.state.gs.durable_g@)),
                match_g: Ghost(Map::<u64, u64>::empty()), next_g: Ghost(Map::<u64, u64>::empty()),
                accepted_g: Ghost(0int), sent_g: Ghost(0int), votes_g: Ghost(Set::<int>::empty()),
                reads_g: Ghost(Seq::<LReadReq>::empty()), served_g: Ghost(Set::<int>::empty()),
                ..st.gs }),
            replay(post.state.glog()) == restart_follower_post(st.gc(), replay(st.glog()), replay(st.glog()).log.take(prev.state.gs.durable_g@), st.commit_view()),
            st.glog().is_prefix_of(post.state.glog()),
            st.mem_ok_log(prev.state.gs.log_g@.take(prev.state.gs.durable_g@)),   // [O8-3, K row 54]
            st.com_index() < st.eff_index() || st.eff_index() == 0,   // [S9 §4f, K row 54]
        ensures
            post.inv(),
    {
        reveal(Engine::wf); reveal(Engine::leader_wf); reveal(Engine::candidate_wf); reveal(Engine::pre_candidate_wf);
        reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        let p = prev.state;
        let q = post.state;
        let u = p.universe();
        let s = replay(st.glog());
        let d = p.gs.durable_g@;
        let dlog = s.log.take(d);
        assert(s == prev.alpha());
        Engine::lemma_restart_logs(prev, Engine { state: st, ..post }, q);
        assert(q.gs.log_g@ == p.gs.log_g@.take(d));   // [O8-3] the durable prefix
        assert(q.mem_ok());
        q.lemma_conf_of_log();   // [O8-3d] the durable log's last configuration entry
        q.lemma_mem_ok_second_last();   // [S9 §4f]
        assert(post.alpha() == replay(q.glog()));
        assert(q.log_ids_agree() && q.gate_log() && q.log_mono() && q.commit_in());
        assert(q.acc_ok());
        Engine::lemma_wire_ok_frame(post, post);
        assert(post.inv_g0());
    }

    /// [O4-6] The durable prefix of the log, and the rebuilt log ids, keep the log clauses.
    #[verifier::spinoff_prover]
    pub(crate) proof fn lemma_restart_logs(prev: Engine, e: Engine, q: RaftState)
        requires
            prev.inv(),
            e.restart_ok(prev),
            q == (RaftState { gs: q.gs, ..e.state }),
            q.gs.universe == e.state.gs.universe,
            q.gs.durable_g == e.state.gs.durable_g,
            q.gs.log_g@ == replay(e.state.glog()).log.take(prev.state.gs.durable_g@),
        ensures
            q.log_ids_agree(), q.gate_log(), q.log_mono(), q.commit_in(),
    {
        reveal(Engine::wf); reveal(crate::ports::openraft::raft_state::RaftState::wf); reveal(crate::ports::openraft::engine::LogIdList::wf);
        let p = prev.state;
        let st = e.state;
        let u = p.universe();
        let s = replay(st.glog());
        assert(s == prev.alpha());
        assert(p.gate_log());
        lemma_at_view_beyond(q.log_ids);
        lemma_at_view_beyond(p.log_ids);
        lemma_at_view_last(q.log_ids);
        lemma_at_view_last(p.log_ids);
        // the log ids agree with the durable prefix
        assert forall|i: int| #![trigger q.gs.log_g@[i]] 0 <= i < q.gs.log_g@.len() && q.log_ids.holds_index(i + 1) implies
            q.gs.log_g@[i].term == enc(u, q.log_ids.leader_at(i + 1).term, q.log_ids.leader_at(i + 1).node_id)
            && u.contains(q.log_ids.leader_at(i + 1).node_id) && q.log_ids.leader_at(i + 1).term > 0 by {
            lemma_at_view_holds(q.log_ids, i + 1);
            lemma_at_view_holds(p.log_ids, i + 1);
            assert(q.gs.log_g@[i] == p.gs.log_g@[i]);
        }
        assert(q.log_ids_agree());
        if let Some(l) = q.log_ids.last_spec() {
            assert(q.log_ids.at_view(l.index as int) == p.log_ids.at_view(l.index as int));
            if l.index >= 1 { lemma_at_view_holds(p.log_ids, l.index as int); }
        }
        assert(q.log_ids.at_view(0) == p.log_ids.at_view(0));
        assert(q.gs.log_g@.len() == p.gs.durable_g@);
        assert(forall|i: int| #![trigger q.gs.log_g@[i]] 0 <= i < q.gs.log_g@.len() ==> q.gs.log_g@[i] == p.gs.log_g@[i]);
        if let Some(x) = q.log_ids.last_spec() {
            assert(q.log_ids.at_view(x.index as int) == Some(x));
            assert(p.log_ids.at_view(x.index as int) == Some(x));
            if x.index >= 1 {
                lemma_at_view_holds(p.log_ids, x.index as int);
                assert(p.gs.log_g@[x.index - 1].term == enc(u, p.log_ids.leader_at(x.index as int).term, p.log_ids.leader_at(x.index as int).node_id));
            }
        }
        assert(log_id_wf(u, q.log_ids.last_spec()));
        assert(log_id_wf(u, q.log_ids.at_view(0)));
        assert((q.log_ids.purged is None && (q.log_ids.last_index_view() >= 1 || q.io_state.apply_progress.accepted is Some)) ==> q.log_ids.at_view(0) is Some);
        assert(q.gate_log());
        assert(q.log_mono());
        if let Some(cm) = q.io_state.apply_progress.accepted {
            assert(q.log_ids.at_view(cm.index as int) == p.log_ids.at_view(cm.index as int));
            if cm.index >= 1 {
                lemma_at_view_holds(q.log_ids, cm.index as int);
                lemma_at_view_holds(p.log_ids, cm.index as int);
            }
        }
        assert(q.commit_in());
    }
}

} // verus!
