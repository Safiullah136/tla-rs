//! [O4-6] Restart and leader restore (coupling.md §2.10): the Engine rebuilt from storage after a crash records
//! `LRestart`, the resume decision being `startup`'s.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::{LRestart, prefix_config, last_conf_index, superseded_conf_committed, conf_entry};
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, ActionLabel, replay, apply_set, fully_closed};
use crate::ports::openraft::coupling::rank::*;
use crate::ports::openraft::coupling::view::*;
use crate::ports::openraft::coupling::segment::*;
use crate::ports::openraft::coupling::gstate::GhostState;
use crate::ports::openraft::engine::{Engine, Command};
use crate::ports::openraft::raft_state::{RaftState, IOId};

verus! {

/// [O4-6] With no configuration entry, the prefix configuration is the initial one, no entry changes it, and no
/// configuration entry is superseded.
pub proof fn lemma_plain_prefix_config(c: LConstants, log: Seq<LLogEntry>, commit: int)
    requires forall|i: int| #![trigger log[i]] 0 <= i < log.len() ==> log[i].change is NoChange,
    ensures
        prefix_config(c, log) == (c.init_config, Set::<int>::empty()),
        last_conf_index(log) == 0,
        superseded_conf_committed(log, commit),
    decreases log.len(),
{
    if log.len() > 0 {
        let d = log.drop_last();
        assert forall|i: int| #![trigger d[i]] 0 <= i < d.len() implies d[i].change is NoChange by { assert(d[i] == log[i]); }
        lemma_plain_prefix_config(c, d, commit);
        assert(log.last() == log[log.len() - 1]);
    }
    assert forall|j1: int, j2: int| #![trigger conf_entry(log, j1), conf_entry(log, j2)]
        conf_entry(log, j1) && conf_entry(log, j2) && j1 < j2 implies commit >= j1 by {
        assert(log[j1 - 1].change is NoChange);
    }
}

/// The writes of a restart as a follower: the role, the durable log, the commit, the forgotten records.
pub open spec fn sets_restart_follower(dlog: Seq<LLogEntry>, new_commit: int) -> Seq<(LogField, LogValue)> {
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
    ]
}

/// The writes of a restart as leader (resume): the role, the durable log, the leader's records forgotten.
pub open spec fn sets_restart_leader(s: LState, dlog: Seq<LLogEntry>) -> Seq<(LogField, LogValue)> {
    seq![
        (LogField::Role, LogValue::VRole(LServerRole::Leader)),
        (LogField::RaftLog, LogValue::VLog(dlog)),
        (LogField::MatchIndex, LogValue::VU64Map(Map::<u64, u64>::empty())),
        (LogField::NextIndex, LogValue::VU64Map(Map::<u64, u64>::empty())),
        (LogField::Accepted, LogValue::VInt(s.durable_len)),
    ]
}

pub proof fn lemma_sets_restart(s: LState, sets: Seq<(LogField, LogValue)>)
    ensures forall|k: int| 0 < k <= sets.len() ==> #[trigger] apply_sets(s, sets.take(k)) == apply_set(apply_sets(s, sets.take(k - 1)), sets[k - 1].0, sets[k - 1].1),
        apply_sets(s, sets.take(0)) == s,
{
    assert forall|k: int| 0 < k <= sets.len() implies #[trigger] apply_sets(s, sets.take(k)) == apply_set(apply_sets(s, sets.take(k - 1)), sets[k - 1].0, sets[k - 1].1) by {
        crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, k);
    }
    crate::ports::openraft::coupling::vote::lemma_apply_sets_seq(s, sets, 0);
}


pub open spec fn restart_follower_post(s: LState, dlog: Seq<LLogEntry>, nc: int) -> LState {
    LState {
        role: LServerRole::Follower, log: dlog, commit_index: nc, votes_granted: Set::<int>::empty(),
        match_index: Map::<u64, u64>::empty(), next_index: Map::<u64, u64>::empty(),
        pending_reads: Seq::<LReadReq>::empty(), served_ctxs: Set::<int>::empty(), accepted: 0int, sent_len: 0int, ..s
    }
}

pub open spec fn restart_leader_post(s: LState, dlog: Seq<LLogEntry>) -> LState {
    LState {
        role: LServerRole::Leader, log: dlog, match_index: Map::<u64, u64>::empty(), next_index: Map::<u64, u64>::empty(),
        accepted: s.durable_len, ..s
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_apply_restart_follower(s: LState, dlog: Seq<LLogEntry>, nc: int)
    ensures apply_sets(s, sets_restart_follower(dlog, nc)) == restart_follower_post(s, dlog, nc),
{
    let q = sets_restart_follower(dlog, nc);
    assert(q.take(10) =~= q);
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
}

#[verifier::spinoff_prover]
pub proof fn lemma_apply_restart_leader(s: LState, dlog: Seq<LLogEntry>)
    ensures apply_sets(s, sets_restart_leader(s, dlog)) == restart_leader_post(s, dlog),
{
    let q = sets_restart_leader(s, dlog);
    assert(q.take(5) =~= q);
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
        ensures
            !old(self).resumes() ==> self.inv(),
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
        let ghost sets = if resume { sets_restart_leader(s, dlog) } else { sets_restart_follower(dlog, nc) };
        let ghost no_sends = Seq::<(int, LRaftMessage)>::empty();
        let ghost label = ActionLabel::Restart { resume, new_commit: nc };
        proof {
            reveal(Engine::wf);
            assert(s == prev.alpha());
            assert(forall|i: int| #![trigger s.log[i]] 0 <= i < s.log.len() ==> s.log[i].change is NoChange);
            assert forall|i: int| #![trigger dlog[i]] 0 <= i < dlog.len() implies dlog[i].change is NoChange by { assert(dlog[i] == s.log[i]); }
            lemma_plain_prefix_config(c, dlog, nc);
            let clog = s.log.take(nc);
            assert forall|i: int| #![trigger clog[i]] 0 <= i < clog.len() implies clog[i].change is NoChange by { assert(clog[i] == s.log[i]); }
            lemma_plain_prefix_config(c, clog, nc);
            assert(nc <= p.commit_view());
            if resume {
                // [O4-6, findings.md] the resume guard: what `startup` does not check
                crate::ports::openraft::shims::verus_glue::finding_row(1, s.sent_len <= s.durable_len);   // K7: every entry sent under this leader id is durable
                crate::ports::openraft::shims::verus_glue::finding_row(2, nc == s.commit_index);   // K7: the rebuilt commit is the old one (with K13 it puts every committed entry in the durable prefix)
                crate::ports::openraft::shims::verus_glue::o4_pending(9, s.role is Leader);   // a committed vote of this node is a leader's (a roles_ok clause, part 2; term 0 open, §7)
            }
            if resume { lemma_apply_restart_leader(s, dlog); } else { lemma_apply_restart_follower(s, dlog, nc); }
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
            if !resume { Engine::lemma_restart_follower(prev, st, *self); }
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
            post.state.log_ok(), fully_closed(post.state.glog()),
            post.state.gs == (GhostState {
                log: post.state.gs.log, log_g: Ghost(replay(st.glog()).log.take(prev.state.gs.durable_g@)),
                match_g: Ghost(Map::<u64, u64>::empty()), next_g: Ghost(Map::<u64, u64>::empty()),
                accepted_g: Ghost(0int), sent_g: Ghost(0int), votes_g: Ghost(Set::<int>::empty()),
                reads_g: Ghost(Seq::<LReadReq>::empty()), served_g: Ghost(Set::<int>::empty()),
                ..st.gs }),
            replay(post.state.glog()) == restart_follower_post(replay(st.glog()), replay(st.glog()).log.take(prev.state.gs.durable_g@), st.commit_view()),
            st.glog().is_prefix_of(post.state.glog()),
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
        assert(post.alpha() == replay(q.glog()));
        Engine::lemma_restart_logs(prev, Engine { state: st, ..post }, q);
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
