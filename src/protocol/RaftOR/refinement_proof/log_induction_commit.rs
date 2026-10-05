// Induction of the message and commit invariants: AppendEntriesFromTermLog,
// CommitInfoOk, MatchIndexFromResponses, CommitQuorumsOk,
// LeaderCompletenessGhost, CommitLogOk, ServerCommitPrefix.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::read_index::*;
use crate::protocol::RaftOR::membership::*;
use crate::protocol::RaftOR::raft_refinement::LNextAtomic;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::message_invariants::*;
use crate::protocol::RaftOR::refinement_proof::invariants::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use crate::protocol::RaftOR::refinement_proof::step_kinds::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use crate::protocol::RaftOR::refinement_proof::membership_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_terms::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_votes::*;
use crate::protocol::RaftOR::refinement_proof::read_invariants::*;
use vstd::prelude::*;
use vstd::{map::*, seq::*, set::*, set_lib::*};

verus! {

    // =========================================================================
    // Helpers
    // =========================================================================

    /// Prefix agreement survives extending both sides.
    pub proof fn lemma_prefix_eq_extend_both(a: Seq<LLogEntry>, b: Seq<LLogEntry>, a2: Seq<LLogEntry>, b2: Seq<LLogEntry>, n: int)
        requires
            prefix_eq(a, b, n),
            prefix_eq(a2, a, a.len() as int),
            prefix_eq(b2, b, b.len() as int),
        ensures
            prefix_eq(a2, b2, n),
    {
        assert forall |k: int| #![trigger a2[k]] #![trigger b2[k]] 0 <= k < n implies a2[k] == b2[k] by {
            assert(a2[k] == a[k]);
            assert(b2[k] == b[k]);
        }
    }

    /// A prefix of a log from leaders is a log from leaders.
    pub proof fn lemma_lfl_take(ds: RaftDistributedState, log: Seq<LLogEntry>, n: int)
        requires
            log_from_leaders(ds, log),
            0 <= n <= log.len(),
        ensures
            log_from_leaders(ds, log.take(n)),
    {
        let tk = log.take(n);
        assert forall |k: int| #![trigger tk[k]] 0 <= k < tk.len() implies {
            let t = tk[k].term;
            &&& ds.term_log.dom().contains(t)
            &&& ds.term_log[t].len() > k
            &&& prefix_eq(tk, ds.term_log[t], k + 1)
        } by {
            assert(tk[k] == log[k]);
            let t = log[k].term;
            assert(prefix_eq(log, ds.term_log[t], k + 1));
            assert forall |j: int| #![trigger tk[j]] 0 <= j < k + 1 implies tk[j] == ds.term_log[t][j] by {
                assert(tk[j] == log[j]);
            }
        }
    }

    /// Packets persist, so a success response does.
    pub proof fn lemma_success_response_persists(ds: RaftDistributedState, ds_: RaftDistributedState, t: int, m: int, w: int)
        requires
            success_response(ds, t, m, w),
            forall |pkt: LRaftPacket| ds.network.contains(pkt) ==> ds_.network.contains(pkt),
        ensures
            success_response(ds_, t, m, w),
    {
        let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
            &&& ds.network.contains(p)
            &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
            &&& success && term == t && follower == w && match_index == m
        };
        assert(ds_.network.contains(p));
    }

    /// The preconditions shared by the record-extension lemmas of a step.
    pub open spec fn records_pre(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step) -> bool {
        &&& step_ok(ds, ds_, st)
        &&& WellFormedRaftDistributed(ds)
        &&& TermLogsWellFormed(ds)
        &&& LeadersOwnTermLogs(ds)
        &&& TermVotersOk(ds)
        &&& CandidatesFrozen(ds)
        &&& VotesGrantedAreServers(ds)
        &&& VotersVotedForCandidate(ds)
        &&& OneVotePerTermInNetwork(ds)
        &&& VoteResponseIntegrity(ds)
        &&& CandidateOrLeaderVotedForSelfId(ds)
        &&& VoteLogsOk(ds)
        &&& VotesAgree(ds)
        &&& MatchIndexFromResponses(ds)
        &&& CommitLogOk(ds)
        &&& LeaderCompletenessGhost(ds)
    }

    /// The step's sends of the append kinds (AE / AR), as facts.
    pub proof fn lemma_append_sends(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_ok(ds, ds_, st), WellFormedRaftDistributed(ds)
        ensures
            ({
                let s = st_s(ds, st);
                let s_ = ds_.server_states[st.server_id];
                let c = st_c(ds, st);
                &&& c.my_id == st.server_id
                &&& (forall |i: int| 0 <= i < st.sent.len() && #[trigger] st.sent[i] is AppendEntries ==>
                        st.kind is SendAppend
                        && st.sent[i] == LRaftMessage::AppendEntries {
                            term: s.current_term, leader: st.server_id,
                            prev_index: st.kind->SendAppend_prev, prev_term: st.kind->SendAppend_prev_term,
                            entry_term: st.kind->SendAppend_entry_term, value: st.kind->SendAppend_value,
                            entry_change: st.kind->SendAppend_entry_change,
                            has_entry: st.kind->SendAppend_has_entry, leader_commit: st.kind->SendAppend_leader_commit,
                            read_ctx: st.kind->SendAppend_read_ctx,
                        })
                &&& (forall |i: int| 0 <= i < st.sent.len() && #[trigger] st.sent[i] is AppendResponse && st.sent[i]->AppendResponse_success ==>
                        (st.kind is FollowerHeartbeat || st.kind is FollowerAppend || st.kind is StaleAppend || st.kind is InstallSnapshot)
                        && st.sent[i]->AppendResponse_follower == st.server_id
                        && st.sent[i]->AppendResponse_term == s_.current_term)
                // [A10] a snapshot send is the leader's committed prefix; an install answers at its commit index
                &&& (forall |i: int| 0 <= i < st.sent.len() && #[trigger] st.sent[i] is Snapshot ==>
                        st.kind is SendSnapshot && s.role is Leader && s_ == s
                        && 0 < st.kind->SendSnapshot_snap_index <= s.commit_index
                        && st.kind->SendSnapshot_snap_index <= s.log.len()
                        && st.sent[i] == LRaftMessage::Snapshot {
                            term: s.current_term, index: st.kind->SendSnapshot_snap_index,
                            snap_term: s.log[st.kind->SendSnapshot_snap_index - 1].term,
                            prefix: s.log.take(st.kind->SendSnapshot_snap_index),
                        })
                &&& (st.kind is InstallSnapshot ==> {
                        &&& s_.current_term == s.current_term
                        &&& s_.commit_index >= s.commit_index
                        // [S5] the reply claims the commit index or the snapshot's position within it
                        &&& st.sent.len() == 1
                        &&& st.sent[0] is AppendResponse
                        &&& st.sent[0]->AppendResponse_term == s_.current_term
                        &&& st.sent[0]->AppendResponse_follower == st.server_id
                        &&& st.sent[0]->AppendResponse_read_ctx == 0
                        &&& st.sent[0]->AppendResponse_success == (st.sent[0]->AppendResponse_match_index > 0)
                        &&& st.sent[0]->AppendResponse_match_index <= s_.commit_index
                        &&& (st.sent[0]->AppendResponse_match_index == s_.commit_index
                             || (1 <= st.kind->InstallSnapshot_index && st.sent[0]->AppendResponse_match_index == st.kind->InstallSnapshot_index))
                        &&& st.sent == seq![LRaftMessage::AppendResponse { term: s_.current_term, success: st.sent[0]->AppendResponse_match_index > 0, match_index: st.sent[0]->AppendResponse_match_index, follower: st.server_id, read_ctx: 0int }]
                    })
                &&& (st.kind is StaleAppend ==> {
                        &&& s_.log == s.log
                        &&& s_.commit_index == s.commit_index
                        &&& s_.current_term == st.kind->StaleAppend_term
                        &&& s_.current_term >= s.current_term
                        &&& 0 <= st.kind->StaleAppend_prev < s.commit_index
                        &&& st.sent == seq![LRaftMessage::AppendResponse { term: s_.current_term, success: true, match_index: s.commit_index, follower: st.server_id, read_ctx: 0int }]
                    })
            }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        assert(c.my_id == st.server_id);
        match st.kind {
            StepKind::SendAppend { .. } => { assert(st.sent.len() == 1); },
            StepKind::FollowerHeartbeat { .. } => { assert(st.sent.len() == 1); },
            StepKind::FollowerAppend { .. } => { assert(st.sent.len() == 1); },
            StepKind::StaleAppend { pkt, term, prev } => {
                assert(st.sent.len() == 1);
                assert(LFollowerStaleAppend(s, s_, c, term, prev, st.sent));
            },
            StepKind::RejectAppend { .. } => { assert(st.sent.len() == 1); assert(!st.sent[0]->AppendResponse_success); },
            StepKind::Timeout => { assert(st.sent.len() == 1); assert(st.sent[0] is RequestVote); },
            StepKind::GrantVote { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is VoteResponse); },
            StepKind::RejectVote { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is VoteResponse); },
            StepKind::ShareCommit { .. } => { assert(st.sent.len() == 1); assert(st.sent[0] is CommitInfo); },
            // [A10] a snapshot send; an install's answer
            StepKind::SendSnapshot { follower, snap_index } => {
                assert(st.sent.len() == 1);
                assert(LSendSnapshot(s, s_, c, follower, snap_index, st.sent));
            },
            StepKind::InstallSnapshot { pkt, term, index, snap_term, prefix } => {
                assert(LInstallSnapshot(s, s_, c, term, index, snap_term, prefix, st.sent));
                assert(st.sent.len() == 1);
                // [S5] the reply's match is read off the packet; rebuild the literal shape
                let m = st.sent[0]->AppendResponse_match_index;
                assert(st.sent[0] == LRaftMessage::AppendResponse { term: s.current_term, success: m > 0, match_index: m, follower: c.my_id, read_ctx: 0int });
                assert(st.sent =~= seq![st.sent[0]]);
            },
            // [A8] the read kinds send read messages only
            StepKind::ReadRequest { ctx, has_origin, origin } => {
                assert forall |i: int| 0 <= i < st.sent.len() implies #[trigger] st.sent[i] is ReadIndexResp by {
                    lemma_read_request_sends(s, s_, c, ctx, has_origin, origin, st.sent, i);
                }
            },
            StepKind::ReadRecvAck { term, ctx, voter, .. } => {
                assert forall |i: int| 0 <= i < st.sent.len() implies #[trigger] st.sent[i] is ReadIndexResp by {
                    lemma_read_recv_ack_sends(s, s_, c, term, ctx, voter, st.sent, i);
                }
            },
            StepKind::ReadAnswer { ctx } => {
                assert forall |i: int| 0 <= i < st.sent.len() implies #[trigger] st.sent[i] is ReadIndexResp by {
                    lemma_read_answer_sends(s, s_, c, ctx, st.sent, i);
                }
            },
            _ => { assert(st.sent.len() == 0); },
        }
    }

    // =========================================================================
    // AppendEntriesFromTermLog
    // =========================================================================

    pub proof fn lemma_ae_from_term_log_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            AppendEntriesFromTermLog(ds),
            ServerCommitPrefix(ds),
            LeadersOwnTermLogs(ds),
            MatchIndexFromResponses(ds),
        ensures AppendEntriesFromTermLog(ds_)
    {
        lemma_append_sends(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) implies
            match p.msg {
                LRaftMessage::AppendEntries { term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit, .. } => {
                    let tl = ds_.term_log[term];
                    &&& ds_.term_log.dom().contains(term)
                    &&& ds_.term_leader[term] == leader
                    &&& prev_index >= 0
                    &&& tl.len() >= prev_index + ae_entry_count(has_entry)
                    &&& (prev_index > 0 ==> tl[prev_index - 1].term == prev_term)
                    &&& (has_entry ==> tl[prev_index] == LLogEntry { term: entry_term, value: value, change: entry_change })
                    &&& 0 <= leader_commit <= ds_.commit_log.len()
                    &&& prefix_eq(tl, ds_.commit_log, leader_commit)
                    &&& (leader_commit > 0 ==> exists |t2: int| #![trigger ds_.term_log.dom().contains(t2)]
                            ds_.term_log.dom().contains(t2) && t2 <= term && leader_commit <= ds_.term_commit[t2])
                    &&& (!has_entry && prev_index == 0 && leader_commit > 0 ==>
                            exists |m: int| #![trigger success_response(ds_, term, m, p.dst)]
                                m >= leader_commit && success_response(ds_, term, m, p.dst))
                }
                _ => true,
            } by {
            if p.msg is AppendEntries {
                let m = p.msg;
                let term = m->AppendEntries_term;
                let prev = m->AppendEntries_prev_index;
                let lc = m->AppendEntries_leader_commit;
                if ds.network.contains(p) {
                    lemma_ae_packet_facts(ds, p);
                    let old_tl = ds.term_log[term];
                    let tl = ds_.term_log[term];
                    assert(prefix_eq(tl, old_tl, old_tl.len() as int));
                    assert(tl.len() >= old_tl.len());
                    if prev > 0 { assert(tl[prev - 1] == old_tl[prev - 1]); }
                    if m->AppendEntries_has_entry { assert(tl[prev] == old_tl[prev]); }
                    lemma_prefix_eq_extend_both(old_tl, ds.commit_log, tl, ds_.commit_log, lc);
                    if lc > 0 {
                        let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                            ds.term_log.dom().contains(t2) && t2 <= term && lc <= ds.term_commit[t2];
                        assert(ds_.term_log.dom().contains(t2) && lc <= ds_.term_commit[t2]);
                    }
                    if !m->AppendEntries_has_entry && prev == 0 && lc > 0 {
                        let mm = choose |mm: int| #![trigger success_response(ds, term, mm, p.dst)]
                            mm >= lc && success_response(ds, term, mm, p.dst);
                        lemma_success_response_persists(ds, ds_, term, mm, p.dst);
                    }
                } else {
                    // A new AppendEntries: the leader's send.
                    let i = choose |i: int| 0 <= i < st.sent.len() && p.msg == st.sent[i];
                    assert(st.kind is SendAppend);
                    let follower = st.kind->SendAppend_follower;
                    assert(term == s.current_term && m->AppendEntries_leader == sid);
                    assert(s.role is Leader);
                    assert(s_.role is Leader);
                    assert(s_.log == s.log);
                    assert(ds.term_log.dom().contains(term) && ds.term_log[term] == s.log);
                    assert(ds_.term_log == ds.term_log.insert(term, s_.log));
                    assert(ds_.term_log[term] == s.log);
                    assert(ds_.term_leader[term] == sid);
                    assert(ae_payload_ok(s, m->AppendEntries_entry_term, m->AppendEntries_value, m->AppendEntries_entry_change, prev, m->AppendEntries_prev_term, m->AppendEntries_has_entry));
                    // commit bound
                    assert(lc <= s.commit_index);
                    assert(0 <= s.commit_index <= ds.commit_log.len());
                    assert(prefix_eq(s.log, ds.commit_log, s.commit_index));
                    assert(0 <= lc);
                    assert(ds_.commit_log == ds.commit_log);
                    lemma_prefix_eq_shrink(s.log, ds.commit_log, s.commit_index, lc);
                    if lc > 0 {
                        let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                            ds.term_log.dom().contains(t2) && t2 <= s.current_term && s.commit_index <= ds.term_commit[t2];
                        assert(ds_.term_log.dom().contains(t2) && lc <= ds_.term_commit[t2]);
                    }
                    if !m->AppendEntries_has_entry && prev == 0 && lc > 0 {
                        assert(heartbeat_commit_ok(s, follower, lc));
                        assert(routed(st.received_from, st.target, p.dst));
                        assert(st.target == Some(follower));
                        assert(p.dst == follower);
                        let f: u64 = follower as u64;
                        assert(s.match_index.contains_key(f));
                        assert(success_response(ds, term, s.match_index[f] as int, f as int));
                        assert(f as int == follower);
                        let mm = s.match_index[f] as int;
                        lemma_success_response_persists(ds, ds_, term, mm, follower);
                        assert(mm >= lc && success_response(ds_, term, mm, p.dst));
                    }
                }
            }
        }
    }

    // =========================================================================
    // CommitInfoOk
    // =========================================================================

    /// A CommitInfo the stepping server sends is a share of its own commit
    /// position (split out of `lemma_commit_info_inductive` for the rolling
    /// rlimit, 2026-09-22).
    pub proof fn lemma_commit_info_new_packet(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, p: LRaftPacket)
        requires
            step_facts(ds, ds_, st),
            ds_.network.contains(p),
            !ds.network.contains(p),
        ensures
            ({
                let s = st_s(ds, st);
                p.msg is CommitInfo ==> st.kind is ShareCommit
                    && p.msg->CommitInfo_term == s.current_term
                    && commit_info_of(s, p.msg->CommitInfo_commit, p.msg->CommitInfo_commit_term)
            }),
    {
        lemma_sent_shape(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let i = choose |i: int| 0 <= i < st.sent.len() && p.msg == st.sent[i];
        match st.kind {
            StepKind::ShareCommit { commit, commit_term } => {
                assert(p.msg == LRaftMessage::CommitInfo { term: s.current_term, commit, commit_term });
            },
            // [A8] the read kinds send read messages only
            StepKind::ReadRequest { ctx, has_origin, origin } => {
                lemma_read_request_sends(s, s_, c, ctx, has_origin, origin, st.sent, i);
                assert(p.msg is ReadIndexResp);
            },
            StepKind::ReadRecvAck { term, ctx, voter, .. } => {
                lemma_read_recv_ack_sends(s, s_, c, term, ctx, voter, st.sent, i);
                assert(p.msg is ReadIndexResp);
            },
            StepKind::ReadAnswer { ctx } => {
                lemma_read_answer_sends(s, s_, c, ctx, st.sent, i);
                assert(p.msg is ReadIndexResp);
            },
            _ => {
                assert(!(p.msg is CommitInfo));
            },
        }
    }

    pub proof fn lemma_commit_info_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            CommitInfoOk(ds),
            ServerCommitPrefix(ds),
            TermLogsWellFormed(ds),
            // [A8] a read answer's position comes from the answered read's record
            ReadRespsOk(ds_),
            ReadyReadsOk(ds_),
        ensures CommitInfoOk(ds_)
    {
        lemma_sent_shape(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        // Any position the stepping server vouches for is valid at its term.
        assert forall |cm: int, ct: int| #[trigger] commit_info_of(s, cm, ct) implies commit_info_ok(ds_, s.current_term, cm, ct) by {
            assert(0 <= s.commit_index <= ds.commit_log.len());
            assert(ds.commit_log.len() <= ds_.commit_log.len());
            if cm > 0 {
                assert(prefix_eq(s.log, ds.commit_log, s.commit_index));
                assert(ds.commit_log[cm - 1] == s.log[cm - 1]);
                assert(ds_.commit_log[cm - 1] == ds.commit_log[cm - 1]);
                let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                    ds.term_log.dom().contains(t2) && t2 <= s.current_term && s.commit_index <= ds.term_commit[t2];
                assert(ds_.term_log.dom().contains(t2) && cm <= ds_.term_commit[t2]);
            }
        }
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) implies
            match p.msg {
                LRaftMessage::CommitInfo { term, commit, commit_term } =>
                    commit_info_ok(ds_, term, commit, commit_term),
                LRaftMessage::ReadIndexResp { term, index, .. } =>
                    commit_info_ok(ds_, term, index, term),
                _ => true,
            } by {
            if p.msg is ReadIndexResp {
                // [A8] from the answered read's record, in the post-state
                let e = choose |e: LReadyRead| #![trigger ds_.ready_reads.contains(e)]
                    ds_.ready_reads.contains(e)
                    && e.term == p.msg->ReadIndexResp_term
                    && e.ctx == p.msg->ReadIndexResp_ctx
                    && e.index == p.msg->ReadIndexResp_index;
                assert(ds_.term_log.dom().contains(e.term) && e.index <= ds_.term_commit[e.term]);
            } else if ds.network.contains(p) {
                if p.msg is CommitInfo {
                    let term = msg_term_of(p.msg);
                    let commit = msg_commit_of(p.msg);
                    let ct = msg_commit_term_of(p.msg);
                    assert(commit_info_ok(ds, term, commit, ct));
                    if commit > 0 {
                        assert(ds_.commit_log[commit - 1] == ds.commit_log[commit - 1]);
                        let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                            ds.term_log.dom().contains(t2) && t2 <= term && commit <= ds.term_commit[t2];
                        assert(ds_.term_log.dom().contains(t2) && commit <= ds_.term_commit[t2]);
                    }
                }
            } else {
                lemma_commit_info_new_packet(ds, ds_, st, p);
                if p.msg is CommitInfo {
                    assert(commit_info_of(s, p.msg->CommitInfo_commit, p.msg->CommitInfo_commit_term));
                }
            }
        }
    }

    // =========================================================================
    // MatchIndexFromResponses
    // =========================================================================

    pub proof fn lemma_match_index_from_responses_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            others_unchanged(ds, ds_, st.server_id),
            MatchIndexFromResponses(ds),
        ensures MatchIndexFromResponses(ds_)
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        assert forall |i: int, f: u64| #![trigger ds_.server_states[i].match_index[f]]
            0 <= i < ds_.num_servers
            && ds_.server_states[i].role is Leader
            && ds_.server_states[i].match_index.dom().contains(f)
            implies success_response(ds_, ds_.server_states[i].current_term,
                                     ds_.server_states[i].match_index[f] as int, f as int) by {
            if i != sid {
                assert(ds_.server_states[i] == ds.server_states[i]);
                lemma_success_response_persists(ds, ds_, ds.server_states[i].current_term,
                    ds.server_states[i].match_index[f] as int, f as int);
            } else {
                lemma_leader_frame(ds, ds_, st);
                match st.kind {
                    StepKind::BecomeLeader => {
                        assert(s_.match_index == Map::<u64, u64>::empty());
                        assert(false);
                    },
                    StepKind::HandleAppendResponse { pkt, term, match_index, follower, read_ctx } => {
                        assert(s_.match_index =~= s.match_index.insert(follower as u64, match_index as u64));
                        assert(term == s.current_term && s_.current_term == s.current_term);
                        if f == follower as u64 {
                            assert(ds.network.contains(pkt));
                            assert(ds_.network.contains(pkt));
                            assert(pkt.msg == LRaftMessage::AppendResponse { term, success: true, match_index, follower, read_ctx });
                            assert((follower as u64) as int == follower);
                            assert((match_index as u64) as int == match_index);
                            assert(s_.match_index[f] as int == match_index);
                            assert(success_response(ds_, term, match_index, follower));
                        } else {
                            assert(s.match_index.dom().contains(f));
                            assert(s_.match_index[f] == s.match_index[f]);
                            lemma_success_response_persists(ds, ds_, s.current_term, s.match_index[f] as int, f as int);
                        }
                    },
                    _ => {
                        assert(s_.current_term == s.current_term);
                        assert(s.role is Leader);
                        // [A9] an apply may drop a node's entry; what it keeps is the old entry
                        assert(s.match_index.dom().contains(f) && s_.match_index[f] == s.match_index[f]) by {
                            if st.kind is ApplyConfChange {
                                assert(kind_holds(st.kind, ds, sid, s, s_, c, st.sent));
                                assert(match_shrunk(s_.match_index, s.match_index));   // [A9-2] the table only shrinks
                            } else {
                                assert(s_.match_index == s.match_index);
                            }
                        }
                        lemma_success_response_persists(ds, ds_, s.current_term, s.match_index[f] as int, f as int);
                    },
                }
            }
        }
    }

    // =========================================================================
    // CommitQuorumsOk
    // =========================================================================

    pub proof fn lemma_commit_quorums_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            CommitQuorumsOk(ds),
            LeadersOwnTermLogs(ds),
            ConfigsInUniverse(ds), // [A9]
        ensures CommitQuorumsOk(ds_)
    {
        let s = st_s(ds, st);
        let c = st_c(ds, st);
        let sid = st.server_id;
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)] ds_.term_log.dom().contains(t) implies {
            let q = ds_.term_commit_quorum[t];
            &&& (forall |w: int| #![trigger q.contains(w)] q.contains(w) ==>
                    0 <= w < ds_.num_servers && replicated(ds_, t, ds_.term_commit[t], w))
        } by {
            let q = ds_.term_commit_quorum[t];
            if ds.term_log.dom().contains(t) {
                if ds_.term_commit[t] == ds.term_commit[t] {
                    assert(q == ds.term_commit_quorum[t]);
                    assert forall |w: int| #![trigger q.contains(w)] q.contains(w) implies
                        0 <= w < ds_.num_servers && replicated(ds_, t, ds_.term_commit[t], w) by {
                        assert(replicated(ds, t, ds.term_commit[t], w));
                        if w == ds.term_leader[t] || ds.term_commit[t] == 0 {
                        } else {
                            let m = choose |m: int| #![trigger success_response(ds, t, m, w)] m >= ds.term_commit[t] && success_response(ds, t, m, w);
                            lemma_success_response_persists(ds, ds_, t, m, w);
                        }
                    }
                } else {
                    let nci = st.kind->AdvanceCommit_nci;
                    assert(t == s.current_term);
                    assert(q == replicators(s, c, nci));
                    assert forall |w: int| #![trigger q.contains(w)] q.contains(w) implies
                        0 <= w < ds_.num_servers && replicated(ds_, t, nci, w) by {
                        assert(replicated(ds, t, nci, w));
                        if w == ds.term_leader[t] || nci == 0 {
                        } else {
                            let m = choose |m: int| #![trigger success_response(ds, t, m, w)] m >= nci && success_response(ds, t, m, w);
                            lemma_success_response_persists(ds, ds_, t, m, w);
                        }
                    }
                }
            } else {
                // [A9] an election records the new leader's applied configuration
                let s_ = ds_.server_states[sid];
                assert(q == voters_of(s_));   // [A9-2] both halves of the applied configuration
                assert(ds_.term_commit[t] == 0);
                assert(s_.config.subset_of(Set::<int>::range(0, ds.num_servers)) && s_.outgoing.subset_of(Set::<int>::range(0, ds.num_servers))) by {
                    lemma_leader_frame(ds, ds_, st);
                    assert(s_.config == s.config && s_.outgoing == s.outgoing) by { lemma_conf_change_facts(ds, ds_, st); }
                }
                assert forall |w: int| #![trigger q.contains(w)] q.contains(w) implies
                    0 <= w < ds_.num_servers && replicated(ds_, t, 0, w) by {
                    assert(Set::<int>::range(0, ds.num_servers).contains(w));
                }
            }
        }
    }

    // =========================================================================
    // LeaderCompletenessGhost
    // =========================================================================

    pub proof fn lemma_leader_completeness_ghost_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            LeaderCompletenessGhost(ds),
            TermLogsWellFormed(ds),
            WellFormedRaftDistributed(ds_),
            TermLogsWellFormed(ds_),
            TermVotersOk(ds_),
            VoteLogsOk(ds_),
            VotesAgree(ds_),
            CommitQuorumsOk(ds_),
            MembershipInvariants(ds_), // [A9]
            CommitLogOk(ds_),
        ensures LeaderCompletenessGhost(ds_)
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        assert forall |t: int, u: int| #![trigger ds_.term_log.dom().contains(t), ds_.term_log.dom().contains(u)]
            ds_.term_log.dom().contains(t) && ds_.term_log.dom().contains(u) && t < u
            implies prefix_eq(ds_.term_log[u], ds_.term_log[t], ds_.term_commit[t]) by {
            if !ds.term_log.dom().contains(t) {
                assert(ds_.term_commit[t] == 0);
            } else if !ds.term_log.dom().contains(u) {
                // A new election at u: the term induction in the post state.
                assert(TermCommitConfigOk(ds_) && TermConfigOk(ds_) && TermConfCertsOk(ds_));
                lemma_transfer_inv_of(ds_);
                lemma_leader_completeness_new_term(ds_, t, u);
            } else {
                let tc = ds.term_commit[t];
                if ds_.term_commit[t] == tc {
                    assert(prefix_eq(ds.term_log[u], ds.term_log[t], tc));
                    lemma_prefix_eq_extend_both(ds.term_log[u], ds.term_log[t], ds_.term_log[u], ds_.term_log[t], tc);
                } else {
                    let nci = st.kind->AdvanceCommit_nci;
                    assert(t == s.current_term);
                    assert(ds_.term_commit[t] == nci);
                    assert(prefix_eq(ds.term_log[u], s.log, nci));
                    assert(ds_.term_log[t] == s_.log);
                    assert(s_.log == s.log);
                    assert(prefix_eq(ds_.term_log[u], ds.term_log[u], ds.term_log[u].len() as int));
                    lemma_prefix_eq_extend_both(ds.term_log[u], s.log, ds_.term_log[u], s.log, nci);
                }
            }
        }
    }

    /// [A9] The commit record of `t` transfers to a later recorded term `u`
    /// (the term induction over the post state, with the record's
    /// configuration).
    proof fn lemma_leader_completeness_new_term(ds: RaftDistributedState, t: int, u: int)
        requires
            transfer_inv(ds),
            CommitQuorumsOk(ds), TermCommitConfigOk(ds), CommitLogOk(ds),
            ds.term_log.dom().contains(t), ds.term_log.dom().contains(u), t < u,
        ensures prefix_eq(ds.term_log[u], ds.term_log[t], ds.term_commit[t]),
    {
        let n_ = ds.term_commit[t];
        let q = ds.term_commit_quorum[t];
        let kq = ds.term_commit_conf_index[t];
        lemma_term_commit_entry(ds, t);
        if n_ == 0 {
            return;
        }
        assert(forall |w: int| #[trigger] q.contains(w) ==> 0 <= w < ds.num_servers && replicated(ds, t, n_, w));
        assert(term_commit_config_rec(ds, t));
        assert(is_quorum_of(q, chain(ds, kq), chain_out(ds, kq)));
        assert(commit_point_recorded(ds, t, kq)) by {
            assert(ds.term_log.dom().contains(t) && t <= t && kq <= ds.term_commit[t]);
        }
        assert(transfer_pre(ds, t, n_, q, kq, u));
        lemma_term_nonneg(ds, u);
        lemma_commit_transfer(ds, t, n_, q, kq, u);
    }

    // =========================================================================
    // CommitLogOk
    // =========================================================================

    pub proof fn lemma_commit_log_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerLogsFromLeaders(ds),
            CommitLogOk(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
        ensures CommitLogOk(ds_)
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let cl = ds.commit_log;
        let cl_ = ds_.commit_log;
        // (1) log from leaders
        if cl_ == cl {
            lemma_lfl_transfer(ds, ds_, cl);
        } else {
            let nci = st.kind->AdvanceCommit_nci;
            assert(cl_ == s.log.take(nci));
            assert(log_from_leaders(ds, s.log));
            lemma_lfl_take(ds, s.log, nci);
            lemma_lfl_transfer(ds, ds_, cl_);
        }
        // (2) source
        assert(cl_.len() > 0 ==> exists |t: int| #![trigger ds_.term_log.dom().contains(t)]
                ds_.term_log.dom().contains(t)
                && ds_.term_commit[t] == cl_.len()
                && prefix_eq(cl_, ds_.term_log[t], cl_.len() as int)) by {
            if cl_.len() > 0 {
                if cl_ == cl {
                    let ts = choose |ts: int| #![trigger ds.term_log.dom().contains(ts)]
                        ds.term_log.dom().contains(ts)
                        && ds.term_commit[ts] == cl.len()
                        && prefix_eq(cl, ds.term_log[ts], cl.len() as int);
                    assert(ds_.term_commit[ts] == cl.len()) by {
                        if ds_.term_commit[ts] != ds.term_commit[ts] {
                                    // ts is the advancing leader's term: its record was below its
                            // commit index, so commit_log would have grown.
                            assert(ts == s.current_term);
                            assert(ds.term_commit[ts] <= s.commit_index);
                            assert(s.commit_index < st.kind->AdvanceCommit_nci);
                            assert(st.kind->AdvanceCommit_nci <= cl.len());
                            assert(false);
                        }
                    }
                    lemma_prefix_eq_extend_both(cl, ds.term_log[ts], cl_, ds_.term_log[ts], cl.len() as int);
                } else {
                    let nci = st.kind->AdvanceCommit_nci;
                    let ts = s.current_term;
                    assert(ds_.term_commit[ts] == nci);
                    assert(ds_.term_log[ts] == s_.log && s_.log == s.log);
                    assert(cl_ == s.log.take(nci));
                    assert(prefix_eq(cl_, s.log, nci)) by {
                        assert forall |k: int| #![trigger cl_[k]] #![trigger s.log[k]] 0 <= k < nci implies cl_[k] == s.log[k] by {}
                    }
                }
            }
        }
        // (3) every term's record lies within commit_log and agrees with it
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)] ds_.term_log.dom().contains(t) implies
            ds_.term_commit[t] <= cl_.len()
            && prefix_eq(cl_, ds_.term_log[t], ds_.term_commit[t]) by {
            if !ds.term_log.dom().contains(t) {
                assert(ds_.term_commit[t] == 0);
            } else if ds_.term_commit[t] == ds.term_commit[t] {
                assert(prefix_eq(cl, ds.term_log[t], ds.term_commit[t]));
                lemma_prefix_eq_extend_both(cl, ds.term_log[t], cl_, ds_.term_log[t], ds.term_commit[t]);
            } else {
                let nci = st.kind->AdvanceCommit_nci;
                assert(t == s.current_term);
                assert(ds_.term_log[t] == s.log);
                if nci <= cl.len() {
                    assert(cl_ == cl);
                    assert(prefix_eq(s.log, cl, nci));
                    lemma_prefix_eq_sym(s.log, cl, nci);
                } else {
                    assert(cl_ == s.log.take(nci));
                    assert forall |k: int| #![trigger cl_[k]] #![trigger s.log[k]] 0 <= k < nci implies cl_[k] == s.log[k] by {}
                }
            }
        }
    }

    // =========================================================================
    // ServerCommitPrefix
    // =========================================================================

    pub proof fn lemma_server_commit_prefix_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerCommitPrefix(ds),
            ServerLogsFromLeaders(ds),
            AppendEntriesFromTermLog(ds),
            ResponsesAgree(ds),
            CommitInfoOk(ds),
            CommitIndexBounded(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            SnapshotPrefixOk(ds), // [A10]
        ensures ServerCommitPrefix(ds_)
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let cl = ds.commit_log;
        let cl_ = ds_.commit_log;
        assert(cl.len() <= cl_.len());
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies {
            let x = ds_.server_states[i];
            &&& 0 <= x.commit_index <= cl_.len()
            &&& prefix_eq(x.log, cl_, x.commit_index)
            &&& (x.commit_index > 0 ==> exists |t: int| #![trigger ds_.term_log.dom().contains(t)]
                    ds_.term_log.dom().contains(t)
                    && t <= x.current_term
                    && x.commit_index <= ds_.term_commit[t])
        } by {
            if i != sid {
                let x = ds.server_states[i];
                assert(ds_.server_states[i] == x);
                assert(prefix_eq(x.log, cl, x.commit_index));
                lemma_prefix_eq_extend_both(x.log, cl, x.log, cl_, x.commit_index);
                if x.commit_index > 0 {
                    let t = choose |t: int| #![trigger ds.term_log.dom().contains(t)]
                        ds.term_log.dom().contains(t) && t <= x.current_term && x.commit_index <= ds.term_commit[t];
                    assert(ds_.term_log.dom().contains(t) && x.commit_index <= ds_.term_commit[t]);
                }
            } else {
                lemma_server_commit_prefix_stepping(ds, ds_, st);
            }
        }
    }

    /// The committed-prefix goal for the stepping server.
    pub open spec fn scp_goal(ds_: RaftDistributedState, sid: int) -> bool {
        let x = ds_.server_states[sid];
        &&& 0 <= x.commit_index <= ds_.commit_log.len()
        &&& prefix_eq(x.log, ds_.commit_log, x.commit_index)
        &&& (x.commit_index > 0 ==> exists |t: int| #![trigger ds_.term_log.dom().contains(t)]
                ds_.term_log.dom().contains(t)
                && t <= x.current_term
                && x.commit_index <= ds_.term_commit[t])
    }

    /// The stepping server's committed prefix.
    proof fn lemma_server_commit_prefix_stepping(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerCommitPrefix(ds),
            ServerLogsFromLeaders(ds),
            AppendEntriesFromTermLog(ds),
            ResponsesAgree(ds),
            CommitInfoOk(ds),
            CommitIndexBounded(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            SnapshotPrefixOk(ds), // [A10]
        ensures scp_goal(ds_, st.server_id),
    {
        match st.kind {
            StepKind::AdvanceCommit { .. } => { lemma_scp_advance(ds, ds_, st); },
            StepKind::FollowerHeartbeat { .. } => { lemma_follower_commit_prefix(ds, ds_, st); },
            StepKind::FollowerAppend { .. } => { lemma_follower_commit_prefix(ds, ds_, st); },
            StepKind::LearnCommit { .. } => { lemma_scp_commit_by_vote(ds, ds_, st); },
            StepKind::InstallSnapshot { .. } => { lemma_scp_install(ds, ds_, st); }, // [A10]
            _ => { lemma_scp_other(ds, ds_, st); },
        }
    }

    /// [A10] An install: below the commit index nothing moves; a matching snapshot
    /// moves the commit index to a position the log agrees with the committed log on
    /// (the LearnCommit argument); otherwise the log becomes the committed prefix,
    /// committed whole. The commit witness is the snapshot's (SnapshotPrefixOk).
    proof fn lemma_scp_install(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerCommitPrefix(ds),
            ServerLogsFromLeaders(ds),
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            SnapshotPrefixOk(ds),
            st.kind is InstallSnapshot,
        ensures scp_goal(ds_, st.server_id),
    {
        lemma_scp_old_witness(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let cl = ds.commit_log;
        let cl_ = ds_.commit_log;
        assert(cl_ == cl);
        let pkt = kind_pkt(st.kind).unwrap();
        assert(ds.network.contains(pkt));
        let term = st.kind->InstallSnapshot_term;
        let index = st.kind->InstallSnapshot_index;
        let snap_term = st.kind->InstallSnapshot_snap_term;
        assert(pkt.msg == LRaftMessage::Snapshot { term, index, snap_term, prefix: st.kind->InstallSnapshot_prefix });
        assert(term == s.current_term && s_.current_term == s.current_term);
        assert(1 <= index <= cl.len());
        assert(cl[index - 1].term == snap_term);
        let ti = choose |ti: int| #![trigger ds.term_log.dom().contains(ti)]
            ds.term_log.dom().contains(ti) && ti <= term && index <= ds.term_commit[ti];
        assert(ds_.term_log.dom().contains(ti) && index <= ds_.term_commit[ti]);
        if s_ == s {
        } else if index <= s.log.len() && s.log[index - 1].term == snap_term {
            assert(s_.log == s.log && s_.commit_index == index);
            assert(log_from_leaders(ds, s.log));
            assert(log_from_leaders(ds, cl));
            lemma_lfl_pair_agree(ds, s.log, cl, index - 1);
            assert(prefix_eq(s_.log, cl_, index));
        } else {
            assert(s_.log == cl.take(index) && s_.commit_index == index);
            assert(prefix_eq(s_.log, cl_, index));
        }
    }

    /// [A10] SnapshotPrefixOk is inductive: an old snapshot's prefix stays a prefix
    /// of the (only growing) committed log and its commit witness stays; a new one
    /// is a leader's committed prefix (ServerCommitPrefix at the sender).
    pub proof fn lemma_snapshot_prefix_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            SnapshotPrefixOk(ds),
            ServerCommitPrefix(ds),
            LeadersOwnTermLogs(ds),
            TermLogsWellFormed(ds),
        ensures SnapshotPrefixOk(ds_),
    {
        lemma_append_sends(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let cl = ds.commit_log;
        let cl_ = ds_.commit_log;
        assert(prefix_eq(cl_, cl, cl.len() as int));
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) implies match p.msg {
            LRaftMessage::Snapshot { term, index, snap_term, prefix } => {
                &&& 1 <= index <= cl_.len()
                &&& prefix == cl_.take(index)
                &&& snap_term == cl_[index - 1].term
                &&& ds_.term_log.dom().contains(term)
                &&& exists |t: int| #![trigger ds_.term_log.dom().contains(t)]
                        ds_.term_log.dom().contains(t) && t <= term && index <= ds_.term_commit[t]
            },
            _ => true,
        } by {
            if p.msg is Snapshot {
                let term = p.msg->Snapshot_term;
                let index = p.msg->Snapshot_index;
                let snap_term = p.msg->Snapshot_snap_term;
                let prefix = p.msg->Snapshot_prefix;
                if ds.network.contains(p) {
                    assert(1 <= index <= cl.len());
                    assert(prefix == cl.take(index));
                    assert(cl_.take(index) =~= cl.take(index));
                    assert(cl_[index - 1] == cl[index - 1]);
                    let t = choose |t: int| #![trigger ds.term_log.dom().contains(t)]
                        ds.term_log.dom().contains(t) && t <= term && index <= ds.term_commit[t];
                    assert(ds_.term_log.dom().contains(t) && index <= ds_.term_commit[t]);
                    assert(ds_.term_log.dom().contains(term));
                } else {
                    let i = choose |i: int| 0 <= i < st.sent.len() && p.msg == st.sent[i];
                    assert(st.kind is SendSnapshot);
                    let si = st.kind->SendSnapshot_snap_index;
                    assert(index == si && prefix == s.log.take(si) && term == s.current_term && snap_term == s.log[si - 1].term);
                    assert(s.role is Leader);
                    assert(cl_ == cl);
                    // the leader's log up to its commit index is the committed log
                    assert(prefix_eq(s.log, cl, s.commit_index));
                    assert(s.commit_index <= cl.len());
                    assert(prefix =~= cl.take(si));
                    assert(cl[si - 1] == s.log[si - 1]);
                    let t = choose |t: int| #![trigger ds.term_log.dom().contains(t)]
                        ds.term_log.dom().contains(t) && t <= s.current_term && s.commit_index <= ds.term_commit[t];
                    assert(ds_.term_log.dom().contains(t) && index <= ds_.term_commit[t]);
                    assert(ds.term_log.dom().contains(s.current_term));
                    assert(ds_.term_log.dom().contains(term));
                }
            }
        }
    }

    /// The old commit witness carries over.
    proof fn lemma_scp_old_witness(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerCommitPrefix(ds),
        ensures
            ({
                let s = st_s(ds, st);
                let s_ = ds_.server_states[st.server_id];
                &&& 0 <= s.commit_index <= ds.commit_log.len()
                &&& prefix_eq(s.log, ds.commit_log, s.commit_index)
                &&& ds.commit_log.len() <= ds_.commit_log.len()
                &&& s_.current_term >= s.current_term
                &&& (s.commit_index > 0 ==> exists |t: int| #![trigger ds_.term_log.dom().contains(t)]
                        ds_.term_log.dom().contains(t) && t <= s_.current_term && s.commit_index <= ds_.term_commit[t])
            }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        if s.commit_index > 0 {
            let t = choose |t: int| #![trigger ds.term_log.dom().contains(t)]
                ds.term_log.dom().contains(t) && t <= s.current_term && s.commit_index <= ds.term_commit[t];
            assert(ds_.term_log.dom().contains(t) && s.commit_index <= ds_.term_commit[t]);
        }
    }

    proof fn lemma_scp_advance(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerCommitPrefix(ds),
            st.kind is AdvanceCommit,
        ensures scp_goal(ds_, st.server_id),
    {
        lemma_scp_old_witness(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let cl = ds.commit_log;
        let cl_ = ds_.commit_log;
        let nci = st.kind->AdvanceCommit_nci;
        assert(s_.commit_index == nci);
        assert(s_.log == s.log);
        if nci > cl.len() {
            assert(cl_ == s.log.take(nci));
            assert forall |k: int| #![trigger s.log[k]] #![trigger cl_[k]] 0 <= k < nci implies s.log[k] == cl_[k] by {}
        } else {
            assert(cl_ == cl);
            assert(prefix_eq(s.log, cl, nci));
        }
        assert(ds_.term_commit[s.current_term] == nci);
        assert(s_.current_term == s.current_term);
    }

    /// The facts a commit-by-vote step rests on (split out of
    /// `lemma_scp_commit_by_vote` for the rlimit, 2026-09-22: LStepAside's
    /// branch widened the kind analysis).
    proof fn lemma_commit_by_vote_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerCommitPrefix(ds),
            CommitInfoOk(ds),
            CommitLogOk(ds),
            st.kind is LearnCommit,
        ensures
            ({
                let s = st_s(ds, st);
                let s_ = ds_.server_states[st.server_id];
                let term = st.kind->LearnCommit_term;
                let commit = st.kind->LearnCommit_commit;
                let commit_term = st.kind->LearnCommit_commit_term;
                &&& s_.log == s.log && s_.commit_index == commit && s_.current_term == s.current_term
                &&& commit_info_ok(ds, term, commit, commit_term)
                &&& term <= s.current_term
                &&& commit > 0
                &&& ds.commit_log[commit - 1].term == commit_term
                &&& s.log[commit - 1].term == commit_term
                &&& ds_.commit_log == ds.commit_log
            }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let pkt = kind_pkt(st.kind).unwrap();
        let term = st.kind->LearnCommit_term;
        let commit = st.kind->LearnCommit_commit;
        let commit_term = st.kind->LearnCommit_commit_term;
        assert(ds.network.contains(pkt));
        assert(s_.log == s.log && s_.commit_index == commit && s_.current_term == s.current_term);
        assert(commit_info_ok(ds, term, commit, commit_term));
        assert(term <= s.current_term);
        assert(commit > 0);
        assert(ds.commit_log[commit - 1].term == commit_term);
        assert(s.log[commit - 1].term == commit_term);
        assert(ds_.commit_log == ds.commit_log);
    }

    proof fn lemma_scp_commit_by_vote(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerCommitPrefix(ds),
            ServerLogsFromLeaders(ds),
            CommitInfoOk(ds),
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            st.kind is LearnCommit,
        ensures scp_goal(ds_, st.server_id),
    {
        lemma_commit_by_vote_facts(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let cl = ds.commit_log;
        let term = st.kind->LearnCommit_term;
        let commit = st.kind->LearnCommit_commit;
        let commit_term = st.kind->LearnCommit_commit_term;
        assert(log_from_leaders(ds, s.log));
        assert(log_from_leaders(ds, cl));
        lemma_lfl_pair_agree(ds, s.log, cl, commit - 1);
        assert(prefix_eq(s.log, cl, commit));
        let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && t2 <= term && commit <= ds.term_commit[t2];
        assert(ds_.term_log.dom().contains(t2) && commit <= ds_.term_commit[t2]);
    }

    proof fn lemma_scp_other(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerCommitPrefix(ds),
            !(st.kind is AdvanceCommit),
            !(st.kind is FollowerHeartbeat),
            !(st.kind is FollowerAppend),
            !(st.kind is LearnCommit),
            !(st.kind is InstallSnapshot),
        ensures scp_goal(ds_, st.server_id),
    {
        lemma_scp_old_witness(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let cl = ds.commit_log;
        let cl_ = ds_.commit_log;
        assert(cl_ == cl);
        assert(s_.commit_index == s.commit_index) by {
            match st.kind {
                StepKind::ClientRequest { .. } => {},
                StepKind::ProposeConfChange { .. } => {},
                StepKind::LoadConfig => {},
                StepKind::ApplyConfChange { .. } => {},
                StepKind::Timeout => {},
                StepKind::SendAppend { .. } => {},
                StepKind::BecomeLeader => {},
                StepKind::StepAside => {},
                StepKind::StepDown { .. } => {},
                StepKind::GrantVote { .. } => {},
                StepKind::RejectVote { .. } => {},
                StepKind::ReceiveVoteGranted { .. } => {},
                StepKind::RejectAppend { .. } => {},
                StepKind::StaleAppend { .. } => {},
                StepKind::HandleAppendResponse { .. } => {},
                StepKind::HandleAppendReject { .. } => {},
                StepKind::ShareCommit { .. } => {},
                StepKind::ReadRequest { .. } => {},
                StepKind::ReadRecvAck { .. } => {},
                StepKind::ReadAnswer { .. } => {},
                StepKind::TakeReadAnswer { .. } => {}, // [A13] no change
                StepKind::SendSnapshot { .. } => {},
                _ => { assert(false); },
            }
        }
        if st.kind is ClientRequest || st.kind is ProposeConfChange {
            assert forall |k: int| #![trigger s_.log[k]] #![trigger cl_[k]] 0 <= k < s.commit_index implies s_.log[k] == cl_[k] by {
                assert(s_.log[k] == s.log[k]);
            }
        } else if st.kind is RejectAppend && s_.log != s.log {
            // [S3] the cut is at or above the commit index: the committed prefix is kept
            lemma_reject_truncation_facts(ds, ds_, st);
            assert forall |k: int| #![trigger s_.log[k]] #![trigger cl_[k]] 0 <= k < s.commit_index implies s_.log[k] == cl_[k] by {
                assert(s_.log[k] == s.log[k]);
            }
        } else {
            assert(s_.log == s.log);
        }
    }

    /// The follower accept keeps its committed prefix and commits only within
    /// the leader's committed, verified prefix.
    proof fn lemma_follower_commit_prefix(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            TermLogsWellFormed(ds),
            ServerCommitPrefix(ds),
            AppendEntriesFromTermLog(ds),
            ResponsesAgree(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            st.kind is FollowerHeartbeat || st.kind is FollowerAppend,
        ensures
            ({
                let x = ds_.server_states[st.server_id];
                &&& 0 <= x.commit_index <= ds_.commit_log.len()
                &&& prefix_eq(x.log, ds_.commit_log, x.commit_index)
                &&& (x.commit_index > 0 ==> exists |t: int| #![trigger ds_.term_log.dom().contains(t)]
                        ds_.term_log.dom().contains(t)
                        && t <= x.current_term
                        && x.commit_index <= ds_.term_commit[t])
            }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        if s_.commit_index == s.commit_index {
            lemma_follower_commit_prefix_kept(ds, ds_, st);
        } else {
            lemma_follower_commit_prefix_advanced(ds, ds_, st);
        }
    }

    /// Commit index unchanged: the committed prefix of the old log is kept.
    proof fn lemma_follower_commit_prefix_kept(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerCommitPrefix(ds),
            st.kind is FollowerHeartbeat || st.kind is FollowerAppend,
            ds_.server_states[st.server_id].commit_index == st_s(ds, st).commit_index,
        ensures
            ({
                let x = ds_.server_states[st.server_id];
                &&& 0 <= x.commit_index <= ds_.commit_log.len()
                &&& prefix_eq(x.log, ds_.commit_log, x.commit_index)
                &&& (x.commit_index > 0 ==> exists |t: int| #![trigger ds_.term_log.dom().contains(t)]
                        ds_.term_log.dom().contains(t)
                        && t <= x.current_term
                        && x.commit_index <= ds_.term_commit[t])
            }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let cl = ds.commit_log;
        let pkt = kind_pkt(st.kind).unwrap();
        let m = pkt.msg;
        let heartbeat = st.kind is FollowerHeartbeat;
        assert(accept_post(ds, s, s_, c, m, st.sent, heartbeat));
        let prev = m->AppendEntries_prev_index;
        let et = m->AppendEntries_entry_term;
        assert(ds_.commit_log == cl);
        assert(0 <= s.commit_index <= cl.len());
        assert(prefix_eq(s.log, cl, s.commit_index));
        assert forall |k: int| #![trigger s_.log[k]] #![trigger cl[k]] 0 <= k < s.commit_index implies s_.log[k] == cl[k] by {
            assert(s.log[k] == cl[k]);
            if !m->AppendEntries_has_entry {
                assert(s_.log == s.log);
            } else if prev == s.log.len() {
                assert(s_.log.len() == s.log.len() + 1);
                assert(k != prev);
                assert(s_.log[k] == s.log[k]);
            } else if s.log[prev].term == et {
                assert(s_.log == s.log);
            } else {
                assert(s_.log == s.log.take(prev).push(LLogEntry { term: et, value: m->AppendEntries_value, change: m->AppendEntries_entry_change }));
                assert(s_.log.len() == prev + 1);
                assert(s_.log.len() < s.log.len() || s_.log.len() == s.log.len());
                assert(prev >= s.commit_index);
                assert(k < prev);
                assert(s_.log[k] == s.log.take(prev)[k]);
                assert(s.log.take(prev)[k] == s.log[k]);
            }
        }
        if s.commit_index > 0 {
            let t0 = choose |t0: int| #![trigger ds.term_log.dom().contains(t0)]
                ds.term_log.dom().contains(t0) && t0 <= s.current_term && s.commit_index <= ds.term_commit[t0];
            assert(ds_.term_log.dom().contains(t0) && s.commit_index <= ds_.term_commit[t0]);
            assert(t0 <= s_.current_term);
        }
    }

    /// The facts the two "commit advanced" halves share: the carried commit
    /// is a committed, verified position of the sending term.
    // [A8] the kind analysis behind `step_facts` grew by the four read kinds;
    // [A9] and by the three membership kinds; the CommitInfo kinds (2026-09-24)
    // moved it past 60 on the pinned release
    #[verifier::rlimit(150)]
    proof fn lemma_follower_commit_prefix_advanced_common(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            TermLogsWellFormed(ds),
            ServerCommitPrefix(ds),
            AppendEntriesFromTermLog(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            st.kind is FollowerHeartbeat || st.kind is FollowerAppend,
            ds_.server_states[st.server_id].commit_index != st_s(ds, st).commit_index,
        ensures
            ({
                let s = st_s(ds, st);
                let s_ = ds_.server_states[st.server_id];
                let m = kind_pkt(st.kind).unwrap().msg;
                let t = m->AppendEntries_term;
                let lc = m->AppendEntries_leader_commit;
                &&& ds.network.contains(kind_pkt(st.kind).unwrap())
                &&& m is AppendEntries
                &&& ds.term_log.dom().contains(t)
                &&& ds_.commit_log == ds.commit_log
                &&& 0 <= s.commit_index <= ds.commit_log.len()
                &&& s_.commit_index <= lc
                &&& s_.commit_index > s.commit_index >= 0
                &&& 0 < lc <= ds.commit_log.len()
                &&& prefix_eq(ds.term_log[t], ds.commit_log, lc)
                &&& exists |t2: int| #![trigger ds_.term_log.dom().contains(t2)]
                        ds_.term_log.dom().contains(t2) && t2 <= s_.current_term && s_.commit_index <= ds_.term_commit[t2]
                // the heartbeat facts the prefix half needs (split 2026-09-22)
                &&& (st.kind is FollowerHeartbeat ==> {
                    &&& !m->AppendEntries_has_entry
                    &&& m->AppendEntries_prev_index == 0
                    &&& s_.log == s.log
                    &&& s.current_term <= t
                    &&& s_.commit_index == (if lc <= s.log.len() { lc } else { s.log.len() as int })
                })
            }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let cl = ds.commit_log;
        let pkt = kind_pkt(st.kind).unwrap();
        let m = pkt.msg;
        let heartbeat = st.kind is FollowerHeartbeat;
        assert(accept_post(ds, s, s_, c, m, st.sent, heartbeat));
        lemma_ae_packet_facts(ds, pkt);
        let t = m->AppendEntries_term;
        let tl = ds.term_log[t];
        let lc = m->AppendEntries_leader_commit;
        assert(ds_.commit_log == cl);
        assert(0 <= s.commit_index <= cl.len());
        let ci_ = s_.commit_index;
        assert(ci_ <= lc);
        assert(ci_ > s.commit_index >= 0);
        assert(lc > 0);
        assert(lc <= cl.len());
        assert(prefix_eq(tl, cl, lc));
        let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && t2 <= t && lc <= ds.term_commit[t2];
        assert(ds_.term_log.dom().contains(t2) && ci_ <= ds_.term_commit[t2] && t2 <= s_.current_term);
    }

    /// Heartbeat half: the carried commit is one this follower acknowledged at t,
    /// so its own log already agrees with the leader's up to it.
    proof fn lemma_follower_commit_prefix_advanced_heartbeat(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            TermLogsWellFormed(ds),
            ServerCommitPrefix(ds),
            AppendEntriesFromTermLog(ds),
            ResponsesAgree(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            st.kind is FollowerHeartbeat,
            ds_.server_states[st.server_id].commit_index != st_s(ds, st).commit_index,
        ensures
            ({
                let x = ds_.server_states[st.server_id];
                &&& 0 <= x.commit_index <= ds_.commit_log.len()
                &&& prefix_eq(x.log, ds_.commit_log, x.commit_index)
                &&& (x.commit_index > 0 ==> exists |t: int| #![trigger ds_.term_log.dom().contains(t)]
                        ds_.term_log.dom().contains(t)
                        && t <= x.current_term
                        && x.commit_index <= ds_.term_commit[t])
            }),
    {
        lemma_follower_commit_prefix_advanced_common(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let pkt = kind_pkt(st.kind).unwrap();
        let m = pkt.msg;
        lemma_heartbeat_commit_prefix(ds, st.server_id, s, s_, pkt, m->AppendEntries_term, m->AppendEntries_leader_commit);
    }

    /// The prefix half of the heartbeat case, from explicit facts only (split
    /// out 2026-09-22: with the pre-vote message variants the one-piece lemma
    /// exceeds the rolling rlimit): the carried commit was acknowledged by
    /// this follower at t, so its log agrees with term_log[t], hence with the
    /// commit log, up to it.
    proof fn lemma_heartbeat_commit_prefix(
        ds: RaftDistributedState, sid: int, s: LState, s_: LState, pkt: LRaftPacket, t: int, lc: int,
    )
        requires
            ResponsesAgree(ds),
            AppendEntriesFromTermLog(ds),
            ds.network.contains(pkt),
            pkt.dst == sid,
            ds.server_states[sid] == s,
            pkt.msg is AppendEntries,
            !pkt.msg->AppendEntries_has_entry,
            pkt.msg->AppendEntries_prev_index == 0,
            pkt.msg->AppendEntries_term == t,
            pkt.msg->AppendEntries_leader_commit == lc,
            s.current_term <= t,
            s_.log == s.log,
            s_.commit_index == (if lc <= s.log.len() { lc } else { s.log.len() as int }),
            lc > 0,
            ds.term_log.dom().contains(t),
            lc <= ds.commit_log.len(),
            prefix_eq(ds.term_log[t], ds.commit_log, lc),
        ensures
            prefix_eq(s_.log, ds.commit_log, s_.commit_index),
    {
        let tl = ds.term_log[t];
        let cl = ds.commit_log;
        assert(exists |mm: int| #![trigger success_response(ds, t, mm, sid)]
            mm >= lc && success_response(ds, t, mm, sid));
        lemma_heartbeat_ack_prefix(ds, sid, t, lc);
        assert(prefix_eq(s.log, tl, lc));
        assert(s.log.len() >= lc);
        assert(s_.commit_index == lc);
        lemma_prefix_eq_trans(s.log, tl, cl, lc);
        assert(prefix_eq(s_.log, cl, lc));
    }

    /// The acknowledgement behind a heartbeat's commit: the follower answered
    /// success at t reaching at least `lc`, and (being at a term no later
    /// than t) has not been truncated since, so its log agrees with
    /// term_log[t] up to `lc`. Split out of the heartbeat half (rolling
    /// Verus rlimit cliff, 2026-09-08).
    proof fn lemma_heartbeat_ack_prefix(ds: RaftDistributedState, sid: int, t: int, lc: int)
        requires
            ResponsesAgree(ds),
            ds.server_states[sid].current_term <= t,
            0 <= lc,
            exists |mm: int| #![trigger success_response(ds, t, mm, sid)]
                mm >= lc && success_response(ds, t, mm, sid),
        ensures
            prefix_eq(ds.server_states[sid].log, ds.term_log[t], lc),
    {
        let s = ds.server_states[sid];
        let mm = choose |mm: int| #![trigger success_response(ds, t, mm, sid)]
            mm >= lc && success_response(ds, t, mm, sid);
        let rp = choose |rp: LRaftPacket| #![trigger ds.network.contains(rp)] {
            &&& ds.network.contains(rp)
            &&& rp.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
            &&& success && term == t && follower == sid && match_index == mm
        };
        assert(agrees_or_conflicted(ds, s.log, t, mm, s.current_term, false));
        assert forall |tx: int| #![trigger ds.term_log.dom().contains(tx)]
            ds.term_log.dom().contains(tx) && t < tx && tx <= s.current_term
            implies !conflict_below(ds, t, tx, lc) by {}
        lemma_agree_at(ds, s.log, t, mm, s.current_term, false, lc);
    }

    /// Append half: the new commit lies within the accepted, verified payload.
    proof fn lemma_follower_commit_prefix_advanced_append(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            TermLogsWellFormed(ds),
            ServerCommitPrefix(ds),
            AppendEntriesFromTermLog(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            st.kind is FollowerAppend,
            ds_.server_states[st.server_id].commit_index != st_s(ds, st).commit_index,
        ensures
            ({
                let x = ds_.server_states[st.server_id];
                &&& 0 <= x.commit_index <= ds_.commit_log.len()
                &&& prefix_eq(x.log, ds_.commit_log, x.commit_index)
                &&& (x.commit_index > 0 ==> exists |t: int| #![trigger ds_.term_log.dom().contains(t)]
                        ds_.term_log.dom().contains(t)
                        && t <= x.current_term
                        && x.commit_index <= ds_.term_commit[t])
            }),
    {
        lemma_follower_commit_prefix_advanced_common(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let cl = ds.commit_log;
        let pkt = kind_pkt(st.kind).unwrap();
        let m = pkt.msg;
        assert(accept_post(ds, s, s_, c, m, st.sent, false));
        let t = m->AppendEntries_term;
        let tl = ds.term_log[t];
        let prev = m->AppendEntries_prev_index;
        let lc = m->AppendEntries_leader_commit;
        let last_new = prev + ae_entry_count(m->AppendEntries_has_entry);
        let ci_ = s_.commit_index;
        assert(ci_ <= last_new);
        assert(prefix_eq(s_.log, tl, last_new));
        lemma_prefix_eq_shrink(s_.log, tl, last_new, ci_);
        lemma_prefix_eq_shrink(tl, cl, lc, ci_);
        lemma_prefix_eq_trans(s_.log, tl, cl, ci_);
    }

    /// Commit index advanced: only within the leader's committed, verified prefix.
    proof fn lemma_follower_commit_prefix_advanced(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            TermLogsWellFormed(ds),
            ServerCommitPrefix(ds),
            AppendEntriesFromTermLog(ds),
            ResponsesAgree(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            st.kind is FollowerHeartbeat || st.kind is FollowerAppend,
            ds_.server_states[st.server_id].commit_index != st_s(ds, st).commit_index,
        ensures
            ({
                let x = ds_.server_states[st.server_id];
                &&& 0 <= x.commit_index <= ds_.commit_log.len()
                &&& prefix_eq(x.log, ds_.commit_log, x.commit_index)
                &&& (x.commit_index > 0 ==> exists |t: int| #![trigger ds_.term_log.dom().contains(t)]
                        ds_.term_log.dom().contains(t)
                        && t <= x.current_term
                        && x.commit_index <= ds_.term_commit[t])
            }),
    {
        if st.kind is FollowerHeartbeat {
            lemma_follower_commit_prefix_advanced_heartbeat(ds, ds_, st);
        } else {
            lemma_follower_commit_prefix_advanced_append(ds, ds_, st);
        }
    }
}
