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
use crate::protocol::RaftOR::refinement_proof::commit_transfer_eager::{lemma_transfer_inv_e_from, lemma_record_event, lemma_transfer_e};
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use crate::protocol::RaftOR::refinement_proof::membership_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_agree::lemma_install_commit_prefix; // [S8-2]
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
                        st.kind is SendSnapshot && s.role is Leader && s_ == (LState { sent_len: s_.sent_len, ..s }) // [S8] the sent prefix moves
                        && 0 < st.kind->SendSnapshot_snap_index <= s.commit_index
                        && st.kind->SendSnapshot_snap_index <= s.log.len()
                        && st.sent[i] == LRaftMessage::Snapshot {
                            term: s.current_term, index: st.kind->SendSnapshot_snap_index,
                            snap_term: s.log[st.kind->SendSnapshot_snap_index - 1].term,
                            prefix: s.log.take(st.kind->SendSnapshot_snap_index),
                        })
                &&& (stale_install(ds, ds_, st) ==> s_ == s && st.sent == seq![LRaftMessage::AppendResponse { term: s.current_term, success: false, match_index: 0int, follower: st.server_id, read_ctx: 0int }])   // [S11]
                &&& ((st.kind is InstallSnapshot && !stale_install(ds, ds_, st)) ==> {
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
        reveal(stale_install);   // [S11]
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
                reveal(stale_install);
                assert(LInstallSnapshot(s, s_, c, term, index, snap_term, prefix, st.sent));
                assert(st.sent.len() == 1);
                if !install_stale(s, s_, c, term, st.sent) {
                    // [S5] the reply's match is read off the packet; rebuild the literal shape
                    let m = st.sent[0]->AppendResponse_match_index;
                    assert(st.sent[0] == LRaftMessage::AppendResponse { term: s.current_term, success: m > 0, match_index: m, follower: c.my_id, read_ctx: 0int });
                    assert(st.sent =~= seq![st.sent[0]]);
                }
            },
            // [A8] the read kinds send read messages only
            StepKind::ReadRequest { ctx, tag, read_index, has_origin, origin } => {
                assert forall |i: int| 0 <= i < st.sent.len() implies #[trigger] st.sent[i] is ReadIndexResp by {
                    lemma_read_request_sends(s, s_, c, ctx, tag, read_index, has_origin, origin, st.sent, i);
                }
            },
            StepKind::ReadRecvAck { term, ctx, voter, lo, .. } => {
                assert forall |i: int| 0 <= i < st.sent.len() implies #[trigger] st.sent[i] is ReadIndexResp by {
                    lemma_read_recv_ack_sends(s, s_, c, term, ctx, voter, lo, st.sent, i);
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
                    &&& p.dst != leader
                    &&& prev_index >= 0
                    &&& tl.len() >= prev_index + ae_entry_count(has_entry)
                    &&& (prev_index > 0 ==> tl[prev_index - 1].term == prev_term)
                    &&& (has_entry ==> tl[prev_index] == LLogEntry { term: entry_term, value: value, change: entry_change })
                    &&& 0 <= leader_commit <= ds_.commit_log.len()
                    &&& prefix_eq(tl, ds_.commit_log, leader_commit)
                    &&& (leader_commit > 0 ==> exists |t2: int| #![trigger ds_.term_log.dom().contains(t2)]
                            ds_.term_log.dom().contains(t2) && t2 <= term && leader_commit <= ds_.term_commit[t2])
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
                } else {
                    // A new AppendEntries: the leader's send.
                    let i = choose |i: int| 0 <= i < st.sent.len() && p.msg == st.sent[i];
                    assert(st.kind is SendAppend);
                    let follower = st.kind->SendAppend_follower;
                    assert(term == s.current_term && m->AppendEntries_leader == sid);
                    // [S8, T1] the packet is routed to the follower, which is not the leader
                    assert(st.received_from is None && st.target == Some(follower));
                    assert(routed_msg(st.received_from, st.target, p));
                    assert(p.dst == follower && follower != c.my_id && c.my_id == sid);
                    assert(s.role is Leader);
                    assert(s_.role is Leader);
                    assert(s_.log == s.log);
                    assert(ds.term_log.dom().contains(term));
                    // [S8] the send publishes the leader's log up to the payload's end
                    let n = ds_.term_log[term].len() as int;
                    assert(ds_.term_log[term] == s_.log.take(n) && n <= s_.log.len());
                    assert(ds_.term_log[term] == s.log.take(n));
                    assert(ds_.term_leader[term] == sid);
                    assert(ae_payload_ok(s, m->AppendEntries_entry_term, m->AppendEntries_value, m->AppendEntries_entry_change, prev, m->AppendEntries_prev_term, m->AppendEntries_has_entry));
                    assert(n >= prev + ae_entry_count(m->AppendEntries_has_entry)) by {
                        assert(ghost_step(ds, ds_, sid, s, s_, c, st.sent));
                        assert(sent_end(st.sent) == prev + ae_entry_count(m->AppendEntries_has_entry));
                        assert(ds_.term_log == ds.term_log.insert(term, s_.log.take(published_len(ds, s_, st.sent))));
                        assert(prev + ae_entry_count(m->AppendEntries_has_entry) <= s.log.len());
                    }
                    assert(prefix_eq(ds_.term_log[term], s.log, n));
                    if prev > 0 { assert(ds_.term_log[term][prev - 1] == s.log[prev - 1]); }
                    if m->AppendEntries_has_entry { assert(ds_.term_log[term][prev] == s.log[prev]); }
                    // commit bound
                    assert(lc <= s.commit_index);
                    assert(0 <= s.commit_index <= ds.commit_log.len());
                    assert(prefix_eq(s.log, ds.commit_log, s.commit_index));
                    assert(0 <= lc);
                    assert(ds_.commit_log == ds.commit_log);
                    lemma_prefix_eq_shrink(s.log, ds.commit_log, s.commit_index, lc);
                    assert(lc <= s.commit_index <= n);
                    assert(prefix_eq(ds_.term_log[term], ds.commit_log, lc)) by {
                        assert forall |k: int| #![trigger ds_.term_log[term][k]] #![trigger ds.commit_log[k]] 0 <= k < lc
                            implies ds_.term_log[term][k] == ds.commit_log[k] by {
                            assert(ds_.term_log[term][k] == s.log[k]);
                        }
                    }
                    if lc > 0 {
                        let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                            ds.term_log.dom().contains(t2) && t2 <= s.current_term && s.commit_index <= ds.term_commit[t2];
                        assert(ds_.term_log.dom().contains(t2) && lc <= ds_.term_commit[t2]);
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
            StepKind::ReadRequest { ctx, tag, read_index, has_origin, origin } => {
                lemma_read_request_sends(s, s_, c, ctx, tag, read_index, has_origin, origin, st.sent, i);
                assert(p.msg is ReadIndexResp);
            },
            StepKind::ReadRecvAck { term, ctx, voter, lo, .. } => {
                lemma_read_recv_ack_sends(s, s_, c, term, ctx, voter, lo, st.sent, i);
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
                    && e.tag == p.msg->ReadIndexResp_ctx
                    && e.index == p.msg->ReadIndexResp_index
                    && e.forwarded;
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
                    0 <= w < ds_.num_servers && replicated_rec(ds_, t, ds_.term_commit[t], w))
        } by {
            let q = ds_.term_commit_quorum[t];
            if ds.term_log.dom().contains(t) {
                assert(ds_.term_leader[t] == ds.term_leader[t] && ds_.term_vouched[t] >= ds.term_vouched[t]);
                if ds_.term_commit[t] == ds.term_commit[t] {
                    assert(q == ds.term_commit_quorum[t]);
                    assert forall |w: int| #![trigger q.contains(w)] q.contains(w) implies
                        0 <= w < ds_.num_servers && replicated_rec(ds_, t, ds_.term_commit[t], w) by {
                        assert(replicated_rec(ds, t, ds.term_commit[t], w));
                        if (w == ds.term_leader[t] && ds.term_commit[t] <= ds.term_vouched[t]) || ds.term_commit[t] == 0 {
                        } else {
                            let m = choose |m: int| #![trigger success_response(ds, t, m, w)] m >= ds.term_commit[t] && success_response(ds, t, m, w);
                            lemma_success_response_persists(ds, ds_, t, m, w);
                        }
                    }
                } else {
                    let nci = st.kind->AdvanceCommit_nci;
                    assert(t == s.current_term);
                    assert(q == replicators(s, c, nci));
                    assert(ds.term_leader[t] == sid);
                    assert forall |w: int| #![trigger q.contains(w)] q.contains(w) implies
                        0 <= w < ds_.num_servers && replicated_rec(ds_, t, nci, w) by {
                        assert(replicated(ds, t, nci, w));
                        if w == ds.term_leader[t] {
                            // [S8] the leader counted itself: the step records the vouch at nci
                            assert(q.contains(sid));
                            assert(ds_.term_vouched[t] == nci) by {
                                let sx = ds_.server_states[sid];
                                assert(leader_committed(s, sx) && replicators(s, c, sx.commit_index).contains(c.my_id));
                                assert(ds_.term_vouched == ds.term_vouched.insert(t, sx.commit_index));
                            }
                        } else if nci == 0 {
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
                    0 <= w < ds_.num_servers && replicated_rec(ds_, t, 0, w) by {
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
                    // [S8] the term log is published past the commit, a prefix of the leader's log
                    assert(ds_.term_log[t].len() >= nci && ds_.term_log[t] == s.log.take(ds_.term_log[t].len() as int));
                    assert(prefix_eq(ds_.term_log[u], ds.term_log[u], ds.term_log[u].len() as int));
                    lemma_prefix_eq_extend_both(ds.term_log[u], s.log, ds_.term_log[u], s.log, nci);
                    assert forall |k: int| #![trigger ds_.term_log[u][k]] #![trigger ds_.term_log[t][k]] 0 <= k < nci
                        implies ds_.term_log[u][k] == ds_.term_log[t][k] by {
                        assert(ds_.term_log[t][k] == s.log[k]);
                    }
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
            MembershipInvariants(ds), // [S9] the eager discipline's records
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
        if conf_eager_of(ds) {
            // [S9] the eager transfer of the commit record
            lemma_transfer_inv_e_from(ds);
            lemma_record_event(ds, t);
            lemma_transfer_e(ds, t, n_, q, ds.term_commit_log[t], u);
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

    #[verifier::spinoff_prover]   // [S11] isolated: the install step grew a stale branch
    pub proof fn lemma_commit_log_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerLogsFromLeaders(ds),
            CommitLogOk(ds),
            TermLogsWellFormed(ds),
            TermLogsWellFormed(ds_), // [S8] the new committed prefix is the published term log's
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
            lemma_clo_new_commit_log_from_leaders(ds, ds_, st);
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
                    // [S8] the term log is published past the commit, a prefix of the leader's log
                    let tl_ = ds_.term_log[ts];
                    assert(tl_.len() >= nci && tl_ == s.log.take(tl_.len() as int));
                    assert(cl_ == s.log.take(nci));
                    assert(prefix_eq(cl_, tl_, nci)) by {
                        assert forall |k: int| #![trigger cl_[k]] #![trigger tl_[k]] 0 <= k < nci implies cl_[k] == tl_[k] by {
                            assert(cl_[k] == s.log[k]);
                            assert(tl_[k] == s.log[k]);
                        }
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
                // [S8] the term log is published past the commit, a prefix of the leader's log
                let tl_ = ds_.term_log[t];
                assert(tl_.len() >= nci && tl_ == s.log.take(tl_.len() as int));
                assert forall |k: int| #![trigger tl_[k]] #![trigger s.log[k]] 0 <= k < nci implies tl_[k] == s.log[k] by {}
                if nci <= cl.len() {
                    assert(cl_ == cl);
                    assert(prefix_eq(s.log, cl, nci));
                    assert forall |k: int| #![trigger cl_[k]] #![trigger tl_[k]] 0 <= k < nci implies cl_[k] == tl_[k] by { assert(cl[k] == s.log[k]); }
                } else {
                    assert(cl_ == s.log.take(nci));
                    assert forall |k: int| #![trigger cl_[k]] #![trigger tl_[k]] 0 <= k < nci implies cl_[k] == tl_[k] by { assert(cl_[k] == s.log[k]); }
                }
                assert(prefix_eq(cl_, tl_, nci));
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
            StepKind::InstallSnapshot { .. } if !stale_install(ds, ds_, st) => { lemma_scp_install(ds, ds_, st); }, // [A10]; [S11] a stale refusal is another step
            StepKind::Restart { .. } => { lemma_scp_restart(ds, ds_, st); }, // [S8-2]
            _ => { lemma_scp_other(ds, ds_, st); },
        }
    }

    /// [A10] An install: below the commit index nothing moves; a matching snapshot
    /// moves the commit index to a position the log agrees with the committed log on
    /// (the LearnCommit argument); otherwise the log becomes the committed prefix,
    /// committed whole. The commit witness is the snapshot's (SnapshotPrefixOk).
    proof fn lemma_scp_install(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            !stale_install(ds, ds_, st),   // [S11]
            step_facts(ds, ds_, st),
            ServerCommitPrefix(ds),
            ServerLogsFromLeaders(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds), // [S8, T1] the installing server is not the leader of its term
            CommitLogOk(ds),
            SnapshotPrefixOk(ds),
            st.kind is InstallSnapshot,
        ensures scp_goal(ds_, st.server_id),
    {
        reveal(stale_install);   // [S11] the install at the receiver's term
        // [S8-2] the committed-prefix facts of an install, from the agreement file
        // (kept light for the rolling release's limit)
        lemma_install_commit_prefix(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        assert(ds_.commit_log == ds.commit_log);
        assert(prefix_eq(s_.log, ds_.commit_log, s_.commit_index));
        let ti = choose |ti: int| #![trigger ds.term_log.dom().contains(ti)]
            ds.term_log.dom().contains(ti) && ti <= s.current_term && s_.commit_index <= ds.term_commit[ti];
        assert(ds_.term_log.dom().contains(ti) && ti <= s_.current_term && s_.commit_index <= ds_.term_commit[ti]);
    }

    /// The matched install: the follower's log (a leaders' log: the installing server
    /// is no leader) agrees with the committed log up to the snapshot's position.
    proof fn lemma_scp_install_matched(ds: RaftDistributedState, s: LState, sid: int, index: int, snap_term: int)
        requires
            ServerLogsFromLeaders(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            CommitLogOk(ds),
            0 <= sid < ds.num_servers,
            ds.server_states[sid] == s,
            ds.term_log.dom().contains(s.current_term) ==> ds.term_leader[s.current_term] != sid,
            1 <= index <= s.log.len(),
            index <= ds.commit_log.len(),
            s.log[index - 1].term == snap_term,
            ds.commit_log[index - 1].term == snap_term,
        ensures prefix_eq(s.log, ds.commit_log, index),
    {
        let cl = ds.commit_log;
        assert(!(s.role is Leader)) by {
            if s.role is Leader { assert(ds.term_leader[s.current_term] == sid); }
        }
        assert(visible_log(ds, sid) == s.log);
        assert(log_from_leaders(ds, s.log));
        assert(log_from_leaders(ds, cl));
        lemma_lfl_pair_agree(ds, s.log, cl, index - 1);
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
                &&& p.dst != ds_.term_leader[term]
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
                    assert(ds_.term_leader[term] == ds.term_leader[term]);
                } else {
                    let i = choose |i: int| 0 <= i < st.sent.len() && p.msg == st.sent[i];
                    assert(st.kind is SendSnapshot);
                    let si = st.kind->SendSnapshot_snap_index;
                    lemma_send_snapshot_not_to_leader(ds, ds_, st, p); // [S8, T1]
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

    /// [S8, RaftOR; T1] A snapshot a leader sends is routed to a follower, never
    /// to itself, the leader of its term.
    proof fn lemma_send_snapshot_not_to_leader(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, p: LRaftPacket)
        requires
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds),
            st.kind is SendSnapshot,
            ds_.network.contains(p),
            !ds.network.contains(p),
            p.msg is Snapshot,
        ensures
            p.msg->Snapshot_term == st_s(ds, st).current_term,
            p.dst != ds_.term_leader[p.msg->Snapshot_term],
    {
        let s = st_s(ds, st);
        let c = st_c(ds, st);
        let sid = st.server_id;
        let i = choose |i: int| 0 <= i < st.sent.len() && p.msg == st.sent[i];
        let follower = st.kind->SendSnapshot_follower;
        assert(LSendSnapshot(s, ds_.server_states[sid], c, follower, st.kind->SendSnapshot_snap_index, st.sent));
        assert(st.sent.len() == 1 && p.msg == st.sent[0]);
        assert(p.msg->Snapshot_term == s.current_term);
        assert(s.role is Leader);
        assert(ds.server_states[sid] == s);
        assert(ds.term_log.dom().contains(s.current_term) && ds.term_leader[s.current_term] == sid);
        assert(ds_.term_leader[s.current_term] == sid);
        assert(st.received_from is None && st.target == Some(follower));
        assert(routed_msg(st.received_from, st.target, p));
        assert(p.dst == follower && follower != c.my_id && c.my_id == sid);
    }

    /// [S8, RaftOR] The committed log a leader commit writes is a prefix of the
    /// published term log, a leaders' log in the post-state's records.
    proof fn lemma_clo_new_commit_log_from_leaders(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            TermLogsWellFormed(ds_),
            ds_.commit_log != ds.commit_log,
        ensures log_from_leaders(ds_, ds_.commit_log),
    {
        let s = st_s(ds, st);
        let cl_ = ds_.commit_log;
        assert(st.kind is AdvanceCommit);
        let nci = st.kind->AdvanceCommit_nci;
        assert(cl_ == s.log.take(nci));
        let t = s.current_term;
        let tl_ = ds_.term_log[t];
        assert(ds_.term_log.dom().contains(t) && tl_.len() >= nci && tl_ == s.log.take(tl_.len() as int));
        assert(cl_ =~= tl_.take(nci)) by {
            assert forall |k: int| #![trigger cl_[k]] 0 <= k < nci implies cl_[k] == tl_.take(nci)[k] by {
                assert(cl_[k] == s.log[k]);
                assert(tl_[k] == s.log[k]);
            }
        }
        assert(log_from_leaders(ds_, tl_));
        lemma_lfl_take(ds_, tl_, nci);
    }

    /// [S8, RaftOR] A member of the replicator set of a leader commit is recorded as
    /// having replicated the committed position after the step: the leader itself
    /// through the vouch the step records, every other member through its success
    /// response.
    pub proof fn lemma_new_quorum_replicated_rec(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, w: int)
        requires
            step_facts(ds, ds_, st),
            st.kind is AdvanceCommit,
            replicators(st_s(ds, st), st_c(ds, st), st.kind->AdvanceCommit_nci).contains(w),
        ensures replicated_rec(ds_, st_s(ds, st).current_term, st.kind->AdvanceCommit_nci, w),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let nci = st.kind->AdvanceCommit_nci;
        let t = s.current_term;
        assert(replicated(ds, t, nci, w));
        assert(ds.term_leader[t] == sid && ds_.term_leader[t] == sid);
        assert(c.my_id == sid);
        if w == sid {
            assert(ghost_step(ds, ds_, sid, s, s_, c, st.sent));
            assert(leader_committed(s, s_) && s_.commit_index == nci);
            assert(ds_.term_vouched == ds.term_vouched.insert(t, s_.commit_index));
            assert(ds_.term_vouched[t] == nci);
        } else if nci == 0 {
        } else {
            let m = choose |m: int| #![trigger success_response(ds, t, m, w)] m >= nci && success_response(ds, t, m, w);
            lemma_success_response_persists(ds, ds_, t, m, w);
        }
    }

    /// [S8-2] A restart: the saved committed index lies within the old one and
    /// the durable prefix, so the old committed prefix and its witness serve.
    proof fn lemma_scp_restart(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerCommitPrefix(ds),
            st.kind is Restart,
        ensures scp_goal(ds_, st.server_id),
    {
        lemma_scp_old_witness(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let cl = ds.commit_log;
        assert(LRestart(s, s_, c, st.kind->Restart_resume, st.kind->Restart_new_commit, st.kind->Restart_new_applied, st.sent));
        assert(ds_.commit_log == cl);
        let nc = s_.commit_index;
        assert(0 <= nc <= s.commit_index && nc <= s.durable_len);
        assert(s_.log == s.log.take(s.durable_len));
        assert(prefix_eq(s.log, cl, s.commit_index));
        assert forall |k: int| #![trigger s_.log[k]] #![trigger cl[k]] 0 <= k < nc implies s_.log[k] == cl[k] by {
            assert(s_.log[k] == s.log[k]);
        }
        assert(prefix_eq(s_.log, cl, nc));
        if nc > 0 {
            let t = choose |t: int| #![trigger ds_.term_log.dom().contains(t)]
                ds_.term_log.dom().contains(t) && t <= s_.current_term && s.commit_index <= ds_.term_commit[t];
            assert(ds_.term_log.dom().contains(t) && t <= s_.current_term && nc <= ds_.term_commit[t]);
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
                &&& (s.role is Leader ==> commit_term < s.current_term)   // [S10]
                &&& commit <= s.log.len()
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
        assert(s.role is Leader ==> commit_term < s.current_term);
        assert(commit <= s.log.len());
    }

    proof fn lemma_scp_commit_by_vote(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerCommitPrefix(ds),
            ServerLogsFromLeaders(ds),
            CommitInfoOk(ds),
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            LeadersOwnTermLogs(ds),
            st.kind is LearnCommit,
        ensures scp_goal(ds_, st.server_id),
    {
        lemma_commit_by_vote_facts(ds, ds_, st);
        let s = st_s(ds, st);
        assert(ds.server_states[st.server_id] == s);
        assert(forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==>
            ds_.term_log.dom().contains(t) && ds_.term_commit[t] >= ds.term_commit[t]);
        lemma_scp_commit_by_vote_core(ds, ds_, st.server_id, st.kind->LearnCommit_term, st.kind->LearnCommit_commit, st.kind->LearnCommit_commit_term);
    }

    /// [S9] The previous lemma's argument without the step (split out for the rolling release's limit).
    #[verifier::spinoff_prover]
    proof fn lemma_scp_commit_by_vote_core(ds: RaftDistributedState, ds_: RaftDistributedState, sid: int, term: int, commit: int, commit_term: int)
        requires
            ServerLogsFromLeaders(ds),
            CommitInfoOk(ds),
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            LeadersOwnTermLogs(ds),
            0 <= sid < ds.num_servers,
            ({
                let s = ds.server_states[sid];
                let s_ = ds_.server_states[sid];
                &&& s_.log == s.log && s_.commit_index == commit && s_.current_term == s.current_term
                &&& commit_info_ok(ds, term, commit, commit_term)
                &&& term <= s.current_term
                &&& commit > 0
                &&& ds.commit_log[commit - 1].term == commit_term
                &&& s.log[commit - 1].term == commit_term
                &&& ds_.commit_log == ds.commit_log
                &&& (s.role is Leader ==> commit_term < s.current_term)   // [S10]
                &&& commit <= s.log.len()
            }),
            forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==>
                ds_.term_log.dom().contains(t) && ds_.term_commit[t] >= ds.term_commit[t],
        ensures scp_goal(ds_, sid),
    {
        let s = ds.server_states[sid];
        let s_ = ds_.server_states[sid];
        let cl = ds.commit_log;
        assert(log_from_leaders(ds, cl));
        if s.role is Leader {
            // [S10] a leader learns a position of an earlier term: within its published prefix (its tail is its own term's)
            let n = ds.term_log[s.current_term].len() as int;
            let vis = s.log.take(n);
            assert(visible_log(ds, sid) == vis);
            assert(log_from_leaders(ds, vis));
            assert(commit <= n) by { if commit > n { assert(s.log[commit - 1].term == s.current_term); } }
            lemma_lfl_pair_agree(ds, vis, cl, commit - 1);
            assert(prefix_eq(s.log, cl, commit)) by { assert(forall |k: int| 0 <= k < commit ==> #[trigger] vis[k] == s.log[k]); }
        } else {
            assert(log_from_leaders(ds, s.log));
            lemma_lfl_pair_agree(ds, s.log, cl, commit - 1);
            assert(prefix_eq(s.log, cl, commit));
        }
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
            st.kind is InstallSnapshot ==> stale_install(ds, ds_, st),   // [S11] only a stale refusal
            !(st.kind is Restart), // [S8-2]
        ensures scp_goal(ds_, st.server_id),
    {
        reveal(stale_install);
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
                StepKind::Flush { .. } => {}, // [S8]
                StepKind::InstallSnapshot { .. } => { reveal(stale_install); assert(s_ == s); }, // [S11] a stale refusal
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
            LeadersOwnTermLogs(ds), // [S8]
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
            AppendEntriesFromTermLog(ds), LeadersOwnTermLogs(ds), // [S8]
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
        lemma_accept_core(ds, ds_, st); // [S8] on the pre-state's records
        assert(accept_post_core(ds, s, s_, c, m, st.sent, heartbeat));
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
    // [S8 split, 2026-10-05] the step's facts are read once (lemma_accept_step_facts), the
    // argument runs on them (lemma_follower_commit_prefix_advanced_core): the step's
    // context passed the limit once the state carried the durable and sent prefixes
    proof fn lemma_follower_commit_prefix_advanced_common(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            TermLogsWellFormed(ds),
            ServerCommitPrefix(ds),
            AppendEntriesFromTermLog(ds),
            LeadersOwnTermLogs(ds), // [S8]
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
                })
            }),
    {
        lemma_accept_step_facts(ds, ds_, st);
        lemma_follower_commit_prefix_advanced_core(ds, ds_, st);
    }

    /// The accept's facts, read off the step (log_change's accept disjunct, the
    /// records' extension).
    proof fn lemma_accept_step_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            AppendEntriesFromTermLog(ds), LeadersOwnTermLogs(ds), // [S8]
            st.kind is FollowerHeartbeat || st.kind is FollowerAppend,
        ensures
            kind_pkt(st.kind) is Some,
            ds.network.contains(kind_pkt(st.kind).unwrap()),
            kind_pkt(st.kind).unwrap().msg is AppendEntries,
            accept_post_core(ds, st_s(ds, st), ds_.server_states[st.server_id], st_c(ds, st), kind_pkt(st.kind).unwrap().msg, st.sent, st.kind is FollowerHeartbeat),
            ds_.commit_log == ds.commit_log,
            term_records_ext(ds, ds_, st),
            st.kind is FollowerHeartbeat ==> !kind_pkt(st.kind).unwrap().msg->AppendEntries_has_entry,
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        lemma_accept_core(ds, ds_, st); // [S8]
        assert(!(s_.role is Leader));
        assert(ds_.commit_log == ds.commit_log);
    }

    /// The common facts from the accept's facts alone.
    proof fn lemma_follower_commit_prefix_advanced_core(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            TermLogsWellFormed(ds),
            ServerCommitPrefix(ds),
            AppendEntriesFromTermLog(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            0 <= st.server_id < ds.num_servers,
            st.kind is FollowerHeartbeat || st.kind is FollowerAppend,
            kind_pkt(st.kind) is Some,
            ds.network.contains(kind_pkt(st.kind).unwrap()),
            kind_pkt(st.kind).unwrap().msg is AppendEntries,
            accept_post_core(ds, st_s(ds, st), ds_.server_states[st.server_id], st_c(ds, st), kind_pkt(st.kind).unwrap().msg, st.sent, st.kind is FollowerHeartbeat),
            ds_.commit_log == ds.commit_log,
            term_records_ext(ds, ds_, st),
            st.kind is FollowerHeartbeat ==> !kind_pkt(st.kind).unwrap().msg->AppendEntries_has_entry,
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
                &&& (st.kind is FollowerHeartbeat ==> {
                    &&& !m->AppendEntries_has_entry
                    &&& m->AppendEntries_prev_index == 0
                    &&& s_.log == s.log
                    &&& s.current_term <= t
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
        lemma_ae_packet_facts(ds, pkt);
        let t = m->AppendEntries_term;
        let tl = ds.term_log[t];
        let lc = m->AppendEntries_leader_commit;
        assert(ds.server_states[st.server_id] == s);
        assert(0 <= s.commit_index <= cl.len());
        let ci_ = s_.commit_index;
        assert(ci_ <= lc);
        assert(ci_ > s.commit_index >= 0);
        assert(lc > 0);
        assert(lc <= cl.len());
        assert(prefix_eq(tl, cl, lc));
        let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && t2 <= t && lc <= ds.term_commit[t2];
        assert(ds.term_log.dom().contains(t2));
        assert(ds_.term_log.dom().contains(t2) && ci_ <= ds_.term_commit[t2] && t2 <= s_.current_term);
    }

    /// [S6, RaftOR] Commit index advanced: only within the leader's committed,
    /// verified prefix (lemma_follower_commit_prefix_advanced_common) and within
    /// the accepted prefix, which agrees with the leader's log (accept_post).
    /// One argument for the heartbeat and the append: raft-rs's heartbeat case
    /// (the carried commit was acknowledged at t: ResponsesAgree) is now the
    /// accepted prefix's, recorded in the state.
    proof fn lemma_follower_commit_prefix_advanced(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            TermLogsWellFormed(ds),
            ServerCommitPrefix(ds),
            AppendEntriesFromTermLog(ds),
            LeadersOwnTermLogs(ds), // [S8]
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
        lemma_follower_commit_prefix_advanced_common(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let cl = ds.commit_log;
        let pkt = kind_pkt(st.kind).unwrap();
        let m = pkt.msg;
        let heartbeat = st.kind is FollowerHeartbeat;
        lemma_accept_core(ds, ds_, st); // [S8] on the pre-state's records
        assert(accept_post_core(ds, s, s_, c, m, st.sent, heartbeat));
        let t = m->AppendEntries_term;
        let tl = ds.term_log[t];
        let lc = m->AppendEntries_leader_commit;
        let ci_ = s_.commit_index;
        assert(ci_ <= s_.accepted);
        assert(prefix_eq(s_.log, tl, s_.accepted));
        assert(0 <= ci_);
        lemma_prefix_eq_shrink(s_.log, tl, s_.accepted, ci_);
        lemma_prefix_eq_shrink(tl, cl, lc, ci_);
        lemma_prefix_eq_trans(s_.log, tl, cl, ci_);
    }
}
