//! [A8] Induction of the read invariants (read_invariants.rs) over one
//! distributed step, and the read-safety theorem's per-step core: a read
//! is answered only after a quorum of echoes at the leader's term, and a
//! term led when the read was queued has a quorum of voters none of whom
//! can echo at that term -- the two quorums meet.
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::read_index::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::invariants::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::step_kinds::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use crate::protocol::RaftOR::refinement_proof::log_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::*;
use crate::protocol::RaftOR::refinement_proof::read_invariants::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer_eager::{lemma_from_leaders_ok, lemma_agree_conf, lemma_conf_parent_facts};
use crate::protocol::RaftOR::refinement_proof::eager_induction::lemma_step_grow;
use crate::protocol::RaftOR::refinement_proof::read_eager::lemma_blocked_read_no_quorum_e;
use vstd::prelude::*;
use vstd::{map::*, seq::*, set::*, set_lib::*};

verus! {

    // =====================================================================
    // The read frame: how the stepping server's read state moves
    // =====================================================================

    /// The read state, the term and the role are untouched.
    pub open spec fn read_kept(s: LState, s_: LState) -> bool {
        &&& s_.pending_reads == s.pending_reads
        &&& s_.served_ctxs == s.served_ctxs
        &&& s_.current_term == s.current_term
        &&& s_.role == s.role
    }

    /// The read state is reset (every transition into Follower, Candidate
    /// or Leader: raft-rs `reset`).
    pub open spec fn read_cleared(s_: LState) -> bool {
        &&& s_.pending_reads == Seq::<LReadReq>::empty()
        &&& s_.served_ctxs == Set::<int>::empty()
    }

    pub proof fn lemma_read_frame(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_ok(ds, ds_, st),
        ensures ({
            let s = st_s(ds, st);
            let s_ = ds_.server_states[st.server_id];
            ||| st.kind is ReadRequest
            ||| st.kind is ReadRecvAck
            ||| st.kind is ReadAnswer
            ||| read_kept(s, s_)
            ||| read_cleared(s_)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        match st.kind {
            StepKind::Timeout => { assert(read_cleared(s_)); },
            StepKind::ClientRequest { .. } => { assert(read_kept(s, s_)); },
            StepKind::SendAppend { .. } => { assert(read_kept(s, s_)); },
            StepKind::AdvanceCommit { .. } => { assert(read_kept(s, s_)); },
            StepKind::BecomeLeader => { assert(read_cleared(s_)); },
            StepKind::StepAside => { assert(read_cleared(s_)); },
            StepKind::StepDown { .. } => { assert(read_cleared(s_)); },
            StepKind::GrantVote { .. } => { assert(read_cleared(s_)); },
            StepKind::RejectVote { .. } => { assert(read_kept(s, s_)); },
            StepKind::LearnCommit { .. } => { assert(read_kept(s, s_)); },
            StepKind::ReceiveVoteGranted { .. } => { assert(read_kept(s, s_)); },
            StepKind::FollowerHeartbeat { .. } => { assert(read_cleared(s_)); },
            StepKind::FollowerAppend { .. } => { assert(read_cleared(s_)); },
            StepKind::RejectAppend { .. } => { assert(read_kept(s, s_)); },
            StepKind::StaleAppend { .. } => { assert(read_cleared(s_)); },
            StepKind::HandleAppendResponse { .. } => { assert(read_kept(s, s_)); },
            StepKind::HandleAppendReject { .. } => { assert(read_kept(s, s_)); },
            StepKind::ShareCommit { .. } => { assert(read_kept(s, s_)); },
            StepKind::ReadRequest { .. } => {},
            // [A9] the membership steps touch only the configuration and the log
            StepKind::LoadConfig => { assert(read_kept(s, s_)); },
            StepKind::ProposeConfChange { .. } => { assert(read_kept(s, s_)); },
            StepKind::ApplyConfChange { .. } => { assert(read_kept(s, s_)); },
            // [A10] a snapshot send changes nothing; an install leaves the read queue alone
            StepKind::SendSnapshot { .. } => { assert(read_kept(s, s_)); },
            StepKind::InstallSnapshot { .. } => { assert(read_kept(s, s_)); },
            StepKind::ReadRecvAck { .. } => {},
            StepKind::ReadAnswer { .. } => {},
            StepKind::TakeReadAnswer { .. } => { assert(read_kept(s, s_)); }, // [A13] no change
            StepKind::Flush { .. } => { assert(read_kept(s, s_)); }, // [S8] the durable prefix only
            // [S8-2] a resumed leader keeps its read queue; a follower restarts without one
            StepKind::Restart { resume, .. } => { if resume { assert(read_kept(s, s_)); } else { assert(read_cleared(s_)); } },
        }
    }

    /// A read step, as the induction reads it: `reads` is the queue after
    /// the kind's own edit (a request pushed, an echo counted, or the queue
    /// as it stands for an answer); when `answered` every read up to `ctx`
    /// leaves it, answered and retired, otherwise nothing else moves.
    pub open spec fn settle_facts(
        s: LState, s_: LState, c: LConstants, reads: Seq<LReadReq>, ctx: int, sent: Seq<LRaftMessage>, answered: bool,
    ) -> bool {
        &&& s_.current_term == s.current_term
        &&& s_.role == s.role
        &&& s_.log == s.log
        &&& s_.commit_index == s.commit_index
        &&& s_.config == s.config
        &&& if answered {
                let k = read_pos(reads, ctx);
                &&& 0 <= k < reads.len()
                &&& reads[k].ctx == ctx
                &&& quorum_ok(reads[k].acks, s.config, s.outgoing)
                &&& s_.pending_reads == reads.skip(k + 1)
                &&& s_.served_ctxs == s.served_ctxs.union(read_ctxs(reads.take(k + 1)))
                &&& sent == read_responses(s.current_term, reads.take(k + 1))
            } else {
                &&& s_.pending_reads == reads
                &&& s_.served_ctxs == s.served_ctxs
                &&& sent == Seq::<LRaftMessage>::empty()
            }
    }

    /// The read kinds' actions, unpacked.
    pub proof fn lemma_read_request_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_ok(ds, ds_, st), st.kind is ReadRequest, WellFormedRaftDistributed(ds), ReadsWellFormed(ds),
        ensures ({
            let s = st_s(ds, st);
            let s_ = ds_.server_states[st.server_id];
            let c = st_c(ds, st);
            let ctx = st.kind->ReadRequest_ctx;
            let req = LReadReq {
                ctx: ctx, tag: st.kind->ReadRequest_tag, read_index: st.kind->ReadRequest_read_index, has_origin: st.kind->ReadRequest_has_origin,
                origin: st.kind->ReadRequest_origin, acks: Set::<int>::empty().insert(st.server_id),
            };
            &&& s.role is Leader
            &&& read_index_ok(s, st.kind->ReadRequest_read_index)
            &&& (st.kind->ReadRequest_has_origin ==> st.kind->ReadRequest_read_index == s.commit_index)
            &&& !read_ctxs(s.pending_reads).contains(ctx)
            &&& !s.served_ctxs.contains(ctx)
            &&& (forall |j: int| #![trigger s.pending_reads[j]] 0 <= j < s.pending_reads.len() ==> s.pending_reads[j].ctx != ctx)
            &&& settle_facts(s, s_, c, s.pending_reads.push(req), ctx, st.sent, false)
            &&& read_ctxs(s.pending_reads.push(req)) == read_ctxs(s.pending_reads).insert(ctx)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let ctx = st.kind->ReadRequest_ctx;
        assert(c.my_id == sid);
        let req = LReadReq {
            ctx: ctx, tag: st.kind->ReadRequest_tag, read_index: st.kind->ReadRequest_read_index, has_origin: st.kind->ReadRequest_has_origin,
            origin: st.kind->ReadRequest_origin, acks: Set::<int>::empty().insert(sid),
        };
        assert(LReadRequest(s, s_, c, ctx, st.kind->ReadRequest_tag, st.kind->ReadRequest_read_index, st.kind->ReadRequest_has_origin, st.kind->ReadRequest_origin, st.sent));
        let reads = s.pending_reads.push(req);
        lemma_read_ctxs_contains(s.pending_reads, ctx);
        lemma_read_ctxs_push(s.pending_reads, req);
        assert forall |j: int, j2: int| #![trigger reads[j], reads[j2]]
            0 <= j < reads.len() && 0 <= j2 < reads.len() && j != j2 implies reads[j].ctx != reads[j2].ctx by {
            if j < s.pending_reads.len() && j2 < s.pending_reads.len() {
                assert(pending_read_ok(ds, sid, s, j));
                assert(s.pending_reads[j2].ctx != s.pending_reads[j].ctx);
            } else if j < s.pending_reads.len() {
                assert(s.pending_reads[j].ctx != ctx);
            } else {
                assert(s.pending_reads[j2].ctx != ctx);
            }
        }
    }

    pub proof fn lemma_read_recv_ack_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_ok(ds, ds_, st), st.kind is ReadRecvAck, WellFormedRaftDistributed(ds), ReadsWellFormed(ds),
        ensures ({
            let s = st_s(ds, st);
            let s_ = ds_.server_states[st.server_id];
            let c = st_c(ds, st);
            let ctx = st.kind->ReadRecvAck_ctx;
            let voter = st.kind->ReadRecvAck_voter;
            let lo = st.kind->ReadRecvAck_lo;
        let lo = st.kind->ReadRecvAck_lo;
            let pkt = st.kind->ReadRecvAck_pkt;
            &&& s.role is Leader
            &&& st.kind->ReadRecvAck_term == s.current_term
            &&& 0 <= voter < ds.num_servers
            &&& read_ctxs(s.pending_reads).contains(ctx)
            &&& 0 <= read_pos(s.pending_reads, ctx) < s.pending_reads.len()
            &&& s.pending_reads[read_pos(s.pending_reads, ctx)].ctx == ctx
            &&& ds.network.contains(pkt)
            &&& ctx != 0
            &&& pkt.msg is AppendResponse
            &&& pkt.msg->AppendResponse_term == s.current_term
            &&& pkt.msg->AppendResponse_read_ctx == ctx
            &&& pkt.msg->AppendResponse_follower == voter
            &&& settle_facts(s, s_, c, read_acked_range(s.pending_reads, lo, read_pos(s.pending_reads, ctx), voter), ctx, st.sent, false)
            &&& read_pos(read_acked_range(s.pending_reads, lo, read_pos(s.pending_reads, ctx), voter), ctx) == read_pos(s.pending_reads, ctx)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let ctx = st.kind->ReadRecvAck_ctx;
        let voter = st.kind->ReadRecvAck_voter;
        let lo = st.kind->ReadRecvAck_lo;
        assert(LReadRecvAck(s, s_, c, st.kind->ReadRecvAck_term, ctx, voter, lo, st.sent));
        vstd::set_lib::lemma_int_range(0, ds.num_servers);
        assert(c.servers.contains(voter));
        assert(0 <= voter < ds.num_servers);
        lemma_read_pos(s.pending_reads, ctx);
        let reads = read_acked_range(s.pending_reads, lo, read_pos(s.pending_reads, ctx), voter);
        lemma_read_acked_shape(s.pending_reads, lo, read_pos(s.pending_reads, ctx), voter);
        assert forall |j: int, j2: int| #![trigger reads[j], reads[j2]]
            0 <= j < reads.len() && 0 <= j2 < reads.len() && j != j2 implies reads[j].ctx != reads[j2].ctx by {
            assert(pending_read_ok(ds, sid, s, j));
            assert(s.pending_reads[j2].ctx != s.pending_reads[j].ctx);
        }
        let k = read_pos(s.pending_reads, ctx);
        assert(reads[k].ctx == ctx);
        lemma_read_pos_unique(reads, ctx, k);
    }

    pub proof fn lemma_read_answer_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_ok(ds, ds_, st), st.kind is ReadAnswer, WellFormedRaftDistributed(ds), ReadsWellFormed(ds),
        ensures ({
            let s = st_s(ds, st);
            let s_ = ds_.server_states[st.server_id];
            let c = st_c(ds, st);
            let ctx = st.kind->ReadAnswer_ctx;
            let reads = s.pending_reads;
            let k = read_pos(reads, ctx);
            &&& s.role is Leader
            &&& read_ctxs(reads).contains(ctx)
            &&& 0 <= k < reads.len()
            &&& reads[k].ctx == ctx
            &&& read_quorum_reached(reads, ctx, s.config, s.outgoing)
            &&& quorum_ok(reads[k].acks, s.config, s.outgoing)
            &&& settle_facts(s, s_, c, reads, ctx, st.sent, true)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let ctx = st.kind->ReadAnswer_ctx;
        assert(LReadAnswer(s, s_, c, ctx, st.sent));
        let reads = s.pending_reads;
        lemma_read_pos(reads, ctx);
        let k = read_pos(reads, ctx);
        let j = choose |j: int| 0 <= j < reads.len() && (#[trigger] reads[j]).ctx == ctx && quorum_ok(reads[j].acks, s.config, s.outgoing);
        assert(pending_read_ok(ds, sid, s, j));
        assert(j == k);
    }

    // =====================================================================
    // Facts about the records and the network across a step
    // =====================================================================

    /// The read records only gain the queued read's key; the term records
    /// of a led term persist.
    pub proof fn lemma_records_persist(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, key: (int, int))
        requires step_facts(ds, ds_, st),
        ensures
            ds.read_snaps.dom().contains(key) ==> ds_.read_snaps.dom().contains(key),
            ds.read_blocker.dom().contains(key) ==> ds_.read_blocker.dom().contains(key),
            (key.0 != st.server_id || queued_read(st_s(ds, st), ds_.server_states[st.server_id]) != Some(key.1))
                ==> ds_.read_snaps.dom().contains(key) == ds.read_snaps.dom().contains(key)
                    && (ds.read_snaps.dom().contains(key) ==> ds_.read_snaps[key] == ds.read_snaps[key])
                    && (ds.read_blocker.dom().contains(key) ==> ds_.read_blocker[key] == ds.read_blocker[key]),
            forall |e: LReadyRead| ds.ready_reads.contains(e) ==> ds_.ready_reads.contains(e),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        assert(ghost_step(ds, ds_, st.server_id, s, s_, st_c(ds, st), st.sent));
    }

    /// [S9] What the eager clause of `ack_ok` reads.
    pub open spec fn read_eager_pre(ds: RaftDistributedState) -> bool {
        conf_eager_of(ds) ==> EagerOk(ds) && ConfEntriesInUniverse(ds) && TermLogsWellFormed(ds) && CommitLogOk(ds)
    }

    /// [S9] A committed configuration entry that does not refine its parent came after its
    /// term's barrier.
    pub proof fn lemma_commit_log_barrier(ds: RaftDistributedState, j: int)
        requires
            read_eager_pre(ds), conf_eager_of(ds),
            is_conf_entry(ds.commit_log, j), !entry_refines(ds, ds.commit_log, j),
        ensures ({
            let tau = ds.commit_log[j - 1].term;
            &&& ds.term_barrier.dom().contains(tau)
            &&& ds.term_log.dom().contains(tau)
            &&& barrier_rec(ds, tau)
        }),
    {
        lemma_from_leaders_ok(ds, ds.commit_log);
        assert(entry_ok(ds, ds.commit_log, j));
        let tau = ds.commit_log[j - 1].term;
        assert(ds.term_log.dom().contains(tau));
    }

    /// [S9] A member of a barrier's quorum has reached the barrier's term.
    pub proof fn lemma_barrier_member_term(ds: RaftDistributedState, tau: int, w: int)
        requires
            ResponsesAgree(ds), LeadersOwnTermLogs(ds),
            ds.term_log.dom().contains(tau), barrier_rec(ds, tau),
            ds.term_barrier[tau].quorum.contains(w),
        ensures ds.server_states[w].current_term >= tau,
    {
        let b = ds.term_barrier[tau];
        assert(replicated_rec(ds, tau, b.commit, w));
        if w == ds.term_leader[tau] && b.commit <= ds.term_vouched[tau] {
            assert(ds.server_states[w].current_term >= tau);
        } else {
            let m = choose |m: int| #![trigger success_response(ds, tau, m, w)] m >= b.commit && success_response(ds, tau, m, w);
            let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                &&& ds.network.contains(p)
                &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
                &&& success && term == tau && follower == w && match_index == m
            };
            assert(ds.server_states[w].current_term >= tau);
        }
    }

    /// A voter of a led term has reached that term.
    pub proof fn lemma_voter_term(ds: RaftDistributedState, b: int, w: int)
        requires TermVotersOk(ds), VoteLogsOk(ds), ds.term_log.dom().contains(b), ds.term_voters[b].contains(w),
        ensures 0 <= w < ds.num_servers, ds.server_states[w].current_term >= b,
    {
        assert(ds.vote_log.dom().contains((w, b)));
    }

    /// [A9] A server below a term `b` (and below every term that certified a
    /// configuration entry) is neither a voter of `b` nor in such a quorum: a
    /// voter has reached its term; a quorum member answered the certifying
    /// leader at its term (or is that leader).
    pub proof fn lemma_server_ack_ok(ds: RaftDistributedState, w: int, snap: int, b: int)
        requires
            read_eager_pre(ds), // [S9]
            TermVotersOk(ds), VoteLogsOk(ds), ConfCertsOk(ds), ResponsesAgree(ds), LeadersOwnTermLogs(ds),
            0 <= w < ds.num_servers,
            ds.term_log.dom().contains(b), b > ds.server_states[w].current_term,
        ensures ack_ok(ds, ds.server_states[w].current_term, snap, b, w),
    {
        let t = ds.server_states[w].current_term;
        if ds.term_voters[b].contains(w) {
            lemma_voter_term(ds, b, w);
        }
        assert forall |j: int| #![trigger is_conf_entry(ds.commit_log, j)]
            is_conf_entry(ds.commit_log, j) && j <= snap && ds.conf_certs[j].term > t
            implies !ds.conf_certs[j].quorum.contains(w) by {
            if ds.conf_certs[j].quorum.contains(w) {
                lemma_cert_member_term(ds, j, w);
            }
        }
        if conf_eager_of(ds) {
            assert forall |j: int| #![trigger is_conf_entry(ds.commit_log, j)]
                is_conf_entry(ds.commit_log, j) && j <= snap && ds.commit_log[j - 1].term > t
                && !entry_refines(ds, ds.commit_log, j)
                implies !ds.term_barrier[ds.commit_log[j - 1].term].quorum.contains(w) by {
                let tau = ds.commit_log[j - 1].term;
                lemma_commit_log_barrier(ds, j);
                if ds.term_barrier[tau].quorum.contains(w) {
                    lemma_barrier_member_term(ds, tau, w);
                }
            }
        }
    }

    /// A member of a certifying quorum has reached the certifying term.
    pub proof fn lemma_cert_member_term(ds: RaftDistributedState, j: int, w: int)
        requires
            ConfCertsOk(ds), ResponsesAgree(ds), LeadersOwnTermLogs(ds),
            is_conf_entry(ds.commit_log, j),
            ds.conf_certs[j].quorum.contains(w),
        ensures 0 <= w < ds.num_servers, ds.server_states[w].current_term >= ds.conf_certs[j].term,
    {
        let cert = ds.conf_certs[j];
        let ct = cert.term;
        assert(ds.conf_certs.dom().contains(j));
        assert(conf_cert_rec(ds, j));
        assert(cert_ok(ds, ct, j, cert));
        reveal(cert_ok);
        assert(replicated(ds, ct, cert.commit, w));
        assert(cert.commit > 0);
        if w == ds.term_leader[ct] {
            assert(ds.server_states[w].current_term >= ct);
        } else {
            let m = choose |m: int| #![trigger success_response(ds, ct, m, w)] m >= cert.commit && success_response(ds, ct, m, w);
            let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                &&& ds.network.contains(p)
                &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
                &&& success && term == ct && follower == w && match_index == m
            };
            assert(ds.server_states[w].current_term >= ct);
        }
    }

    /// A new echo (an AppendResponse carrying a read context) of this step
    /// is the stepping server's heartbeat response, at a term no lower than
    /// its own (the kind analysis, kept apart from the record facts).
    proof fn lemma_new_ack_shape(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, p: LRaftPacket)
        requires
            step_facts(ds, ds_, st),
            ds_.network.contains(p), !ds.network.contains(p),
            p.msg is AppendResponse, p.msg->AppendResponse_read_ctx != 0,
        ensures
            p.msg->AppendResponse_follower == st.server_id,
            p.msg->AppendResponse_term >= st_s(ds, st).current_term,
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let x = choose |x: int| 0 <= x < st.sent.len() && p.msg == st.sent[x];
        match st.kind {
            StepKind::FollowerHeartbeat { pkt, term, leader_commit, read_ctx } => {
                assert(LFollowerHeartbeat(s, s_, c, term, leader_commit, read_ctx, st.sent));
                assert(p.msg == LRaftMessage::AppendResponse { term: term, success: true, match_index: 0int, follower: c.my_id, read_ctx: read_ctx });
                assert(c.my_id == sid);
            },
            StepKind::ReadRequest { ctx, tag, read_index, has_origin, origin } => {
                lemma_read_request_sends(s, s_, c, ctx, tag, read_index, has_origin, origin, st.sent, x);
                assert(false);
            },
            StepKind::ReadRecvAck { term, ctx, voter, lo, .. } => {
                lemma_read_recv_ack_sends(s, s_, c, term, ctx, voter, lo, st.sent, x);
                assert(false);
            },
            StepKind::ReadAnswer { ctx } => {
                lemma_read_answer_sends(s, s_, c, ctx, st.sent, x);
                assert(false);
            },
            StepKind::Timeout => { assert(false); },
            StepKind::GrantVote { .. } => { assert(false); },
            StepKind::RejectVote { .. } => { assert(false); },
            StepKind::SendAppend { .. } => { assert(false); },
            StepKind::FollowerAppend { .. } => { assert(false); },
            StepKind::RejectAppend { pkt, term, prev, prev_term, has_entry, read_ctx, reply_ctx } => {
                // [S3] a refusal may echo the request's read context, at the refusing node's term
                assert(LRejectAppendEntries(s, s_, c, term, prev, prev_term, has_entry, read_ctx, reply_ctx, st.sent));
                assert(p.msg == LRaftMessage::AppendResponse { term: s.current_term, success: false, match_index: 0int, follower: c.my_id, read_ctx: reply_ctx });
                assert(c.my_id == sid);
            },
            StepKind::StaleAppend { .. } => { assert(false); },
            StepKind::ShareCommit { .. } => { assert(false); },
            _ => { assert(st.sent.len() == 0); assert(false); },
        }
    }

    /// A new echo of this step is the stepping server's, at a term no lower
    /// than its own: no voter of a later led term, and no member of a later
    /// certifying quorum, sent it (`ack_ok` weakens as the term rises).
    pub proof fn lemma_new_ack_ok(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, p: LRaftPacket, snap: int, b: int)
        requires
            read_eager_pre(ds), // [S9]
            step_facts(ds, ds_, st), TermVotersOk(ds), VoteLogsOk(ds), ConfCertsOk(ds), ResponsesAgree(ds), LeadersOwnTermLogs(ds),
            ds_.network.contains(p), !ds.network.contains(p),
            p.msg is AppendResponse, p.msg->AppendResponse_read_ctx != 0,
            ds.term_log.dom().contains(b), b > p.msg->AppendResponse_term,
        ensures ack_ok(ds, p.msg->AppendResponse_term, snap, b, p.msg->AppendResponse_follower),
    {
        lemma_new_ack_shape(ds, ds_, st, p);
        lemma_server_ack_ok(ds, st.server_id, snap, b);
        let t = p.msg->AppendResponse_term;
        let t0 = st_s(ds, st).current_term;
        assert forall |j: int| #![trigger is_conf_entry(ds.commit_log, j)]
            is_conf_entry(ds.commit_log, j) && j <= snap && ds.conf_certs[j].term > t
            implies !ds.conf_certs[j].quorum.contains(st.server_id) by {
            assert(ds.conf_certs[j].term > t0);
        }
    }

    /// The certificate of a committed configuration entry persists across a
    /// step (a commit step adds certificates only past the old commit_log).
    pub proof fn lemma_cert_persists(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires step_facts(ds, ds_, st), ConfCertsOk(ds), is_conf_entry(ds.commit_log, j),
        ensures
            is_conf_entry(ds_.commit_log, j),
            ds_.conf_certs.dom().contains(j),
            ds_.conf_certs[j] == ds.conf_certs[j],
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        assert(ghost_step(ds, ds_, st.server_id, s, s_, c, st.sent));
        assert(prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int));
        assert(ds_.commit_log[j - 1] == ds.commit_log[j - 1]);
        assert(ds.conf_certs.dom().contains(j));
        if leader_committed(s, s_) && s_.commit_index > ds.commit_log.len() {
            let lo = ds.commit_log.len() as int;
            let cert = LConfCert { term: s_.current_term, config: s.config, outgoing: s.outgoing, conf_index: s.conf_index, quorum: replicators(s, c, s_.commit_index), commit: s_.commit_index };
            assert(ds_.conf_certs == add_conf_certs(ds.conf_certs, s_.log, lo, s_.commit_index, cert));
            assert(s_.commit_index <= s_.log.len());
            lemma_add_conf_certs(ds.conf_certs, s_.log, lo, s_.commit_index, cert);
            assert(j <= lo);
        }
    }

    /// `ack_ok` persists: the voters and the certificates within the
    /// snapshot are unchanged.
    pub proof fn lemma_ack_ok_persists(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int, snap: int, b: int, w: int)
        requires
            read_eager_pre(ds), // [S9]
            step_facts(ds, ds_, st), ConfCertsOk(ds),
            ds.term_log.dom().contains(b),
            snap <= ds.commit_log.len(),
            ack_ok(ds, t, snap, b, w),
        ensures ack_ok(ds_, t, snap, b, w),
    {
        assert(ds_.term_voters[b] == ds.term_voters[b]);
        assert(prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int));
        assert forall |j: int| #![trigger is_conf_entry(ds_.commit_log, j)]
            is_conf_entry(ds_.commit_log, j) && j <= snap && ds_.conf_certs[j].term > t
            implies !ds_.conf_certs[j].quorum.contains(w) by {
            assert(ds_.commit_log[j - 1] == ds.commit_log[j - 1]);
            assert(is_conf_entry(ds.commit_log, j));
            lemma_cert_persists(ds, ds_, st, j);
        }
        if conf_eager_of(ds) {
            lemma_step_grow(ds, ds_, st);
            assert(init_config_of(ds_) == init_config_of(ds));
            assert forall |j: int| #![trigger is_conf_entry(ds_.commit_log, j)]
                is_conf_entry(ds_.commit_log, j) && j <= snap && ds_.commit_log[j - 1].term > t
                && !entry_refines(ds_, ds_.commit_log, j)
                implies !ds_.term_barrier[ds_.commit_log[j - 1].term].quorum.contains(w) by {
                assert(ds_.commit_log[j - 1] == ds.commit_log[j - 1]);
                assert(is_conf_entry(ds.commit_log, j));
                assert(prefix_eq(ds_.commit_log, ds.commit_log, j)) by {
                    assert forall |k: int| #![trigger ds_.commit_log[k]] 0 <= k < j implies ds_.commit_log[k] == ds.commit_log[k] by {}
                }
                lemma_agree_conf(init_config_of(ds), ds_.commit_log, ds.commit_log, j);
                lemma_conf_parent_facts(ds_.commit_log, j);
                lemma_agree_conf(init_config_of(ds), ds_.commit_log, ds.commit_log, conf_parent(ds_.commit_log, j));
                assert(!entry_refines(ds, ds.commit_log, j));
                lemma_commit_log_barrier(ds, j);
            }
        }
    }

    /// The election point of a led term lies within the committed prefix.
    pub proof fn lemma_election_point_committed(ds: RaftDistributedState, b: int)
        requires TermConfigOk(ds), ds.term_log.dom().contains(b),
            TermVotersOk(ds), TermLogsWellFormed(ds), CommitLogOk(ds), VoteLogsOk(ds),
            ds.term_commit[b] > 0,   // [S9] eager: the term committed past its election log
        ensures 0 <= ds.term_conf_index[b] <= ds.commit_log.len(),
    {
        if conf_eager_of(ds) {
            // [S9] the election point lies within the election log, below the term's own commit
            assert(term_config_rec_e(ds, b));
            let el = ds.vote_log[(ds.term_leader[b], b)];
            let tl = ds.term_log[b];
            let n = ds.term_commit[b];
            lemma_last_conf_index_facts(el);
            assert(tl[n - 1].term == b);
            assert(el.len() < n) by {
                if el.len() >= n {
                    assert(tl[n - 1] == el[n - 1]);
                    assert(terms_monotone(el));
                    assert(el[n - 1].term <= el[el.len() - 1].term);
                }
            }
            assert(n <= ds.commit_log.len());
        } else {
            assert(term_config_rec(ds, b));
        }
    }


    /// A new ReadIndexResp packet of this step comes from a read kind.
    pub proof fn lemma_new_resp_kind(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, p: LRaftPacket)
        requires
            step_facts(ds, ds_, st),
            ds_.network.contains(p), !ds.network.contains(p), p.msg is ReadIndexResp,
        ensures st.kind is ReadAnswer,
            exists |x: int| 0 <= x < st.sent.len() && p.msg == #[trigger] st.sent[x],
    {
        let x = choose |x: int| 0 <= x < st.sent.len() && p.msg == st.sent[x];
        assert(0 <= x < st.sent.len() && p.msg == st.sent[x]);
        match st.kind {
            StepKind::ReadAnswer { .. } => {},
            StepKind::ReadRequest { .. } => { assert(st.sent.len() == 0); assert(false); },
            StepKind::ReadRecvAck { .. } => { assert(st.sent.len() == 0); assert(false); },
            StepKind::Timeout => { assert(false); },
            StepKind::GrantVote { .. } => { assert(false); },
            StepKind::RejectVote { .. } => { assert(false); },
            StepKind::SendAppend { .. } => { assert(false); },
            StepKind::FollowerHeartbeat { .. } => { assert(false); },
            StepKind::FollowerAppend { .. } => { assert(false); },
            StepKind::RejectAppend { .. } => { assert(false); },
            StepKind::StaleAppend { .. } => { assert(false); },
            StepKind::ShareCommit { .. } => { assert(false); },
            _ => { assert(st.sent.len() == 0); assert(false); },
        }
    }

    /// A new probe (an AppendEntries carrying a read context) of this step
    /// is the stepping leader's append for one of its pending reads.
    pub proof fn lemma_new_probe_kind(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, p: LRaftPacket)
        requires
            step_facts(ds, ds_, st),
            ds_.network.contains(p), !ds.network.contains(p),
            p.msg is AppendEntries, p.msg->AppendEntries_read_ctx != 0,
        ensures ({
            let s = st_s(ds, st);
            &&& st.kind is SendAppend
            &&& s.role is Leader
            &&& p.msg->AppendEntries_term == s.current_term
            &&& read_ctxs(s.pending_reads).contains(p.msg->AppendEntries_read_ctx)
            // an append step moves at most the leader's next_index
            &&& ds_.server_states[st.server_id] == (LState { next_index: ds_.server_states[st.server_id].next_index, sent_len: ds_.server_states[st.server_id].sent_len, ..s })
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let x = choose |x: int| 0 <= x < st.sent.len() && p.msg == st.sent[x];
        match st.kind {
            StepKind::SendAppend { read_ctx, .. } => {
                assert(x == 0);
                assert(p.msg->AppendEntries_read_ctx == read_ctx);
            },
            StepKind::ReadRequest { ctx, tag, read_index, has_origin, origin } => {
                lemma_read_request_sends(s, s_, c, ctx, tag, read_index, has_origin, origin, st.sent, x);
                assert(false);
            },
            StepKind::ReadRecvAck { term, ctx, voter, lo, .. } => {
                lemma_read_recv_ack_sends(s, s_, c, term, ctx, voter, lo, st.sent, x);
                assert(false);
            },
            StepKind::ReadAnswer { ctx } => {
                lemma_read_answer_sends(s, s_, c, ctx, st.sent, x);
                assert(false);
            },
            StepKind::Timeout => { assert(false); },
            StepKind::GrantVote { .. } => { assert(false); },
            StepKind::RejectVote { .. } => { assert(false); },
            StepKind::FollowerHeartbeat { .. } => { assert(false); },
            StepKind::FollowerAppend { .. } => { assert(false); },
            StepKind::RejectAppend { .. } => { assert(false); },
            StepKind::StaleAppend { .. } => { assert(false); },
            StepKind::ShareCommit { .. } => { assert(false); },
            _ => { assert(st.sent.len() == 0); assert(false); },
        }
    }

    // =====================================================================
    // Two facts about a leader that has committed at its own term
    // =====================================================================

    /// Such a leader has recorded that commit: its commit index lies within
    /// term_commit of its term (an older term's record cannot reach an entry
    /// of the current term).
    pub proof fn lemma_leader_commit_recorded(ds: RaftDistributedState, i: int)
        requires
            WellFormedRaftDistributed(ds), 0 <= i < ds.num_servers,
            ds.server_states[i].role is Leader,
            committed_at_current_term(ds.server_states[i]),
            LeadersOwnTermLogs(ds), TermLogsWellFormed(ds), ServerCommitPrefix(ds), LeaderCompletenessGhost(ds),
        ensures ({
            let s = ds.server_states[i];
            let t = s.current_term;
            &&& ds.term_log.dom().contains(t)
            // [S8] the term log is the published prefix of the leader's log, past its commit
            &&& prefix_eq(s.log, ds.term_log[t], ds.term_log[t].len() as int)
            &&& s.commit_index <= ds.term_log[t].len()
            &&& 0 < s.commit_index <= s.log.len()
            &&& s.commit_index <= ds.term_commit[t]
            &&& s.log[s.commit_index - 1].term == t
            &&& s.commit_index <= ds.commit_log.len()
            &&& ds.commit_log[s.commit_index - 1].term == t
        }),
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let ci = s.commit_index;
        assert(ds.term_log.dom().contains(t));
        assert(prefix_eq(s.log, ds.term_log[t], ds.term_log[t].len() as int) && ci <= ds.term_log[t].len());
        assert(prefix_eq(s.log, ds.commit_log, ci));
        assert(ds.commit_log[ci - 1] == s.log[ci - 1]);
        assert(ds.term_log[t][ci - 1] == s.log[ci - 1]);
        let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && t2 <= t && ci <= ds.term_commit[t2];
        if t2 < t {
            assert(prefix_eq(ds.term_log[t], ds.term_log[t2], ds.term_commit[t2]));
            assert(ds.term_log[t][ci - 1] == ds.term_log[t2][ci - 1]);
            assert(ds.term_log[t2][ci - 1].term <= t2);
            assert(false);
        }
    }

    /// When commit_log runs past such a leader's commit index, the term
    /// whose record reached commit_log's length is a later one.
    /// [S7, RaftOR] stated for a read index `r` (an entry of the leader's term at
    /// or above its commit index): raft-rs's case is `r == commit_index`.
    pub proof fn lemma_blocker(ds: RaftDistributedState, i: int, r: int)
        requires
            WellFormedRaftDistributed(ds), 0 <= i < ds.num_servers,
            ds.server_states[i].role is Leader,
            read_index_ok(ds.server_states[i], r),
            LeadersOwnTermLogs(ds), TermLogsWellFormed(ds), ServerCommitPrefix(ds), LeaderCompletenessGhost(ds),
            CommitLogOk(ds),
            ds.commit_log.len() > r,
        ensures ({
            let b = blocker_of(ds, ds.server_states[i]);
            &&& b > ds.server_states[i].current_term
            &&& ds.term_log.dom().contains(b)
            &&& ds.term_commit[b] == ds.commit_log.len()
        }),
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let ci = s.commit_index;
        assert(ds.term_log.dom().contains(t));
        // [S8] the term log is the published prefix of the leader's log
        assert(prefix_eq(s.log, ds.term_log[t], ds.term_log[t].len() as int));
        assert(ds.term_commit[t] <= ci);
        assert(ds.commit_log.len() > ci);
        assert(ds.commit_log.len() > 0);
        assert(exists |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && ds.term_commit[t2] == ds.commit_log.len());
        let b = blocker_of(ds, s);
        assert(ds.term_log.dom().contains(b) && ds.term_commit[b] == ds.commit_log.len());
        if b == t {
            assert(false);
        } else if b < t {
            assert(prefix_eq(ds.term_log[t], ds.term_log[b], ds.term_commit[b]));
            assert(ds.term_log[t][r - 1] == ds.term_log[b][r - 1]);
            assert(ds.term_log[t][r - 1] == s.log[r - 1]);
            assert(ds.term_log[b][r - 1].term <= b);
            assert(false);
        }
    }

    /// [A9] The invariants the read-quorum argument reads (opaque, as
    /// commit_transfer::transfer_inv).
    #[verifier::opaque]
    pub open spec fn read_inv(ds: RaftDistributedState) -> bool {
        &&& WellFormedRaftDistributed(ds)
        &&& transfer_inv(ds)
        &&& ConfCertsOk(ds)
        &&& ConfIndexOk(ds)
        &&& ConfLag(ds)
        &&& LeadersOwnTermLogs(ds)
        &&& ServerCommitPrefix(ds)
    }

    /// [S9] commit_log's legality, out of the folded bundle.
    pub proof fn lemma_read_inv_legal(ds: RaftDistributedState)
        requires read_inv(ds),
        ensures CommitLogLegal(ds),
    {
        reveal(read_inv);
        lemma_commit_log_legal_of(ds);
    }

    pub proof fn lemma_read_inv_from_log_invariants(ds: RaftDistributedState)
        requires WellFormedRaftDistributed(ds), LogInvariants(ds),
        ensures read_inv(ds),
    {
        reveal(read_inv);
        reveal(transfer_inv);
    }

    /// [A9] No quorum of a blocked read's acknowledgers exists: a majority of
    /// the leader's applied configuration, none of whose members is a voter
    /// of the blocker `b` nor in a later certifying quorum within the
    /// snapshot. Adjacent configurations: the blocker's voters meet the
    /// acknowledgers. The blocker's election two or more entries ahead: the
    /// second entry's certificate was made at a term above the leader's (its
    /// quorum meets the acknowledgers), at the leader's term (the leader
    /// holds both entries, against its lag), or below (the leader's election
    /// log holds both, against its recorded lag). The leader two or more
    /// entries ahead: the blocker's election is behind a commit point of a
    /// term below it (lemma_election_behind_commit).
    pub proof fn lemma_blocked_read_no_quorum(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>)
        requires
            read_inv(ds),
            conf_eager_of(ds) ==> election_inv(ds) && ConfCertsOk(ds) && 0 < snap <= ds.term_commit[b],   // [S9]
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Leader,
            ds.term_log.dom().contains(b), b > ds.server_states[i].current_term,
            ds.term_conf_index[b] <= snap <= ds.commit_log.len(),
            forall |w: int| #[trigger] acks.contains(w) ==> ack_ok(ds, ds.server_states[i].current_term, snap, b, w),
            quorum_ok(acks, ds.server_states[i].config, ds.server_states[i].outgoing),
        ensures false,
    {
        if conf_eager_of(ds) {
            lemma_blocked_read_no_quorum_e(ds, i, snap, b, acks);
            return;
        }
        let s = ds.server_states[i];
        let t = s.current_term;
        let kt = s.conf_index;
        let kb = ds.term_conf_index[b];
        lemma_acks_majority(s, acks);
        lemma_read_leader_facts(ds, i);
        if chain_adjacent(ds, kt, kb) {
            lemma_read_adjacent(ds, i, snap, b, acks);
        } else if kt < kb {
            lemma_read_blocker_ahead(ds, i, snap, b, acks);
        } else {
            lemma_read_leader_ahead(ds, i, snap, b, acks);
        }
    }

    /// The leader's configuration facts.
    proof fn lemma_read_leader_facts(ds: RaftDistributedState, i: int)
        requires !conf_eager_of(ds),
            read_inv(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Leader,
            ds.server_states[i].config.len() > 0,
        ensures ({
            let s = ds.server_states[i];
            &&& ds.term_log.dom().contains(s.current_term)
            // [S8] the term log is the published prefix of the leader's log, past its commit
            &&& prefix_eq(s.log, ds.term_log[s.current_term], ds.term_log[s.current_term].len() as int)
            &&& s.commit_index <= ds.term_log[s.current_term].len()
            &&& ds.term_commit[s.current_term] <= s.commit_index
            &&& loaded(s)
            &&& s.config == chain(ds, s.conf_index)
            &&& s.outgoing == chain_out(ds, s.conf_index)
            &&& 0 <= s.conf_index
            &&& ds.term_conf_index[s.current_term] <= s.conf_index <= s.commit_index <= ds.commit_log.len()
            &&& conf_lag_log(s.log, s.conf_index)
            &&& prefix_eq(s.log, ds.commit_log, s.commit_index)
            &&& (s.commit_index > 0 ==> exists |tc: int| #![trigger ds.term_log.dom().contains(tc)]
                    ds.term_log.dom().contains(tc) && tc <= s.current_term && s.commit_index <= ds.term_commit[tc])
        }),
    {
        reveal(read_inv);
        let s = ds.server_states[i];
        assert(conf_srv_ok(init_config_of(ds), false, s));
        assert(loaded(s)) by { if !loaded(s) { assert(s.config == Set::<int>::empty()); } }
        lemma_conf_chain_point(ds, false, s);
    }

    /// The election record of the blocker, unfolded.
    proof fn lemma_read_election_facts(ds: RaftDistributedState, b: int)
        requires !conf_eager_of(ds), read_inv(ds), ds.term_log.dom().contains(b),
        ensures
            0 <= ds.term_conf_index[b] <= ds.commit_log.len(),
            ds.term_config[b] == chain(ds, ds.term_conf_index[b]),
            ds.term_outgoing[b] == chain_out(ds, ds.term_conf_index[b]),
            is_quorum_of(term_voters_q(ds, b), ds.term_config[b], ds.term_outgoing[b]),
    {
        reveal(read_inv);
        reveal(transfer_inv);
        assert(term_config_rec(ds, b));
    }

    /// The acknowledgers among the voters are a quorum of the leader's
    /// configuration (a non-empty one).
    proof fn lemma_acks_majority(s: LState, acks: Set<int>)
        requires quorum_ok(acks, s.config, s.outgoing),
        ensures s.config.len() > 0, is_quorum_of(acks.intersect(voters_of(s)), s.config, s.outgoing),
    {
        lemma_quorum_of_votes(acks, s.config, s.outgoing);
    }

    proof fn lemma_read_adjacent(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>)
        requires !conf_eager_of(ds),
            read_inv(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Leader,
            ds.term_log.dom().contains(b), b > ds.server_states[i].current_term,
            forall |w: int| #[trigger] acks.contains(w) ==> ack_ok(ds, ds.server_states[i].current_term, snap, b, w),
            quorum_ok(acks, ds.server_states[i].config, ds.server_states[i].outgoing),
            chain_adjacent(ds, ds.server_states[i].conf_index, ds.term_conf_index[b]),
        ensures false,
    {
        let s = ds.server_states[i];
        let kt = s.conf_index;
        let kb = ds.term_conf_index[b];
        let cb = ds.term_config[b];
        let vs = ds.term_voters[b];
        let vq = term_voters_q(ds, b);
        let aq = acks.intersect(voters_of(s));
        lemma_acks_majority(s, acks);
        lemma_read_leader_facts(ds, i);
        lemma_read_election_facts(ds, b);
        lemma_read_inv_legal(ds);
        assert(exists |w: int| #![auto] aq.contains(w) && vq.contains(w)) by {
            if kt <= kb {
                lemma_chain_adjacent_configs(ds, kt, kb);
                lemma_adjacent_quorums_meet(chain(ds, kt), chain_out(ds, kt), chain(ds, kb), chain_out(ds, kb), aq, vq);
            } else {
                lemma_chain_adjacent_configs(ds, kb, kt);
                lemma_adjacent_quorums_meet(chain(ds, kb), chain_out(ds, kb), chain(ds, kt), chain_out(ds, kt), vq, aq);
            }
        }
        let w = choose |w: int| #![auto] aq.contains(w) && vq.contains(w);
        assert(acks.contains(w) && vs.contains(w));
        assert(ack_ok(ds, s.current_term, snap, b, w));
    }

    proof fn lemma_read_blocker_ahead(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>)
        requires !conf_eager_of(ds),
            read_inv(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Leader,
            ds.term_log.dom().contains(b), b > ds.server_states[i].current_term,
            ds.term_conf_index[b] <= snap <= ds.commit_log.len(),
            forall |w: int| #[trigger] acks.contains(w) ==> ack_ok(ds, ds.server_states[i].current_term, snap, b, w),
            quorum_ok(acks, ds.server_states[i].config, ds.server_states[i].outgoing),
            !chain_adjacent(ds, ds.server_states[i].conf_index, ds.term_conf_index[b]),
            ds.server_states[i].conf_index < ds.term_conf_index[b],
        ensures false,
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let kt = s.conf_index;
        let kb = ds.term_conf_index[b];
        lemma_acks_majority(s, acks);
        lemma_read_leader_facts(ds, i);
        lemma_not_adjacent_two_entries(ds, kt, kb);
        lemma_first_two_conf_entries(ds, kt, kb);
        let j1 = first_conf_entry_after(ds.commit_log, kt, kb);
        let j2 = first_conf_entry_after(ds.commit_log, j1, kb);
        assert(j2 <= snap);
        // the certificate of j2
        let cert = ds.conf_certs[j2];
        let tf = cert.term;
        assert(conf_cert_rec(ds, j2)) by { reveal(read_inv); }
        assert(cert_ok(ds, tf, j2, cert));
        lemma_cert_entries(ds, tf, j2, cert, j1);
        let kc = cert.conf_index;
        let nc = cert.commit;
        assert(chain_adjacent(ds, kt, kc)) by {
            assert forall |a: int, c2: int| #![trigger is_conf_entry(ds.commit_log, a), is_conf_entry(ds.commit_log, c2)]
                kt < a < c2 <= kc implies !(is_conf_entry(ds.commit_log, a) && is_conf_entry(ds.commit_log, c2)) by {
                if is_conf_entry(ds.commit_log, a) && is_conf_entry(ds.commit_log, c2) {
                    assert(a == j1) by { if a < j1 { assert(!is_conf_entry(ds.commit_log, a)); } else if a > j1 { assert(a < j2); assert(!is_conf_entry(ds.commit_log, a)); } }
                    assert(c2 == j1) by { if c2 < j1 { assert(!is_conf_entry(ds.commit_log, c2)); } else if c2 > j1 { assert(c2 < j2); assert(!is_conf_entry(ds.commit_log, c2)); } }
                }
            }
        }
        if tf > t {
            // the certifying quorum meets the acknowledgers
            assert(0 <= kt <= kc <= ds.commit_log.len());
            lemma_read_inv_legal(ds);
            lemma_chain_adjacent_configs(ds, kt, kc);
            let aq = acks.intersect(voters_of(s));
            lemma_adjacent_quorums_meet(chain(ds, kt), chain_out(ds, kt), chain(ds, kc), chain_out(ds, kc), aq, cert.quorum);
            let w = choose |w: int| #![auto] aq.contains(w) && cert.quorum.contains(w);
            assert(acks.contains(w));
            assert(ack_ok(ds, t, snap, b, w));
            assert(!ds.conf_certs[j2].quorum.contains(w));
        } else if tf == t {
            // the leader committed j2 itself: both entries are in its log
            assert(nc <= ds.term_commit[t] <= s.commit_index);
            assert(is_conf_entry(s.log, j1) && is_conf_entry(s.log, j2));
            assert(conf_lag_log(s.log, kt));
            assert(kt >= j1);
        } else {
            // an earlier term committed j2: the leader's election log holds both
            assert(transfer_inv(ds)) by { reveal(read_inv); }
            lemma_cert_ok_transfer_pre(ds, tf, j2, cert, t);
            assert forall |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                ds.term_log.dom().contains(t2) && tf < t2 && t2 < t
                implies prefix_eq(ds.term_log[t2], ds.term_log[tf], nc) by
            {
                lemma_cert_ok_transfer_pre(ds, tf, j2, cert, t2);
                lemma_term_nonneg(ds, t2);
                lemma_commit_transfer(ds, tf, nc, cert.quorum, kc, t2);
            }
            lemma_term_nonneg(ds, t);
            lemma_commit_transfer(ds, tf, nc, cert.quorum, kc, t);
            assert(ds.term_conf_index[t] <= kt < j1);
            lemma_election_log_two_entries_contra(ds, tf, nc, j1, j2, t);
        }
    }

    #[verifier::spinoff_prover]   // [S3'] isolated: at the resource limit's edge as the spec's context changes
    proof fn lemma_read_leader_ahead(ds: RaftDistributedState, i: int, snap: int, b: int, acks: Set<int>)
        requires !conf_eager_of(ds),
            read_inv(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Leader,
            ds.term_log.dom().contains(b), b > ds.server_states[i].current_term,
            quorum_ok(acks, ds.server_states[i].config, ds.server_states[i].outgoing),
            !chain_adjacent(ds, ds.server_states[i].conf_index, ds.term_conf_index[b]),
            ds.server_states[i].conf_index > ds.term_conf_index[b],
        ensures false,
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let kt = s.conf_index;
        let kb = ds.term_conf_index[b];
        lemma_acks_majority(s, acks);
        lemma_read_leader_facts(ds, i);
        assert(0 <= kb) by { reveal(read_inv); reveal(transfer_inv); assert(term_config_rec(ds, b)); }
        assert(!chain_adjacent(ds, kb, kt));
        lemma_not_adjacent_two_entries(ds, kb, kt);
        lemma_first_two_conf_entries(ds, kb, kt);
        let j1 = first_conf_entry_after(ds.commit_log, kb, kt);
        let j2 = first_conf_entry_after(ds.commit_log, j1, kt);
        // the leader's committed prefix was committed by a term at or below t
        assert(j2 <= kt <= s.commit_index);
        assert(s.commit_index > 0);
        let tc = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
            ds.term_log.dom().contains(tc) && tc <= s.current_term && s.commit_index <= ds.term_commit[tc];
        assert(j2 <= ds.term_commit[tc]);
        assert(transfer_inv(ds)) by { reveal(read_inv); }
        lemma_term_nonneg(ds, b);
        lemma_election_behind_commit(ds, tc, j1, j2, b);
    }

    // =====================================================================
    // ReadsWellFormed
    // =====================================================================

    /// A well-formed pending read stays well formed when the records grow.
    proof fn lemma_pending_read_ok_monotone(ds: RaftDistributedState, ds_: RaftDistributedState, i: int, s: LState, s_: LState, j: int)
        requires
            pending_read_ok(ds, i, s, j),
            0 <= j < s.pending_reads.len(),
            s_.pending_reads == s.pending_reads, s_.served_ctxs == s.served_ctxs, s_.current_term == s.current_term,
            ds.term_log.dom().contains(s.current_term),
            ds_.term_log.dom().contains(s.current_term),
            prefix_eq(ds_.term_log[s.current_term], ds.term_log[s.current_term], ds.term_log[s.current_term].len() as int),
            ds_.term_commit[s.current_term] >= ds.term_commit[s.current_term],
            prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int), // [S8]
            ds_.num_servers == ds.num_servers,
            ds_.read_snaps.dom().contains((i, s.pending_reads[j].ctx)),
            ds_.read_blocker.dom().contains((i, s.pending_reads[j].ctx)),
        ensures pending_read_ok(ds_, i, s_, j),
    {
        let r = s.pending_reads[j];
        let t = s.current_term;
        if r.has_origin { assert(ds_.commit_log[r.read_index - 1] == ds.commit_log[r.read_index - 1]); }
    }

    /// The term-record facts of a leader's term across a step.
    proof fn lemma_leader_term_records(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires step_facts(ds, ds_, st), ds.term_log.dom().contains(t),
        ensures
            ds_.term_log.dom().contains(t),
            prefix_eq(ds_.term_log[t], ds.term_log[t], ds.term_log[t].len() as int),
            ds_.term_commit[t] >= ds.term_commit[t],
            ds_.term_voters[t] == ds.term_voters[t],
            ds_.term_leader[t] == ds.term_leader[t],
            ds_.term_conf_index[t] == ds.term_conf_index[t],
            ds_.commit_log.len() >= ds.commit_log.len(),
            prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int), // [S8]
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        assert(ghost_step(ds, ds_, st.server_id, s, s_, c, st.sent));
        if became_leader(s, s_) {
            assert(!ds.term_log.dom().contains(s_.current_term));
        }
    }

    proof fn lemma_wf_read_request(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds), TermLogsWellFormed(ds), ServerCommitPrefix(ds), LeaderCompletenessGhost(ds),
            ReadsWellFormed(ds),
            st.kind is ReadRequest,
            0 <= j < ds_.server_states[st.server_id].pending_reads.len(),
        ensures pending_read_ok(ds_, st.server_id, ds_.server_states[st.server_id], j),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let t = s.current_term;
        let ctx = st.kind->ReadRequest_ctx;
        lemma_read_request_facts(ds, ds_, st);
        let req = LReadReq {
            ctx: ctx, tag: st.kind->ReadRequest_tag, read_index: st.kind->ReadRequest_read_index, has_origin: st.kind->ReadRequest_has_origin,
            origin: st.kind->ReadRequest_origin, acks: Set::<int>::empty().insert(sid),
        };
        let reads = s.pending_reads.push(req);
        let ri = st.kind->ReadRequest_read_index;
        assert(ds.term_log.dom().contains(t));
        if st.kind->ReadRequest_has_origin { lemma_leader_commit_recorded(ds, sid); }
        lemma_leader_term_records(ds, ds_, st, t);
        let n = s.pending_reads.len() as int;
        assert(s_.pending_reads == reads);
        assert(queued_read(s, s_) == Some(ctx));
        assert(ghost_step(ds, ds_, sid, s, s_, c, st.sent));
        assert(ds_.read_snaps == ds.read_snaps.insert((sid, ctx), ds.commit_log.len() as int));
        assert(ds_.read_blocker == ds.read_blocker.insert((sid, ctx), blocker_of(ds, s)));
        if j < n {
            assert(reads[j] == s.pending_reads[j]);
            assert(pending_read_ok(ds, sid, s, j));
            let r = s.pending_reads[j];
            if r.has_origin { assert(ds_.commit_log[r.read_index - 1] == ds.commit_log[r.read_index - 1]); }
            assert forall |j2: int| #![trigger s_.pending_reads[j2]]
                0 <= j2 < s_.pending_reads.len() && j2 != j implies s_.pending_reads[j2].ctx != r.ctx by {
                if j2 < n { assert(s.pending_reads[j2].ctx != r.ctx); } else { assert(r.ctx != ctx); }
            }
        } else {
            assert(s_.pending_reads[j] == req);
            assert(read_index_ok(s, ri));
            if st.kind->ReadRequest_has_origin {
                // [S7, S8] a forwarded read's index is the commit index: a committed entry
                // of the leader's term, which the committed log keeps
                assert(ri == s.commit_index);
                assert(ri <= ds.term_commit[t] && ri <= ds.commit_log.len() && ds.commit_log[ri - 1].term == t);
                assert(ds_.commit_log[ri - 1] == ds.commit_log[ri - 1]);
            }
            assert forall |w: int| #[trigger] req.acks.contains(w) implies 0 <= w < ds.num_servers by {
                assert(w == sid);
            }
        }
    }

    proof fn lemma_wf_read_recv_ack(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            step_facts(ds, ds_, st), LeadersOwnTermLogs(ds), ReadsWellFormed(ds),
            st.kind is ReadRecvAck,
            0 <= j < ds_.server_states[st.server_id].pending_reads.len(),
        ensures pending_read_ok(ds_, st.server_id, ds_.server_states[st.server_id], j),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let t = s.current_term;
        let ctx = st.kind->ReadRecvAck_ctx;
        let voter = st.kind->ReadRecvAck_voter;
        let lo = st.kind->ReadRecvAck_lo;
        lemma_read_recv_ack_facts(ds, ds_, st);
        let reads = read_acked_range(s.pending_reads, lo, read_pos(s.pending_reads, ctx), voter);
        lemma_read_acked_shape(s.pending_reads, lo, read_pos(s.pending_reads, ctx), voter);
        lemma_leader_term_records(ds, ds_, st, t);
        assert(queued_read(s, s_) is None);
        assert(ghost_step(ds, ds_, sid, s, s_, c, st.sent));
        assert(ds_.read_snaps == ds.read_snaps);
        assert(ds_.read_blocker == ds.read_blocker);
        assert(s_.pending_reads[j] == reads[j]);
        assert(pending_read_ok(ds, sid, s, j));
        let r0 = s.pending_reads[j];
        let r = s_.pending_reads[j];
        assert(r.ctx == r0.ctx && r.read_index == r0.read_index);
        if r.has_origin { assert(ds_.commit_log[r.read_index - 1] == ds.commit_log[r.read_index - 1]); } // [S8]
        assert forall |w: int| #[trigger] r.acks.contains(w) implies 0 <= w < ds.num_servers by {
            if r0.acks.contains(w) {} else { assert(w == voter); }
        }
        assert forall |j2: int| #![trigger s_.pending_reads[j2]]
            0 <= j2 < s_.pending_reads.len() && j2 != j implies s_.pending_reads[j2].ctx != r.ctx by {
            assert(s_.pending_reads[j2] == reads[j2]);
            assert(s.pending_reads[j2].ctx != r0.ctx);
        }
    }

    proof fn lemma_wf_read_answer(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            step_facts(ds, ds_, st), LeadersOwnTermLogs(ds), ReadsWellFormed(ds),
            st.kind is ReadAnswer,
            0 <= j < ds_.server_states[st.server_id].pending_reads.len(),
        ensures pending_read_ok(ds_, st.server_id, ds_.server_states[st.server_id], j),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let t = s.current_term;
        let ctx = st.kind->ReadAnswer_ctx;
        lemma_read_answer_facts(ds, ds_, st);
        let reads = s.pending_reads;
        let k = read_pos(reads, ctx);
        lemma_leader_term_records(ds, ds_, st, t);
        assert(queued_read(s, s_) is None);
        assert(ghost_step(ds, ds_, sid, s, s_, c, st.sent));
        assert(ds_.read_snaps == ds.read_snaps);
        assert(ds_.read_blocker == ds.read_blocker);
        // the position of this entry in the pre-state queue
        let jj = j + k + 1;
        assert(0 <= jj < reads.len());
        assert(s_.pending_reads[j] == reads[jj]);
        assert(pending_read_ok(ds, sid, s, jj));
        let r = s_.pending_reads[j];
        if r.has_origin { assert(ds_.commit_log[r.read_index - 1] == ds.commit_log[r.read_index - 1]); } // [S8]
        assert forall |j2: int| #![trigger s_.pending_reads[j2]]
            0 <= j2 < s_.pending_reads.len() && j2 != j implies s_.pending_reads[j2].ctx != r.ctx by {
            assert(s_.pending_reads[j2] == reads[j2 + k + 1]);
            assert(reads[j2 + k + 1].ctx != r.ctx);
        }
        assert(s_.served_ctxs == s.served_ctxs.union(read_ctxs(reads.take(k + 1))));
        lemma_read_ctxs_split(reads, k + 1, r.ctx);
        if read_ctxs(reads.take(k + 1)).contains(r.ctx) {
            let y = choose |y: int| 0 <= y < k + 1 && (#[trigger] reads[y]).ctx == r.ctx;
            assert(y != jj);
            assert(false);
        }
    }

    pub proof fn lemma_reads_well_formed_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds), TermLogsWellFormed(ds), ServerCommitPrefix(ds), LeaderCompletenessGhost(ds),
            ReadsWellFormed(ds),
        ensures ReadsWellFormed(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        lemma_read_frame(ds, ds_, st);
        assert forall |i: int, j: int| #![trigger ds_.server_states[i].pending_reads[j]]
            0 <= i < ds_.num_servers && ds_.server_states[i].role is Leader
            && 0 <= j < ds_.server_states[i].pending_reads.len()
            implies pending_read_ok(ds_, i, ds_.server_states[i], j) by {
            let si = ds_.server_states[i];
            if i != sid {
                assert(si == ds.server_states[i]);
                assert(pending_read_ok(ds, i, si, j));
                lemma_records_persist(ds, ds_, st, (i, si.pending_reads[j].ctx));
                lemma_leader_term_records(ds, ds_, st, si.current_term);
                lemma_pending_read_ok_monotone(ds, ds_, i, si, si, j);
            } else if st.kind is ReadRequest {
                lemma_wf_read_request(ds, ds_, st, j);
            } else if st.kind is ReadRecvAck {
                lemma_wf_read_recv_ack(ds, ds_, st, j);
            } else if st.kind is ReadAnswer {
                lemma_wf_read_answer(ds, ds_, st, j);
            } else if read_kept(s, s_) {
                assert(s.role is Leader);
                assert(pending_read_ok(ds, sid, s, j));
                lemma_records_persist(ds, ds_, st, (sid, s.pending_reads[j].ctx));
                lemma_leader_term_records(ds, ds_, st, s.current_term);
                lemma_pending_read_ok_monotone(ds, ds_, sid, s, s_, j);
            } else {
                assert(read_cleared(s_));
                assert(false);
            }
        }
    }

    // =====================================================================
    // ReadsBlocked
    // =====================================================================

    /// The blocked clause of a read persists when the queue it reads is the
    /// same (or the pre-state's, position by position) and the network only
    /// gained the stepping server's echo.
    proof fn lemma_blocked_persists(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, i: int, s: LState, s_: LState, j: int)
        requires
            read_eager_pre(ds), // [S9]
            step_facts(ds, ds_, st), TermVotersOk(ds), VoteLogsOk(ds),
            ConfCertsOk(ds), ResponsesAgree(ds), LeadersOwnTermLogs(ds),
            read_blocked(ds, i, s, j),
            0 <= j < s.pending_reads.len(),
            s_.pending_reads == s.pending_reads, s_.current_term == s.current_term,
            ds_.read_blocker[(i, s.pending_reads[j].ctx)] == ds.read_blocker[(i, s.pending_reads[j].ctx)],
            ds_.read_snaps[(i, s.pending_reads[j].ctx)] == ds.read_snaps[(i, s.pending_reads[j].ctx)],
        ensures read_blocked(ds_, i, s_, j),
    {
        let r = s.pending_reads[j];
        let b = ds.read_blocker[(i, r.ctx)];
        let snap = ds.read_snaps[(i, r.ctx)];
        lemma_leader_term_records(ds, ds_, st, b);
        assert forall |m: int, w: int| #![trigger s_.pending_reads[m].acks.contains(w)]
            j <= m < s_.pending_reads.len() && s_.pending_reads[m].acks.contains(w)
            implies ack_ok(ds_, s_.current_term, snap, b, w) by {
            lemma_ack_ok_persists(ds, ds_, st, s.current_term, snap, b, w);
        }
        assert forall |p: LRaftPacket, m: int| #![trigger ds_.network.contains(p), s_.pending_reads[m]]
            ds_.network.contains(p) && j <= m < s_.pending_reads.len()
            && p.msg is AppendResponse
            && p.msg->AppendResponse_read_ctx != 0
            && p.msg->AppendResponse_term == s_.current_term
            && p.msg->AppendResponse_read_ctx == s_.pending_reads[m].ctx
            implies ack_ok(ds_, s_.current_term, snap, b, p.msg->AppendResponse_follower) by {
            if ds.network.contains(p) {
                lemma_ack_ok_persists(ds, ds_, st, s.current_term, snap, b, p.msg->AppendResponse_follower);
            } else {
                lemma_new_ack_ok(ds, ds_, st, p, snap, b);
                lemma_ack_ok_persists(ds, ds_, st, s.current_term, snap, b, p.msg->AppendResponse_follower);
            }
        }
    }

    /// No echo of a fresh context is in flight: an echo answers a probe, a
    /// probe of a term's leader names a pending or retired context (both
    /// ride the append messages, told apart by a non-zero context).
    proof fn lemma_fresh_ctx_no_ack(ds: RaftDistributedState, i: int, ctx: int)
        requires
            WellFormedRaftDistributed(ds), LeadersOwnTermLogs(ds), ReadProbesOk(ds), ReadAcksOk(ds),
            0 <= i < ds.num_servers, ds.server_states[i].role is Leader,
            !read_ctxs(ds.server_states[i].pending_reads).contains(ctx),
            !ds.server_states[i].served_ctxs.contains(ctx),
        ensures forall |p: LRaftPacket| #![trigger ds.network.contains(p)]
            ds.network.contains(p) && p.msg is AppendResponse && p.msg->AppendResponse_read_ctx != 0 && p.msg->AppendResponse_term == ds.server_states[i].current_term
            ==> p.msg->AppendResponse_read_ctx != ctx,
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        assert forall |p: LRaftPacket| #![trigger ds.network.contains(p)]
            ds.network.contains(p) && p.msg is AppendResponse && p.msg->AppendResponse_read_ctx != 0 && p.msg->AppendResponse_term == t
            implies p.msg->AppendResponse_read_ctx != ctx by {
            if p.msg->AppendResponse_read_ctx == ctx {
                let q = choose |q: LRaftPacket| #![trigger ds.network.contains(q)]
                    ds.network.contains(q) && q.msg is AppendEntries && q.msg->AppendEntries_term == t && q.msg->AppendEntries_read_ctx == ctx;
                assert(ds.term_log.dom().contains(t));
                assert(ds.term_leader[t] == i);
                assert(false);
            }
        }
    }

    /// A read request that leaves a non-empty queue queued its read: the
    /// step's shape, as the blocked-read induction reads it.
    proof fn lemma_read_request_queued(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), ReadsWellFormed(ds),
            st.kind is ReadRequest,
            ds_.server_states[st.server_id].pending_reads.len() > 0,
        ensures ({
            let s = st_s(ds, st);
            let s_ = ds_.server_states[st.server_id];
            let ctx = st.kind->ReadRequest_ctx;
            let req = LReadReq {
                ctx: ctx, tag: st.kind->ReadRequest_tag, read_index: st.kind->ReadRequest_read_index, has_origin: st.kind->ReadRequest_has_origin,
                origin: st.kind->ReadRequest_origin, acks: Set::<int>::empty().insert(st.server_id),
            };
            &&& s.role is Leader
            &&& read_index_ok(s, st.kind->ReadRequest_read_index)
            &&& (st.kind->ReadRequest_has_origin ==> st.kind->ReadRequest_read_index == s.commit_index)
            &&& s_.current_term == s.current_term
            &&& s_.pending_reads == s.pending_reads.push(req)
            &&& s_.served_ctxs == s.served_ctxs
            &&& !read_ctxs(s.pending_reads).contains(ctx)
            &&& !s.served_ctxs.contains(ctx)
            &&& (forall |j: int| #![trigger s.pending_reads[j]] 0 <= j < s.pending_reads.len() ==> s.pending_reads[j].ctx != ctx)
            &&& st.sent == Seq::<LRaftMessage>::empty()
            &&& (forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) ==> ds.network.contains(p))
            &&& ds_.read_snaps == ds.read_snaps.insert((st.server_id, ctx), ds.commit_log.len() as int)
            &&& ds_.read_blocker == ds.read_blocker.insert((st.server_id, ctx), blocker_of(ds, s))
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let ctx = st.kind->ReadRequest_ctx;
        lemma_read_request_facts(ds, ds_, st);
        let req = LReadReq {
            ctx: ctx, tag: st.kind->ReadRequest_tag, read_index: st.kind->ReadRequest_read_index, has_origin: st.kind->ReadRequest_has_origin,
            origin: st.kind->ReadRequest_origin, acks: Set::<int>::empty().insert(sid),
        };
        let reads = s.pending_reads.push(req);
        let n = s.pending_reads.len() as int;
        assert(queued_read(s, s_) == Some(ctx));
        assert(ghost_step(ds, ds_, sid, s, s_, c, st.sent));
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) implies ds.network.contains(p) by {
            if !ds.network.contains(p) {
                let x = choose |x: int| 0 <= x < st.sent.len() && p.msg == st.sent[x];
                assert(false);
            }
        }
    }

    /// The reads already queued before a request: their blocked clause
    /// extends to the new last read (acknowledged by the leader alone, whose
    /// term is below any blocker; no echo of a fresh context is in flight).
    proof fn lemma_blocked_read_request_old(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            read_eager_pre(ds), // [S9]
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds), TermVotersOk(ds), VoteLogsOk(ds), ConfCertsOk(ds), ResponsesAgree(ds),
            ReadsWellFormed(ds), ReadsBlocked(ds), ReadProbesOk(ds), ReadAcksOk(ds),
            st.kind is ReadRequest,
            0 <= j < st_s(ds, st).pending_reads.len(),
            ds_.server_states[st.server_id].pending_reads.len() > 0,
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            ||| ds_.read_snaps[(st.server_id, s_.pending_reads[j].ctx)] <= s_.pending_reads[j].read_index
            ||| read_blocked(ds_, st.server_id, s_, j)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let ctx = st.kind->ReadRequest_ctx;
        let n = s.pending_reads.len() as int;
        lemma_read_request_queued(ds, ds_, st);
        lemma_fresh_ctx_no_ack(ds, sid, ctx);
        let r = s.pending_reads[j];
        assert(s_.pending_reads[j] == r);
        assert(r.ctx != ctx);
        assert(ds_.read_snaps[(sid, r.ctx)] == ds.read_snaps[(sid, r.ctx)]);
        assert(ds_.read_blocker[(sid, r.ctx)] == ds.read_blocker[(sid, r.ctx)]);
        if ds.read_snaps[(sid, r.ctx)] <= r.read_index {
        } else {
            assert(read_blocked(ds, sid, s, j));
            let b = ds.read_blocker[(sid, r.ctx)];
            let snap = ds.read_snaps[(sid, r.ctx)];
            lemma_leader_term_records(ds, ds_, st, b);
            lemma_server_ack_ok(ds, sid, snap, b);
            assert forall |m: int, w: int| #![trigger s_.pending_reads[m].acks.contains(w)]
                j <= m < s_.pending_reads.len() && s_.pending_reads[m].acks.contains(w)
                implies ack_ok(ds_, s_.current_term, snap, b, w) by {
                if m < n {
                    assert(s.pending_reads[m].acks.contains(w));
                } else {
                    assert(w == sid);
                }
                lemma_ack_ok_persists(ds, ds_, st, s.current_term, snap, b, w);
            }
            assert forall |p: LRaftPacket, m: int| #![trigger ds_.network.contains(p), s_.pending_reads[m]]
                ds_.network.contains(p) && j <= m < s_.pending_reads.len()
                && p.msg is AppendResponse
                && p.msg->AppendResponse_read_ctx != 0
                && p.msg->AppendResponse_term == s_.current_term
                && p.msg->AppendResponse_read_ctx == s_.pending_reads[m].ctx
                implies ack_ok(ds_, s_.current_term, snap, b, p.msg->AppendResponse_follower) by {
                assert(ds.network.contains(p));
                if m < n {
                    assert(s.pending_reads[m] == s_.pending_reads[m]);
                    lemma_ack_ok_persists(ds, ds_, st, s.current_term, snap, b, p.msg->AppendResponse_follower);
                } else {
                    assert(p.msg->AppendResponse_read_ctx == ctx);
                    assert(false);
                }
            }
            assert(read_blocked(ds_, sid, s_, j));
        }
    }

    /// The read just queued: its snapshot is covered, or its blocker (the
    /// term whose commit record ran past the read index) is a later led
    /// term that the leader alone has not voted in.
    proof fn lemma_blocked_read_request_new(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            read_eager_pre(ds), // [S9]
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds), TermLogsWellFormed(ds), ServerCommitPrefix(ds), LeaderCompletenessGhost(ds),
            CommitLogOk(ds), TermVotersOk(ds), VoteLogsOk(ds), ConfCertsOk(ds), ResponsesAgree(ds), TermConfigOk(ds),
            ReadsWellFormed(ds), ReadProbesOk(ds), ReadAcksOk(ds),
            st.kind is ReadRequest,
            ds_.server_states[st.server_id].pending_reads.len() > 0,
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            let j = s_.pending_reads.len() - 1;
            ||| ds_.read_snaps[(st.server_id, s_.pending_reads[j].ctx)] <= s_.pending_reads[j].read_index
            ||| read_blocked(ds_, st.server_id, s_, j)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let ctx = st.kind->ReadRequest_ctx;
        let n = s.pending_reads.len() as int;
        lemma_read_request_queued(ds, ds_, st);
        lemma_fresh_ctx_no_ack(ds, sid, ctx);
        let j = n;
        let ri = st.kind->ReadRequest_read_index;
        assert(s_.pending_reads[j].ctx == ctx);
        assert(s_.pending_reads[j].read_index == ri);
        assert(ds_.read_snaps[(sid, ctx)] == ds.commit_log.len());
        assert(ds_.read_blocker[(sid, ctx)] == blocker_of(ds, s));
        if ds.commit_log.len() <= ri {
        } else {
            lemma_blocker(ds, sid, ri);
            let b = blocker_of(ds, s);
            let snap = ds.commit_log.len() as int;
            lemma_leader_term_records(ds, ds_, st, b);
            lemma_election_point_committed(ds, b);
            assert(ds_.commit_log == ds.commit_log);
            lemma_server_ack_ok(ds, sid, snap, b);
            assert forall |m: int, w: int| #![trigger s_.pending_reads[m].acks.contains(w)]
                j <= m < s_.pending_reads.len() && s_.pending_reads[m].acks.contains(w)
                implies ack_ok(ds_, s_.current_term, snap, b, w) by {
                assert(m == n);
                assert(w == sid);
                lemma_ack_ok_persists(ds, ds_, st, s.current_term, snap, b, w);
            }
            assert forall |p: LRaftPacket, m: int| #![trigger ds_.network.contains(p), s_.pending_reads[m]]
                ds_.network.contains(p) && j <= m < s_.pending_reads.len()
                && p.msg is AppendResponse
                && p.msg->AppendResponse_read_ctx != 0
                && p.msg->AppendResponse_term == s_.current_term
                && p.msg->AppendResponse_read_ctx == s_.pending_reads[m].ctx
                implies ack_ok(ds_, s_.current_term, snap, b, p.msg->AppendResponse_follower) by {
                assert(ds.network.contains(p));
                assert(m == n);
                assert(p.msg->AppendResponse_read_ctx == ctx);
                assert(false);
            }
            assert(read_blocked(ds_, sid, s_, j));
        }
    }

    proof fn lemma_blocked_read_request(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            read_eager_pre(ds), // [S9]
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds), TermLogsWellFormed(ds), ServerCommitPrefix(ds), LeaderCompletenessGhost(ds),
            CommitLogOk(ds), TermVotersOk(ds), VoteLogsOk(ds), ConfCertsOk(ds), ResponsesAgree(ds), TermConfigOk(ds),
            ReadsWellFormed(ds), ReadsBlocked(ds), ReadProbesOk(ds), ReadAcksOk(ds),
            st.kind is ReadRequest,
            0 <= j < ds_.server_states[st.server_id].pending_reads.len(),
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            ||| ds_.read_snaps[(st.server_id, s_.pending_reads[j].ctx)] <= s_.pending_reads[j].read_index
            ||| read_blocked(ds_, st.server_id, s_, j)
        }),
    {
        let s = st_s(ds, st);
        if j < s.pending_reads.len() {
            lemma_blocked_read_request_old(ds, ds_, st, j);
        } else {
            lemma_blocked_read_request_len(ds, ds_, st, j);
            lemma_blocked_read_request_new(ds, ds_, st);
        }
    }

    /// The queued read is the last one.
    proof fn lemma_blocked_read_request_len(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            step_facts(ds, ds_, st), ReadsWellFormed(ds), st.kind is ReadRequest,
            0 <= j < ds_.server_states[st.server_id].pending_reads.len(),
            j >= st_s(ds, st).pending_reads.len(),
        ensures j == ds_.server_states[st.server_id].pending_reads.len() - 1,
    {
        lemma_read_request_queued(ds, ds_, st);
    }

    /// The shape of a counted echo, as the blocked-read induction reads it:
    /// the post-queue is the acknowledged pre-queue (a suffix of it once a
    /// quorum settled), the records are unchanged, the new packets are read
    /// answers.
    proof fn lemma_read_recv_ack_shape(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), ReadsWellFormed(ds), st.kind is ReadRecvAck,
        ensures ({
            let s = st_s(ds, st);
            let s_ = ds_.server_states[st.server_id];
            let c = st_c(ds, st);
            let ctx = st.kind->ReadRecvAck_ctx;
            let voter = st.kind->ReadRecvAck_voter;
            let lo = st.kind->ReadRecvAck_lo;
        let lo = st.kind->ReadRecvAck_lo;
            let reads = read_acked_range(s.pending_reads, lo, read_pos(s.pending_reads, ctx), voter);
            let shift: int = 0;
            &&& s.role is Leader
            &&& s_.current_term == s.current_term
            &&& 0 <= voter < ds.num_servers
            &&& 0 <= read_pos(s.pending_reads, ctx) < s.pending_reads.len()
            &&& s.pending_reads[read_pos(s.pending_reads, ctx)].ctx == ctx
            &&& ds.network.contains(st.kind->ReadRecvAck_pkt)
            &&& ctx != 0
            &&& st.kind->ReadRecvAck_pkt.msg is AppendResponse
            &&& st.kind->ReadRecvAck_pkt.msg->AppendResponse_term == s.current_term
            &&& st.kind->ReadRecvAck_pkt.msg->AppendResponse_read_ctx == ctx
            &&& st.kind->ReadRecvAck_pkt.msg->AppendResponse_follower == voter
            &&& 0 <= shift
            &&& s_.pending_reads.len() + shift == s.pending_reads.len()
            &&& (forall |m: int| #![trigger s_.pending_reads[m]] 0 <= m < s_.pending_reads.len() ==> {
                    let r = s_.pending_reads[m];
                    let r0 = s.pending_reads[m + shift];
                    &&& r.ctx == r0.ctx
                    &&& r.read_index == r0.read_index
                    &&& r.acks == (if lo <= m + shift <= read_pos(s.pending_reads, ctx) { r0.acks.insert(voter) } else { r0.acks })
                })
            &&& ds_.read_snaps == ds.read_snaps
            &&& ds_.read_blocker == ds.read_blocker
            &&& (forall |p: LRaftPacket| #![trigger ds_.network.contains(p)]
                    ds_.network.contains(p) && !ds.network.contains(p) ==> p.msg is ReadIndexResp)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let t = s.current_term;
        let ctx = st.kind->ReadRecvAck_ctx;
        let voter = st.kind->ReadRecvAck_voter;
        let lo = st.kind->ReadRecvAck_lo;
        lemma_read_recv_ack_facts(ds, ds_, st);
        let reads = read_acked_range(s.pending_reads, lo, read_pos(s.pending_reads, ctx), voter);
        lemma_read_acked_shape(s.pending_reads, lo, read_pos(s.pending_reads, ctx), voter);
        assert(queued_read(s, s_) is None);
        assert(ghost_step(ds, ds_, sid, s, s_, c, st.sent));
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)]
            ds_.network.contains(p) && !ds.network.contains(p) implies p.msg is ReadIndexResp by {
            let x = choose |x: int| 0 <= x < st.sent.len() && p.msg == st.sent[x];
            lemma_read_recv_ack_sends(s, s_, c, t, ctx, voter, lo, st.sent, x);
        }
        let shift: int = 0;
        assert forall |m: int| #![trigger s_.pending_reads[m]] 0 <= m < s_.pending_reads.len() implies {
            let r = s_.pending_reads[m];
            let r0 = s.pending_reads[m + shift];
            &&& r.ctx == r0.ctx
            &&& r.read_index == r0.read_index
            &&& r.acks == (if lo <= m + shift <= read_pos(s.pending_reads, ctx) { r0.acks.insert(voter) } else { r0.acks })
        } by {
            assert(s_.pending_reads[m] == reads[m + shift]);
        }
    }

    proof fn lemma_blocked_read_recv_ack(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            read_eager_pre(ds), // [S9]
            step_facts(ds, ds_, st), TermVotersOk(ds), VoteLogsOk(ds), ConfCertsOk(ds),
            ReadsWellFormed(ds), ReadsBlocked(ds),
            st.kind is ReadRecvAck,
            0 <= j < ds_.server_states[st.server_id].pending_reads.len(),
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            ||| ds_.read_snaps[(st.server_id, s_.pending_reads[j].ctx)] <= s_.pending_reads[j].read_index
            ||| read_blocked(ds_, st.server_id, s_, j)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let ctx = st.kind->ReadRecvAck_ctx;
        let voter = st.kind->ReadRecvAck_voter;
        let lo = st.kind->ReadRecvAck_lo;
        let pkt = st.kind->ReadRecvAck_pkt;
        lemma_read_recv_ack_shape(ds, ds_, st);
        let reads = read_acked_range(s.pending_reads, lo, read_pos(s.pending_reads, ctx), voter);
        let shift: int = 0;
        let jj = j + shift;
        let r0 = s.pending_reads[jj];
        let r = s_.pending_reads[j];
        assert(r.ctx == r0.ctx && r.read_index == r0.read_index);
        if ds.read_snaps[(sid, r0.ctx)] <= r0.read_index {
        } else {
            assert(read_blocked(ds, sid, s, jj));
            let b = ds.read_blocker[(sid, r0.ctx)];
            let snap = ds.read_snaps[(sid, r0.ctx)];
            lemma_leader_term_records(ds, ds_, st, b);
            assert forall |m: int, w: int| #![trigger s_.pending_reads[m].acks.contains(w)]
                j <= m < s_.pending_reads.len() && s_.pending_reads[m].acks.contains(w)
                implies ack_ok(ds_, s_.current_term, snap, b, w) by {
                let mm = m + shift;
                assert(jj <= mm < s.pending_reads.len());
                if s.pending_reads[mm].acks.contains(w) {
                    assert(ack_ok(ds, s.current_term, snap, b, w));
                } else {
                    // [S7] the echo of the read at k acknowledges the reads lo..=k; it
                    // is in the network, for a read (k) at or after jj
                    let k = read_pos(s.pending_reads, ctx);
                    assert(lo <= mm <= k);
                    assert(w == voter);
                    assert(ds.network.contains(pkt));
                    assert(jj <= k < s.pending_reads.len());
                    assert(pkt.msg->AppendResponse_read_ctx == s.pending_reads[k].ctx);
                    assert(ack_ok(ds, s.current_term, snap, b, voter));
                }
                lemma_ack_ok_persists(ds, ds_, st, s.current_term, snap, b, w);
            }
            assert forall |p: LRaftPacket, m: int| #![trigger ds_.network.contains(p), s_.pending_reads[m]]
                ds_.network.contains(p) && j <= m < s_.pending_reads.len()
                && p.msg is AppendResponse
                && p.msg->AppendResponse_read_ctx != 0
                && p.msg->AppendResponse_term == s_.current_term
                && p.msg->AppendResponse_read_ctx == s_.pending_reads[m].ctx
                implies ack_ok(ds_, s_.current_term, snap, b, p.msg->AppendResponse_follower) by {
                assert(ds.network.contains(p));
                let mm = m + shift;
                assert(jj <= mm < s.pending_reads.len());
                assert(s.pending_reads[mm].ctx == s_.pending_reads[m].ctx);
                lemma_ack_ok_persists(ds, ds_, st, s.current_term, snap, b, p.msg->AppendResponse_follower);
            }
            assert(read_blocked(ds_, sid, s_, j));
        }
    }

    /// The reads left pending by an answer are the pre-queue's tail, entry by
    /// entry, with their acknowledgements; nothing else moved.
    proof fn lemma_blocked_read_answer(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            read_eager_pre(ds), // [S9]
            step_facts(ds, ds_, st), TermVotersOk(ds), VoteLogsOk(ds), ConfCertsOk(ds), ResponsesAgree(ds), LeadersOwnTermLogs(ds),
            WellFormedRaftDistributed(ds), ReadsWellFormed(ds), ReadsBlocked(ds),
            st.kind is ReadAnswer,
            0 <= j < ds_.server_states[st.server_id].pending_reads.len(),
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            ||| ds_.read_snaps[(st.server_id, s_.pending_reads[j].ctx)] <= s_.pending_reads[j].read_index
            ||| read_blocked(ds_, st.server_id, s_, j)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let ctx = st.kind->ReadAnswer_ctx;
        lemma_read_answer_facts(ds, ds_, st);
        let reads = s.pending_reads;
        let k = read_pos(reads, ctx);
        let shift = k + 1;
        assert(queued_read(s, s_) is None);
        assert(ghost_step(ds, ds_, sid, s, s_, c, st.sent));
        assert(ds_.read_snaps == ds.read_snaps);
        assert(ds_.read_blocker == ds.read_blocker);
        assert(s_.pending_reads == reads.skip(shift));
        let jj = j + shift;
        let r0 = s.pending_reads[jj];
        let r = s_.pending_reads[j];
        assert(r == r0);
        if ds.read_snaps[(sid, r0.ctx)] <= r0.read_index {
        } else {
            assert(read_blocked(ds, sid, s, jj));
            let b = ds.read_blocker[(sid, r0.ctx)];
            let snap = ds.read_snaps[(sid, r0.ctx)];
            lemma_leader_term_records(ds, ds_, st, b);
            assert forall |m: int, w: int| #![trigger s_.pending_reads[m].acks.contains(w)]
                j <= m < s_.pending_reads.len() && s_.pending_reads[m].acks.contains(w)
                implies ack_ok(ds_, s_.current_term, snap, b, w) by {
                let mm = m + shift;
                assert(s_.pending_reads[m] == s.pending_reads[mm]);
                assert(jj <= mm < s.pending_reads.len());
                assert(s.pending_reads[mm].acks.contains(w));
                assert(ack_ok(ds, s.current_term, snap, b, w));
                lemma_ack_ok_persists(ds, ds_, st, s.current_term, snap, b, w);
            }
            assert forall |p: LRaftPacket, m: int| #![trigger ds_.network.contains(p), s_.pending_reads[m]]
                ds_.network.contains(p) && j <= m < s_.pending_reads.len()
                && p.msg is AppendResponse
                && p.msg->AppendResponse_read_ctx != 0
                && p.msg->AppendResponse_term == s_.current_term
                && p.msg->AppendResponse_read_ctx == s_.pending_reads[m].ctx
                implies ack_ok(ds_, s_.current_term, snap, b, p.msg->AppendResponse_follower) by {
                let mm = m + shift;
                assert(s_.pending_reads[m] == s.pending_reads[mm]);
                if ds.network.contains(p) {
                    assert(ack_ok(ds, s.current_term, snap, b, p.msg->AppendResponse_follower));
                    lemma_ack_ok_persists(ds, ds_, st, s.current_term, snap, b, p.msg->AppendResponse_follower);
                } else {
                    let x = choose |x: int| 0 <= x < st.sent.len() && p.msg == st.sent[x];
                    lemma_read_answer_sends(s, s_, c, ctx, st.sent, x);
                    assert(false);
                }
            }
            assert(read_blocked(ds_, sid, s_, j));
        }
    }

    pub proof fn lemma_reads_blocked_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            read_eager_pre(ds), // [S9]
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds), TermLogsWellFormed(ds), ServerCommitPrefix(ds), LeaderCompletenessGhost(ds),
            CommitLogOk(ds), TermVotersOk(ds), VoteLogsOk(ds), ConfCertsOk(ds), ResponsesAgree(ds), TermConfigOk(ds),
            ReadsWellFormed(ds), ReadsBlocked(ds), ReadProbesOk(ds), ReadAcksOk(ds),
        ensures ReadsBlocked(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        lemma_read_frame(ds, ds_, st);
        assert forall |i: int, j: int| #![trigger ds_.server_states[i].pending_reads[j]]
            0 <= i < ds_.num_servers && ds_.server_states[i].role is Leader
            && 0 <= j < ds_.server_states[i].pending_reads.len()
            implies ({
                let si = ds_.server_states[i];
                ||| ds_.read_snaps[(i, si.pending_reads[j].ctx)] <= si.pending_reads[j].read_index
                ||| read_blocked(ds_, i, si, j)
            }) by {
            let si = ds_.server_states[i];
            if i != sid {
                assert(si == ds.server_states[i]);
                lemma_records_persist(ds, ds_, st, (i, si.pending_reads[j].ctx));
                assert(pending_read_ok(ds, i, si, j));
                if ds.read_snaps[(i, si.pending_reads[j].ctx)] <= si.pending_reads[j].read_index {
                } else {
                    assert(read_blocked(ds, i, si, j));
                    lemma_blocked_persists(ds, ds_, st, i, si, si, j);
                }
            } else if st.kind is ReadRequest {
                lemma_blocked_read_request(ds, ds_, st, j);
            } else if st.kind is ReadRecvAck {
                lemma_blocked_read_recv_ack(ds, ds_, st, j);
            } else if st.kind is ReadAnswer {
                lemma_blocked_read_answer(ds, ds_, st, j);
            } else if read_kept(s, s_) {
                assert(s.role is Leader);
                assert(queued_read(s, s_) is None);
                lemma_records_persist(ds, ds_, st, (sid, s.pending_reads[j].ctx));
                assert(pending_read_ok(ds, sid, s, j));
                if ds.read_snaps[(sid, s.pending_reads[j].ctx)] <= s.pending_reads[j].read_index {
                } else {
                    assert(read_blocked(ds, sid, s, j));
                    lemma_blocked_persists(ds, ds_, st, sid, s, s_, j);
                }
            } else {
                assert(read_cleared(s_));
                assert(false);
            }
        }
    }

    // =====================================================================
    // ReadProbesOk, ReadAcksOk
    // =====================================================================

    /// The contexts a settlement keeps or retires: every context of the
    /// pre-queue is pending or retired afterwards.
    proof fn lemma_settle_keeps_ctxs(s: LState, s_: LState, c: LConstants, reads: Seq<LReadReq>, ctx: int, sent: Seq<LRaftMessage>, answered: bool, x: int)
        requires settle_facts(s, s_, c, reads, ctx, sent, answered), read_ctxs(reads).contains(x),
        ensures read_ctxs(s_.pending_reads).contains(x) || s_.served_ctxs.contains(x),
    {
        if answered {
            let k = read_pos(reads, ctx);
            lemma_read_ctxs_contains(reads, x);
            lemma_read_ctxs_split(reads, k + 1, x);
            let y = choose |y: int| 0 <= y < reads.len() && (#[trigger] reads[y]).ctx == x;
            if y < k + 1 {
                assert(read_ctxs(reads.take(k + 1)).contains(x));
            } else {
                assert(read_ctxs(reads.skip(k + 1)).contains(x));
            }
        }
    }

    /// The leader of a led term does not lead it again after a reset: a
    /// kind that resets the read state leaves a Follower or Candidate, or
    /// (BecomeLeader) started from a Candidate, which the leader of a
    /// recorded term never is at that term.
    proof fn lemma_cleared_not_leader_at(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st), LeadersOwnTermLogs(ds),
            ds.term_log.dom().contains(t), ds.term_leader[t] == st.server_id,
            !(st.kind is ReadRequest), !(st.kind is ReadRecvAck), !(st.kind is ReadAnswer),
            !read_kept(st_s(ds, st), ds_.server_states[st.server_id]),
        ensures !(ds_.server_states[st.server_id].role is Leader && ds_.server_states[st.server_id].current_term == t),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        lemma_read_frame(ds, ds_, st);
        assert(read_cleared(s_));
        assert(s.current_term >= t);
        assert(s.current_term == t ==> !(s.role is Candidate));
        match st.kind {
            StepKind::Timeout => { assert(s_.role is Candidate); },
            StepKind::BecomeLeader => { assert(s.role is Candidate); assert(s_.current_term == s.current_term); },
            StepKind::StepAside => { assert(s_.role is Follower); },
            StepKind::StepDown { .. } => { assert(s_.role is Follower); },
            StepKind::GrantVote { .. } => { assert(s_.role is Follower); },
            StepKind::FollowerHeartbeat { .. } => { assert(s_.role is Follower); },
            StepKind::FollowerAppend { .. } => { assert(s_.role is Follower); },
            StepKind::StaleAppend { .. } => { assert(s_.role is Follower); },
            // [S8-2] a resumed leader keeps its queue; a follower restart is no leader
            StepKind::Restart { resume, .. } => { if resume { assert(read_kept(s, s_)); } else { assert(s_.role is Follower); } },
            _ => { assert(read_kept(s, s_)); },
        }
    }

    pub proof fn lemma_read_probes_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), TermLogsWellFormed(ds), LeadersOwnTermLogs(ds),
            ReadsWellFormed(ds), ReadProbesOk(ds),
        ensures ReadProbesOk(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        lemma_read_frame(ds, ds_, st);
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)]
            ds_.network.contains(p) && p.msg is AppendEntries && p.msg->AppendEntries_read_ctx != 0 implies {
                let t = p.msg->AppendEntries_term;
                let ctx = p.msg->AppendEntries_read_ctx;
                &&& ds_.term_log.dom().contains(t)
                &&& ({
                    let l = ds_.server_states[ds_.term_leader[t]];
                    l.role is Leader && l.current_term == t
                        ==> read_ctxs(l.pending_reads).contains(ctx) || l.served_ctxs.contains(ctx)
                })
            } by {
            let t = p.msg->AppendEntries_term;
            let ctx = p.msg->AppendEntries_read_ctx;
            if ds.network.contains(p) {
                assert(ds.term_log.dom().contains(t));
                lemma_leader_term_records(ds, ds_, st, t);
                let li = ds.term_leader[t];
                let l = ds.server_states[li];
                let l_ = ds_.server_states[li];
                if l_.role is Leader && l_.current_term == t {
                    if li != sid {
                        assert(l_ == l);
                    } else if st.kind is ReadRequest {
                        lemma_read_request_facts(ds, ds_, st);
                        assert(l == s);
                        assert(s.role is Leader && s.current_term == t);
                        assert(l.role is Leader && l.current_term == t
                            ==> read_ctxs(l.pending_reads).contains(ctx) || l.served_ctxs.contains(ctx));
                        assert(read_ctxs(l.pending_reads).contains(ctx) || l.served_ctxs.contains(ctx));
                        let req = LReadReq {
                            ctx: st.kind->ReadRequest_ctx, tag: st.kind->ReadRequest_tag, read_index: st.kind->ReadRequest_read_index, has_origin: st.kind->ReadRequest_has_origin,
                            origin: st.kind->ReadRequest_origin, acks: Set::<int>::empty().insert(sid),
                        };
                        let reads = s.pending_reads.push(req);
                        if read_ctxs(l.pending_reads).contains(ctx) {
                            lemma_settle_keeps_ctxs(s, s_, c, reads, st.kind->ReadRequest_ctx, st.sent, false, ctx);
                        } else {
                            assert(s_.served_ctxs.contains(ctx));
                        }
                    } else if st.kind is ReadRecvAck {
                        lemma_read_recv_ack_facts(ds, ds_, st);
                        assert(l == s);
                        assert(s.role is Leader && s.current_term == t);
                        assert(l.role is Leader && l.current_term == t
                            ==> read_ctxs(l.pending_reads).contains(ctx) || l.served_ctxs.contains(ctx));
                        assert(read_ctxs(l.pending_reads).contains(ctx) || l.served_ctxs.contains(ctx));
                        let reads = read_acked_range(s.pending_reads, st.kind->ReadRecvAck_lo, read_pos(s.pending_reads, st.kind->ReadRecvAck_ctx), st.kind->ReadRecvAck_voter);
                        lemma_read_acked_shape(s.pending_reads, st.kind->ReadRecvAck_lo, read_pos(s.pending_reads, st.kind->ReadRecvAck_ctx), st.kind->ReadRecvAck_voter);
                        if read_ctxs(l.pending_reads).contains(ctx) {
                            lemma_settle_keeps_ctxs(s, s_, c, reads, st.kind->ReadRecvAck_ctx, st.sent, false, ctx);
                        } else {
                            assert(s_.served_ctxs.contains(ctx));
                        }
                    } else if st.kind is ReadAnswer {
                        lemma_read_answer_facts(ds, ds_, st);
                        assert(l == s);
                        assert(s.role is Leader && s.current_term == t);
                        assert(read_ctxs(l.pending_reads).contains(ctx) || l.served_ctxs.contains(ctx));
                        if read_ctxs(l.pending_reads).contains(ctx) {
                            lemma_settle_keeps_ctxs(s, s_, c, s.pending_reads, st.kind->ReadAnswer_ctx, st.sent, true, ctx);
                        } else {
                            assert(s_.served_ctxs.contains(ctx));
                        }
                    } else if read_kept(s, s_) {
                        assert(l.role is Leader && l.current_term == t);
                    } else {
                        lemma_cleared_not_leader_at(ds, ds_, st, t);
                        assert(false);
                    }
                }
            } else {
                lemma_new_probe_kind(ds, ds_, st, p);
                assert(s.role is Leader);
                assert(ds.term_log.dom().contains(t) && ds.term_leader[t] == sid);
                lemma_leader_term_records(ds, ds_, st, t);
                assert(ds_.server_states[sid].pending_reads == s.pending_reads);
            }
        }
    }

    pub proof fn lemma_read_acks_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), ReadAcksOk(ds),
        ensures ReadAcksOk(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)]
            ds_.network.contains(p) && p.msg is AppendResponse && p.msg->AppendResponse_read_ctx != 0 implies {
                &&& 0 <= p.msg->AppendResponse_follower < ds_.num_servers
                &&& exists |q: LRaftPacket| #![trigger ds_.network.contains(q)]
                        ds_.network.contains(q)
                        && q.msg is AppendEntries
                        && q.msg->AppendEntries_term == p.msg->AppendResponse_term
                        && q.msg->AppendEntries_read_ctx == p.msg->AppendResponse_read_ctx
            } by {
            if ds.network.contains(p) {
                let q = choose |q: LRaftPacket| #![trigger ds.network.contains(q)]
                    ds.network.contains(q)
                    && q.msg is AppendEntries
                    && q.msg->AppendEntries_term == p.msg->AppendResponse_term
                    && q.msg->AppendEntries_read_ctx == p.msg->AppendResponse_read_ctx;
                assert(ds_.network.contains(q));
            } else {
                let x = choose |x: int| 0 <= x < st.sent.len() && p.msg == st.sent[x];
                match st.kind {
                    StepKind::FollowerHeartbeat { pkt, term, leader_commit, read_ctx } => {
                        assert(LFollowerHeartbeat(s, s_, c, term, leader_commit, read_ctx, st.sent));
                        assert(p.msg == LRaftMessage::AppendResponse { term: term, success: true, match_index: 0int, follower: c.my_id, read_ctx: read_ctx });
                        assert(c.my_id == sid);
                        assert(ds.network.contains(pkt));
                        assert(pkt.msg is AppendEntries && pkt.msg->AppendEntries_term == term && pkt.msg->AppendEntries_read_ctx == read_ctx);
                        assert(ds_.network.contains(pkt));
                    },
                    StepKind::ReadRequest { ctx, tag, read_index, has_origin, origin } => {
                        lemma_read_request_sends(s, s_, c, ctx, tag, read_index, has_origin, origin, st.sent, x);
                        assert(false);
                    },
                    StepKind::ReadRecvAck { term, ctx, voter, lo, .. } => {
                        lemma_read_recv_ack_sends(s, s_, c, term, ctx, voter, lo, st.sent, x);
                        assert(false);
                    },
                    StepKind::ReadAnswer { ctx } => {
                        lemma_read_answer_sends(s, s_, c, ctx, st.sent, x);
                        assert(false);
                    },
                    StepKind::Timeout => { assert(false); },
                    StepKind::GrantVote { .. } => { assert(false); },
                    StepKind::RejectVote { .. } => { assert(false); },
                    StepKind::SendAppend { .. } => { assert(false); },
                    StepKind::FollowerAppend { .. } => { assert(false); },
                    StepKind::RejectAppend { pkt, term, prev, prev_term, has_entry, read_ctx, reply_ctx } => {
                        // [S3] the echo answers the refused request: same term (the refusing
                        // node's own), same context
                        assert(LRejectAppendEntries(s, s_, c, term, prev, prev_term, has_entry, read_ctx, reply_ctx, st.sent));
                        assert(p.msg == LRaftMessage::AppendResponse { term: s.current_term, success: false, match_index: 0int, follower: c.my_id, read_ctx: reply_ctx });
                        assert(reply_ctx == read_ctx && term == s.current_term);
                        assert(c.my_id == sid);
                        assert(ds.network.contains(pkt));
                        assert(pkt.msg is AppendEntries && pkt.msg->AppendEntries_term == term && pkt.msg->AppendEntries_read_ctx == read_ctx);
                        assert(ds_.network.contains(pkt));
                    },
                    StepKind::StaleAppend { .. } => { assert(false); },
                    StepKind::ShareCommit { .. } => { assert(false); },
                    _ => { assert(st.sent.len() == 0); assert(false); },
                }
            }
        }
    }

    proof fn lemma_ready_of_elem(ds: RaftDistributedState, i: int, s: LState, s_: LState, e: LReadyRead)
        requires ready_of(ds, i, s, s_).contains(e),
        ensures
            s_.served_ctxs.contains(e.ctx), !s.served_ctxs.contains(e.ctx),
            e == ready_read_of(ds, i, s, e.ctx),
    {
        let ctxs = s_.served_ctxs.filter(|ctx: int| !s.served_ctxs.contains(ctx));
        let ctx = choose |ctx: int| ctxs.contains(ctx) && #[trigger] ready_read_of(ds, i, s, ctx) == e;
        assert(ctxs.contains(ctx));
        assert(e.ctx == ctx);
    }

    proof fn lemma_ready_of_has(ds: RaftDistributedState, i: int, s: LState, s_: LState, ctx: int)
        requires s_.served_ctxs.contains(ctx), !s.served_ctxs.contains(ctx),
        ensures ready_of(ds, i, s, s_).contains(ready_read_of(ds, i, s, ctx)),
    {
        let ctxs = s_.served_ctxs.filter(|ctx: int| !s.served_ctxs.contains(ctx));
        assert(ctxs.contains(ctx));
        assert(ctxs.map(|ctx: int| ready_read_of(ds, i, s, ctx)).contains(ready_read_of(ds, i, s, ctx)));
    }

    /// The queue behind an answered read: an answer step, the context that
    /// settled it (`sctx`, at position `k`, a quorum of servers
    /// acknowledging) and the answered read's own position `y <= k`.
    pub open spec fn ready_shape(
        ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, e: LReadyRead, k: int, y: int,
    ) -> bool {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let reads = s.pending_reads;
        &&& st.kind is ReadAnswer
        &&& s.role is Leader
        &&& e.leader == st.server_id
        &&& e.term == s.current_term
        &&& settle_facts(s, s_, c, reads, st.kind->ReadAnswer_ctx, st.sent, true)
        &&& k == read_pos(reads, st.kind->ReadAnswer_ctx)
        &&& 0 <= y <= k < reads.len()
        &&& reads[y].ctx == e.ctx
        &&& quorum_ok(reads[k].acks, s.config, s.outgoing)
        &&& (forall |w: int| #[trigger] reads[k].acks.contains(w) ==> 0 <= w < ds.num_servers)
        &&& e.index == reads[y].read_index
        &&& e.snap == ds.read_snaps[(st.server_id, e.ctx)]
        &&& e.forwarded == reads[y].has_origin
    }

    proof fn lemma_ready_shape(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, e: LReadyRead)
        requires
            step_facts(ds, ds_, st), ReadsWellFormed(ds),
            ready_of(ds, st.server_id, st_s(ds, st), ds_.server_states[st.server_id]).contains(e),
        ensures exists |k: int, y: int| #[trigger] ready_shape(ds, ds_, st, e, k, y),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let n = s.pending_reads.len() as int;
        lemma_ready_of_elem(ds, sid, s, s_, e);
        let ctx = e.ctx;
        lemma_read_frame(ds, ds_, st);
        if !(st.kind is ReadAnswer) {
            if st.kind is ReadRequest { lemma_read_request_facts(ds, ds_, st); assert(s_.served_ctxs == s.served_ctxs); assert(false); }
            else if st.kind is ReadRecvAck { lemma_read_recv_ack_facts(ds, ds_, st); assert(s_.served_ctxs == s.served_ctxs); assert(false); }
            else if read_kept(s, s_) { assert(s.served_ctxs.contains(ctx)); assert(false); }
            else { assert(read_cleared(s_)); assert(false); }
        }
        lemma_read_answer_facts(ds, ds_, st);
        let reads = s.pending_reads;
        let sctx = st.kind->ReadAnswer_ctx;
        let k = read_pos(reads, sctx);
        lemma_read_ctxs_split(reads, k + 1, ctx);
        assert(read_ctxs(reads.take(k + 1)).contains(ctx));
        let y = choose |y: int| 0 <= y < k + 1 && (#[trigger] reads[y]).ctx == ctx;
        assert(pending_read_ok(ds, sid, s, k));
        assert(pending_read_ok(ds, sid, s, y));
        lemma_read_pos_unique(s.pending_reads, ctx, y);
        assert(read_ctxs(s.pending_reads).contains(ctx));
        assert(e == ready_read_of(ds, sid, s, ctx));
        assert(ready_shape(ds, ds_, st, e, k, y));
    }

    /// The settling quorum meets no blocker's voters: an answered read is
    /// not blocked, so its snapshot is covered.
    proof fn lemma_ready_pending_covered(
        ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, e: LReadyRead, k: int, y: int,
    )
        requires election_inv(ds), // [S9]
            
            step_facts(ds, ds_, st), LogInvariants(ds),
            ReadsWellFormed(ds), ReadsBlocked(ds),
            ready_shape(ds, ds_, st, e, k, y),
        ensures e.snap <= e.index,
    {
        let s = st_s(ds, st);
        let sid = st.server_id;
        let reads = s.pending_reads;
        let r = reads[y];
        assert(pending_read_ok(ds, sid, s, y));
        if ds.read_snaps[(sid, e.ctx)] <= r.read_index {
        } else {
            assert(read_blocked(ds, sid, s, y));
            let b = ds.read_blocker[(sid, e.ctx)];
            let snap = ds.read_snaps[(sid, e.ctx)];
            assert forall |w: int| #[trigger] reads[k].acks.contains(w) implies ack_ok(ds, s.current_term, snap, b, w) by {
                assert(y <= k);
            }
            lemma_read_inv_from_log_invariants(ds);
            lemma_blocked_read_no_quorum(ds, sid, snap, b, reads[k].acks);
        }
    }

    /// A read the stepping leader answers now is linearizable and names an
    /// entry of its term ([S7] committed, for a forwarded read).
    proof fn lemma_new_ready_read(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, e: LReadyRead)
        requires
            step_facts(ds, ds_, st), LogInvariants(ds),
            election_inv(ds), // [S9]
            ready_of(ds, st.server_id, st_s(ds, st), ds_.server_states[st.server_id]).contains(e),
        ensures
            e.snap <= e.index,
            ds.term_log.dom().contains(e.term),
            0 < e.index,
            e.forwarded ==> 0 < e.index <= ds.commit_log.len()
                && ds.commit_log[e.index - 1].term == e.term
                && e.index <= ds.term_commit[e.term],
    {
        lemma_ready_shape(ds, ds_, st, e);
        let (k, y) = choose |k: int, y: int| #[trigger] ready_shape(ds, ds_, st, e, k, y);
        lemma_ready_pending_covered(ds, ds_, st, e, k, y);
        lemma_ready_read_of_term(ds, ds_, st, e, k, y);
    }

    /// The answered read names an entry of the leader's term, committed for a
    /// forwarded read (split out of `lemma_new_ready_read` for the rolling
    /// release's resource limit).
    proof fn lemma_ready_read_of_term(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, e: LReadyRead, k: int, y: int)
        requires
            step_facts(ds, ds_, st), ReadsWellFormed(ds),
            LeadersOwnTermLogs(ds), TermLogsWellFormed(ds), ServerCommitPrefix(ds), LeaderCompletenessGhost(ds),
            ready_shape(ds, ds_, st, e, k, y),
        ensures
            ds.term_log.dom().contains(e.term),
            0 < e.index,
            e.forwarded ==> 0 < e.index <= ds.commit_log.len()
                && ds.commit_log[e.index - 1].term == e.term
                && e.index <= ds.term_commit[e.term],
    {
        let s = st_s(ds, st);
        let sid = st.server_id;
        let t = s.current_term;
        assert(ds.term_log.dom().contains(t));
        let r = s.pending_reads[y];
        assert(pending_read_ok(ds, sid, s, y));
        assert(0 < r.read_index);
        if e.forwarded {
            // [S8] what the queue records of a forwarded read
            assert(r.has_origin);
            assert(0 < e.index <= ds.term_commit[t]);
            assert(e.index <= ds.commit_log.len() && ds.commit_log[e.index - 1].term == t);
        }
    }

    pub proof fn lemma_ready_reads_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires election_inv(ds), // [S9]
            
            step_facts(ds, ds_, st), LogInvariants(ds),
            ReadyReadsOk(ds),
        ensures ReadyReadsOk(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        assert(ghost_step(ds, ds_, sid, s, s_, c, st.sent));
        assert(ds_.ready_reads == ds.ready_reads.union(ready_of(ds, sid, s, s_)));
        assert forall |e: LReadyRead| #[trigger] ds_.ready_reads.contains(e) implies {
            &&& e.snap <= e.index
            &&& ds_.term_log.dom().contains(e.term)
            &&& 0 < e.index
            &&& (e.forwarded ==> 0 < e.index <= ds_.commit_log.len()
                    && ds_.commit_log[e.index - 1].term == e.term
                    && e.index <= ds_.term_commit[e.term])
        } by {
            if !ds.ready_reads.contains(e) {
                lemma_new_ready_read(ds, ds_, st, e);
            }
            lemma_leader_term_records(ds, ds_, st, e.term);
            assert(prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int));
            if e.forwarded {
                assert(ds_.commit_log[e.index - 1] == ds.commit_log[e.index - 1]);
            }
        }
    }

    pub proof fn lemma_read_resps_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), ReadsWellFormed(ds), ReadRespsOk(ds),
        ensures ReadRespsOk(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let t = s.current_term;
        assert(ghost_step(ds, ds_, sid, s, s_, c, st.sent));
        assert(ds_.ready_reads == ds.ready_reads.union(ready_of(ds, sid, s, s_)));
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)]
            ds_.network.contains(p) && p.msg is ReadIndexResp implies
                exists |e: LReadyRead| #![trigger ds_.ready_reads.contains(e)]
                    ds_.ready_reads.contains(e)
                    && e.term == p.msg->ReadIndexResp_term
                    && e.tag == p.msg->ReadIndexResp_ctx
                    && e.index == p.msg->ReadIndexResp_index
                    && e.forwarded by {
            if ds.network.contains(p) {
                let e = choose |e: LReadyRead| #![trigger ds.ready_reads.contains(e)]
                    ds.ready_reads.contains(e)
                    && e.term == p.msg->ReadIndexResp_term
                    && e.tag == p.msg->ReadIndexResp_ctx
                    && e.index == p.msg->ReadIndexResp_index
                    && e.forwarded;
                assert(ds_.ready_reads.contains(e));
            } else {
                lemma_new_resp_kind(ds, ds_, st, p);
                let x = choose |x: int| 0 <= x < st.sent.len() && p.msg == #[trigger] st.sent[x];
                lemma_read_answer_facts(ds, ds_, st);
                let reads = s.pending_reads;
                let sctx = st.kind->ReadAnswer_ctx;
                assert(settle_facts(s, s_, c, reads, sctx, st.sent, true));
                let k = read_pos(reads, sctx);
                let popped = reads.take(k + 1);
                assert(st.sent == read_responses(t, popped));
                lemma_read_responses_elem(t, popped, x);
                let y = choose |y: int| 0 <= y < popped.len() && (#[trigger] popped[y]).has_origin
                    && read_responses(t, popped)[x] == (LRaftMessage::ReadIndexResp { term: t, ctx: popped[y].tag, index: popped[y].read_index, origin: popped[y].origin });
                let r = popped[y];
                assert(r == reads[y]);
                let n = s.pending_reads.len() as int;
                // its context is retired now and was not before
                lemma_read_ctxs_split(reads, k + 1, r.ctx);
                assert(read_ctxs(popped).contains(r.ctx));
                assert(s_.served_ctxs.contains(r.ctx));
                assert(pending_read_ok(ds, sid, s, y));
                assert(!s.served_ctxs.contains(r.ctx));
                lemma_read_pos_unique(s.pending_reads, r.ctx, y);
                lemma_ready_of_has(ds, sid, s, s_, r.ctx);
                let e = ready_read_of(ds, sid, s, r.ctx);
                assert(ds_.ready_reads.contains(e));
                assert(e.term == t && e.ctx == r.ctx && e.tag == r.tag && e.index == r.read_index && e.forwarded);
            }
        }
    }

    // =====================================================================
    // The bundle
    // =====================================================================

    pub proof fn lemma_read_invariants_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires election_inv(ds), // [S9]
             step_facts(ds, ds_, st), LogInvariants(ds),
        ensures ReadInvariants(ds_),
    {
        lemma_reads_well_formed_inductive(ds, ds_, st);
        lemma_reads_blocked_inductive(ds, ds_, st);
        lemma_read_probes_ok_inductive(ds, ds_, st);
        lemma_read_acks_ok_inductive(ds, ds_, st);
        lemma_ready_reads_ok_inductive(ds, ds_, st);
        lemma_read_resps_ok_inductive(ds, ds_, st);
    }
}
