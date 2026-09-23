// Step classification for the distributed model: turns the big disjunction
// RaftActionProduces / RaftMessageAction into a ghost enum carrying the
// action's parameters (and the received packet) as witnesses, so that the
// inductive proofs of the log-side invariants can do a plain `match` instead
// of re-deriving the branch from the disjunction in every lemma.

use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::read_index::*;
use crate::protocol::Raft::membership::*;
use crate::protocol::Raft::raft_composite::*;
use crate::protocol::Raft::raft_refinement::LNextAtomic;
use crate::protocol::Raft::refinement_proof::state_machine::*;
use vstd::prelude::*;

verus! {

    /// Which atomic action a server step took, with its parameters. Message
    /// triggered kinds carry the packet that was received.
    pub enum StepKind {
        Timeout,
        ClientRequest { value: int },
        /// The leader send: the state is unchanged (next_index is kept free
        /// in the summary), and one AppendEntries is sent.
        SendAppend { follower: int, entry_term: int, value: int, entry_change: LConfChange, prev: int, prev_term: int, has_entry: bool, leader_commit: int },
        AdvanceCommit { nci: int },
        BecomeLeader,
        LoseElection,
        /// [A7-4] check_quorum: the leader abdicates at the same term.
        Abdicate,
        StepDown { pkt: LRaftPacket, new_term: int },
        GrantVote { pkt: LRaftPacket, term: int, cand: int, lli: int, llt: int },
        RejectVote { pkt: LRaftPacket, term: int, cand: int, lli: int, llt: int },
        CommitByVote { pkt: LRaftPacket, term: int, commit: int, commit_term: int },
        ReceiveVoteGranted { pkt: LRaftPacket, term: int, voter: int },
        /// An entry-less AppendEntries at prev 0 (LFollowerHeartbeat).
        FollowerHeartbeat { pkt: LRaftPacket, term: int, leader_commit: int },
        FollowerAppend { pkt: LRaftPacket, term: int, leader: int, prev: int, prev_term: int, entry_term: int, value: int, entry_change: LConfChange, has_entry: bool, leader_commit: int },
        RejectAppend { pkt: LRaftPacket, term: int, prev: int, prev_term: int, has_entry: bool },
        StaleAppend { pkt: LRaftPacket, term: int, prev: int },
        HandleAppendResponse { pkt: LRaftPacket, term: int, match_index: int, follower: int },
        HandleAppendReject { pkt: LRaftPacket, term: int, match_index: int, follower: int, new_next: int },
        /// [A7] pre-vote: a broadcast, a grant, a refusal; none changes state.
        PreVote,
        GrantPreVote { pkt: LRaftPacket, term: int, cand: int, lli: int, llt: int },
        RejectPreVote { pkt: LRaftPacket, term: int, cand: int, lli: int, llt: int },
        /// [A8] ReadIndex: the request (spontaneous), the per-follower probe
        /// (a leader send with a target), the echo, the leader's count.
        ReadRequest { ctx: int, has_origin: bool, origin: int },
        SendReadProbe { follower: int, ctx: int },
        ReadAck { pkt: LRaftPacket, term: int, ctx: int },
        ReadRecvAck { pkt: LRaftPacket, term: int, ctx: int, voter: int },
        /// [A9] membership: the load at construction, a proposed change (one
        /// entry), an applied change (the configuration switches).
        LoadConfig,
        ProposeConfChange { change: LConfChange },
        ApplyConfChange { conf_index: int },
    }

    /// The packet a message-triggered kind carries.
    pub open spec fn kind_pkt(k: StepKind) -> Option<LRaftPacket> {
        match k {
            StepKind::StepDown { pkt, .. } => Some(pkt),
            StepKind::GrantVote { pkt, .. } => Some(pkt),
            StepKind::RejectVote { pkt, .. } => Some(pkt),
            StepKind::CommitByVote { pkt, .. } => Some(pkt),
            StepKind::ReceiveVoteGranted { pkt, .. } => Some(pkt),
            StepKind::FollowerHeartbeat { pkt, .. } => Some(pkt),
            StepKind::FollowerAppend { pkt, .. } => Some(pkt),
            StepKind::RejectAppend { pkt, .. } => Some(pkt),
            StepKind::StaleAppend { pkt, .. } => Some(pkt),
            StepKind::HandleAppendResponse { pkt, .. } => Some(pkt),
            StepKind::HandleAppendReject { pkt, .. } => Some(pkt),
            StepKind::GrantPreVote { pkt, .. } => Some(pkt),
            StepKind::RejectPreVote { pkt, .. } => Some(pkt),
            StepKind::ReadAck { pkt, .. } => Some(pkt),
            StepKind::ReadRecvAck { pkt, .. } => Some(pkt),
            _ => None,
        }
    }

    /// [A8] The kinds that are a leader send with a target.
    pub open spec fn kind_target(k: StepKind) -> Option<int> {
        match k {
            StepKind::SendAppend { follower, .. } => Some(follower),
            StepKind::SendReadProbe { follower, .. } => Some(follower),
            _ => None,
        }
    }

    /// What each kind guarantees about the step: the action predicate with
    /// the kind's parameters, the message binding for message kinds, and the
    /// disjunct-level guards.
    pub open spec fn kind_holds(
        k: StepKind, ds: RaftDistributedState, server_id: int,
        s: LState, s_: LState, c: LConstants, sent: Seq<LRaftMessage>,
    ) -> bool {
        &&& (match kind_pkt(k) {
            Some(pkt) => ds.network.contains(pkt) && pkt.dst == server_id,
            None => true,
        })
        &&& match k {
            StepKind::Timeout => LTimeout(s, s_, c, sent) && timeout_ok(s, c),
            StepKind::ClientRequest { value } => LClientRequest(s, s_, c, value, sent),
            StepKind::LoadConfig => LLoadConfig(s, s_, c, sent),
            StepKind::ProposeConfChange { change } => LProposeConfChange(s, s_, c, change, sent),
            StepKind::ApplyConfChange { conf_index } => LApplyConfChange(s, s_, c, conf_index, sent),
            StepKind::SendAppend { follower, entry_term, value, entry_change, prev, prev_term, has_entry, leader_commit } => {
                &&& s.role is Leader
                &&& c.servers.contains(follower)
                &&& ae_payload_ok(s, entry_term, value, entry_change, prev, prev_term, has_entry)
                &&& leader_commit <= s.commit_index
                &&& (leader_commit == s.commit_index || 0 <= leader_commit)
                &&& (has_entry ==> leader_commit == s.commit_index) // [A9]
                &&& (!has_entry && prev == 0 ==> heartbeat_commit_ok(s, follower, leader_commit))
                &&& s_ == (LState { next_index: s_.next_index, ..s })
                &&& sent == seq![LRaftMessage::AppendEntries {
                    term: s.current_term, leader: c.my_id, prev_index: prev, prev_term: prev_term,
                    entry_term: entry_term, value: value, entry_change: entry_change, has_entry: has_entry, leader_commit: leader_commit,
                }]
            },
            StepKind::AdvanceCommit { nci } => LAdvanceCommitIndex(s, s_, c, nci, sent),
            StepKind::BecomeLeader => LBecomeLeader(s, s_, c, sent),
            StepKind::LoseElection => LLoseElection(s, s_, c, sent),
            StepKind::Abdicate => LAbdicate(s, s_, c, sent),
            StepKind::StepDown { pkt, new_term } => {
                &&& LStepDown(s, s_, c, new_term, sent)
                &&& msg_term_of(pkt.msg) == new_term
            },
            StepKind::GrantVote { pkt, term, cand, lli, llt } => {
                &&& pkt.msg == LRaftMessage::RequestVote {
                    term, candidate: cand, last_log_index: lli, last_log_term: llt,
                    commit: pkt.msg->RequestVote_commit, commit_term: pkt.msg->RequestVote_commit_term,
                }
                &&& LGrantVote(s, s_, c, term, llt, lli, cand, sent)
                &&& candidate_log_ok(s, llt, lli)
            },
            StepKind::RejectVote { pkt, term, cand, lli, llt } => {
                &&& pkt.msg == LRaftMessage::RequestVote {
                    term, candidate: cand, last_log_index: lli, last_log_term: llt,
                    commit: pkt.msg->RequestVote_commit, commit_term: pkt.msg->RequestVote_commit_term,
                }
                &&& LRejectVote(s, s_, c, term, llt, lli, cand, sent)
            },
            StepKind::CommitByVote { pkt, term, commit, commit_term } => {
                &&& (pkt.msg is RequestVote || pkt.msg is VoteResponse || pkt.msg is PreVote || pkt.msg is PreVoteResponse
                     || pkt.msg is ReadIndexResp)
                &&& msg_term_of(pkt.msg) == term
                &&& msg_commit_of(pkt.msg) == commit
                &&& msg_commit_term_of(pkt.msg) == commit_term
                &&& LCommitByVote(s, s_, c, term, commit, commit_term, sent)
            },
            StepKind::ReceiveVoteGranted { pkt, term, voter } => {
                &&& pkt.msg == LRaftMessage::VoteResponse {
                    term, granted: true, voter,
                    commit: pkt.msg->VoteResponse_commit, commit_term: pkt.msg->VoteResponse_commit_term,
                }
                &&& LReceiveVoteGranted(s, s_, c, term, true, voter, sent)
                &&& term == s.current_term
            },
            StepKind::FollowerHeartbeat { pkt, term, leader_commit } => {
                &&& pkt.msg is AppendEntries
                &&& pkt.msg->AppendEntries_term == term
                &&& pkt.msg->AppendEntries_prev_index == 0
                &&& !pkt.msg->AppendEntries_has_entry
                &&& pkt.msg->AppendEntries_leader_commit == leader_commit
                &&& LFollowerHeartbeat(s, s_, c, term, leader_commit, sent)
            },
            StepKind::FollowerAppend { pkt, term, leader, prev, prev_term, entry_term, value, entry_change, has_entry, leader_commit } => {
                &&& pkt.msg == LRaftMessage::AppendEntries {
                    term, leader, prev_index: prev, prev_term, entry_term, value, entry_change, has_entry, leader_commit,
                }
                &&& LFollowerAppendEntries(s, s_, c, term, leader, prev, prev_term, entry_term, value, entry_change, has_entry, leader_commit, sent)
            },
            StepKind::RejectAppend { pkt, term, prev, prev_term, has_entry } => {
                &&& pkt.msg is AppendEntries
                &&& pkt.msg->AppendEntries_term == term
                &&& pkt.msg->AppendEntries_prev_index == prev
                &&& pkt.msg->AppendEntries_prev_term == prev_term
                &&& pkt.msg->AppendEntries_has_entry == has_entry
                &&& LRejectAppendEntries(s, s_, c, term, prev, prev_term, has_entry, sent)
            },
            StepKind::StaleAppend { pkt, term, prev } => {
                &&& pkt.msg is AppendEntries
                &&& pkt.msg->AppendEntries_term == term
                &&& pkt.msg->AppendEntries_prev_index == prev
                &&& LFollowerStaleAppend(s, s_, c, term, prev, sent)
            },
            StepKind::HandleAppendResponse { pkt, term, match_index, follower } => {
                &&& pkt.msg == LRaftMessage::AppendResponse { term, success: true, match_index, follower }
                &&& 0 <= follower <= u64::MAX as int
                &&& 0 <= match_index <= u64::MAX as int
                &&& LHandleAppendResponse(s, s_, c, term, true, match_index, follower,
                        follower as u64, match_index as u64, sent)
                &&& term == s.current_term
            },
            StepKind::HandleAppendReject { pkt, term, match_index, follower, new_next } => {
                &&& pkt.msg == LRaftMessage::AppendResponse { term, success: false, match_index, follower }
                &&& 0 <= follower <= u64::MAX as int
                &&& 0 <= new_next <= u64::MAX as int
                &&& LHandleAppendReject(s, s_, c, term, false, match_index, follower,
                        follower as u64, new_next as u64, sent)
            },
            StepKind::PreVote => LPreVote(s, s_, c, sent),
            StepKind::GrantPreVote { pkt, term, cand, lli, llt } => {
                &&& pkt.msg == LRaftMessage::PreVote {
                    term, candidate: cand, last_log_index: lli, last_log_term: llt,
                    commit: pkt.msg->PreVote_commit, commit_term: pkt.msg->PreVote_commit_term,
                }
                &&& LGrantPreVote(s, s_, c, term, llt, lli, cand, sent)
            },
            StepKind::RejectPreVote { pkt, term, cand, lli, llt } => {
                &&& pkt.msg == LRaftMessage::PreVote {
                    term, candidate: cand, last_log_index: lli, last_log_term: llt,
                    commit: pkt.msg->PreVote_commit, commit_term: pkt.msg->PreVote_commit_term,
                }
                &&& LRejectPreVote(s, s_, c, term, llt, lli, cand, sent)
            },
            StepKind::ReadRequest { ctx, has_origin, origin } => LReadRequest(s, s_, c, ctx, has_origin, origin, sent),
            StepKind::SendReadProbe { follower, ctx } => LSendReadProbe(s, s_, c, follower, ctx, sent),
            StepKind::ReadAck { pkt, term, ctx } => {
                &&& pkt.msg == LRaftMessage::ReadProbe { term, ctx }
                &&& LReadAck(s, s_, c, term, ctx, sent)
            },
            StepKind::ReadRecvAck { pkt, term, ctx, voter } => {
                &&& pkt.msg == LRaftMessage::ReadAck { term, ctx, voter }
                &&& LReadRecvAck(s, s_, c, term, ctx, voter, sent)
            },
        }
    }

    pub open spec fn msg_term_of(m: LRaftMessage) -> int {
        match m {
            LRaftMessage::RequestVote { term, .. } => term,
            LRaftMessage::VoteResponse { term, .. } => term,
            LRaftMessage::AppendEntries { term, .. } => term,
            LRaftMessage::AppendResponse { term, .. } => term,
            LRaftMessage::PreVote { term, .. } => term,
            LRaftMessage::PreVoteResponse { term, .. } => term,
            LRaftMessage::ReadProbe { term, .. } => term,
            LRaftMessage::ReadAck { term, .. } => term,
            LRaftMessage::ReadIndexResp { term, .. } => term,
        }
    }

    pub open spec fn msg_commit_of(m: LRaftMessage) -> int {
        match m {
            LRaftMessage::RequestVote { commit, .. } => commit,
            LRaftMessage::VoteResponse { commit, .. } => commit,
            LRaftMessage::PreVote { commit, .. } => commit,
            LRaftMessage::PreVoteResponse { commit, .. } => commit,
            // [A8] a read answer's index is a commit position of its term
            LRaftMessage::ReadIndexResp { index, .. } => index,
            _ => 0int,
        }
    }

    pub open spec fn msg_commit_term_of(m: LRaftMessage) -> int {
        match m {
            LRaftMessage::RequestVote { commit_term, .. } => commit_term,
            LRaftMessage::VoteResponse { commit_term, .. } => commit_term,
            LRaftMessage::PreVote { commit_term, .. } => commit_term,
            LRaftMessage::PreVoteResponse { commit_term, .. } => commit_term,
            LRaftMessage::ReadIndexResp { term, .. } => term,
            _ => 0int,
        }
    }

    /// Classify a message-triggered step.
    proof fn classify_message_action(
        ds: RaftDistributedState, server_id: int, pkt: LRaftPacket,
        s: LState, s_: LState, c: LConstants, sent: Seq<LRaftMessage>,
    ) -> (k: StepKind)
        requires
            ds.network.contains(pkt),
            pkt.dst == server_id,
            RaftMessageAction(s, s_, c, pkt.msg, sent),
        ensures
            kind_holds(k, ds, server_id, s, s_, c, sent),
            kind_pkt(k) == Some(pkt),
    {
        match pkt.msg {
            LRaftMessage::RequestVote { term, candidate, last_log_index, last_log_term, commit, commit_term } => {
                if LStepDown(s, s_, c, term, sent) {
                    StepKind::StepDown { pkt, new_term: term }
                } else if LGrantVote(s, s_, c, term, last_log_term, last_log_index, candidate, sent)
                          && candidate_log_ok(s, last_log_term, last_log_index) {
                    StepKind::GrantVote { pkt, term, cand: candidate, lli: last_log_index, llt: last_log_term }
                } else if LRejectVote(s, s_, c, term, last_log_term, last_log_index, candidate, sent) {
                    StepKind::RejectVote { pkt, term, cand: candidate, lli: last_log_index, llt: last_log_term }
                } else {
                    assert(LCommitByVote(s, s_, c, term, commit, commit_term, sent));
                    StepKind::CommitByVote { pkt, term, commit, commit_term }
                }
            },
            LRaftMessage::VoteResponse { term, granted, voter, commit, commit_term } => {
                if LStepDown(s, s_, c, term, sent) {
                    StepKind::StepDown { pkt, new_term: term }
                } else if LReceiveVoteGranted(s, s_, c, term, granted, voter, sent) && term == s.current_term {
                    StepKind::ReceiveVoteGranted { pkt, term, voter }
                } else {
                    assert(LCommitByVote(s, s_, c, term, commit, commit_term, sent));
                    StepKind::CommitByVote { pkt, term, commit, commit_term }
                }
            },
            LRaftMessage::AppendEntries { term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit } => {
                if LStepDown(s, s_, c, term, sent) {
                    StepKind::StepDown { pkt, new_term: term }
                } else if LFollowerHeartbeat(s, s_, c, term, leader_commit, sent)
                          && !has_entry && prev_index == 0 {
                    StepKind::FollowerHeartbeat { pkt, term, leader_commit }
                } else if LRejectAppendEntries(s, s_, c, term, prev_index, prev_term, has_entry, sent) {
                    StepKind::RejectAppend { pkt, term, prev: prev_index, prev_term, has_entry }
                } else if LFollowerAppendEntries(s, s_, c, term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit, sent) {
                    StepKind::FollowerAppend { pkt, term, leader, prev: prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit }
                } else {
                    assert(LFollowerStaleAppend(s, s_, c, term, prev_index, sent));
                    StepKind::StaleAppend { pkt, term, prev: prev_index }
                }
            },
            LRaftMessage::PreVote { term, candidate, last_log_index, last_log_term, commit, commit_term } => {
                if LStepDown(s, s_, c, term, sent) {
                    StepKind::StepDown { pkt, new_term: term }
                } else if LGrantPreVote(s, s_, c, term, last_log_term, last_log_index, candidate, sent) {
                    StepKind::GrantPreVote { pkt, term, cand: candidate, lli: last_log_index, llt: last_log_term }
                } else if LRejectPreVote(s, s_, c, term, last_log_term, last_log_index, candidate, sent) {
                    StepKind::RejectPreVote { pkt, term, cand: candidate, lli: last_log_index, llt: last_log_term }
                } else {
                    assert(LCommitByVote(s, s_, c, term, commit, commit_term, sent));
                    StepKind::CommitByVote { pkt, term, commit, commit_term }
                }
            },
            LRaftMessage::PreVoteResponse { term, granted, voter, commit, commit_term } => {
                if LStepDown(s, s_, c, term, sent) {
                    StepKind::StepDown { pkt, new_term: term }
                } else {
                    assert(LCommitByVote(s, s_, c, term, commit, commit_term, sent));
                    StepKind::CommitByVote { pkt, term, commit, commit_term }
                }
            },
            // [A8]
            LRaftMessage::ReadProbe { term, ctx } => {
                if LStepDown(s, s_, c, term, sent) {
                    StepKind::StepDown { pkt, new_term: term }
                } else {
                    assert(LReadAck(s, s_, c, term, ctx, sent));
                    StepKind::ReadAck { pkt, term, ctx }
                }
            },
            LRaftMessage::ReadAck { term, ctx, voter } => {
                if LStepDown(s, s_, c, term, sent) {
                    StepKind::StepDown { pkt, new_term: term }
                } else {
                    assert(LReadRecvAck(s, s_, c, term, ctx, voter, sent));
                    StepKind::ReadRecvAck { pkt, term, ctx, voter }
                }
            },
            LRaftMessage::ReadIndexResp { term, ctx, index, .. } => {
                if LStepDown(s, s_, c, term, sent) {
                    StepKind::StepDown { pkt, new_term: term }
                } else {
                    assert(LCommitByVote(s, s_, c, term, index, term, sent));
                    StepKind::CommitByVote { pkt, term, commit: index, commit_term: term }
                }
            },
            LRaftMessage::AppendResponse { term, success, match_index, follower } => {
                if LStepDown(s, s_, c, term, sent) {
                    StepKind::StepDown { pkt, new_term: term }
                } else if exists |f: u64, nmi: u64|
                        LHandleAppendResponse(s, s_, c, term, success, match_index, follower, f, nmi, sent)
                        && f as int == follower && nmi as int == match_index
                        && term == s.current_term {
                    let (f, nmi) = choose |f: u64, nmi: u64|
                        LHandleAppendResponse(s, s_, c, term, success, match_index, follower, f, nmi, sent)
                        && f as int == follower && nmi as int == match_index
                        && term == s.current_term;
                    assert(success);
                    assert(f == follower as u64);
                    assert(nmi == match_index as u64);
                    StepKind::HandleAppendResponse { pkt, term, match_index, follower }
                } else {
                    let (f, nni) = choose |f: u64, nni: u64|
                        LHandleAppendReject(s, s_, c, term, success, match_index, follower, f, nni, sent)
                        && f as int == follower;
                    assert(!success);
                    assert(f == follower as u64);
                    assert(nni == (nni as int) as u64);
                    StepKind::HandleAppendReject { pkt, term, match_index, follower, new_next: nni as int }
                }
            },
        }
    }

    /// Classify a step from RaftActionProducesT.
    pub proof fn classify_step(
        ds: RaftDistributedState, server_id: int,
        s: LState, s_: LState, c: LConstants, sent: Seq<LRaftMessage>, received_from: Option<int>, target: Option<int>,
    ) -> (k: StepKind)
        requires
            RaftActionProducesT(ds, server_id, s, s_, c, sent, received_from, target),
        ensures
            kind_holds(k, ds, server_id, s, s_, c, sent),
            (kind_pkt(k) is Some) == (received_from is Some),
            kind_pkt(k) is Some ==> received_from == Some(kind_pkt(k).unwrap().src),
            (kind_target(k) is Some) == (target is Some),
            kind_target(k) is Some ==> target == kind_target(k),
    {
        if received_from is None {
            // [A9] split on the target first: the two leader sends carry one, every
            // other spontaneous kind carries none (so the target postcondition is
            // immediate and the kinds need not be told apart by their effects).
            if target is Some {
                if exists |follower: int, et: int, ev: int, ec: LConfChange, pli: int, plt: int, he: bool, lc: int|
                        LSendAppendEntries(s, s_, c, follower, et, ev, ec, pli, plt, he, lc, sent)
                        && target == Some(follower) {
                    let (follower, et, ev, ec, pli, plt, he, lc) = choose |follower: int, et: int, ev: int, ec: LConfChange, pli: int, plt: int, he: bool, lc: int|
                        LSendAppendEntries(s, s_, c, follower, et, ev, ec, pli, plt, he, lc, sent)
                        && target == Some(follower);
                    assert(s_ == (LState { next_index: s_.next_index, ..s }));
                    let k = StepKind::SendAppend { follower, entry_term: et, value: ev, entry_change: ec, prev: pli, prev_term: plt, has_entry: he, leader_commit: lc };
                    assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                    k
                } else {
                    let (follower, ctx) = choose |follower: int, ctx: int|
                        LSendReadProbe(s, s_, c, follower, ctx, sent) && target == Some(follower);
                    let k = StepKind::SendReadProbe { follower, ctx };
                    assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                    k
                }
            } else if LTimeout(s, s_, c, sent) && timeout_ok(s, c) {
                let k = StepKind::Timeout;
                assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                k
            } else if exists |value: int| LClientRequest(s, s_, c, value, sent) {
                let value = choose |value: int| LClientRequest(s, s_, c, value, sent);
                let k = StepKind::ClientRequest { value };
                assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                k
            } else if exists |nci: int| LAdvanceCommitIndex(s, s_, c, nci, sent) {
                let nci = choose |nci: int| LAdvanceCommitIndex(s, s_, c, nci, sent);
                let k = StepKind::AdvanceCommit { nci };
                assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                k
            } else if LBecomeLeader(s, s_, c, sent) {
                let k = StepKind::BecomeLeader;
                assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                k
            } else if LLoseElection(s, s_, c, sent) {
                let k = StepKind::LoseElection;
                assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                k
            } else if LAbdicate(s, s_, c, sent) {
                let k = StepKind::Abdicate;
                assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                k
            } else if LPreVote(s, s_, c, sent) {
                let k = StepKind::PreVote;
                assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                k
            } else if exists |ctx: int, ho: bool, o: int| LReadRequest(s, s_, c, ctx, ho, o, sent) {
                let (ctx, ho, o) = choose |ctx: int, ho: bool, o: int| LReadRequest(s, s_, c, ctx, ho, o, sent);
                let k = StepKind::ReadRequest { ctx, has_origin: ho, origin: o };
                assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                k
            } else if LLoadConfig(s, s_, c, sent) {
                let k = StepKind::LoadConfig;
                assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                k
            } else if exists |ch: LConfChange| LProposeConfChange(s, s_, c, ch, sent) {
                let ch = choose |ch: LConfChange| LProposeConfChange(s, s_, c, ch, sent);
                let k = StepKind::ProposeConfChange { change: ch };
                assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                k
            } else {
                let i = choose |i: int| LApplyConfChange(s, s_, c, i, sent);
                let k = StepKind::ApplyConfChange { conf_index: i };
                assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                k
            }
        } else {
            let pkt = choose |pkt: LRaftPacket| #![trigger ds.network.contains(pkt)] {
                &&& received_from == Some(pkt.src)
                &&& ds.network.contains(pkt)
                &&& pkt.dst == server_id
                &&& RaftMessageAction(s, s_, c, pkt.msg, sent)
            };
            classify_message_action(ds, server_id, pkt, s, s_, c, sent)
        }
    }

    /// The parameters of a full distributed step, as one record.
    pub struct Step {
        pub server_id: int,
        pub sent: Seq<LRaftMessage>,
        pub received_from: Option<int>,
        pub target: Option<int>,
        pub kind: StepKind,
    }

    /// Everything RaftDistributedNext says about a step, extracted.
    pub open spec fn step_ok(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step) -> bool {
        let s = ds.server_states[st.server_id];
        let s_ = ds_.server_states[st.server_id];
        let c = ds.server_constants[st.server_id];
        &&& 0 <= st.server_id < ds.num_servers
        &&& (forall |j: int| #![trigger ds_.server_states[j]]
            0 <= j < ds.num_servers && j != st.server_id ==>
            ds_.server_states[j] == ds.server_states[j])
        &&& kind_holds(st.kind, ds, st.server_id, s, s_, c, st.sent)
        &&& (kind_pkt(st.kind) is Some) == (st.received_from is Some)
        &&& (kind_pkt(st.kind) is Some ==> st.received_from == Some(kind_pkt(st.kind).unwrap().src))
        &&& (kind_target(st.kind) is Some) == (st.target is Some)
        &&& (kind_target(st.kind) is Some ==> st.target == kind_target(st.kind))
        &&& (forall |pkt: LRaftPacket| ds.network.contains(pkt) ==> ds_.network.contains(pkt))
        &&& (forall |pkt: LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
            ds_.network.contains(pkt) && !ds.network.contains(pkt) ==> {
                &&& pkt.src == st.server_id
                &&& 0 <= pkt.dst < ds.num_servers
                &&& (exists |i: int| 0 <= i < st.sent.len() && pkt.msg == st.sent[i])
                &&& routed_msg(st.received_from, st.target, pkt)
            })
        &&& ghost_step(ds, ds_, st.server_id, s, s_, c, st.sent)
        &&& LNextAtomic(s, s_, c)
    }

    pub proof fn extract_step(ds: RaftDistributedState, ds_: RaftDistributedState) -> (st: Step)
        requires RaftDistributedNext(ds, ds_)
        ensures step_ok(ds, ds_, st)
    {
        let server_id = choose |sid: int| #![trigger ds.server_states[sid]] {
            &&& 0 <= sid < ds.num_servers
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != sid ==>
                ds_.server_states[j] == ds.server_states[j])
            &&& RaftServerStepWithNetwork(ds, ds_, sid)
        };
        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];
        let (sent, received_from, target) = choose |sp: Seq<LRaftMessage>, rf: Option<int>, tg: Option<int>|
            #![trigger RaftActionProducesT(ds, server_id, s, s_, c, sp, rf, tg)]
            {
                &&& RaftActionProducesT(ds, server_id, s, s_, c, sp, rf, tg)
                &&& (forall |pkt: LRaftPacket| ds.network.contains(pkt) ==> ds_.network.contains(pkt))
                &&& (forall |pkt: LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
                    ds_.network.contains(pkt) && !ds.network.contains(pkt) ==> {
                        &&& pkt.src == server_id
                        &&& 0 <= pkt.dst < ds.num_servers
                        &&& (exists |i: int| 0 <= i < sp.len() && pkt.msg == sp[i])
                        &&& routed_msg(rf, tg, pkt)
                    })
                &&& ghost_step(ds, ds_, server_id, s, s_, c, sp)
            };
        let kind = classify_step(ds, server_id, s, s_, c, sent, received_from, target);
        lemma_action_produces_t_implies_atomic(ds, server_id, s, s_, c, sent, received_from, target);
        let st = Step { server_id, sent, received_from, target, kind };
        assert(kind_holds(st.kind, ds, st.server_id, s, s_, c, st.sent));
        assert(ghost_step(ds, ds_, st.server_id, s, s_, c, st.sent));
        assert(step_ok(ds, ds_, st));
        st
    }
}
