// Step classification for the distributed model: turns the big disjunction
// RaftActionProduces / RaftMessageAction into a ghost enum carrying the
// action's parameters (and the received packet) as witnesses, so that the
// inductive proofs of the log-side invariants can do a plain `match` instead
// of re-deriving the branch from the disjunction in every lemma.

use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::raft_refinement::LNextAtomic;
use crate::protocol::Raft::refinement_proof::state_machine::*;
use vstd::prelude::*;

verus! {

    /// Which atomic action a server step took, with its parameters. Message
    /// triggered kinds carry the packet that was received.
    pub enum StepKind {
        Timeout,
        ClientRequest { value: int },
        /// Any of the three leader sends (strict / advance / any): the state is
        /// unchanged except possibly next_index, and one AppendEntries is sent.
        SendAppend { follower: int, entry_term: int, value: int, prev: int, prev_term: int, has_entry: bool, leader_commit: int },
        AdvanceCommit { nci: int },
        BecomeLeader,
        LoseElection,
        StepDown { pkt: LRaftPacket, new_term: int },
        GrantVote { pkt: LRaftPacket, term: int, cand: int, lli: int, llt: int },
        RejectVote { pkt: LRaftPacket, term: int, cand: int, lli: int, llt: int },
        CommitByVote { pkt: LRaftPacket, term: int, commit: int, commit_term: int },
        ReceiveVoteGranted { pkt: LRaftPacket, term: int, voter: int },
        FollowerAppendStrict { pkt: LRaftPacket, term: int, leader: int, prev: int, prev_term: int, value: int, has_entry: bool, leader_commit: int },
        FollowerAppendAny { pkt: LRaftPacket, term: int, leader: int, prev: int, prev_term: int, entry_term: int, value: int, has_entry: bool, leader_commit: int },
        RejectAppend { pkt: LRaftPacket, term: int, prev: int, prev_term: int, has_entry: bool },
        StaleAppend { pkt: LRaftPacket, term: int, prev: int },
        HandleAppendResponse { pkt: LRaftPacket, term: int, match_index: int, follower: int },
        HandleAppendReject { pkt: LRaftPacket, term: int, match_index: int, follower: int },
        HandleAppendRejectTo { pkt: LRaftPacket, term: int, match_index: int, follower: int, new_next: int },
    }

    /// The packet a message-triggered kind carries.
    pub open spec fn kind_pkt(k: StepKind) -> Option<LRaftPacket> {
        match k {
            StepKind::StepDown { pkt, .. } => Some(pkt),
            StepKind::GrantVote { pkt, .. } => Some(pkt),
            StepKind::RejectVote { pkt, .. } => Some(pkt),
            StepKind::CommitByVote { pkt, .. } => Some(pkt),
            StepKind::ReceiveVoteGranted { pkt, .. } => Some(pkt),
            StepKind::FollowerAppendStrict { pkt, .. } => Some(pkt),
            StepKind::FollowerAppendAny { pkt, .. } => Some(pkt),
            StepKind::RejectAppend { pkt, .. } => Some(pkt),
            StepKind::StaleAppend { pkt, .. } => Some(pkt),
            StepKind::HandleAppendResponse { pkt, .. } => Some(pkt),
            StepKind::HandleAppendReject { pkt, .. } => Some(pkt),
            StepKind::HandleAppendRejectTo { pkt, .. } => Some(pkt),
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
            StepKind::Timeout => LTimeout(s, s_, c, sent),
            StepKind::ClientRequest { value } => LClientRequest(s, s_, c, value, sent),
            StepKind::SendAppend { follower, entry_term, value, prev, prev_term, has_entry, leader_commit } => {
                &&& s.role is Leader
                &&& c.servers.contains(follower)
                &&& ae_payload_ok(s, entry_term, value, prev, prev_term, has_entry)
                &&& leader_commit <= s.commit_index
                &&& (leader_commit == s.commit_index || 0 <= leader_commit)
                &&& (!has_entry && prev == 0 ==> heartbeat_commit_ok(s, follower, leader_commit))
                &&& s_ == (LState { next_index: s_.next_index, ..s })
                &&& sent == seq![LRaftMessage::AppendEntries {
                    term: s.current_term, leader: c.my_id, prev_index: prev, prev_term: prev_term,
                    entry_term: entry_term, value: value, has_entry: has_entry, leader_commit: leader_commit,
                }]
            },
            StepKind::AdvanceCommit { nci } => LAdvanceCommitIndex(s, s_, c, nci, sent),
            StepKind::BecomeLeader => LBecomeLeader(s, s_, c, sent),
            StepKind::LoseElection => LLoseElection(s, s_, c, sent),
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
                &&& log_up_to_date(s, llt, lli)
            },
            StepKind::RejectVote { pkt, term, cand, lli, llt } => {
                &&& pkt.msg == LRaftMessage::RequestVote {
                    term, candidate: cand, last_log_index: lli, last_log_term: llt,
                    commit: pkt.msg->RequestVote_commit, commit_term: pkt.msg->RequestVote_commit_term,
                }
                &&& LRejectVote(s, s_, c, term, llt, lli, cand, sent)
            },
            StepKind::CommitByVote { pkt, term, commit, commit_term } => {
                &&& (pkt.msg is RequestVote || pkt.msg is VoteResponse)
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
            StepKind::FollowerAppendStrict { pkt, term, leader, prev, prev_term, value, has_entry, leader_commit } => {
                &&& pkt.msg == LRaftMessage::AppendEntries {
                    term, leader, prev_index: prev, prev_term,
                    entry_term: pkt.msg->AppendEntries_entry_term,
                    value, has_entry, leader_commit,
                }
                &&& (has_entry ==> pkt.msg->AppendEntries_entry_term == term)
                &&& (!has_entry ==> prev == 0)
                &&& LFollowerAppendEntries(s, s_, c, term, leader, prev, prev_term, value, has_entry, leader_commit, sent)
                &&& prev_log_ok(s, prev, prev_term)
                &&& append_pos_ok(s, prev, has_entry)
            },
            StepKind::FollowerAppendAny { pkt, term, leader, prev, prev_term, entry_term, value, has_entry, leader_commit } => {
                &&& pkt.msg == LRaftMessage::AppendEntries {
                    term, leader, prev_index: prev, prev_term, entry_term, value, has_entry, leader_commit,
                }
                &&& LFollowerAppendEntriesAny(s, s_, c, term, leader, prev, prev_term, entry_term, value, has_entry, leader_commit, sent)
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
            StepKind::HandleAppendReject { pkt, term, match_index, follower } => {
                &&& pkt.msg == LRaftMessage::AppendResponse { term, success: false, match_index, follower }
                &&& 0 <= follower <= u64::MAX as int
                &&& LHandleAppendReject(s, s_, c, term, false, match_index, follower, follower as u64, sent)
            },
            StepKind::HandleAppendRejectTo { pkt, term, match_index, follower, new_next } => {
                &&& pkt.msg == LRaftMessage::AppendResponse { term, success: false, match_index, follower }
                &&& 0 <= follower <= u64::MAX as int
                &&& 0 <= new_next <= u64::MAX as int
                &&& LHandleAppendRejectTo(s, s_, c, term, false, match_index, follower,
                        follower as u64, new_next as u64, sent)
            },
        }
    }

    pub open spec fn msg_term_of(m: LRaftMessage) -> int {
        match m {
            LRaftMessage::RequestVote { term, .. } => term,
            LRaftMessage::VoteResponse { term, .. } => term,
            LRaftMessage::AppendEntries { term, .. } => term,
            LRaftMessage::AppendResponse { term, .. } => term,
        }
    }

    pub open spec fn msg_commit_of(m: LRaftMessage) -> int {
        match m {
            LRaftMessage::RequestVote { commit, .. } => commit,
            LRaftMessage::VoteResponse { commit, .. } => commit,
            _ => 0int,
        }
    }

    pub open spec fn msg_commit_term_of(m: LRaftMessage) -> int {
        match m {
            LRaftMessage::RequestVote { commit_term, .. } => commit_term,
            LRaftMessage::VoteResponse { commit_term, .. } => commit_term,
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
                          && log_up_to_date(s, last_log_term, last_log_index) {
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
            LRaftMessage::AppendEntries { term, leader, prev_index, prev_term, entry_term, value, has_entry, leader_commit } => {
                if LStepDown(s, s_, c, term, sent) {
                    StepKind::StepDown { pkt, new_term: term }
                } else if LFollowerAppendEntries(s, s_, c, term, leader, prev_index, prev_term, value, has_entry, leader_commit, sent)
                          && prev_log_ok(s, prev_index, prev_term)
                          && append_pos_ok(s, prev_index, has_entry)
                          && (has_entry ==> entry_term == term)
                          && (!has_entry ==> prev_index == 0) {
                    StepKind::FollowerAppendStrict { pkt, term, leader, prev: prev_index, prev_term, value, has_entry, leader_commit }
                } else if LRejectAppendEntries(s, s_, c, term, prev_index, prev_term, has_entry, sent) {
                    StepKind::RejectAppend { pkt, term, prev: prev_index, prev_term, has_entry }
                } else if LFollowerAppendEntriesAny(s, s_, c, term, leader, prev_index, prev_term, entry_term, value, has_entry, leader_commit, sent) {
                    StepKind::FollowerAppendAny { pkt, term, leader, prev: prev_index, prev_term, entry_term, value, has_entry, leader_commit }
                } else {
                    assert(LFollowerStaleAppend(s, s_, c, term, prev_index, sent));
                    StepKind::StaleAppend { pkt, term, prev: prev_index }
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
                } else if exists |f: u64|
                        LHandleAppendReject(s, s_, c, term, success, match_index, follower, f, sent)
                        && f as int == follower {
                    let f = choose |f: u64|
                        LHandleAppendReject(s, s_, c, term, success, match_index, follower, f, sent)
                        && f as int == follower;
                    assert(!success);
                    assert(f == follower as u64);
                    StepKind::HandleAppendReject { pkt, term, match_index, follower }
                } else {
                    let (f, nni) = choose |f: u64, nni: u64|
                        LHandleAppendRejectTo(s, s_, c, term, success, match_index, follower, f, nni, sent)
                        && f as int == follower;
                    assert(!success);
                    assert(f == follower as u64);
                    assert(nni == (nni as int) as u64);
                    StepKind::HandleAppendRejectTo { pkt, term, match_index, follower, new_next: nni as int }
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
            (k is SendAppend) == (target is Some),
            k is SendAppend ==> target == Some(k->SendAppend_follower),
    {
        if received_from is None {
            if LTimeout(s, s_, c, sent) {
                let k = StepKind::Timeout;
                assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                k
            } else if exists |value: int| LClientRequest(s, s_, c, value, sent) {
                let value = choose |value: int| LClientRequest(s, s_, c, value, sent);
                let k = StepKind::ClientRequest { value };
                assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                k
            } else if exists |follower: int, ev: int, pli: int, plt: int, he: bool|
                    LSendAppendEntries(s, s_, c, follower, ev, pli, plt, he, sent)
                    && (he || pli > 0 || heartbeat_commit_ok(s, follower, s.commit_index))
                    && target == Some(follower) {
                let (follower, ev, pli, plt, he) = choose |follower: int, ev: int, pli: int, plt: int, he: bool|
                    LSendAppendEntries(s, s_, c, follower, ev, pli, plt, he, sent)
                    && (he || pli > 0 || heartbeat_commit_ok(s, follower, s.commit_index))
                    && target == Some(follower);
                assert(s_ == (LState { next_index: s_.next_index, ..s }));
                assert(ae_payload_ok(s, s.current_term, ev, pli, plt, he));
                let k = StepKind::SendAppend { follower, entry_term: s.current_term, value: ev, prev: pli, prev_term: plt, has_entry: he, leader_commit: s.commit_index };
                assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                k
            } else if exists |follower: int, et: int, ev: int, pli: int, plt: int, lc: int, fu: u64|
                    LSendAppendEntriesAdvance(s, s_, c, follower, et, ev, pli, plt, lc, fu, sent)
                    && target == Some(follower) {
                let (follower, et, ev, pli, plt, lc, fu) = choose |follower: int, et: int, ev: int, pli: int, plt: int, lc: int, fu: u64|
                    LSendAppendEntriesAdvance(s, s_, c, follower, et, ev, pli, plt, lc, fu, sent)
                    && target == Some(follower);
                assert(s_ == (LState { next_index: s_.next_index, ..s }));
                let k = StepKind::SendAppend { follower, entry_term: et, value: ev, prev: pli, prev_term: plt, has_entry: true, leader_commit: lc };
                assert(kind_holds(k, ds, server_id, s, s_, c, sent));
                k
            } else if exists |follower: int, et: int, ev: int, pli: int, plt: int, he: bool, lc: int|
                    LSendAppendEntriesAny(s, s_, c, follower, et, ev, pli, plt, he, lc, sent)
                    && target == Some(follower) {
                let (follower, et, ev, pli, plt, he, lc) = choose |follower: int, et: int, ev: int, pli: int, plt: int, he: bool, lc: int|
                    LSendAppendEntriesAny(s, s_, c, follower, et, ev, pli, plt, he, lc, sent)
                    && target == Some(follower);
                assert(s_ == (LState { next_index: s_.next_index, ..s }));
                let k = StepKind::SendAppend { follower, entry_term: et, value: ev, prev: pli, prev_term: plt, has_entry: he, leader_commit: lc };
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
            } else {
                assert(LLoseElection(s, s_, c, sent));
                let k = StepKind::LoseElection;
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
        &&& (st.kind is SendAppend) == (st.target is Some)
        &&& (st.kind is SendAppend ==> st.target == Some(st.kind->SendAppend_follower))
        &&& (forall |pkt: LRaftPacket| ds.network.contains(pkt) ==> ds_.network.contains(pkt))
        &&& (forall |pkt: LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
            ds_.network.contains(pkt) && !ds.network.contains(pkt) ==> {
                &&& pkt.src == st.server_id
                &&& 0 <= pkt.dst < ds.num_servers
                &&& (exists |i: int| 0 <= i < st.sent.len() && pkt.msg == st.sent[i])
                &&& routed(st.received_from, st.target, pkt.dst)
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
                        &&& routed(rf, tg, pkt.dst)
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
