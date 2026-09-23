use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::raft_refinement::LNextAtomic;
use crate::protocol::Raft::refinement_proof::state_machine::*;
use vstd::prelude::*;
use vstd::{map::*, seq::*, set::*};

verus! {

    // =========================================================================
    // Message Invariant 1: Sender Integrity
    // =========================================================================
    //
    // Every packet's src field matches the identity field in the message.
    // This follows from the network model: src == server_id, and the message
    // fields (candidate, voter, leader, follower) are set to c.my_id == server_id.

    pub open spec fn SenderIntegrity(ds: RaftDistributedState) -> bool {
        forall |p: LRaftPacket| #![trigger ds.network.contains(p)] ds.network.contains(p) ==> {
            &&& 0 <= p.src < ds.num_servers
            &&& 0 <= p.dst < ds.num_servers
            &&& match p.msg {
                LRaftMessage::RequestVote { candidate, .. } => p.src == candidate,
                LRaftMessage::VoteResponse { voter, .. } => p.src == voter,
                LRaftMessage::AppendEntries { leader, .. } => p.src == leader,
                LRaftMessage::AppendResponse { follower, .. } => p.src == follower,
                LRaftMessage::PreVote { candidate, .. } => p.src == candidate,
                LRaftMessage::PreVoteResponse { voter, .. } => p.src == voter,
                // [A8] an echo names its sender; a probe and a read answer name nobody
                LRaftMessage::ReadProbe { .. } => true,
                LRaftMessage::ReadAck { voter, .. } => p.src == voter,
                LRaftMessage::ReadIndexResp { .. } => true,
            }
        }
    }

    // =========================================================================
    // Message Invariant 2: Vote Response Integrity
    // =========================================================================
    //
    // If a VoteResponse{granted: true, term: t, voter: v} packet is in the
    // network going to destination d, then:
    // - v actually has voted (has_voted == true, voted_for == d at term t)
    // - OR v has moved to a term higher than t
    //
    // The `voted_for == p.dst` clause uses the routing constraint in the
    // network model: VoteResponse packets are routed back to the candidate
    // that sent the RequestVote (received_from == Some(pkt.src)).

    pub open spec fn VoteResponseIntegrity(ds: RaftDistributedState) -> bool {
        forall |p: LRaftPacket| #![trigger ds.network.contains(p)] ds.network.contains(p) ==>
            match p.msg {
                LRaftMessage::VoteResponse { term: t, granted, voter: v, .. } => {
                    granted ==> {
                        &&& 0 <= v < ds.num_servers
                        &&& p.src == v
                        &&& (ds.server_states[v].current_term > t
                            || (ds.server_states[v].current_term == t
                                && ds.server_states[v].has_voted
                                && ds.server_states[v].voted_for == p.dst))
                    }
                }
                _ => true,
            }
    }

    // =========================================================================
    // Message Invariant 2b: VoteResponse -> RequestVote provenance
    // =========================================================================
    //
    // Every granted VoteResponse packet in the network has a matching
    // RequestVote packet in the network from the candidate to the voter
    // for the same term.
    //
    // This is a packet-level provenance hook needed when we later connect
    // overlap-voter witnesses back to request-vote context.

    pub open spec fn VoteResponseHasRequestVote(ds: RaftDistributedState) -> bool {
        forall |p: LRaftPacket| #![trigger ds.network.contains(p)] ds.network.contains(p) ==>
            match p.msg {
                LRaftMessage::VoteResponse { term: t, granted, voter: v, .. } => {
                    granted ==> exists |req: LRaftPacket| #![trigger ds.network.contains(req)] {
                        &&& ds.network.contains(req)
                        &&& req.src == p.dst
                        &&& req.dst == v
                        &&& req.msg matches LRaftMessage::RequestVote {
                            term,
                            candidate,
                            ..
                        }
                        &&& term == t
                        &&& candidate == p.dst
                    }
                }
                _ => true,
            }
    }

    // =========================================================================
    // Message Invariant 2b'': RequestVote last_log_term < term
    // =========================================================================
    //
    // For any in-network RequestVote with last_log_index > 0, we have
    // last_log_term < term. This holds because LTimeout creates the RV
    // with term = s.current_term + 1 and last_log_term = s.log.last().term,
    // and CurrentTermGeLogTerms gives s.log.last().term <= s.current_term < term.
    //
    // When last_log_index == 0, last_log_term == 0, so the bound is trivially
    // satisfied as long as term > 0 (which holds since term starts at 1+).

    pub open spec fn RequestVoteLastLogTermBound(ds: RaftDistributedState) -> bool {
        forall |p: LRaftPacket| #![trigger ds.network.contains(p)] ds.network.contains(p) ==>
            match p.msg {
                LRaftMessage::RequestVote {
                    term: t,
                    last_log_index: last_idx,
                    last_log_term: last_term,
                    ..
                } => {
                    last_idx > 0 ==> last_term < t
                }
                _ => true,
            }
    }

    // =========================================================================
    // Message Invariant 2c': RequestVote log params consistent per (candidate, term)
    // =========================================================================
    //
    // All RequestVote packets from the same candidate at the same term carry
    // identical (last_log_index, last_log_term). This holds because LTimeout
    // produces exactly one message per invocation and increments the term,
    // so all copies at a given term originate from the same step.

    pub open spec fn RequestVoteLogParamsConsistent(ds: RaftDistributedState) -> bool {
        forall |p1: LRaftPacket, p2: LRaftPacket|
            #![trigger ds.network.contains(p1), ds.network.contains(p2)]
            ds.network.contains(p1) && ds.network.contains(p2)
            && (p1.msg is RequestVote) && (p2.msg is RequestVote)
            && p1.msg->RequestVote_term == p2.msg->RequestVote_term
            && p1.msg->RequestVote_candidate == p2.msg->RequestVote_candidate
        ==> {
            &&& p1.msg->RequestVote_last_log_index == p2.msg->RequestVote_last_log_index
            &&& p1.msg->RequestVote_last_log_term == p2.msg->RequestVote_last_log_term
        }
    }

    // =========================================================================
    // Message Invariant 4: One Vote Per Term in Network
    // =========================================================================
    //
    // Each server votes at most once per term. If two VoteResponse{granted: true}
    // packets have the same voter and term, they have the same destination.
    // This follows from the has_voted guard in LGrantVote: a server only sends
    // VoteResponse{granted: true} when !has_voted (first vote in that term).

    pub open spec fn OneVotePerTermInNetwork(ds: RaftDistributedState) -> bool {
        forall |p1: LRaftPacket, p2: LRaftPacket| #![trigger ds.network.contains(p1), ds.network.contains(p2)]
            ds.network.contains(p1) && ds.network.contains(p2) ==>
            match p1.msg {
                LRaftMessage::VoteResponse { term: t1, granted: g1, voter: v1, .. } =>
                    match p2.msg {
                        LRaftMessage::VoteResponse { term: t2, granted: g2, voter: v2, .. } =>
                            (g1 && g2 && v1 == v2 && t1 == t2) ==> p1.dst == p2.dst,
                        _ => true,
                    },
                _ => true,
            }
    }

    // =========================================================================
    // Message Invariant 8a: Current Term >= Log Entry Terms
    // =========================================================================
    //
    // For every server, every log entry's term is <= the server's current_term.
    //
    // This is an auxiliary invariant needed for LogTermsMonotonic. It holds
    // because every appended entry has term <= current_term at append time:
    //   - LClientRequest: entry.term = s.current_term
    //   - LFollowerAppendEntries: entry.term = ae_term, and s_.current_term = ae_term
    // And current_term is monotonically non-decreasing, so existing entries
    // remain bounded.

    pub open spec fn CurrentTermGeLogTerms(ds: RaftDistributedState) -> bool {
        forall |i: int, k: int|
            #![trigger ds.server_states[i].log[k]]
            0 <= i < ds.num_servers
            && 0 <= k < ds.server_states[i].log.len()
        ==> ds.server_states[i].log[k].term <= ds.server_states[i].current_term
    }

    // =========================================================================
    // Message Invariant 8b: Log Terms Monotonic
    // =========================================================================
    //
    // For every server, log entry terms are monotonically non-decreasing:
    //   forall j, k: 0 <= j <= k < log.len() ==> log[j].term <= log[k].term
    //
    // This holds because the simplified Raft spec only appends entries, and
    // every appended entry has term >= current_term at the time of the append:
    //   - LClientRequest: appends LLogEntry { term: s.current_term, .. }
    //   - LFollowerAppendEntries: appends LLogEntry { term: ae_term, .. }
    //     where ae_term >= s.current_term
    // Since current_term is monotonically non-decreasing and existing entries
    // are never modified (no log truncation), the last entry's term is always
    // >= the current_term at the time of the previous append, ensuring
    // monotonicity across the entire log.

    pub open spec fn LogTermsMonotonic(ds: RaftDistributedState) -> bool {
        forall |i: int, j: int, k: int|
            #![trigger ds.server_states[i].log[j], ds.server_states[i].log[k]]
            0 <= i < ds.num_servers
            && 0 <= j <= k
            && k < ds.server_states[i].log.len()
        ==> ds.server_states[i].log[j].term <= ds.server_states[i].log[k].term
    }

    // =========================================================================
    // Message Invariant 8c: Terms Non-Negative
    // =========================================================================
    //
    // For every server:
    //   - current_term >= 0
    //   - All log entry terms >= 0
    //
    // This holds because:
    //   - LInit sets current_term = 0 and log = []
    //   - LTimeout: current_term' = current_term + 1 >= 1
    //   - LClientRequest: appends at current_term >= 0
    //   - LFollowerAppendEntries: ae_term >= current_term >= 0
    //   - Step-ups to higher terms maintain non-negativity by IH

    pub open spec fn TermsNonNegative(ds: RaftDistributedState) -> bool {
        &&& (forall |i: int|
            #![trigger ds.server_states[i].current_term]
            0 <= i < ds.num_servers
            ==> ds.server_states[i].current_term >= 0)
        &&& (forall |i: int, k: int|
            #![trigger ds.server_states[i].log[k]]
            0 <= i < ds.num_servers
            && 0 <= k < ds.server_states[i].log.len()
            ==> ds.server_states[i].log[k].term >= 0)
    }

}
