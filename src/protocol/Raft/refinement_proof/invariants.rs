use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::read_index::*;
use crate::protocol::Raft::raft_composite::*;
use crate::protocol::Raft::raft_refinement::LNextAtomic;
use crate::protocol::Raft::refinement_proof::state_machine::*;
use crate::protocol::Raft::refinement_proof::message_invariants::*;
use crate::protocol::Raft::refinement_proof::log_invariants::*;
use crate::common::collections::sets::*;
use vstd::prelude::*;
use vstd::{map::*, seq::*, set::*, set_lib::*};

verus! {

    // =========================================================================
    // Invariant 1: Election Safety
    // At most one leader per term across all servers.
    // =========================================================================

    pub open spec fn ElectionSafety(ds: RaftDistributedState) -> bool {
        forall |i: int, j: int| #![trigger ds.server_states[i], ds.server_states[j]]
            0 <= i < ds.num_servers && 0 <= j < ds.num_servers
            && ds.server_states[i].role is Leader
            && ds.server_states[j].role is Leader
            && ds.server_states[i].current_term == ds.server_states[j].current_term
            ==> i == j
    }

    // =========================================================================
    // Invariant 2: Log Matching
    // If two servers have entries at the same index with the same term,
    // then all preceding entries also match.
    // =========================================================================

    pub open spec fn LogMatching(ds: RaftDistributedState) -> bool {
        forall |i: int, j: int, k: int| #![trigger ds.server_states[i], ds.server_states[j].log[k]] #![trigger ds.server_states[i].log[k], ds.server_states[j]]
            0 <= i < ds.num_servers && 0 <= j < ds.num_servers
            && 0 <= k < ds.server_states[i].log.len()
            && 0 <= k < ds.server_states[j].log.len()
            && ds.server_states[i].log[k].term == ds.server_states[j].log[k].term
            ==> (forall |m: int| 0 <= m <= k
                && m < ds.server_states[i].log.len()
                && m < ds.server_states[j].log.len()
                ==> ds.server_states[i].log[m] == ds.server_states[j].log[m])
    }

    // =========================================================================
    // Invariant 4: State Machine Safety
    // If any server has applied a log entry at a given index, no other server
    // will ever apply a different entry for that index.
    //
    // This follows from Log Matching + Leader Completeness: committed
    // entries are never overwritten.
    // =========================================================================

    pub open spec fn StateMachineSafety(ds: RaftDistributedState) -> bool {
        forall |i: int, j: int, k: int| #![trigger ds.server_states[i], ds.server_states[j].log[k]] #![trigger ds.server_states[j], ds.server_states[i].log[k]]
            0 <= i < ds.num_servers && 0 <= j < ds.num_servers
            && 0 <= k < ds.server_states[i].commit_index
            && 0 <= k < ds.server_states[j].commit_index
            && k < ds.server_states[i].log.len()
            && k < ds.server_states[j].log.len()
            ==> ds.server_states[i].log[k] == ds.server_states[j].log[k]
    }

    // =========================================================================
    // Supporting invariants for Election Safety
    // =========================================================================

    /// Each voter in a leader/candidate's votes_granted set is a valid server ID
    pub open spec fn VotesGrantedAreServers(ds: RaftDistributedState) -> bool {
        forall |i: int, v: int|
            0 <= i < ds.num_servers
            && ds.server_states[i].votes_granted.contains(v)
            ==> 0 <= v < ds.num_servers
    }

    /// A leader/candidate has itself in its votes_granted set
    /// (Leaders and Candidates always start by voting for themselves)
    pub open spec fn CandidateOrLeaderVotedForSelf(ds: RaftDistributedState) -> bool {
        forall |i: int| #![trigger ds.server_states[i]] #![trigger ds.server_constants[i]]
            0 <= i < ds.num_servers
            && (ds.server_states[i].role is Candidate || ds.server_states[i].role is Leader)
            ==> ds.server_states[i].votes_granted.contains(ds.server_constants[i].my_id)
    }

    /// A leader/candidate has voted for itself (voted_for == i).
    /// LTimeout sets voted_for = my_id when becoming Candidate. All transitions
    /// that preserve Candidate/Leader role also preserve voted_for.
    pub open spec fn CandidateOrLeaderVotedForSelfId(ds: RaftDistributedState) -> bool {
        forall |i: int| #![trigger ds.server_states[i]]
            0 <= i < ds.num_servers
            && (ds.server_states[i].role is Candidate || ds.server_states[i].role is Leader)
            ==> ds.server_states[i].has_voted && ds.server_states[i].voted_for == i
    }

    /// Network-level invariant: if server i is a Leader or Candidate with voter v
    /// in its votes_granted set, then voter v voted for i in i's current term.
    /// This links the local votes_granted set to the global voting state.
    ///
    /// Network-based vote tracking: if v is in candidate/leader i's votes_granted,
    /// there must be a VoteResponse{granted: true, term: i.current_term} packet
    /// in the network from v to i.
    ///
    /// This formulation is inductive because:
    /// 1. The network is monotonic (packets are never removed).
    /// 2. When LHandleVoteResponseMsg adds voter v, the received VoteResponse
    ///    packet is already in the network (with the right term, by the new
    ///    term check guard).
    /// 3. votes_granted is reset on term change (step_down or LTimeout), so
    ///    old votes from previous terms don't carry over.
    ///
    /// Combined with OneVotePerTermInNetwork, this gives ElectionSafety:
    /// two leaders at the same term would need overlapping quorums, but the
    /// quorum intersection voter has a unique VoteResponse destination.
    pub open spec fn VotersVotedForCandidate(ds: RaftDistributedState) -> bool {
        forall |i: int, v: int|
            0 <= i < ds.num_servers
            && 0 <= v < ds.num_servers
            && v != i
            && (ds.server_states[i].role is Candidate || ds.server_states[i].role is Leader)
            && ds.server_states[i].votes_granted.contains(v)
            ==> exists |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                &&& ds.network.contains(p)
                &&& p.dst == i
                &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
                &&& term == ds.server_states[i].current_term
                &&& granted
                &&& voter == v
            }
    }

    /// Commit index is bounded by log length
    pub open spec fn CommitIndexBounded(ds: RaftDistributedState) -> bool {
        forall |i: int| #![trigger ds.server_states[i]]
            0 <= i < ds.num_servers
            ==> ds.server_states[i].commit_index <= ds.server_states[i].log.len()
    }

    // =========================================================================
    // Invariant: RequestVoteSenderState
    // =========================================================================
    //
    // If RequestVote{term: T, candidate: d} is in the network, then:
    //   d.current_term > T, or (d.current_term == T && d.has_voted && d.voted_for == d)
    //
    // This is analogous to VoteResponseIntegrity but for RequestVote packets.
    // At creation (LTimeout): d.current_term = T, has_voted = true, voted_for = d.
    // After creation: term monotonicity + voted_for only changes when term changes.

    pub open spec fn RequestVoteSenderState(ds: RaftDistributedState) -> bool {
        forall |p: LRaftPacket| #![trigger ds.network.contains(p)] ds.network.contains(p) ==>
            match p.msg {
                LRaftMessage::RequestVote { term: t, candidate: d, .. } => {
                    &&& 0 <= d < ds.num_servers
                    &&& p.src == d
                    &&& (ds.server_states[d].current_term > t
                        || (ds.server_states[d].current_term == t
                            && ds.server_states[d].has_voted
                            && ds.server_states[d].voted_for == d))
                }
                _ => true,
            }
    }

    // =========================================================================
    // Invariant: CandidateVoteDestinationUnique
    // =========================================================================
    //
    // If RequestVote{term: T, candidate: d} and
    // VoteResponse{term: T, voter: d, granted: true, dst: c} are both
    // in the network, then c == d (i.e., d only voted for itself at term T).
    //
    // Proof: by RequestVoteSenderState, d.current_term >= T.
    // Case d.current_term == T: by RequestVoteSenderState, d.voted_for == d.
    //   By VoteResponseIntegrity, d.voted_for == c. So c == d.
    // Case d.current_term > T: by VoteResponseIntegrity, d.current_term > T or
    //   (d.current_term == T && ...). Since d.current_term > T, both are consistent.
    //   But the VoteResponse{T, voter: d, granted: true} could only have been created
    //   when d.current_term was <= T. By the has_voted guard in LGrantVote, d could only
    //   vote for the same candidate it first voted for at term T, which is d.
    //   This case is handled inductively (not from single-state reasoning alone).

    pub open spec fn CandidateVoteDestinationUnique(ds: RaftDistributedState) -> bool {
        forall |p_req: LRaftPacket, p_vote: LRaftPacket| #![trigger ds.network.contains(p_req), ds.network.contains(p_vote)]
            ds.network.contains(p_req) && ds.network.contains(p_vote) ==>
            match p_req.msg {
                LRaftMessage::RequestVote { term: t_req, candidate: d, .. } =>
                    match p_vote.msg {
                        LRaftMessage::VoteResponse { term: t_vote, granted, voter: v, .. } =>
                            (granted && t_req == t_vote && v == d)
                                ==> p_vote.dst == d,
                        _ => true,
                    },
                _ => true,
            }
    }

    // =========================================================================
    // Composite Invariant
    // =========================================================================

    /// The full inductive invariant: conjunction of all safety invariants
    pub open spec fn RaftSafetyInvariant(ds: RaftDistributedState) -> bool {
        &&& WellFormedRaftDistributed(ds)
        // Election
        &&& ElectionSafety(ds)
        &&& VotesGrantedAreServers(ds)
        &&& CandidateOrLeaderVotedForSelf(ds)
        &&& CandidateOrLeaderVotedForSelfId(ds)
        &&& VotersVotedForCandidate(ds)
        // Message invariants
        &&& SenderIntegrity(ds)
        &&& VoteResponseIntegrity(ds)
        &&& VoteResponseHasRequestVote(ds)
        &&& OneVotePerTermInNetwork(ds)
        &&& RequestVoteSenderState(ds)
        &&& RequestVoteLastLogTermBound(ds)
        &&& RequestVoteLogParamsConsistent(ds)
        &&& CandidateVoteDestinationUnique(ds)
        // Log structure
        &&& CommitIndexBounded(ds)
        &&& CurrentTermGeLogTerms(ds)
        &&& LogTermsMonotonic(ds)
        &&& TermsNonNegative(ds)
        // Log safety (round 3): the history-variable bundle and its two
        // classical consequences.
        &&& LogInvariants(ds)
        &&& LogMatching(ds)
        &&& StateMachineSafety(ds)
    }

    // =========================================================================
    // Invariant holds at init
    // =========================================================================

    pub proof fn lemma_init_establishes_invariant(ds: RaftDistributedState)
        requires RaftDistributedInit(ds)
        ensures RaftSafetyInvariant(ds)
    {
        // All servers start as Followers with empty logs and votes; the network
        // and every history variable are empty: every conjunct is vacuous or
        // trivial. The log bundle has its own init lemma.
        lemma_log_invariants_init(ds);
        lemma_log_matching_from_invariants(ds);
        lemma_sms_from_invariants(ds);
    }

    // =========================================================================
    // Election Safety Induction Proof
    // =========================================================================

    /// [A9] Election safety follows from the term records: every leader owns
    /// its term's log and is that term's recorded leader, so two leaders at
    /// one term are the same server.
    pub proof fn lemma_election_safety_from_leaders(ds: RaftDistributedState)
        requires LeadersOwnTermLogs(ds),
        ensures ElectionSafety(ds),
    {
        assert forall |i: int, j: int| #![trigger ds.server_states[i], ds.server_states[j]]
            0 <= i < ds.num_servers && 0 <= j < ds.num_servers
            && ds.server_states[i].role is Leader
            && ds.server_states[j].role is Leader
            && ds.server_states[i].current_term == ds.server_states[j].current_term
            implies i == j by {
            let t = ds.server_states[i].current_term;
            assert(ds.term_leader[t] == i);
            assert(ds.term_leader[t] == j);
        }
    }

    // =========================================================================
    // Supporting invariant induction: VotesGrantedAreServers
    // =========================================================================

    /// Helper: characterize what LNext can do to votes_granted.
    /// Every element of s_.votes_granted is either in s.votes_granted,
    /// or equals c.my_id, or is in c.servers.
    spec fn votes_granted_change_bounded(
        s: LState, s_: LState, c: LConstants
    ) -> bool {
        forall |v: int| s_.votes_granted.contains(v) ==> {
            ||| s.votes_granted.contains(v)
            ||| v == c.my_id
            ||| c.servers.contains(v)
        }
    }

    /// Prove that LNext preserves the property that votes_granted elements
    /// come from {old votes} ∪ {my_id} ∪ c.servers.
    proof fn lemma_lnext_votes_bounded(s: LState, s_: LState, c: LConstants)
        requires LNextAtomic(s, s_, c)
        ensures votes_granted_change_bounded(s, s_, c)
    {
        // LNext is a disjunction. Verus will case-split on which branch is taken.
        // For each branch, the spec explicitly sets s_.votes_granted to one of:
        //   - s.votes_granted (frame, most branches)
        //   - Set::empty().insert(c.my_id) (LTimeout)
        //   - s.votes_granted.insert(voter) or s_mid.votes_granted.insert(voter)
        //     where c.servers.contains(voter) (LReceiveVoteGranted, LReceiveVoteAndBecomeLeader)
        //   - Set::empty() (step_down_if_needed with higher term)
        //   - s.votes_granted (via step_down_if_needed with same term)
        //
        // In all cases, every element of s_.votes_granted is either in
        // s.votes_granted, equals c.my_id, or is in c.servers.
        //
        // Note: step_down_if_needed(s, term) when term > s.current_term sets
        // votes_granted = Set::empty(). When term <= current_term, returns s unchanged.
        // The s_mid passed to sub-actions has votes_granted ⊆ s.votes_granted ∪ {}.
    }

    proof fn lemma_votes_granted_are_servers_inductive(
        ds: RaftDistributedState, ds_: RaftDistributedState
    )
        requires
            WellFormedRaftDistributed(ds),
            VotesGrantedAreServers(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            VotesGrantedAreServers(ds_)
    {
        lemma_distributed_next_implies_legacy(ds, ds_);
        let server_id = choose |server_id: int| #![trigger ds.server_states[server_id]] #![trigger ds_.server_states[server_id]] #![trigger ds.server_constants[server_id]] {
            &&& 0 <= server_id < ds.num_servers
            &&& LNextAtomic(ds.server_states[server_id], ds_.server_states[server_id], ds.server_constants[server_id])
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != server_id ==>
                ds_.server_states[j] == ds.server_states[j])
        };

        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];

        // Establish that votes_granted changes are bounded
        lemma_lnext_votes_bounded(s, s_, c);

        assert forall |i: int, v: int|
            0 <= i < ds_.num_servers
            && ds_.server_states[i].votes_granted.contains(v)
        implies 0 <= v < ds_.num_servers by {
            if i != server_id {
                assert(ds_.server_states[i] == ds.server_states[i]);
            } else {
                // By lemma_lnext_votes_bounded: v is in s.votes_granted,
                // or v == c.my_id, or c.servers.contains(v)
                assert(votes_granted_change_bounded(s, s_, c));
                if s.votes_granted.contains(v) {
                    // IH: VotesGrantedAreServers(ds) gives 0 <= v < num_servers
                } else if v == c.my_id {
                    assert(WellFormedRaftDistributed(ds));
                    assert(0 <= c.my_id < ds.num_servers);
                } else {
                    // c.servers.contains(v)
                    assert(WellFormedRaftDistributed(ds));
                    assert(c.servers =~= Set::<int>::range(0, ds.num_servers));
                }
            }
        }
    }

    // =========================================================================
    // Supporting invariant induction: CandidateOrLeaderVotedForSelf
    // =========================================================================

    /// Helper: if LNext produces a Candidate or Leader in s_, then
    /// s_.votes_granted contains c.my_id, given that the same holds
    /// for s if s was Candidate or Leader.
    proof fn lemma_lnext_self_vote_preserved(s: LState, s_: LState, c: LConstants)
        requires
            LNextAtomic(s, s_, c),
            (s.role is Candidate || s.role is Leader) ==>
                s.votes_granted.contains(c.my_id),
        ensures
            (s_.role is Candidate || s_.role is Leader) ==>
                s_.votes_granted.contains(c.my_id),
    {
        // Verus case-splits on LNext branches.
        // LTimeout: s_ is Candidate, votes_granted = Set::empty().insert(my_id).
        // LReceiveVoteGranted/LReceiveVoteAndBecomeLeader:
        //   s was Candidate, so s.votes_granted.contains(my_id).
        //   s_.votes_granted = s.votes_granted.insert(voter) or s_mid.votes_granted.insert(voter)
        //   where s_mid.votes_granted ⊆ s.votes_granted (step_down clears votes to empty,
        //   but then s_mid is Follower → not Candidate → those branches don't apply).
        // Leader-preserving actions: s_.votes_granted == s.votes_granted.
        // Step-down/follower actions: s_ is Follower → conclusion vacuous.
    }

    proof fn lemma_candidate_or_leader_voted_for_self_inductive(
        ds: RaftDistributedState, ds_: RaftDistributedState
    )
        requires
            WellFormedRaftDistributed(ds),
            CandidateOrLeaderVotedForSelf(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            CandidateOrLeaderVotedForSelf(ds_)
    {
        lemma_distributed_next_implies_legacy(ds, ds_);
        let server_id = choose |server_id: int| #![trigger ds.server_states[server_id]] #![trigger ds_.server_states[server_id]] #![trigger ds.server_constants[server_id]] {
            &&& 0 <= server_id < ds.num_servers
            &&& LNextAtomic(ds.server_states[server_id], ds_.server_states[server_id], ds.server_constants[server_id])
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != server_id ==>
                ds_.server_states[j] == ds.server_states[j])
        };

        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];

        // Use helper lemma for the stepping server
        assert(CandidateOrLeaderVotedForSelf(ds));
        lemma_lnext_self_vote_preserved(s, s_, c);

        assert forall |i: int| #![trigger ds_.server_states[i]] #![trigger ds_.server_constants[i]]
            0 <= i < ds_.num_servers
            && (ds_.server_states[i].role is Candidate || ds_.server_states[i].role is Leader)
        implies ds_.server_states[i].votes_granted.contains(ds_.server_constants[i].my_id) by {
            if i != server_id {
                assert(ds_.server_states[i] == ds.server_states[i]);
            }
            // For i == server_id: lemma_lnext_self_vote_preserved gives the result
        }
    }

    // =========================================================================
    // Supporting invariant induction: CandidateOrLeaderVotedForSelfId
    // =========================================================================

    /// Helper: if LNext produces a Candidate or Leader in s_, then
    /// s_.has_voted && s_.voted_for == c.my_id, given that the same holds
    /// for s if s was Candidate or Leader.
    proof fn lemma_lnext_voted_for_id_preserved(s: LState, s_: LState, c: LConstants)
        requires
            LNextAtomic(s, s_, c),
            (s.role is Candidate || s.role is Leader) ==>
                (s.has_voted && s.voted_for == c.my_id),
        ensures
            (s_.role is Candidate || s_.role is Leader) ==>
                (s_.has_voted && s_.voted_for == c.my_id),
    {
        // Verus case-splits on LNext branches.
        // LTimeout: s_ is Candidate, voted_for = c.my_id, has_voted = true.
        // LReceiveVoteGranted/LReceiveVoteAndBecomeLeader:
        //   s was Candidate, so s.has_voted && s.voted_for == c.my_id.
        //   s_.voted_for = s.voted_for, s_.has_voted = s.has_voted.
        // Leader-preserving actions: s_.voted_for == s.voted_for, s_.has_voted == s.has_voted.
        // Step-down/follower actions: s_ is Follower → conclusion vacuous.
    }

    proof fn lemma_candidate_or_leader_voted_for_self_id_inductive(
        ds: RaftDistributedState, ds_: RaftDistributedState
    )
        requires
            WellFormedRaftDistributed(ds),
            CandidateOrLeaderVotedForSelfId(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            CandidateOrLeaderVotedForSelfId(ds_)
    {
        lemma_distributed_next_implies_legacy(ds, ds_);
        let server_id = choose |server_id: int| #![trigger ds.server_states[server_id]] #![trigger ds_.server_states[server_id]] #![trigger ds.server_constants[server_id]] {
            &&& 0 <= server_id < ds.num_servers
            &&& LNextAtomic(ds.server_states[server_id], ds_.server_states[server_id], ds.server_constants[server_id])
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != server_id ==>
                ds_.server_states[j] == ds.server_states[j])
        };

        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];

        // Use helper lemma for the stepping server
        assert(CandidateOrLeaderVotedForSelfId(ds));
        lemma_lnext_voted_for_id_preserved(s, s_, c);

        assert forall |i: int| #![trigger ds_.server_states[i]]
            0 <= i < ds_.num_servers
            && (ds_.server_states[i].role is Candidate || ds_.server_states[i].role is Leader)
        implies ds_.server_states[i].has_voted && ds_.server_states[i].voted_for == i by {
            if i != server_id {
                assert(ds_.server_states[i] == ds.server_states[i]);
            } else {
                // lemma_lnext_voted_for_id_preserved gives voted_for == c.my_id
                // WellFormedRaftDistributed ensures c.my_id == server_id == i
                assert(WellFormedRaftDistributed(ds));
            }
        }
    }

    // =========================================================================
    // Supporting invariant induction: VotersVotedForCandidate
    // =========================================================================

    /// Network-based VotersVotedForCandidate is inductive because:
    /// - Network is monotonic (packets never removed)
    /// - When a vote is added via LHandleVoteResponseMsg, the received
    ///   VoteResponse packet is already in the network with matching term
    ///   (ensured by the term check guard: term == s.current_term)
    /// - votes_granted is reset on term change (step_down/LTimeout)
    proof fn lemma_voters_voted_for_candidate_inductive(
        ds: RaftDistributedState, ds_: RaftDistributedState
    )
        requires
            VotersVotedForCandidate(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            VotersVotedForCandidate(ds_)
    {
        lemma_distributed_next_implies_legacy(ds, ds_);
        let server_id = choose |sid: int|
            #![trigger ds.server_states[sid]]
        {
            &&& 0 <= sid < ds.num_servers
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != sid ==>
                ds_.server_states[j] == ds.server_states[j])
            &&& RaftServerStepWithNetwork(ds, ds_, sid)
        };

        assert forall |i: int, v: int|
            0 <= i < ds_.num_servers
            && 0 <= v < ds_.num_servers
            && v != i
            && (ds_.server_states[i].role is Candidate || ds_.server_states[i].role is Leader)
            && ds_.server_states[i].votes_granted.contains(v)
        implies exists |p: LRaftPacket| #![trigger ds_.network.contains(p)] {
            &&& ds_.network.contains(p)
            &&& p.dst == i
            &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
            &&& term == ds_.server_states[i].current_term
            &&& granted
            &&& voter == v
        } by {
            if i != server_id {
                // i didn't step: state unchanged from ds
                assert(ds_.server_states[i] == ds.server_states[i]);
                // VotersVotedForCandidate(ds) gives us a packet p in ds.network
                // ds.network ⊆ ds_.network (monotonic), so p in ds_.network
            }
            // For i == server_id: the stepping server
            // Key cases:
            // 1. step_down/LTimeout: votes_granted reset, only contains self → v != i vacuous
            // 2. LHandleVoteResponseMsg with term == current_term: the received
            //    VoteResponse packet is in ds.network (and thus ds_.network)
            // 3. Other actions: votes_granted unchanged → use ds invariant
        }
    }

    // =========================================================================
    // Supporting invariant induction: CommitIndexBounded
    // =========================================================================

    /// Helper: LNext preserves commit_index <= log.len() for all branches.
    /// Key cases:
    /// - LTimeout, LReceiveVoteGranted, LBecomeLeader, LSendAppendEntries,
    ///   LHandleAppendResponse, LHandleAppendReject, LStepDown: both unchanged.
    /// - LClientRequest: log grows by 1, commit_index unchanged → still bounded.
    /// - LAdvanceCommitIndex: new_commit_index <= s.log.len() by spec precondition.
    /// - LFollowerAppendEntries: commit_index = min(ae_leader_commit, new_log_len)
    ///   which is bounded by s_.log.len() by construction.
    proof fn lemma_lnext_commit_bounded(s: LState, s_: LState, c: LConstants)
        requires
            LNextAtomic(s, s_, c),
            s.commit_index <= s.log.len(),
        ensures
            s_.commit_index <= s_.log.len(),
    {
        // Verus case-splits on LNext and verifies each branch automatically.
    }

    /// A well-bounded commit index never decreases across LNext.
    proof fn lemma_lnext_commit_index_monotone(
        s: LState, s_: LState, c: LConstants,
    )
        requires
            LNextAtomic(s, s_, c),
            s.commit_index <= s.log.len(),
        ensures
            s_.commit_index >= s.commit_index,
    {
        // The only modifying branches advance the commit index or take the
        // minimum of a larger leader_commit and a log length that is at least
        // the old log length.
    }

    proof fn lemma_commit_index_bounded_inductive(
        ds: RaftDistributedState, ds_: RaftDistributedState
    )
        requires
            WellFormedRaftDistributed(ds),
            CommitIndexBounded(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            CommitIndexBounded(ds_)
    {
        lemma_distributed_next_implies_legacy(ds, ds_);
        let server_id = choose |server_id: int| #![trigger ds.server_states[server_id]] #![trigger ds_.server_states[server_id]] #![trigger ds.server_constants[server_id]] {
            &&& 0 <= server_id < ds.num_servers
            &&& LNextAtomic(ds.server_states[server_id], ds_.server_states[server_id], ds.server_constants[server_id])
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != server_id ==>
                ds_.server_states[j] == ds.server_states[j])
        };

        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];

        assert(CommitIndexBounded(ds));
        lemma_lnext_commit_bounded(s, s_, c);

        assert forall |i: int| #![trigger ds_.server_states[i]]
            0 <= i < ds_.num_servers
        implies
            ds_.server_states[i].commit_index <= ds_.server_states[i].log.len()
        by {
            if i != server_id {
                assert(ds_.server_states[i] == ds.server_states[i]);
            }
        }
    }

    // =========================================================================
    // Message Invariant Induction
    // =========================================================================

    proof fn lemma_sender_integrity_inductive(
        ds: RaftDistributedState, ds_: RaftDistributedState
    )
        requires
            WellFormedRaftDistributed(ds),
            SenderIntegrity(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            SenderIntegrity(ds_)
    {
        // Old packets: from SenderIntegrity(ds) + network monotonicity.
        // New packets: src == server_id, msg identity field == c.my_id == server_id.
        // All actions explicitly set identity fields to c.my_id (verified by SMT
        // unfolding of RaftActionProduces + action definitions).
        // [A8] the read actions' sends: an echo names its sender, the rest name nobody
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)]
            ds_.network.contains(p) && !ds.network.contains(p) implies {
                &&& 0 <= p.src < ds_.num_servers
                &&& 0 <= p.dst < ds_.num_servers
                &&& match p.msg {
                    LRaftMessage::RequestVote { candidate, .. } => p.src == candidate,
                    LRaftMessage::VoteResponse { voter, .. } => p.src == voter,
                    LRaftMessage::AppendEntries { leader, .. } => p.src == leader,
                    LRaftMessage::AppendResponse { follower, .. } => p.src == follower,
                    LRaftMessage::CommitInfo { .. } => true,
                    LRaftMessage::ReadProbe { .. } => true,
                    LRaftMessage::ReadAck { voter, .. } => p.src == voter,
                    LRaftMessage::ReadIndexResp { .. } => true,
                }
            } by {
            let (sid, sp, rf) = lemma_new_packet_witness(ds, ds_, p);
            let s = ds.server_states[sid];
            let s_ = ds_.server_states[sid];
            let c = ds.server_constants[sid];
            let i = choose |i: int| 0 <= i < sp.len() && p.msg == #[trigger] sp[i];
            assert(c.my_id == sid);
            if (exists |ctx: int, ho: bool, o: int| LReadRequest(s, s_, c, ctx, ho, o, sp))
                || (exists |f: int, ctx: int| LSendReadProbe(s, s_, c, f, ctx, sp))
                || (exists |ctx: int| LReadAnswer(s, s_, c, ctx, sp)) {
                lemma_read_actions_send_reads(s, s_, c, sp, i);
            }
            if rf is Some {
                let pkt = choose |pkt: LRaftPacket| #![trigger ds.network.contains(pkt)] {
                    &&& rf == Some(pkt.src)
                    &&& ds.network.contains(pkt)
                    &&& pkt.dst == sid
                    &&& RaftMessageAction(s, s_, c, pkt.msg, sp)
                };
                match pkt.msg {
                    LRaftMessage::ReadProbe { term, ctx } => {
                        if !LStepDown(s, s_, c, term, sp) { assert(LReadAck(s, s_, c, term, ctx, sp)); }
                    },
                    LRaftMessage::ReadAck { .. } => { lemma_message_action_read_msg(s, s_, c, pkt.msg, sp, i); },
                    LRaftMessage::ReadIndexResp { .. } => { lemma_message_action_read_msg(s, s_, c, pkt.msg, sp, i); },
                    _ => {},
                }
            }
        }
    }

    /// Extract step parameters from RaftDistributedNext.
    /// Returns (server_id, sent_pkts, recv_from) with all relevant properties.
    pub proof fn lemma_extract_step_with_network(
        ds: RaftDistributedState,
        ds_: RaftDistributedState,
    ) -> (res: (int, Seq<LRaftMessage>, Option<int>))
        requires
            RaftDistributedNext(ds, ds_),
        ensures
            0 <= res.0 < ds.num_servers,
            LNextAtomic(ds.server_states[res.0], ds_.server_states[res.0], ds.server_constants[res.0]),
            forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != res.0 ==>
                ds_.server_states[j] == ds.server_states[j],
            RaftActionProduces(ds, res.0,
                    ds.server_states[res.0], ds_.server_states[res.0],
                    ds.server_constants[res.0], res.1, res.2),
            forall |pkt: LRaftPacket| ds.network.contains(pkt)
                ==> ds_.network.contains(pkt),
            new_packets_ok(ds, ds_, res.0, res.1, res.2),
    {
        // Extract server_id from RaftDistributedNext directly (not via legacy)
        // so we get RaftServerStepWithNetwork
        let server_id = choose |sid: int|
            #![trigger ds.server_states[sid]]
            {
                &&& 0 <= sid < ds.num_servers
                &&& (forall |j: int| #![trigger ds_.server_states[j]]
                    0 <= j < ds.num_servers && j != sid ==>
                    ds_.server_states[j] == ds.server_states[j])
                &&& RaftServerStepWithNetwork(ds, ds_, sid)
            };
        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];

        lemma_step_witness_legacy(ds, ds_, server_id);
        let (sent_pkts, recv_from) = choose |sp: Seq<LRaftMessage>, rf: Option<int>|
            #![trigger RaftActionProduces(ds, server_id, s, s_, c, sp, rf)]
            {
                &&& RaftActionProduces(ds, server_id, s, s_, c, sp, rf)
                &&& (forall |pkt: LRaftPacket| ds.network.contains(pkt)
                    ==> ds_.network.contains(pkt))
                &&& (forall |pkt: LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
                    ds_.network.contains(pkt) && !ds.network.contains(pkt) ==> {
                        &&& pkt.src == server_id
                        &&& 0 <= pkt.dst < ds.num_servers
                        &&& (exists |i: int| 0 <= i < sp.len() && pkt.msg == sp[i])
                        &&& (pkt.msg is ReadIndexResp || match rf {
                            Some(src) => pkt.dst == src,
                            None => true,
                        })
                    })
            };

        lemma_action_produces_implies_atomic(ds, server_id, s, s_, c, sent_pkts, recv_from);
        assert(new_packets_ok(ds, ds_, server_id, sent_pkts, recv_from));
        let res = (server_id, sent_pkts, recv_from);
        assert(res.0 == server_id && res.1 == sent_pkts && res.2 == recv_from);
        res
    }

    proof fn lemma_vote_response_integrity_inductive(
        ds: RaftDistributedState, ds_: RaftDistributedState
    )
        requires
            VoteResponseIntegrity(ds),
            SenderIntegrity(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            VoteResponseIntegrity(ds_)
    {
        lemma_vote_response_integrity_old_packets(ds, ds_);
        let (server_id, sent_pkts, recv_from) =
            lemma_extract_step_with_network(ds, ds_);
        lemma_vote_response_integrity_new_packets(
            ds, ds_, server_id, sent_pkts, recv_from);
    }

    /// Old packets preserve VoteResponseIntegrity: if a granted VoteResponse
    /// was in ds.network, the invariant properties still hold in ds_.
    proof fn lemma_vote_response_integrity_old_packets(
        ds: RaftDistributedState,
        ds_: RaftDistributedState,
    )
        requires
            VoteResponseIntegrity(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] #![trigger ds.network.contains(p)]
                ds_.network.contains(p) && ds.network.contains(p)
            ==> match p.msg {
                LRaftMessage::VoteResponse { term: t, granted, voter: v, .. } => {
                    granted ==> {
                        &&& 0 <= v < ds_.num_servers
                        &&& p.src == v
                        &&& (ds_.server_states[v].current_term > t
                            || (ds_.server_states[v].current_term == t
                                && ds_.server_states[v].has_voted
                                && ds_.server_states[v].voted_for == p.dst))
                    }
                }
                _ => true,
            }
    {
        lemma_distributed_next_implies_legacy(ds, ds_);
        let server_id = choose |sid: int| #![trigger ds.server_states[sid]] #![trigger ds_.server_states[sid]] #![trigger ds.server_constants[sid]] {
            &&& 0 <= sid < ds.num_servers
            &&& LNextAtomic(ds.server_states[sid], ds_.server_states[sid],
                       ds.server_constants[sid])
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != sid ==>
                ds_.server_states[j] == ds.server_states[j])
        };
        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];
        lemma_lnext_term_monotone(s, s_, c);

        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] #![trigger ds.network.contains(p)]
            ds_.network.contains(p) && ds.network.contains(p)
        implies match p.msg {
            LRaftMessage::VoteResponse { term: t, granted, voter: v, .. } => {
                granted ==> {
                    &&& 0 <= v < ds_.num_servers
                    &&& p.src == v
                    &&& (ds_.server_states[v].current_term > t
                        || (ds_.server_states[v].current_term == t
                            && ds_.server_states[v].has_voted
                            && ds_.server_states[v].voted_for == p.dst))
                }
            }
            _ => true,
        } by {
            assert(VoteResponseIntegrity(ds));
            if p.msg is VoteResponse && p.msg->VoteResponse_granted {
                let v = p.msg->VoteResponse_voter;
                let t = p.msg->VoteResponse_term;
                if v != server_id {
                    assert(ds_.server_states[v] == ds.server_states[v]);
                } else {
                    if s_.current_term > s.current_term {
                        // Term increased: was >= t, now strictly > t
                    } else {
                        assert(s_.current_term == s.current_term);
                        if ds.server_states[v].current_term > t {
                            // Was already > t, term didn't decrease
                        } else {
                            lemma_lnext_voted_for_stable(s, s_, c);
                        }
                    }
                }
            }
        }
    }

    /// Characterize granted VoteResponse outputs from LHandleMessage:
    /// The only way to produce a granted VoteResponse is through LGrantVote,
    /// which sets voter = c.my_id, term = candidate_term = s_.current_term,
    /// s_.has_voted = true.
    proof fn lemma_lhandle_message_granted_vote_response(
        s: LState, s_: LState, c: LConstants,
        msg: LRaftMessage, sent_packets: Seq<LRaftMessage>, i: int,
    )
        requires
            RaftMessageAction(s, s_, c, msg, sent_packets),
            0 <= i < sent_packets.len(),
            sent_packets[i] is VoteResponse,
            sent_packets[i]->VoteResponse_granted,
        ensures
            sent_packets[i]->VoteResponse_voter == c.my_id,
            sent_packets[i]->VoteResponse_term == s_.current_term,
            s_.has_voted,
            // msg must be a RequestVote, and s_.voted_for == its candidate field
            msg is RequestVote,
            s_.voted_for == msg->RequestVote_candidate,
    {
        // [A8] a read message triggers a read action, which sends read messages
        if msg is ReadProbe || msg is ReadAck || msg is ReadIndexResp {
            lemma_message_action_read_msg(s, s_, c, msg, sent_packets, i);
        }
    }

    /// If RaftActionProduces outputs a granted VoteResponse, the action must be
    /// LHandleMessage processing a RequestVote packet from the network.
    proof fn lemma_action_granted_vr_implies_handle_request_vote(
        ds: RaftDistributedState,
        server_id: int,
        s: LState, s_: LState, c: LConstants,
        sent_pkts: Seq<LRaftMessage>,
        recv_from: Option<int>,
        i: int,
    )
        requires
            RaftActionProduces(ds, server_id, s, s_, c, sent_pkts, recv_from),
            0 <= i < sent_pkts.len(),
            sent_pkts[i] is VoteResponse,
            sent_pkts[i]->VoteResponse_granted,
        ensures
            exists |pkt: LRaftPacket| #![trigger ds.network.contains(pkt)] {
                &&& ds.network.contains(pkt)
                &&& pkt.dst == server_id
                &&& recv_from == Some(pkt.src)
                &&& RaftMessageAction(s, s_, c, pkt.msg, sent_pkts)
                &&& pkt.msg is RequestVote
            },
    {
        // RaftActionProduces is a disjunction. Only the LHandleMessage branch
        // can produce a VoteResponse. Among LHandleMessage sub-cases, only
        // LHandleRequestVoteMsg → LGrantVote produces a granted VoteResponse.
        // The other branches (LTimeout, LClientRequest, LSendAppendEntries,
        // LTryAdvanceCommitIndex) never produce VoteResponse messages.
        // [A8] nor do the read actions
        lemma_produces_not_read(ds, server_id, s, s_, c, sent_pkts, recv_from, i);
        if recv_from is Some {
            let pkt = choose |pkt: LRaftPacket| #![trigger ds.network.contains(pkt)] {
                &&& recv_from == Some(pkt.src)
                &&& ds.network.contains(pkt)
                &&& pkt.dst == server_id
                &&& RaftMessageAction(s, s_, c, pkt.msg, sent_pkts)
            };
            lemma_lhandle_message_granted_vote_response(s, s_, c, pkt.msg, sent_pkts, i);
        }
    }

    /// When LHandleMessage processes a RequestVote and grants a vote,
    /// the RequestVote's log parameters pass candidate_log_ok against the
    /// voter's pre-state log.
    proof fn lemma_granted_vote_log_up_to_date(
        s: LState, s_: LState, c: LConstants,
        msg: LRaftMessage, sent_packets: Seq<LRaftMessage>,
    )
        requires
            RaftMessageAction(s, s_, c, msg, sent_packets),
            sent_packets.len() > 0,
            sent_packets[0] is VoteResponse,
            sent_packets[0]->VoteResponse_granted,
        ensures
            msg is RequestVote,
            // The candidate_log_ok check: candidate's log params vs voter's pre-state log
            ({
                let lt = msg->RequestVote_last_log_term;
                let li = msg->RequestVote_last_log_index;
                let L: int = s.log.len() as int;
                let my_last_term: int = if L == 0 { 0int } else { s.log[L - 1].term };
                lt > my_last_term || (lt == my_last_term && li >= L)
            }),
            // The voter's post-state log is unchanged
            s_.log == s.log,
    {
        // LHandleMessage dispatches on msg type. Only LHandleRequestVoteMsg
        // produces a granted VoteResponse (via LGrantVote).
        // LHandleRequestVoteMsg: s_mid = step_down_if_needed(s, term).
        // step_down_if_needed preserves s.log (s_mid.log == s.log).
        // The candidate_log_ok check is candidate_log_ok(s_mid, last_log_term, last_log_index).
        // Since s_mid.log == s.log, this gives us candidate_log_ok against s.log.
        // LGrantVote: s_.log == s_mid.log == s.log.
        // [A8] a read message triggers a read action, which sends read messages
        if msg is ReadProbe || msg is ReadAck || msg is ReadIndexResp {
            lemma_message_action_read_msg(s, s_, c, msg, sent_packets, 0);
        }
    }

    /// If RaftActionProduces outputs a RequestVote, the action must be LTimeout,
    /// so sent_pkts has exactly one message and term = s.current_term + 1.
    proof fn lemma_action_request_vote_implies_timeout(
        ds: RaftDistributedState,
        server_id: int,
        s: LState, s_: LState, c: LConstants,
        sent_pkts: Seq<LRaftMessage>,
        recv_from: Option<int>,
        i: int,
    )
        requires
            RaftActionProduces(ds, server_id, s, s_, c, sent_pkts, recv_from),
            0 <= i < sent_pkts.len(),
            sent_pkts[i] is RequestVote,
        ensures
            sent_pkts[i]->RequestVote_term == s.current_term + 1,
            sent_pkts[i]->RequestVote_candidate == c.my_id,
            sent_pkts.len() == 1,
    {
        // RaftActionProduces disjunction: only LTimeout produces RequestVote.
        // LTimeout: sent_packets == seq![RequestVote{term: s.current_term+1, ...}]
        // [A8] the read actions send read messages
        lemma_produces_not_read(ds, server_id, s, s_, c, sent_pkts, recv_from, i);
    }

    /// New packets satisfy VoteResponseIntegrity: any granted VoteResponse
    /// newly added to the network was produced by LGrantVote.
    proof fn lemma_vote_response_integrity_new_packets(
        ds: RaftDistributedState,
        ds_: RaftDistributedState,
        server_id: int,
        sent_pkts: Seq<LRaftMessage>,
        recv_from: Option<int>,
    )
        requires
            WellFormedRaftDistributed(ds),
            WellFormedRaftDistributed(ds_),
            ds_.num_servers == ds.num_servers,
            ds_.server_constants == ds.server_constants,
            SenderIntegrity(ds),
            0 <= server_id < ds.num_servers,
            RaftActionProduces(ds, server_id,
                ds.server_states[server_id], ds_.server_states[server_id],
                ds.server_constants[server_id], sent_pkts, recv_from),
            forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != server_id ==>
                ds_.server_states[j] == ds.server_states[j],
            forall |pkt: LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
                ds_.network.contains(pkt) && !ds.network.contains(pkt) ==> {
                    &&& pkt.src == server_id
                    &&& 0 <= pkt.dst < ds.num_servers
                    &&& (exists |i: int| 0 <= i < sent_pkts.len() && pkt.msg == sent_pkts[i])
                    &&& (pkt.msg is ReadIndexResp || match recv_from {
                        Some(src) => pkt.dst == src,
                        None => true,
                    })
                },
        ensures
            forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] #![trigger ds.network.contains(p)]
                ds_.network.contains(p) && !ds.network.contains(p)
            ==> match p.msg {
                LRaftMessage::VoteResponse { term: t, granted, voter: v, .. } => {
                    granted ==> {
                        &&& 0 <= v < ds_.num_servers
                        &&& p.src == v
                        &&& (ds_.server_states[v].current_term > t
                            || (ds_.server_states[v].current_term == t
                                && ds_.server_states[v].has_voted
                                && ds_.server_states[v].voted_for == p.dst))
                    }
                }
                _ => true,
            }
    {
        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];

        // c.my_id == server_id from WellFormedRaftDistributed
        assert(c.my_id == server_id) by {
            assert(WellFormedRaftDistributed(ds));
        };

        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] #![trigger ds.network.contains(p)]
            ds_.network.contains(p) && !ds.network.contains(p)
        implies match p.msg {
            LRaftMessage::VoteResponse { term: t, granted, voter: v, .. } => {
                granted ==> {
                    &&& 0 <= v < ds_.num_servers
                    &&& p.src == v
                    &&& (ds_.server_states[v].current_term > t
                        || (ds_.server_states[v].current_term == t
                            && ds_.server_states[v].has_voted
                            && ds_.server_states[v].voted_for == p.dst))
                }
            }
            _ => true,
        } by {
            if p.msg is VoteResponse && p.msg->VoteResponse_granted {
                assert(p.src == server_id);
                let idx = choose |i: int|
                    0 <= i < sent_pkts.len() && p.msg == sent_pkts[i];

                // The action must be LHandleMessage with a RequestVote
                lemma_action_granted_vr_implies_handle_request_vote(
                    ds, server_id, s, s_, c, sent_pkts, recv_from, idx);
                let req_pkt = choose |pkt: LRaftPacket| #![trigger ds.network.contains(pkt)] {
                    &&& ds.network.contains(pkt)
                    &&& pkt.dst == server_id
                    &&& recv_from == Some(pkt.src)
                    &&& RaftMessageAction(s, s_, c, pkt.msg, sent_pkts)
                    &&& pkt.msg is RequestVote
                };

                // Get voter/term/has_voted/voted_for from LHandleMessage
                lemma_lhandle_message_granted_vote_response(
                    s, s_, c, req_pkt.msg, sent_pkts, idx);
                let v = p.msg->VoteResponse_voter;
                assert(v == c.my_id);
                assert(v == server_id);
                assert(0 <= v && v < ds_.num_servers);
                assert(p.src == v);
                let t = p.msg->VoteResponse_term;
                assert(t == s_.current_term);
                assert(s_.has_voted);
                assert(ds_.server_states[v] == s_);
                // s_.voted_for == candidate_id from RequestVote
                assert(s_.voted_for == req_pkt.msg->RequestVote_candidate);
                // Routing: p.dst == recv_from.unwrap() == req_pkt.src
                assert(recv_from == Some(req_pkt.src));
                assert(p.dst == req_pkt.src);
                // SenderIntegrity(ds): req_pkt.src == candidate_id
                assert(SenderIntegrity(ds));
                assert(ds.network.contains(req_pkt));
                assert(req_pkt.src == req_pkt.msg->RequestVote_candidate);
                assert(ds_.server_states[v].voted_for == p.dst);
            }
        }
    }

    proof fn lemma_vote_response_has_request_vote_inductive(
        ds: RaftDistributedState, ds_: RaftDistributedState
    )
        requires
            WellFormedRaftDistributed(ds),
            WellFormedRaftDistributed(ds_),
            ds_.num_servers == ds.num_servers,
            ds_.server_constants == ds.server_constants,
            RaftDistributedNext(ds, ds_),
            VoteResponseHasRequestVote(ds),
            SenderIntegrity(ds),
        ensures
            VoteResponseHasRequestVote(ds_)
    {
        // Use full distributed-next witness (not legacy), so we can reason
        // about old/new packets and response routing.
        let server_id = choose |sid: int|
            #![trigger ds.server_states[sid]]
        {
            &&& 0 <= sid < ds.num_servers
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != sid ==>
                ds_.server_states[j] == ds.server_states[j])
            &&& RaftServerStepWithNetwork(ds, ds_, sid)
        };

        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];

        lemma_step_witness_legacy(ds, ds_, server_id);
        let (sent_packets, received_from) =
            choose |sp: Seq<LRaftMessage>, rf: Option<int>| {
                &&& RaftActionProduces(ds, server_id, s, s_, c, sp, rf)
                &&& (forall |pkt: LRaftPacket| ds.network.contains(pkt) ==> ds_.network.contains(pkt))
                &&& (forall |pkt: LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
                    ds_.network.contains(pkt) && !ds.network.contains(pkt) ==> {
                        &&& pkt.src == server_id
                        &&& 0 <= pkt.dst < ds.num_servers
                        &&& (exists |i: int| 0 <= i < sp.len() && pkt.msg == sp[i])
                        &&& (pkt.msg is ReadIndexResp || match rf {
                            Some(src) => pkt.dst == src,
                            None => true,
                        })
                    })
            };

        assert(RaftActionProduces(ds, server_id, s, s_, c, sent_packets, received_from));
        assert(forall |pkt: LRaftPacket| ds.network.contains(pkt) ==> ds_.network.contains(pkt));
        assert(forall |pkt: LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
            ds_.network.contains(pkt) && !ds.network.contains(pkt) ==> {
                &&& pkt.src == server_id
                &&& 0 <= pkt.dst < ds.num_servers
                &&& (exists |i: int| 0 <= i < sent_packets.len() && pkt.msg == sent_packets[i])
                &&& (pkt.msg is ReadIndexResp || match received_from {
                    Some(src) => pkt.dst == src,
                    None => true,
                })
            });

        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) implies
            match p.msg {
                LRaftMessage::VoteResponse { term: t, granted, voter: v, .. } => {
                    granted ==> exists |req: LRaftPacket| #![trigger ds_.network.contains(req)] {
                        &&& ds_.network.contains(req)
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
        by {
            if p.msg is VoteResponse {
                if p.msg->VoteResponse_granted {
                    if ds.network.contains(p) {
                        // Old packet: reuse IH witness and network monotonicity.
                        assert(VoteResponseHasRequestVote(ds));
                        let req = choose |req: LRaftPacket| #![trigger ds.network.contains(req)] {
                            &&& ds.network.contains(req)
                            &&& req.src == p.dst
                            &&& req.dst == p.msg->VoteResponse_voter
                            &&& req.msg matches LRaftMessage::RequestVote {
                                term,
                                candidate,
                                ..
                            }
                            &&& term == p.msg->VoteResponse_term
                            &&& candidate == p.dst
                        };
                        assert(ds_.network.contains(req));
                    } else {
                        // New packet: produced in this step from sent_packets.
                        assert(p.src == server_id);
                        let i = choose |i: int| 0 <= i < sent_packets.len() && p.msg == sent_packets[i];
                        assert(0 <= i < sent_packets.len());
                        assert(sent_packets[i] == p.msg);

                        // If a VoteResponse packet is sent in this model, it comes from
                        // handling RequestVote.
                        // [A8] and not from a read action
                        lemma_produces_not_read(ds, server_id, s, s_, c, sent_packets, received_from, i);
                        let req_pkt = choose |pkt: LRaftPacket| #![trigger ds.network.contains(pkt)] {
                            &&& received_from == Some(pkt.src)
                            &&& ds.network.contains(pkt)
                            &&& pkt.dst == server_id
                            &&& RaftMessageAction(s, s_, c, pkt.msg, sent_packets)
                        };
                        assert(ds.network.contains(req_pkt));
                        assert(req_pkt.dst == server_id);
                        assert(received_from == Some(req_pkt.src));
                        assert(RaftMessageAction(s, s_, c, req_pkt.msg, sent_packets));
                        lemma_lhandle_message_granted_vote_response(s, s_, c, req_pkt.msg, sent_packets, i);
                        assert(req_pkt.msg is RequestVote);

                        let req_term = req_pkt.msg->RequestVote_term;
                        let req_candidate = req_pkt.msg->RequestVote_candidate;
                        let req_last_log_index = req_pkt.msg->RequestVote_last_log_index;
                        let req_last_log_term = req_pkt.msg->RequestVote_last_log_term;
                        assert(LGrantVote(
                            s, s_, c, req_term, req_last_log_term, req_last_log_index, req_candidate,
                            sent_packets));
                        assert(sent_packets == seq![LRaftMessage::VoteResponse {
                            term: req_term,
                            granted: true,
                            voter: c.my_id,
                        }]);

                        // Packet shape equalities from new-packet rule + action shape.
                        assert(p.msg == LRaftMessage::VoteResponse {
                            term: req_term,
                            granted: true,
                            voter: c.my_id,
                        });
                        assert(p.msg->VoteResponse_term == req_term);
                        assert(p.msg->VoteResponse_voter == c.my_id);
                        assert(c.my_id == server_id);

                        // Routing gives dst == source of the received RequestVote.
                        assert(p.dst == req_pkt.src);
                        // SenderIntegrity on ds: RequestVote.candidate == src.
                        assert(SenderIntegrity(ds));
                        assert(req_candidate == req_pkt.src);

                        // The received RequestVote packet is still in ds_ (network monotonicity),
                        // and is the required provenance witness.
                        assert(ds_.network.contains(req_pkt));
                        assert(exists |req: LRaftPacket| #![trigger ds_.network.contains(req)] {
                            &&& ds_.network.contains(req)
                            &&& req.src == p.dst
                            &&& req.dst == p.msg->VoteResponse_voter
                            &&& req.msg matches LRaftMessage::RequestVote {
                                term,
                                candidate,
                                ..
                            }
                            &&& term == p.msg->VoteResponse_term
                            &&& candidate == p.dst
                        }) by {
                            let req = req_pkt;
                            assert(req.src == p.dst);
                            assert(req.dst == p.msg->VoteResponse_voter);
                            assert(req.msg matches LRaftMessage::RequestVote {
                                term,
                                candidate,
                                ..
                            });
                            assert(req.msg->RequestVote_term == p.msg->VoteResponse_term);
                            assert(req.msg->RequestVote_candidate == p.dst);
                        };
                    }
                }
            }
        };
    }

    proof fn lemma_one_vote_per_term_inductive(
        ds: RaftDistributedState, ds_: RaftDistributedState
    )
        requires
            OneVotePerTermInNetwork(ds),
            VoteResponseIntegrity(ds),
            SenderIntegrity(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            OneVotePerTermInNetwork(ds_)
    {
        let (server_id, sent_pkts, recv_from) =
            lemma_extract_step_with_network(ds, ds_);
        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];

        assert forall |p1: LRaftPacket, p2: LRaftPacket| #![trigger ds_.network.contains(p1), ds_.network.contains(p2)]
            ds_.network.contains(p1) && ds_.network.contains(p2)
        implies match p1.msg {
            LRaftMessage::VoteResponse { term: t1, granted: g1, voter: v1, .. } =>
                match p2.msg {
                    LRaftMessage::VoteResponse { term: t2, granted: g2, voter: v2, .. } =>
                        (g1 && g2 && v1 == v2 && t1 == t2) ==> p1.dst == p2.dst,
                    _ => true,
                },
            _ => true,
        } by {
            if p1.msg is VoteResponse && p2.msg is VoteResponse
                && p1.msg->VoteResponse_granted && p2.msg->VoteResponse_granted
                && p1.msg->VoteResponse_voter == p2.msg->VoteResponse_voter
                && p1.msg->VoteResponse_term == p2.msg->VoteResponse_term
            {
                let v = p1.msg->VoteResponse_voter;
                let t = p1.msg->VoteResponse_term;

                if ds.network.contains(p1) && ds.network.contains(p2) {
                    // Both old: from OneVotePerTermInNetwork(ds)
                    assert(OneVotePerTermInNetwork(ds));
                } else if !ds.network.contains(p1) && !ds.network.contains(p2) {
                    // Both new: from same step, same sent_pkts, same routing
                    // Both p1.dst and p2.dst == recv_from (routing constraint)
                    assert(match recv_from {
                        Some(src) => p1.dst == src && p2.dst == src,
                        None => true,
                    });
                    // If recv_from is None, both p1.dst and p2.dst are
                    // unconstrained but they came from the same sent_pkts
                    // with the same routing. Actually for VoteResponse,
                    // recv_from must be Some (from LHandleMessage).
                    lemma_action_granted_vr_implies_handle_request_vote(
                        ds, server_id, s, s_, c, sent_pkts, recv_from,
                        choose |i: int| 0 <= i < sent_pkts.len()
                            && p1.msg == sent_pkts[i]);
                    // recv_from is Some, so p1.dst == p2.dst
                } else {
                    // One old, one new. WLOG assume p1 is old, p2 is new.
                    // (symmetric argument if p1 new, p2 old)
                    if ds.network.contains(p1) && !ds.network.contains(p2) {
                        lemma_one_vote_old_new_match(
                            ds, ds_, server_id, s, s_, c,
                            sent_pkts, recv_from, p1, p2);
                    } else {
                        // p1 new, p2 old: symmetric
                        lemma_one_vote_old_new_match(
                            ds, ds_, server_id, s, s_, c,
                            sent_pkts, recv_from, p2, p1);
                    }
                }
            }
        }
    }

    /// Helper: old-new pair in OneVotePerTermInNetwork.
    /// If p_old is an old granted VoteResponse and p_new is a new one with
    /// the same (voter, term), then p_old.dst == p_new.dst.
    proof fn lemma_one_vote_old_new_match(
        ds: RaftDistributedState,
        ds_: RaftDistributedState,
        server_id: int,
        s: LState, s_: LState, c: LConstants,
        sent_pkts: Seq<LRaftMessage>,
        recv_from: Option<int>,
        p_old: LRaftPacket,
        p_new: LRaftPacket,
    )
        requires
            WellFormedRaftDistributed(ds),
            WellFormedRaftDistributed(ds_),
            ds_.num_servers == ds.num_servers,
            ds_.server_constants == ds.server_constants,
            VoteResponseIntegrity(ds),
            SenderIntegrity(ds),
            0 <= server_id < ds.num_servers,
            s == ds.server_states[server_id],
            s_ == ds_.server_states[server_id],
            c == ds.server_constants[server_id],
            RaftActionProduces(ds, server_id, s, s_, c, sent_pkts, recv_from),
            forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != server_id ==>
                ds_.server_states[j] == ds.server_states[j],
            forall |pkt: LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
                ds_.network.contains(pkt) && !ds.network.contains(pkt) ==> {
                    &&& pkt.src == server_id
                    &&& 0 <= pkt.dst < ds.num_servers
                    &&& (exists |i: int| 0 <= i < sent_pkts.len() && pkt.msg == sent_pkts[i])
                    &&& (pkt.msg is ReadIndexResp || match recv_from {
                        Some(src) => pkt.dst == src,
                        None => true,
                    })
                },
            // p_old is old, p_new is new
            ds.network.contains(p_old),
            ds_.network.contains(p_new),
            !ds.network.contains(p_new),
            // Both are granted VoteResponse with same (voter, term)
            p_old.msg is VoteResponse,
            p_new.msg is VoteResponse,
            p_old.msg->VoteResponse_granted,
            p_new.msg->VoteResponse_granted,
            p_old.msg->VoteResponse_voter == p_new.msg->VoteResponse_voter,
            p_old.msg->VoteResponse_term == p_new.msg->VoteResponse_term,
        ensures
            p_old.dst == p_new.dst,
    {
        let v = p_old.msg->VoteResponse_voter;
        let t = p_old.msg->VoteResponse_term;

        // p_new is a new granted VoteResponse from this step.
        // p_new.src == server_id, and from LGrantVote: voter == c.my_id == server_id
        assert(p_new.src == server_id);
        let idx = choose |i: int|
            0 <= i < sent_pkts.len() && p_new.msg == sent_pkts[i];
        // Use action-level helper: action must be LHandleMessage with RequestVote
        lemma_action_granted_vr_implies_handle_request_vote(
            ds, server_id, s, s_, c, sent_pkts, recv_from, idx);
        let req_pkt = choose |pkt: LRaftPacket| #![trigger ds.network.contains(pkt)] {
            &&& ds.network.contains(pkt)
            &&& pkt.dst == server_id
            &&& recv_from == Some(pkt.src)
            &&& RaftMessageAction(s, s_, c, pkt.msg, sent_pkts)
            &&& pkt.msg is RequestVote
        };

        // From LHandleMessage helper: voter == c.my_id, term == s_.current_term
        lemma_lhandle_message_granted_vote_response(
            s, s_, c, req_pkt.msg, sent_pkts, idx);
        assert(c.my_id == server_id) by { assert(WellFormedRaftDistributed(ds)); };
        assert(v == server_id);
        assert(t == s_.current_term);

        // p_new.dst == recv_from.unwrap() (routing)
        assert(recv_from is Some);
        assert(p_new.dst == recv_from->Some_0);

        // recv_from == Some(req_pkt.src), and SenderIntegrity gives req_pkt.src == candidate_id
        assert(recv_from == Some(req_pkt.src));
        assert(SenderIntegrity(ds));
        assert(req_pkt.src == req_pkt.msg->RequestVote_candidate);
        let candidate_id = req_pkt.msg->RequestVote_candidate;
        assert(p_new.dst == candidate_id);

        // s_.voted_for == candidate_id (from LHandleMessage helper)
        assert(s_.voted_for == candidate_id);

        // Now for p_old: VoteResponseIntegrity(ds) on p_old
        assert(VoteResponseIntegrity(ds));
        // v == server_id, t == s_.current_term
        // VoteResponseIntegrity(ds) gives:
        //   ds.server_states[v].current_term > t || (== t && has_voted && voted_for == p_old.dst)

        // From LHandleRequestVoteMsg: s_mid = step_down_if_needed(s, candidate_term)
        // where candidate_term comes from RequestVote. LGrantVote requires
        // candidate_term >= s_mid.current_term. And t == s_.current_term == candidate_term.
        // s_mid = step_down_if_needed(s, t).
        // If t > s.current_term: s_mid steps down, s_mid.current_term = t,
        //   s_mid.has_voted = false.
        // If t <= s.current_term: s_mid == s.
        // LGrantVote requires t >= s_mid.current_term (always true since s_mid.current_term <= t)

        // Case analysis on VoteResponseIntegrity(ds) for p_old:
        if ds.server_states[v].current_term > t {
            // s.current_term > t. But LGrantVote needs candidate_term >= s_mid.current_term.
            // If t <= s.current_term: s_mid == s, s_mid.current_term == s.current_term > t.
            //   LGrantVote needs t >= s_mid.current_term = s.current_term > t. Contradiction.
            // If t > s.current_term: impossible since s.current_term > t already.
            assert(s.current_term > t);
            // s_mid = step_down_if_needed(s, t) = s (since t <= s.current_term)
            // LGrantVote: candidate_term (=t) >= s_mid.current_term (=s.current_term > t). Contradiction.
            assert(false);
        } else {
            // ds.server_states[v].current_term == t && has_voted && voted_for == p_old.dst
            assert(s.current_term == t);
            assert(s.has_voted);
            assert(s.voted_for == p_old.dst);

            // s_mid = step_down_if_needed(s, t) = s (since t == s.current_term)
            // LGrantVote guard: !s_mid.has_voted || s_mid.voted_for == candidate_id
            // s_mid == s, s.has_voted == true, so s.voted_for == candidate_id
            // p_old.dst == s.voted_for == candidate_id == p_new.dst
            assert(p_old.dst == candidate_id);
            assert(p_old.dst == p_new.dst);
        }
    }

    // =========================================================================
    // RequestVoteSenderState inductive proof
    // =========================================================================

    /// Prove RequestVoteLastLogTermBound inductive.
    ///
    /// Old packets: pure IH (bound on packet fields, no server state).
    /// New packets: delegated to helper to isolate RaftActionProduces.
    proof fn lemma_request_vote_last_log_term_bound_inductive(
        ds: RaftDistributedState, ds_: RaftDistributedState
    )
        requires
            RequestVoteLastLogTermBound(ds),
            CurrentTermGeLogTerms(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            RequestVoteLastLogTermBound(ds_)
    {
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) implies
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
        by {
            if p.msg is RequestVote {
                let last_idx = p.msg->RequestVote_last_log_index;
                if last_idx > 0 {
                    if ds.network.contains(p) {
                        assert(RequestVoteLastLogTermBound(ds));
                    } else {
                        lemma_rv_last_log_term_bound_new_packet(ds, ds_, p);
                    }
                }
            }
        };
    }

    /// Helper: new RequestVote packet satisfies last_log_term < term.
    proof fn lemma_rv_last_log_term_bound_new_packet(
        ds: RaftDistributedState, ds_: RaftDistributedState, p: LRaftPacket
    )
        requires
            WellFormedRaftDistributed(ds),
            CurrentTermGeLogTerms(ds),
            RaftDistributedNext(ds, ds_),
            ds_.network.contains(p),
            !ds.network.contains(p),
            p.msg is RequestVote,
            p.msg->RequestVote_last_log_index > 0,
        ensures
            p.msg->RequestVote_last_log_term < p.msg->RequestVote_term,
    {
        // p is new → comes from LTimeout (only action creating RequestVote)
        // [A8] via the step's witness, with the read actions excluded
        let (server_id, sp, rf) = lemma_new_packet_witness(ds, ds_, p);
        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];
        let i = choose |i: int| 0 <= i < sp.len() && p.msg == #[trigger] sp[i];
        lemma_produces_not_read(ds, server_id, s, s_, c, sp, rf, i);
        assert(LTimeout(s, s_, c, seq![p.msg]));
        let t = p.msg->RequestVote_term;
        let last_term = p.msg->RequestVote_last_log_term;
        assert(t == s.current_term + 1);
        assert(last_term == s.log[s.log.len() - 1].term);
        // CurrentTermGeLogTerms: s.log[k].term <= s.current_term
        let _ = ds.server_states[server_id].log[s.log.len() - 1];
    }

    proof fn lemma_request_vote_sender_state_inductive(
        ds: RaftDistributedState, ds_: RaftDistributedState
    )
        requires
            RequestVoteSenderState(ds),
            SenderIntegrity(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            RequestVoteSenderState(ds_)
    {
        let server_id = choose |sid: int|
            #![trigger ds.server_states[sid]]
        {
            &&& 0 <= sid < ds.num_servers
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != sid ==>
                ds_.server_states[j] == ds.server_states[j])
            &&& RaftServerStepWithNetwork(ds, ds_, sid)
        };

        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];

        lemma_distributed_next_implies_legacy(ds, ds_);
        lemma_lnext_term_monotone(s, s_, c);

        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) implies
            match p.msg {
                LRaftMessage::RequestVote { term: t, candidate: d, .. } => {
                    &&& 0 <= d < ds_.num_servers
                    &&& p.src == d
                    &&& (ds_.server_states[d].current_term > t
                        || (ds_.server_states[d].current_term == t
                            && ds_.server_states[d].has_voted
                            && ds_.server_states[d].voted_for == d))
                }
                _ => true,
            }
        by {
            if p.msg is RequestVote {
                let t = p.msg->RequestVote_term;
                let d = p.msg->RequestVote_candidate;
                if ds.network.contains(p) {
                    // Old packet: IH
                    assert(RequestVoteSenderState(ds));
                    assert(SenderIntegrity(ds));
                    assert(0 <= d < ds.num_servers);
                    assert(p.src == d);
                    if d != server_id {
                        // d unchanged
                        assert(ds_.server_states[d] == ds.server_states[d]);
                    } else {
                        // d == server_id (stepping server)
                        if ds.server_states[d].current_term > t {
                            // Term was > T, stays >= it by monotonicity
                            assert(s_.current_term >= s.current_term);
                            assert(ds_.server_states[d].current_term > t);
                        } else {
                            // ds.server_states[d].current_term == t
                            // && has_voted && voted_for == d
                            assert(ds.server_states[d].current_term == t);
                            assert(ds.server_states[d].has_voted);
                            assert(ds.server_states[d].voted_for == d);
                            if s_.current_term > t {
                                // Term increased: first disjunct
                            } else {
                                // s_.current_term == t (can't decrease, and == t already)
                                assert(s_.current_term == t);
                                // voted_for stable when has_voted and term unchanged
                                lemma_lnext_voted_for_stable(s, s_, c);
                                assert(s_.has_voted);
                                assert(s_.voted_for == d);
                            }
                        }
                    }
                } else {
                    // New packet: LTimeout is the only action that creates RequestVote.
                    // LTimeout: s_.current_term == s.current_term + 1 == T,
                    //           has_voted = true, voted_for = c.my_id = server_id = d.
                    // [A8] through the step's witness, with the read actions excluded
                    let (sid2, sp, rf) = lemma_new_packet_witness(ds, ds_, p);
                    let s2 = ds.server_states[sid2];
                    let s2_ = ds_.server_states[sid2];
                    let c2 = ds.server_constants[sid2];
                    let i = choose |i: int| 0 <= i < sp.len() && p.msg == #[trigger] sp[i];
                    lemma_produces_not_read(ds, sid2, s2, s2_, c2, sp, rf, i);
                    assert(LTimeout(s2, s2_, c2, sp));
                    assert(c2.my_id == sid2);
                    assert(d == sid2 && p.src == sid2);
                }
            }
        };
    }

    // =========================================================================
    // RequestVoteLogParamsConsistent inductive proof
    // =========================================================================
    //
    // All RequestVotes from the same candidate at the same term carry identical
    // (last_log_index, last_log_term).
    //
    // Case analysis on (p1 old/new, p2 old/new):
    // - Both old: IH.
    // - Both new: same LTimeout step produces one message, all copies identical.
    // - One old, one new (WLOG p1 old, p2 new): new RequestVote has term =
    //   s.current_term + 1. Old RequestVote at same term from same candidate
    //   implies (RequestVoteSenderState) candidate had current_term >=
    //   s.current_term + 1 in pre-state. But candidate IS the stepping server
    //   with pre-state current_term = s.current_term. Contradiction.

    /// Helper for mixed old+new case: new RequestVote at term t from stepping
    /// server contradicts RequestVoteSenderState on old RequestVote at same
    /// (candidate, term), since the stepping server's pre-state current_term < t.
    /// [A9] The safety invariant, folded: a dispatcher establishes it once
    /// and hands it to its helpers without re-matching the whole conjunction
    /// at every call (the rolling release exceeds its limit otherwise).
    #[verifier::opaque]
    pub open spec fn safety_folded(ds: RaftDistributedState) -> bool {
        RaftSafetyInvariant(ds)
    }

    proof fn lemma_request_vote_log_params_old_new_contradiction(
        ds: RaftDistributedState, ds_: RaftDistributedState,
        server_id: int,
        sent_pkts: Seq<LRaftMessage>,
        recv_from: Option<int>,
        p_old: LRaftPacket, p_new: LRaftPacket,
    )
        requires
            safety_folded(ds),
            RaftDistributedNext(ds, ds_),
            0 <= server_id < ds.num_servers,
            RaftActionProduces(ds, server_id,
                ds.server_states[server_id], ds_.server_states[server_id],
                ds.server_constants[server_id], sent_pkts, recv_from),
            // p_old is old, p_new is new
            ds.network.contains(p_old),
            ds_.network.contains(p_new), !ds.network.contains(p_new),
            // Both are RequestVotes with matching (candidate, term)
            p_old.msg is RequestVote, p_new.msg is RequestVote,
            p_old.msg->RequestVote_term == p_new.msg->RequestVote_term,
            p_old.msg->RequestVote_candidate == p_new.msg->RequestVote_candidate,
            // New packet routing
            p_new.src == server_id,
            exists |i: int| 0 <= i < sent_pkts.len() && p_new.msg == sent_pkts[i],
        ensures
            false
    {
        reveal(safety_folded);
        let s = ds.server_states[server_id];
        let c = ds.server_constants[server_id];
        let t = p_new.msg->RequestVote_term;
        // Get index of p_new.msg in sent_pkts
        let i = choose |i: int| 0 <= i < sent_pkts.len() && p_new.msg == sent_pkts[i];
        // LTimeout is the only action producing RequestVote
        lemma_action_request_vote_implies_timeout(
            ds, server_id, s, ds_.server_states[server_id], c,
            sent_pkts, recv_from, i);
        // Now: t == s.current_term + 1
        assert(t == s.current_term + 1);
        // SenderIntegrity on p_new: p_new.src == candidate field
        assert(SenderIntegrity(ds_));
        assert(p_new.msg->RequestVote_candidate == server_id);
        // p_old has same candidate == server_id
        // RequestVoteSenderState(ds) on p_old: server_states[server_id].current_term >= t
        assert(RequestVoteSenderState(ds));
        assert(ds.server_states[server_id].current_term >= t);
        // But s.current_term == ds.server_states[server_id].current_term < t
        // Contradiction
    }

    /// Helper for both-new case: two new RequestVotes from the same step
    /// have identical msg content because LTimeout produces one message.
    proof fn lemma_request_vote_log_params_both_new_match(
        ds: RaftDistributedState, ds_: RaftDistributedState,
        server_id: int,
        sent_pkts: Seq<LRaftMessage>,
        recv_from: Option<int>,
        p1: LRaftPacket, p2: LRaftPacket,
    )
        requires
            RaftActionProduces(ds, server_id,
                ds.server_states[server_id], ds_.server_states[server_id],
                ds.server_constants[server_id], sent_pkts, recv_from),
            // Both are new RequestVotes
            !ds.network.contains(p1), !ds.network.contains(p2),
            p1.msg is RequestVote, p2.msg is RequestVote,
            // Their msg comes from sent_pkts
            exists |i: int| 0 <= i < sent_pkts.len() && p1.msg == sent_pkts[i],
            exists |j: int| 0 <= j < sent_pkts.len() && p2.msg == sent_pkts[j],
        ensures
            p1.msg->RequestVote_last_log_index == p2.msg->RequestVote_last_log_index,
            p1.msg->RequestVote_last_log_term == p2.msg->RequestVote_last_log_term,
    {
        let i = choose |i: int| 0 <= i < sent_pkts.len() && p1.msg == sent_pkts[i];
        let j = choose |j: int| 0 <= j < sent_pkts.len() && p2.msg == sent_pkts[j];
        // LTimeout produces sent_pkts of length 1, so i == 0 == j.
        lemma_action_request_vote_implies_timeout(
            ds, server_id, ds.server_states[server_id],
            ds_.server_states[server_id], ds.server_constants[server_id],
            sent_pkts, recv_from, i);
        lemma_action_request_vote_implies_timeout(
            ds, server_id, ds.server_states[server_id],
            ds_.server_states[server_id], ds.server_constants[server_id],
            sent_pkts, recv_from, j);
        // sent_pkts.len() == 1, so sent_pkts[i] == sent_pkts[j] == sent_pkts[0]
    }

    /// One pair of RequestVote packets of the post-state, under the step's
    /// facts: both old (the invariant), both new (one broadcast), or one of
    /// each (a contradiction). Split out of the inductive lemma, 2026-09-25:
    /// the rolling release's rlimit once LoseElection / LAbdicate became one
    /// branch.
    proof fn lemma_request_vote_log_params_pair(
        ds: RaftDistributedState, ds_: RaftDistributedState,
        server_id: int, sent_pkts: Seq<LRaftMessage>, recv_from: Option<int>,
        p1: LRaftPacket, p2: LRaftPacket,
    )
        requires
            RaftSafetyInvariant(ds),
            safety_folded(ds),
            RaftDistributedNext(ds, ds_),
            0 <= server_id < ds.num_servers,
            RaftActionProduces(ds, server_id,
                ds.server_states[server_id], ds_.server_states[server_id],
                ds.server_constants[server_id], sent_pkts, recv_from),
            forall |pkt: LRaftPacket| ds.network.contains(pkt) ==> ds_.network.contains(pkt),
            new_packets_ok(ds, ds_, server_id, sent_pkts, recv_from),
            ds_.network.contains(p1), ds_.network.contains(p2),
            p1.msg is RequestVote, p2.msg is RequestVote,
            p1.msg->RequestVote_term == p2.msg->RequestVote_term,
            p1.msg->RequestVote_candidate == p2.msg->RequestVote_candidate,
        ensures
            p1.msg->RequestVote_last_log_index == p2.msg->RequestVote_last_log_index,
            p1.msg->RequestVote_last_log_term == p2.msg->RequestVote_last_log_term,
    {
        if ds.network.contains(p1) && ds.network.contains(p2) {
            // Both old: IH
            assert(RequestVoteLogParamsConsistent(ds));
        } else if !ds.network.contains(p1) && !ds.network.contains(p2) {
            lemma_request_vote_log_params_both_new_match(
                ds, ds_, server_id, sent_pkts, recv_from, p1, p2);
        } else if ds.network.contains(p1) && !ds.network.contains(p2) {
            lemma_request_vote_log_params_old_new_contradiction(
                ds, ds_, server_id, sent_pkts, recv_from, p1, p2);
        } else {
            lemma_request_vote_log_params_old_new_contradiction(
                ds, ds_, server_id, sent_pkts, recv_from, p2, p1);
        }
    }

    #[verifier::rlimit(100)] // [A9] rolling-release cliff (0.2026.09.21) after the apply action's frame grew; the pair case is its own lemma
    proof fn lemma_request_vote_log_params_consistent_inductive(
        ds: RaftDistributedState, ds_: RaftDistributedState
    )
        requires
            RaftSafetyInvariant(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            RequestVoteLogParamsConsistent(ds_)
    {
        assert(safety_folded(ds)) by { reveal(safety_folded); }
        let (server_id, sent_pkts, recv_from) =
            lemma_extract_step_with_network(ds, ds_);
        assert forall |p1: LRaftPacket, p2: LRaftPacket| #![trigger ds_.network.contains(p1), ds_.network.contains(p2)]
            ds_.network.contains(p1) && ds_.network.contains(p2)
            && (p1.msg is RequestVote) && (p2.msg is RequestVote)
            && p1.msg->RequestVote_term == p2.msg->RequestVote_term
            && p1.msg->RequestVote_candidate == p2.msg->RequestVote_candidate
        implies {
            &&& p1.msg->RequestVote_last_log_index == p2.msg->RequestVote_last_log_index
            &&& p1.msg->RequestVote_last_log_term == p2.msg->RequestVote_last_log_term
        } by {
            lemma_request_vote_log_params_pair(ds, ds_, server_id, sent_pkts, recv_from, p1, p2);
        };
    }

    // =========================================================================
    // CandidateVoteDestinationUnique inductive proof
    // =========================================================================

    proof fn lemma_candidate_vote_destination_unique_inductive(
        ds: RaftDistributedState, ds_: RaftDistributedState
    )
        requires
            WellFormedRaftDistributed(ds),
            WellFormedRaftDistributed(ds_),
            ds_.num_servers == ds.num_servers,
            ds_.server_constants == ds.server_constants,
            RaftDistributedNext(ds, ds_),
            CandidateVoteDestinationUnique(ds),
            RequestVoteSenderState(ds),
            VoteResponseIntegrity(ds),
            SenderIntegrity(ds),
        ensures
            CandidateVoteDestinationUnique(ds_)
    {
        let server_id = choose |sid: int|
            #![trigger ds.server_states[sid]]
        {
            &&& 0 <= sid < ds.num_servers
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != sid ==>
                ds_.server_states[j] == ds.server_states[j])
            &&& RaftServerStepWithNetwork(ds, ds_, sid)
        };

        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];

        // Extract network witnesses
        lemma_step_witness_legacy(ds, ds_, server_id);
        let (sent_packets, received_from) =
            choose |sp: Seq<LRaftMessage>, rf: Option<int>| {
                &&& RaftActionProduces(ds, server_id, s, s_, c, sp, rf)
                &&& (forall |pkt: LRaftPacket| ds.network.contains(pkt) ==> ds_.network.contains(pkt))
                &&& (forall |pkt: LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
                    ds_.network.contains(pkt) && !ds.network.contains(pkt) ==> {
                        &&& pkt.src == server_id
                        &&& 0 <= pkt.dst < ds.num_servers
                        &&& (exists |i: int| 0 <= i < sp.len() && pkt.msg == sp[i])
                        &&& (pkt.msg is ReadIndexResp || match rf {
                            Some(src) => pkt.dst == src,
                            None => true,
                        })
                    })
            };

        assert forall |p_req: LRaftPacket, p_vote: LRaftPacket| #![trigger ds_.network.contains(p_req), ds_.network.contains(p_vote)]
            ds_.network.contains(p_req) && ds_.network.contains(p_vote) implies
            match p_req.msg {
                LRaftMessage::RequestVote { term: t_req, candidate: d, .. } =>
                    match p_vote.msg {
                        LRaftMessage::VoteResponse { term: t_vote, granted, voter: v, .. } =>
                            (granted && t_req == t_vote && v == d)
                                ==> p_vote.dst == d,
                        _ => true,
                    },
                _ => true,
            }
        by {
            if p_req.msg is RequestVote && p_vote.msg is VoteResponse {
                let t = p_req.msg->RequestVote_term;
                let d = p_req.msg->RequestVote_candidate;
                let v = p_vote.msg->VoteResponse_voter;
                // [A8] a new vote packet did not come from a read action
                if !ds.network.contains(p_req) {
                    let i = choose |i: int| 0 <= i < sent_packets.len() && p_req.msg == #[trigger] sent_packets[i];
                    lemma_produces_not_read(ds, server_id, s, s_, c, sent_packets, received_from, i);
                }
                if !ds.network.contains(p_vote) {
                    let i = choose |i: int| 0 <= i < sent_packets.len() && p_vote.msg == #[trigger] sent_packets[i];
                    lemma_produces_not_read(ds, server_id, s, s_, c, sent_packets, received_from, i);
                }
                if p_vote.msg->VoteResponse_granted && t == p_vote.msg->VoteResponse_term && v == d {
                    if ds.network.contains(p_req) && ds.network.contains(p_vote) {
                        // Case 1: both old — IH
                    } else if !ds.network.contains(p_req) && ds.network.contains(p_vote) {
                        // Case 3: new RequestVote + old VoteResponse
                        // p_req is new → p_req.src == server_id, and d == c.my_id == server_id
                        // (from SenderIntegrity on new packet: candidate == src == server_id)
                        // LTimeout: T = s.current_term + 1, so s.current_term = T - 1.
                        // VoteResponseIntegrity on p_vote: d.current_term > T or == T.
                        // But d == server_id, d.current_term == s.current_term == T - 1 < T.
                        // Contradiction: VoteResponse granted can't exist.
                        assert(p_req.src == server_id);
                    } else if ds.network.contains(p_req) && !ds.network.contains(p_vote) {
                        // Case 2: old RequestVote + new VoteResponse
                        // p_vote is new → voter d == c.my_id == server_id
                        assert(p_vote.src == server_id);
                        assert(c.my_id == server_id);
                        // d == server_id, so s == ds.server_states[d]
                        // RequestVoteSenderState on p_req: s.current_term > T or (== T && voted_for == d)
                        // Case s.current_term > T: step_down_if_needed(s, T) is no-op (T <= s.current_term).
                        //   LHandleRequestVoteMsg: T < s.current_term → stale term → no VR → contradiction.
                        // Case s.current_term == T: step_down_if_needed no-op. has_voted && voted_for == d.
                        //   LGrantVote: !has_voted || voted_for == candidate_id → candidate_id == d.
                        //   Routing: p_vote.dst == received_from source == candidate_id == d.
                    } else {
                        // Case 4: both new — impossible (single action, one msg type)
                        assert(p_req.src == server_id);
                        assert(p_vote.src == server_id);
                    }
                }
            }
        };
    }

    // =========================================================================
    // Helper: LNext term monotonicity
    // =========================================================================

    /// LNext never decreases current_term.
    pub proof fn lemma_lnext_term_monotone(s: LState, s_: LState, c: LConstants)
        requires LNextAtomic(s, s_, c)
        ensures s_.current_term >= s.current_term
    {
        // All LNext branches either keep current_term unchanged or increase it
        // (step_down_if_needed increases term when receiving a higher one).
    }

    // =========================================================================
    // Helper: LNext voted_for stability when has_voted and term unchanged
    // =========================================================================

    /// If LNext preserves current_term and has_voted was true before,
    /// then has_voted stays true and voted_for is unchanged.
    /// This follows from analyzing all LNext branches:
    /// - has_voted/voted_for only change via step_down_if_needed (term increases)
    ///   or LGrantVote (requires !has_voted || voted_for == candidate_id).
    /// - If term is unchanged and has_voted was true, LGrantVote can only proceed
    ///   with voted_for == candidate_id, preserving voted_for.
    pub proof fn lemma_lnext_voted_for_stable(s: LState, s_: LState, c: LConstants)
        requires
            LNextAtomic(s, s_, c),
            s.has_voted,
            s_.current_term == s.current_term,
        ensures
            s_.has_voted,
            s_.voted_for == s.voted_for,
    {
        // All LNext branches: if current_term is unchanged, then either:
        // - State fields (has_voted, voted_for) are unchanged (frame conditions), or
        // - LGrantVote fires: requires s_mid.has_voted ==> voted_for == candidate_id.
        //   s_mid == s (since step_down_if_needed doesn't change term).
        //   So s_.voted_for == candidate_id == s.voted_for.
    }

    // =========================================================================
    // Helper: LNext non-Leader to Leader implies Candidate
    // =========================================================================

    /// If LNext produces a Leader from a non-Leader, the pre-state was Candidate.
    pub proof fn lemma_lnext_non_leader_to_leader_was_candidate(
        s: LState, s_: LState, c: LConstants
    )
        requires
            LNextAtomic(s, s_, c),
            !(s.role is Leader),
            s_.role is Leader,
        ensures
            s.role is Candidate,
    {
        // LNext is a disjunction. The only branch that produces Leader from
        // non-Leader is LHandleMessage → LHandleVoteResponseMsg →
        // LReceiveVoteAndBecomeLeader, which requires s_mid.role is Candidate.
        // step_down_if_needed: if term > s.current_term, s_mid.role is Follower
        // (not Candidate → no-op). So s_mid == s, meaning s.role is Candidate.
    }

    // =========================================================================
    // Helper: range set finiteness
    // =========================================================================

    /// The integer range [0, n) is finite with length n.
    proof fn lemma_range_set_finite(n: int)
        requires n >= 0
        ensures
            Set::<int>::range(0, n).len() == n,
    {
        vstd::set_lib::range_set_properties::<int>(0, n);
    }

    // =========================================================================
    // Composite induction step
    // =========================================================================

    /// Top-level induction: the full safety invariant is preserved by RaftDistributedNext
    pub proof fn lemma_safety_invariant_inductive(
        ds: RaftDistributedState, ds_: RaftDistributedState
    )
        requires
            RaftSafetyInvariant(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            RaftSafetyInvariant(ds_)
    {
        // Well-formedness: directly from RaftDistributedNext precondition
        assert(WellFormedRaftDistributed(ds_));

        // Supporting invariants
        lemma_votes_granted_are_servers_inductive(ds, ds_);
        lemma_candidate_or_leader_voted_for_self_inductive(ds, ds_);
        lemma_candidate_or_leader_voted_for_self_id_inductive(ds, ds_);
        lemma_voters_voted_for_candidate_inductive(ds, ds_);
        lemma_commit_index_bounded_inductive(ds, ds_);

        // Message invariants
        lemma_sender_integrity_inductive(ds, ds_);
        lemma_vote_response_integrity_inductive(ds, ds_);
        lemma_vote_response_has_request_vote_inductive(ds, ds_);
        lemma_one_vote_per_term_inductive(ds, ds_);
        lemma_request_vote_sender_state_inductive(ds, ds_);
        lemma_request_vote_last_log_term_bound_inductive(ds, ds_);
        lemma_request_vote_log_params_consistent_inductive(ds, ds_);
        lemma_candidate_vote_destination_unique_inductive(ds, ds_);

        // Log structure
        lemma_current_term_ge_log_terms_inductive(ds, ds_);
        lemma_terms_non_negative_inductive(ds, ds_);

        // Log safety (round 3)
        lemma_log_invariants_inductive(ds, ds_);
        // [A9] Election safety: from the term records
        lemma_election_safety_from_leaders(ds_);
        lemma_log_matching_from_invariants(ds_);
        lemma_sms_from_invariants(ds_);
        lemma_log_terms_monotonic_from_invariants(ds_);
    }
}
