use vstd::prelude::*;

verus! {
    /// Server role in the Raft protocol
    pub enum LServerRole {
        Follower,
        Candidate,
        Leader,
    }

    /// A log entry: term in which the entry was created, and the command value
    pub struct LLogEntry {
        pub term: int,
        pub value: int,
    }

    /// Raft protocol messages
    pub enum LRaftMessage {
        /// `commit`/`commit_term`: the candidate's commit position (raft-rs
        /// MsgRequestVote.commit/commit_term; consumed by LCommitByVote).
        RequestVote { term: int, candidate: int, last_log_index: int, last_log_term: int, commit: int, commit_term: int },
        /// A refusal carries the voter's commit position (raft-rs
        /// MsgRequestVoteResponse.commit/commit_term); a grant carries 0/0.
        VoteResponse { term: int, granted: bool, voter: int, commit: int, commit_term: int },
        /// [A7] Pre-vote (etcd/raft-rs extension): a Follower asks whether it
        /// could win term `term` (= its current term + 1) WITHOUT changing any
        /// state. Same payload as RequestVote; consumed by LGrantPreVote /
        /// LRejectPreVote and (its commit position) by LCommitByVote.
        PreVote { term: int, candidate: int, last_log_index: int, last_log_term: int, commit: int, commit_term: int },
        /// [A7] The answer: a grant carries the asked term and 0/0; a refusal
        /// carries the voter's current term and its commit position (or 0/0).
        /// A refusal at a higher term makes the asker step down (LStepDown);
        /// a grant changes no modeled state at the asker.
        PreVoteResponse { term: int, granted: bool, voter: int, commit: int, commit_term: int },
        /// `entry_term` is the carried entry's own term (raft-rs Entry.term);
        /// `term` is the leader's. They differ when a new leader replicates
        /// an entry created in an earlier term (round-3 hardening, H7).
        AppendEntries { term: int, leader: int, prev_index: int, prev_term: int, entry_term: int, value: int, has_entry: bool, leader_commit: int },
        AppendResponse { term: int, success: bool, match_index: int, follower: int },
    }

    /// Raft protocol state (single-server perspective)
    /// Models the core state needed for leader election + log replication.
    /// Per-server state variables from the TLA+ spec are represented as
    /// properties of a single server interacting with abstract vote/append responses.
    pub struct LState {
        // Persistent state (on all servers)
        pub current_term: int,          // Latest term this server has seen
        pub role: LServerRole,          // Current role: Follower, Candidate, or Leader
        pub has_voted: bool,            // Whether this server has voted in current term
        pub voted_for: int,             // CandidateId that received vote (valid if has_voted)
        pub log: Seq<LLogEntry>,        // Log entries

        // Volatile state (on all servers)
        pub commit_index: int,          // Index of highest log entry known to be committed

        // Candidate state
        pub votes_granted: Set<int>,    // Set of servers that granted vote to this candidate

        // Leader state (u64 keys/values match HashMap<u64, u64> View)
        pub match_index: Map<u64, u64>, // For each server, index of highest known replicated entry
        pub next_index: Map<u64, u64>,  // For each server, index of next log entry to send
    }

    /// A routed Raft message with sender and receiver information.
    /// Used in the distributed-level network model (RaftDistributedState.network)
    /// to track message provenance for safety proofs.
    pub struct LRaftPacket {
        pub src: int,           // Sending server ID
        pub dst: int,           // Destination server ID
        pub msg: LRaftMessage,  // The message payload
    }

    /// Protocol constants
    pub struct LConstants {
        pub servers: Set<int>,          // The set of all server IDs
        pub quorum_size: int,           // Majority threshold: |servers|/2 + 1
        pub my_id: int,                 // This server's own ID
    }
}
