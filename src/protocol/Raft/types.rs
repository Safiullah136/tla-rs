use vstd::prelude::*;

verus! {
    /// Server role in the Raft protocol
    pub enum LServerRole {
        Follower,
        Candidate,
        Leader,
    }

    /// [A9] The membership change a log entry carries: none (an ordinary
    /// command), or one voter added / removed (raft-rs `ConfChangeSingle`
    /// AddNode / RemoveNode applied by `Changer::simple`; learners and joint
    /// changes are outside the gate).
    pub enum LConfChange {
        NoChange,
        AddVoter { node: int },
        RemoveVoter { node: int },
    }

    /// A log entry: term in which the entry was created, and the command value
    pub struct LLogEntry {
        pub term: int,
        pub value: int,
        pub change: LConfChange,        // [A9] the membership change it carries (NoChange for a command)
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
        AppendEntries { term: int, leader: int, prev_index: int, prev_term: int, entry_term: int, value: int, entry_change: LConfChange, has_entry: bool, leader_commit: int },
        AppendResponse { term: int, success: bool, match_index: int, follower: int },
        /// [A8] ReadIndex (raft-rs `read_only.rs`, ReadOnlyOption::Safe). The
        /// leader confirms it still leads before answering a read: it probes
        /// its peers with the read's context (raft-rs: the heartbeat's
        /// `context`), collects their acknowledgements, and answers once a
        /// quorum has echoed the context. `ctx` is the request's identifier
        /// (raft-rs: the request's bytes, injectively viewed).
        ReadProbe { term: int, ctx: int },
        /// [A8] A peer's echo of a probe (raft-rs: MsgHeartbeatResponse with the
        /// probe's `context`); `voter` is the echoing server.
        ReadAck { term: int, ctx: int, voter: int },
        /// [A8] The leader's answer to a forwarded read (raft-rs
        /// MsgReadIndexResp): `index` is the read index, an entry of `term`
        /// that the leader had committed when the read was requested;
        /// `origin` is the follower that forwarded the read (where the answer
        /// goes: the network routes it there, ghost_log's `dst_ok`).
        ReadIndexResp { term: int, ctx: int, index: int, origin: int },
    }

    /// [A8] A read waiting at the leader for its quorum of acknowledgements:
    /// its context, the leader's commit index when it was requested (the
    /// read index it will be answered with), where the answer goes (a
    /// forwarding follower, or nowhere for a local read: `has_origin`), and
    /// the servers that have echoed its probe (the leader counts itself).
    pub struct LReadReq {
        pub ctx: int,
        pub read_index: int,
        pub has_origin: bool,
        pub origin: int,
        pub acks: Set<int>,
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

        // [A9] Membership: the APPLIED voter set (raft-rs `ProgressTracker.conf.voters`,
        // switched when the host applies a configuration entry) and the index of the
        // configuration entry it came from (0: the initial configuration).
        pub config: Set<int>,
        pub conf_index: int,

        // [A8] Leader read state (raft-rs `ReadOnly`), in request order; the
        // contexts already answered at this term (a context identifies one
        // read per leader term: raft-rs's documented contract, port row B31).
        pub pending_reads: Seq<LReadReq>,
        pub served_ctxs: Set<int>,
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
        pub servers: Set<int>,          // [A9] The universe of server IDs (static; the composition's index space)
        pub init_config: Set<int>,      // [A9] The initial voter set (non-empty, a subset of `servers`; the same at every server)
        pub my_id: int,                 // This server's own ID
    }
}
