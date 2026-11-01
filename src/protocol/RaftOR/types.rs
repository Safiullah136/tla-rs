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
        /// [A9-2] Enter a joint configuration (raft-rs `Changer::enter_joint`, a
        /// ConfChangeV2 with several changes or an explicit transition): the
        /// voters become `(config minus removes) union adds`, and the current voters stay
        /// on as the outgoing half until `LeaveJoint`. `adds` and `removes` are
        /// disjoint (a node's last change decides); a learner change is a removal
        /// from the voters (learners take no part in any quorum).
        EnterJoint { adds: Set<int>, removes: Set<int> },
        /// [A9-2] Leave the joint configuration (raft-rs `Changer::leave_joint`,
        /// an empty ConfChangeV2): the outgoing half is dropped.
        LeaveJoint,
        /// [S9, RaftOR] Set the whole voter configuration: `incoming`, and in a joint
        /// configuration the old half `outgoing` (empty for a uniform one). openraft's
        /// membership entries carry the whole membership, not a delta.
        SetConfig { incoming: Set<int>, outgoing: Set<int> },
    }

    /// A log entry: term in which the entry was created, and the command value
    pub struct LLogEntry {
        pub term: int,
        pub value: int,
        pub change: LConfChange,        // [A9] the membership change it carries (NoChange for a command)
    }

    /// Raft protocol messages
    pub enum LRaftMessage {
        RequestVote { term: int, candidate: int, last_log_index: int, last_log_term: int },
        VoteResponse { term: int, granted: bool, voter: int },
        /// A server's word on what is committed: its current term, a position
        /// at or below its commit index and that entry's term (0/0 for
        /// "nothing"). Sent by LShareCommit, consumed by LLearnCommit. raft-rs
        /// attaches such a position to vote requests and refusals and to
        /// pre-vote messages; the pre-vote round itself changes nothing the
        /// model sees, so a pre-vote message reads as this alone.
        CommitInfo { term: int, commit: int, commit_term: int },
        /// `entry_term` is the carried entry's own term (raft-rs Entry.term);
        /// `term` is the leader's. They differ when a new leader replicates
        /// an entry created in an earlier term (round-3 hardening, H7).
        /// `read_ctx` (2026-09-25, spec simplification): the context of a
        /// pending read the leader probes its peers with, riding the append or
        /// heartbeat (raft-rs: the heartbeat's `context`); 0 when none. The
        /// leader confirms it still leads before answering a read: once a
        /// quorum has echoed the context it answers. A context is the read's
        /// identifier (raft-rs: the request's bytes, injectively viewed; never 0).
        AppendEntries { term: int, leader: int, prev_index: int, prev_term: int, entry_term: int, value: int, entry_change: LConfChange, has_entry: bool, leader_commit: int, read_ctx: int },
        /// `read_ctx`: the echo of the append's context (raft-rs: the heartbeat
        /// response carries the heartbeat's `context`); 0 when none.
        AppendResponse { term: int, success: bool, match_index: int, follower: int, read_ctx: int },
        /// [A8] The leader's answer to a forwarded read (raft-rs
        /// MsgReadIndexResp): `index` is the read index, an entry of `term`
        /// that the leader had committed when the read was requested;
        /// `origin` is the follower that forwarded the read (where the answer
        /// goes: the network routes it there, ghost_log's `dst_ok`).
        ReadIndexResp { term: int, ctx: int, index: int, origin: int },
        // [A10] A snapshot: the sender's term, the snapshot's position and that
        // entry's term, and the full content of the first `index` entries (a
        // spec message is abstract and may carry a stretch of log; the wire
        // message carries the state-machine image the prefix produced, and the
        // receiver's proof takes the prefix as a ghost argument).
        Snapshot { term: int, index: int, snap_term: int, prefix: Seq<LLogEntry> },
    }

    /// [A8] A read waiting at the leader for its quorum of acknowledgements:
    /// its context, the leader's commit index when it was requested (the
    /// read index it will be answered with), where the answer goes (a
    /// forwarding follower, or nowhere for a local read: `has_origin`), and
    /// the servers that have echoed its probe (the leader counts itself).
    pub struct LReadReq {
        pub ctx: int,
        /// [fix F9] what the requester gave and gets back with the answer (opaque)
        pub tag: int,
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
        // [A9-2] The outgoing half of a joint configuration (raft-rs
        // `conf.voters.outgoing`): empty in a stable configuration. A quorum
        // must hold a majority of `config` and, when this is non-empty, of it too.
        pub outgoing: Set<int>,
        pub conf_index: int,
        // [S9 §4f, RaftOR] The configuration entry the node knows committed by the leader
        // discipline (openraft's committed membership): the entry before the active one when
        // the node holds or held both (a leader proposes a configuration only when the previous
        // one is committed), or the active one once the commit index reaches it; 0 for the
        // initialization entry. The parent-committed guard of `LProposeConfChange` reads it.
        pub conf_committed: int,
        // [S6, RaftOR] The accepted prefix (openraft `log_progress.accepted`): the
        // length of the prefix this node has accepted from the leader of its
        // current term (0 when none; a leader's own log end). A follower commits
        // at most up to it (LFollowerAppendEntries / LFollowerHeartbeat).
        pub accepted: int,
        // [S8, RaftOR] Persistence: the durable prefix of the log (`log.take(durable_len)`
        // survives a crash; a non-leader's log changes are durable when its
        // reply is sent, a leader's own entries become durable by LFlush), and
        // the longest prefix this node has sent as the leader of its current
        // term (a history variable; 0 when not leading). A crash keeps the
        // durable prefix (LRestart); a leader resumes only if sent_len <= durable_len.
        pub durable_len: int,
        pub sent_len: int,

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
        // [S9, RaftOR] The activation discipline of configuration entries, the same at every server:
        // eager (openraft's use-at-once: an entry is active from the step that places it in the log)
        // or at commit (raft-rs: activated by LApplyConfChange once committed). Not mixed: an eager
        // child of a configuration a lagging node still holds would let two quorums two steps apart decide.
        pub conf_eager: bool,
        pub my_id: int,                 // This server's own ID
    }
}
