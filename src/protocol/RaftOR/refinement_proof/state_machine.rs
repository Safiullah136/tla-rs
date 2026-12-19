use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::read_index::*;
use crate::protocol::RaftOR::membership::*;
use crate::protocol::RaftOR::raft_composite::*;
use crate::protocol::RaftOR::raft_refinement::LNextAtomic;
use crate::protocol::RaftOR::refinement_proof::invariants::CommitIndexBounded;
use vstd::prelude::*;
use vstd::{map::*, seq::*, set::*};

verus! {

    // =========================================================================
    // Distributed Raft System State
    // =========================================================================

    /// The global state of a distributed Raft cluster: N servers each running
    /// the Raft protocol, a network of messages, and ghost HISTORY variables.
    ///
    /// The history variables (round-3 hardening, docs/ghost-log/
    /// spec/raft-spec.md §4) record facts a truncating log can no longer
    /// witness from the current state: what the leader of each term had, what
    /// each voter had when it voted, and what has been committed. They are
    /// deterministic functions of the step (`ghost_step`), so a behavior of
    /// the servers + network extends uniquely to a behavior of this state.
    pub struct RaftDistributedState {
        pub server_states: Seq<LState>,     // Per-server Raft state (indexed by server ID)
        pub server_constants: Seq<LConstants>, // Per-server constants
        pub network: Set<LRaftPacket>,      // Routed messages in transit
        pub num_servers: int,               // Number of servers in the cluster
        /// The log of the leader of term T, kept current while it leads.
        pub term_log: Map<int, Seq<LLogEntry>>,
        /// Which server leads term T.
        pub term_leader: Map<int, int>,
        /// The votes the leader of term T was elected with.
        pub term_voters: Map<int, Set<int>>,
        /// How far the leader of term T committed AS LEADER (0 on election;
        /// an inherited commit index is accounted to the term that made it).
        pub term_commit: Map<int, int>,
        /// The replication quorum that justified term_commit[T].
        pub term_commit_quorum: Map<int, Set<int>>,
        /// [S8, RaftOR] The position up to which the leader of T vouched for its
        /// own log in a commit quorum (0 on election; the committed position of
        /// the latest commit the leader counted itself in, which lies within its
        /// durable prefix): what the leader's own log is relied on for.
        pub term_vouched: Map<int, int>,
        /// (voter, term) -> the voter's log when it FIRST granted its vote at
        /// that term (a leader also records its own log on election).
        pub vote_log: Map<(int, int), Seq<LLogEntry>>,
        /// The votes cast before the term had a leader.
        pub pre_election_votes: Set<(int, int)>,
        /// The global committed prefix, extended by AdvanceCommitIndex.
        pub commit_log: Seq<LLogEntry>,
        /// [A8] (leader, ctx) -> commit_log.len() when the read was queued:
        /// what a linearizable read must see.
        pub read_snaps: Map<(int, int), int>,
        /// [A8] (leader, ctx) -> the term whose commit record reached that
        /// length, when it exceeds the read index (-1 otherwise): a later
        /// term that was already led when the read was queued, whose voters
        /// can never echo the read's probe.
        pub read_blocker: Map<(int, int), int>,
        /// [A8] The reads answered so far, with their read index and snapshot.
        pub ready_reads: Set<LReadyRead>,
        /// [A9] The applied configuration (and the index of its entry) the
        /// leader of term T was elected under, and the one in force at its
        /// latest commit step (the configuration `term_commit_quorum[T]` is a
        /// majority of).
        pub term_config: Map<int, Set<int>>,
        pub term_conf_index: Map<int, int>,
        pub term_commit_config: Map<int, Set<int>>,
        pub term_commit_conf_index: Map<int, int>,
        /// [A9-2] The outgoing halves that go with `term_config` / `term_commit_config`
        /// (empty when the configuration was stable).
        pub term_outgoing: Map<int, Set<int>>,
        pub term_commit_outgoing: Map<int, Set<int>>,
        /// [A9] Certificates of committed configuration entries. `conf_certs`
        /// keys an entry's index in `commit_log` to the commit step that first
        /// extended `commit_log` past it (the read argument needs the step that
        /// came first). `term_conf_certs` keys (term, index) to the step at
        /// which THAT term's leader first committed past the entry (the
        /// commit-transfer and election arguments need a committing term at or
        /// below a given one). Both record the configuration (and its index)
        /// the leader had applied, the majority of it that had replicated the
        /// step's commit index, and that commit index.
        pub conf_certs: Map<int, LConfCert>,
        pub term_conf_certs: Map<(int, int), LConfCert>,
        /// [S9, RaftOR] The leader's log at the step that wrote `term_commit_conf_index[T]`
        /// (its election, then each commit step): in the eager discipline the commit's
        /// configuration is the last configuration entry of that log, which may lie beyond
        /// the commit index and the published prefix.
        pub term_commit_log: Map<int, Seq<LLogEntry>>,
        /// [S9, RaftOR] The barrier of term T: its leader's first commit of an entry of its
        /// own term (written once, at the first such commit step), and the leader's log at
        /// that step.
        pub term_barrier: Map<int, LConfCert>,
        pub term_barrier_log: Map<int, Seq<LLogEntry>>,
    }

    /// [A9] The commit certificate of a configuration entry (see `conf_certs`).
    pub struct LConfCert {
        pub term: int,
        pub config: Set<int>,
        /// [A9-2] the outgoing half of that configuration (empty when stable)
        pub outgoing: Set<int>,
        pub conf_index: int,
        pub quorum: Set<int>,
        pub commit: int,
    }

    /// [A9] The certificates of the configuration entries at indices in
    /// (lo, hi] of `log`, all with the same certificate `cert` (one commit
    /// step covers them together), added to `m`.
    pub open spec fn add_conf_certs(m: Map<int, LConfCert>, log: Seq<LLogEntry>, lo: int, hi: int, cert: LConfCert) -> Map<int, LConfCert>
        decreases hi - lo,
    {
        if hi <= lo {
            m
        } else {
            let m2 = add_conf_certs(m, log, lo, hi - 1, cert);
            if 0 < hi <= log.len() && !(log[hi - 1].change is NoChange) { m2.insert(hi, cert) } else { m2 }
        }
    }

    /// [A9] The same, keyed by (cert.term, index). [S9] Only the entries at or above the step's
    /// active one: always so at commit; in the eager discipline an earlier one was committed by an
    /// earlier term, which certified it (EagerCommitted).
    pub open spec fn add_term_conf_certs(m: Map<(int, int), LConfCert>, log: Seq<LLogEntry>, lo: int, hi: int, cert: LConfCert) -> Map<(int, int), LConfCert>
        decreases hi - lo,
    {
        if hi <= lo {
            m
        } else {
            let m2 = add_term_conf_certs(m, log, lo, hi - 1, cert);
            if 0 < hi <= log.len() && !(log[hi - 1].change is NoChange) && hi >= cert.conf_index { m2.insert((cert.term, hi), cert) } else { m2 }
        }
    }

    /// [A8] A read the leader answered: the leader and its term, the read's
    /// context, the read index it was answered with, and commit_log's length
    /// when it was requested. ReadsLinearizable: snap <= index.
    pub struct LReadyRead {
        pub leader: int,
        pub term: int,
        pub ctx: int,
        pub tag: int,   // [fix F9] the requester's tag, returned with the answer
        pub index: int,
        pub snap: int,
        /// [S7, RaftOR] a forwarded read (answered by a ReadIndexResp, adopted as a commit position)
        pub forwarded: bool,
    }

    /// Well-formedness of the distributed state
    pub open spec fn WellFormedRaftDistributed(ds: RaftDistributedState) -> bool {
        &&& ds.num_servers > 0
        &&& ds.num_servers <= u64::MAX as int
        &&& ds.server_states.len() == ds.num_servers
        &&& ds.server_constants.len() == ds.num_servers
        &&& (forall |i: int| #![trigger ds.server_constants[i]] 0 <= i < ds.num_servers ==> {
            &&& ds.server_constants[i].my_id == i
            &&& ds.server_constants[i].servers =~= Set::<int>::range(0, ds.num_servers)
            // [A9] the initial configuration: shared, non-empty, inside the universe
            &&& ds.server_constants[i].init_config == ds.server_constants[0].init_config
            &&& ds.server_constants[i].init_config.subset_of(Set::<int>::range(0, ds.num_servers))
            &&& ds.server_constants[i].init_config.len() > 0
            // [S9] one activation discipline for the cluster
            &&& ds.server_constants[i].conf_eager == ds.server_constants[0].conf_eager
        })
    }

    /// Distributed system initialization
    pub open spec fn RaftDistributedInit(ds: RaftDistributedState) -> bool {
        &&& WellFormedRaftDistributed(ds)
        &&& (forall |i: int| #![trigger ds.server_states[i]] #![trigger ds.server_constants[i]] 0 <= i < ds.num_servers ==>
            LInit(ds.server_states[i], ds.server_constants[i]))
        &&& ds.network == Set::<LRaftPacket>::empty()
        &&& ds.term_log == Map::<int, Seq<LLogEntry>>::empty()
        &&& ds.term_leader == Map::<int, int>::empty()
        &&& ds.term_voters == Map::<int, Set<int>>::empty()
        &&& ds.term_commit == Map::<int, int>::empty()
        &&& ds.term_commit_quorum == Map::<int, Set<int>>::empty()
        &&& ds.term_vouched == Map::<int, int>::empty()
        &&& ds.vote_log == Map::<(int, int), Seq<LLogEntry>>::empty()
        &&& ds.pre_election_votes == Set::<(int, int)>::empty()
        &&& ds.commit_log == Seq::<LLogEntry>::empty()
        &&& ds.read_snaps == Map::<(int, int), int>::empty()
        &&& ds.read_blocker == Map::<(int, int), int>::empty()
        &&& ds.ready_reads == Set::<LReadyRead>::empty()
        &&& ds.term_config == Map::<int, Set<int>>::empty()
        &&& ds.term_conf_index == Map::<int, int>::empty()
        &&& ds.term_commit_config == Map::<int, Set<int>>::empty()
        &&& ds.term_commit_conf_index == Map::<int, int>::empty()
        &&& ds.term_outgoing == Map::<int, Set<int>>::empty()
        &&& ds.term_commit_outgoing == Map::<int, Set<int>>::empty()
        &&& ds.conf_certs == Map::<int, LConfCert>::empty()
        &&& ds.term_conf_certs == Map::<(int, int), LConfCert>::empty()
        &&& ds.term_commit_log == Map::<int, Seq<LLogEntry>>::empty()
        &&& ds.term_barrier == Map::<int, LConfCert>::empty()
        &&& ds.term_barrier_log == Map::<int, Seq<LLogEntry>>::empty()
    }

    /// The atomic action a received message triggers, with the action's
    /// parameters bound to the message payload. This is the distributed-model
    /// twin of ghost_log::label_compatible: a GrantVote can only be claimed
    /// for the RequestVote that actually arrived, with exactly its fields.
    /// The guards attached at the LNextAtomic disjunct level (candidate_log_ok,
    /// vote-term equality, response-term equality)
    /// are repeated here so that RaftMessageAction implies the corresponding
    /// LNextAtomic branch. A heartbeat (entry-less, prev 0) is
    /// LFollowerHeartbeat.
    pub open spec fn RaftMessageAction(
        s: LState, s_: LState, c: LConstants,
        msg: LRaftMessage, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        match msg {
            LRaftMessage::RequestVote { term, candidate, last_log_index, last_log_term } => {
                ||| LStepDown(s, s_, c, term, sent_packets)
                ||| (LGrantVote(s, s_, c, term, last_log_term, last_log_index, candidate, sent_packets)
                     && candidate_log_ok(s, last_log_term, last_log_index))
                ||| LRejectVote(s, s_, c, term, last_log_term, last_log_index, candidate, sent_packets)
            },
            LRaftMessage::VoteResponse { term, granted, voter } => {
                ||| LStepDown(s, s_, c, term, sent_packets)
                ||| (LReceiveVoteGranted(s, s_, c, term, granted, voter, sent_packets)
                     && term == s.current_term)
            },
            LRaftMessage::AppendEntries { term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit, read_ctx } => {
                ||| LStepDown(s, s_, c, term, sent_packets)
                ||| (LFollowerHeartbeat(s, s_, c, term, leader_commit, read_ctx, sent_packets)
                     && !has_entry && prev_index == 0)
                ||| (exists |rc: int| LRejectAppendEntries(s, s_, c, term, prev_index, prev_term, has_entry, read_ctx, rc, sent_packets))
                ||| LFollowerAppendEntries(s, s_, c, term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit, sent_packets)
                ||| LFollowerStaleAppend(s, s_, c, term, prev_index, sent_packets)
            },
            LRaftMessage::AppendResponse { term, success, match_index, follower, read_ctx } => {
                ||| LStepDown(s, s_, c, term, sent_packets)
                ||| (exists |f: u64, nmi: u64|
                        LHandleAppendResponse(s, s_, c, term, success, match_index, follower, f, nmi, sent_packets)
                        && f as int == follower && nmi as int == match_index
                        && term == s.current_term)
                ||| (exists |f: u64, nni: u64|
                        LHandleAppendReject(s, s_, c, term, success, match_index, follower, f, nni, sent_packets)
                        && f as int == follower)
                // [A8] the echo of a read context the answer carries is counted by
                // the leader (raft-rs handle_heartbeat_response: recv_ack)
                ||| ((exists |lo: int| LReadRecvAck(s, s_, c, term, read_ctx, follower, lo, sent_packets)) && read_ctx != 0)
            },
            // a shared commit position: adopted when the local log agrees, or
            // (from a higher term) a step down
            LRaftMessage::CommitInfo { term, commit, commit_term } => {
                ||| LStepDown(s, s_, c, term, sent_packets)
                ||| LLearnCommit(s, s_, c, term, commit, commit_term, sent_packets)
            },
            // [A8] a read answer is a commit position of the leader's term
            // (raft-rs: maybe_commit(m.index, m.term)); [A13] or it is only
            // taken (handed to the host, the position not adopted).
            LRaftMessage::ReadIndexResp { term, ctx, index, .. } => {
                ||| LStepDown(s, s_, c, term, sent_packets)
                ||| LLearnCommit(s, s_, c, term, index, term, sent_packets)
                ||| LTakeReadAnswer(s, s_, c, sent_packets)
            },
            // [A10] a snapshot: installed, fast-forwarded, or below the commit index
            LRaftMessage::Snapshot { term, index, snap_term, prefix } => {
                ||| LStepDown(s, s_, c, term, sent_packets)
                ||| LInstallSnapshot(s, s_, c, term, index, snap_term, prefix, sent_packets)
            },
        }
    }

    /// Helper: which ATOMIC action was taken, producing the given sent_packets.
    /// `received_from` is None for spontaneous actions, Some(pkt.src) for
    /// message-triggered actions, enabling response routing constraints.
    /// `target` is the intended destination of a leader-driven send (raft-rs
    /// Message.to): a heartbeat's commit bound is only meaningful for the
    /// follower it was computed for, so the network must deliver it there.
    /// The server step is one LNextAtomic branch (the ghost-log refinement
    /// target), not a composite LNext branch.
    pub open spec fn RaftActionProducesT(
        ds: RaftDistributedState, server_id: int,
        s: LState, s_: LState, c: LConstants,
        sent_packets: Seq<LRaftMessage>,
        received_from: Option<int>,
        target: Option<int>,
    ) -> bool {
        {
            // (A) Spontaneous actions -- no message received from network
            ||| (received_from is None && target is None && (exists |new_term: int| LTimeout(s, s_, c, new_term, sent_packets)) && timeout_ok(s, c)) // [A9] guard; [S2] any higher term
            ||| (received_from is None && target is None && (exists |value: int| LClientRequest(s, s_, c, value, sent_packets)))
            ||| (received_from is None && (exists |follower: int, et: int, ev: int, ec: LConfChange, pli: int, plt: int, he: bool, lc: int, rc: int|
                    LSendAppendEntries(s, s_, c, follower, et, ev, ec, pli, plt, he, lc, rc, sent_packets)
                    && target == Some(follower)))
            ||| (received_from is None && target is None && (exists |nci: int| LAdvanceCommitIndex(s, s_, c, nci, sent_packets)))
            ||| (received_from is None && target is None && LBecomeLeader(s, s_, c, sent_packets))
            ||| (received_from is None && target is None && LStepAside(s, s_, c, sent_packets))
            ||| (received_from is None && target is None && (exists |cm: int, ct: int| LShareCommit(s, s_, c, cm, ct, sent_packets))) // broadcast
            // [A8] a read request (local or forwarded: not a modeled packet)
            ||| (received_from is None && target is None && (exists |ctx: int, rt: int, ri: int, ho: bool, o: int|
                    LReadRequest(s, s_, c, ctx, rt, ri, ho, o, sent_packets)))
            ||| (received_from is None && target is None && (exists |ctx: int| LReadAnswer(s, s_, c, ctx, sent_packets)))
            // [S8] a flush: spontaneous, no message
            ||| (received_from is None && target is None && (exists |nl: int| LFlush(s, s_, c, nl, sent_packets)))
            // [S8-2] a restart: spontaneous, no message
            ||| (received_from is None && target is None && (exists |r: bool, nc: int, na: int| LRestart(s, s_, c, r, nc, na, sent_packets)))
            // [A9] membership: load at construction, one proposed change, one applied change
            ||| (received_from is None && target is None && LLoadConfig(s, s_, c, sent_packets))
            ||| (received_from is None && target is None && (exists |ch: LConfChange| LProposeConfChange(s, s_, c, ch, sent_packets)))
            ||| (received_from is None && target is None && (exists |i: int| LApplyConfChange(s, s_, c, i, sent_packets)))
            // [A10] a snapshot send, to its follower
            ||| (received_from is None && (exists |follower: int, si: int|
                    LSendSnapshot(s, s_, c, follower, si, sent_packets) && target == Some(follower)))
            // (B) Message-triggered actions -- received packet must be in network
            ||| (target is None && exists |pkt: LRaftPacket| #![trigger ds.network.contains(pkt)] {
                    &&& received_from == Some(pkt.src)
                    &&& ds.network.contains(pkt)
                    &&& pkt.dst == server_id
                    &&& RaftMessageAction(s, s_, c, pkt.msg, sent_packets)
                })
        }
    }

    /// RaftActionProducesT with the send target abstracted away (what the
    /// election-side proofs use): the same disjunction without the target
    /// conjuncts, so no existential stands between a proof and the branches.
    pub open spec fn RaftActionProduces(
        ds: RaftDistributedState, server_id: int,
        s: LState, s_: LState, c: LConstants,
        sent_packets: Seq<LRaftMessage>,
        received_from: Option<int>,
    ) -> bool {
        {
            ||| (received_from is None && (exists |new_term: int| LTimeout(s, s_, c, new_term, sent_packets)) && timeout_ok(s, c)) // [A9]; [S2]
            ||| (received_from is None && (exists |value: int| LClientRequest(s, s_, c, value, sent_packets)))
            ||| (received_from is None && (exists |follower: int, et: int, ev: int, ec: LConfChange, pli: int, plt: int, he: bool, lc: int, rc: int|
                    LSendAppendEntries(s, s_, c, follower, et, ev, ec, pli, plt, he, lc, rc, sent_packets)))
            ||| (received_from is None && (exists |nci: int| LAdvanceCommitIndex(s, s_, c, nci, sent_packets)))
            ||| (received_from is None && LBecomeLeader(s, s_, c, sent_packets))
            ||| (received_from is None && LStepAside(s, s_, c, sent_packets))
            ||| (received_from is None && (exists |cm: int, ct: int| LShareCommit(s, s_, c, cm, ct, sent_packets)))
            ||| (received_from is None && (exists |ctx: int, rt: int, ri: int, ho: bool, o: int| LReadRequest(s, s_, c, ctx, rt, ri, ho, o, sent_packets))) // [A8]
            ||| (received_from is None && (exists |ctx: int| LReadAnswer(s, s_, c, ctx, sent_packets)))
            ||| (received_from is None && (exists |nl: int| LFlush(s, s_, c, nl, sent_packets))) // [S8]
            ||| (received_from is None && (exists |r: bool, nc: int, na: int| LRestart(s, s_, c, r, nc, na, sent_packets))) // [S8-2]
            ||| (received_from is None && LLoadConfig(s, s_, c, sent_packets)) // [A9]
            ||| (received_from is None && (exists |follower: int, si: int| LSendSnapshot(s, s_, c, follower, si, sent_packets))) // [A10]
            ||| (received_from is None && (exists |ch: LConfChange| LProposeConfChange(s, s_, c, ch, sent_packets)))
            ||| (received_from is None && (exists |i: int| LApplyConfChange(s, s_, c, i, sent_packets)))
            ||| (exists |pkt: LRaftPacket| #![trigger ds.network.contains(pkt)] {
                    &&& received_from == Some(pkt.src)
                    &&& ds.network.contains(pkt)
                    &&& pkt.dst == server_id
                    &&& RaftMessageAction(s, s_, c, pkt.msg, sent_packets)
                })
        }
    }

    /// Dropping the target weakens the action record.
    pub proof fn lemma_action_t_implies_action(
        ds: RaftDistributedState, server_id: int,
        s: LState, s_: LState, c: LConstants,
        sent_packets: Seq<LRaftMessage>, received_from: Option<int>, target: Option<int>,
    )
        requires RaftActionProducesT(ds, server_id, s, s_, c, sent_packets, received_from, target)
        ensures RaftActionProduces(ds, server_id, s, s_, c, sent_packets, received_from)
    {
    }

    /// The new packets of a step, in the target-free form (responses routed
    /// back to the sender; sends unconstrained). A named predicate so that a
    /// lemma returning the step's witnesses can state it without a quantifier
    /// over its return tuple.
    pub open spec fn new_packets_ok(
        ds: RaftDistributedState, ds_: RaftDistributedState, server_id: int,
        sent_packets: Seq<LRaftMessage>, received_from: Option<int>,
    ) -> bool {
        forall |pkt: LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
            ds_.network.contains(pkt) && !ds.network.contains(pkt) ==> {
                &&& pkt.src == server_id
                &&& 0 <= pkt.dst < ds.num_servers
                &&& (exists |i: int| 0 <= i < sent_packets.len() && pkt.msg == sent_packets[i])
                &&& (pkt.msg is ReadIndexResp || match received_from {
                    Some(src) => pkt.dst == src,
                    None => true,
                })
            }
    }

    /// Where a new packet may go: a response returns to the sender of the
    /// received packet; a leader-driven send goes to its target; a broadcast
    /// (RequestVote) anywhere.
    pub open spec fn routed(received_from: Option<int>, target: Option<int>, dst: int) -> bool {
        match received_from {
            Some(src) => dst == src,
            None => match target {
                Some(f) => dst == f,
                None => true,
            },
        }
    }

    /// [A8] `routed`, except that a read answer (ReadIndexResp) goes to the
    /// follower that forwarded the read, wherever that is: the leader answers
    /// reads while counting an echo from someone else. No invariant reads a
    /// ReadIndexResp's destination.
    pub open spec fn routed_msg(received_from: Option<int>, target: Option<int>, pkt: LRaftPacket) -> bool {
        pkt.msg is ReadIndexResp || routed(received_from, target, pkt.dst)
    }

    // -------------------------------------------------------------------------
    // Ghost history update (deterministic in the step)
    // -------------------------------------------------------------------------

    /// The term of the granted VoteResponse this step sent, if any. Every
    /// atomic action sends at most one message.
    pub open spec fn granted_vote_term(sent_packets: Seq<LRaftMessage>) -> Option<int> {
        if sent_packets.len() == 1 && sent_packets[0] is VoteResponse
            && sent_packets[0]->VoteResponse_granted
        {
            Option::Some(sent_packets[0]->VoteResponse_term)
        } else {
            Option::<int>::None
        }
    }

    /// The step is an election: a non-leader became Leader.
    pub open spec fn became_leader(s: LState, s_: LState) -> bool {
        !(s.role is Leader) && s_.role is Leader
    }

    /// The step is a leader advancing its commit index (LAdvanceCommitIndex).
    pub open spec fn leader_committed(s: LState, s_: LState) -> bool {
        &&& s.role is Leader && s_.role is Leader && s_.commit_index > s.commit_index
        // [S10] by its own quorum count: the entry at the new commit index is of its term (a learned commit
        // position is an earlier term's, and leaves the history records alone)
        &&& s_.log[s_.commit_index - 1].term == s.current_term
    }

    /// The servers the leader counts as having replicated up to `idx`: itself
    /// and every follower whose match_index reaches `idx`. This is exactly the
    /// set `replicator_count` measures.
    pub open spec fn replicators(s: LState, c: LConstants, idx: int) -> Set<int> {
        voters_of(s).filter(|v: int|
            (v == c.my_id && idx <= s.durable_len)   // [S8] the leader counts itself only up to its durable prefix
            || (s.match_index.contains_key(v as u64)
                && s.match_index[v as u64] as int >= idx))
    }

    /// How the history variables advance across one step of `server_id`
    /// from `s` to `s_` sending `sent_packets`.
    ///
    /// - term_log/term_leader: while `s_` leads term T they mirror its log.
    /// - term_voters / term_commit / term_commit_quorum: set on election
    ///   (votes, 0, all servers); commit and quorum refreshed on every
    ///   AdvanceCommitIndex with the replicator set that justified it.
    /// - commit_log: extended to the leader's new commit index when that
    ///   exceeds the current length.
    /// - vote_log / pre_election_votes: a granted VoteResponse records the
    ///   voter's log at its FIRST grant for the term, and marks the vote as
    ///   pre-election when the term has no leader yet; an election records
    ///   the new leader's own log the same way.
    pub open spec fn ghost_step(
        ds: RaftDistributedState, ds_: RaftDistributedState, server_id: int,
        s: LState, s_: LState, c: LConstants, sent_packets: Seq<LRaftMessage>,
    ) -> bool {
        let t = s_.current_term;
        // [S8, RaftOR] the term's leader log records the PUBLISHED prefix of the
        // leader's log (published_len): what has left the leader or been committed
        &&& ds_.term_log == (if s_.role is Leader {
                ds.term_log.insert(t, s_.log.take(published_len(ds, s_, sent_packets)))
            } else if s.role is Leader {
                // the leader leaves its term (a step-down, or a restart as a follower):
                // the rest of its log is published, so that the log it keeps as a
                // follower is a leader's log
                ds.term_log.insert(s.current_term, s.log)
            } else {
                ds.term_log
            })
        &&& ds_.term_leader == (if s_.role is Leader { ds.term_leader.insert(t, server_id) } else { ds.term_leader })
        &&& ds_.term_voters == (if became_leader(s, s_) { ds.term_voters.insert(t, s_.votes_granted) } else { ds.term_voters })
        &&& ds_.term_commit == (if became_leader(s, s_) {
                ds.term_commit.insert(t, 0int)
            } else if leader_committed(s, s_) {
                ds.term_commit.insert(t, s_.commit_index)
            } else {
                ds.term_commit
            })
        &&& ds_.term_commit_quorum == (if became_leader(s, s_) {
                ds.term_commit_quorum.insert(t, voters_of(s_))
            } else if leader_committed(s, s_) {
                ds.term_commit_quorum.insert(t, replicators(s, c, s_.commit_index))
            } else {
                ds.term_commit_quorum
            })
        // [S8] the leader vouches for its own log up to a commit it counted itself in
        &&& ds_.term_vouched == (if became_leader(s, s_) {
                ds.term_vouched.insert(t, 0int)
            } else if leader_committed(s, s_) && replicators(s, c, s_.commit_index).contains(c.my_id) {
                ds.term_vouched.insert(t, s_.commit_index)
            } else {
                ds.term_vouched
            })
        // [A9] the configurations behind the election and the commit records
        &&& ds_.term_config == (if became_leader(s, s_) { ds.term_config.insert(t, s_.config) } else { ds.term_config })
        &&& ds_.term_conf_index == (if became_leader(s, s_) { ds.term_conf_index.insert(t, s_.conf_index) } else { ds.term_conf_index })
        &&& ds_.term_commit_config == (if became_leader(s, s_) || leader_committed(s, s_) {
                ds.term_commit_config.insert(t, s.config)
            } else {
                ds.term_commit_config
            })
        &&& ds_.term_outgoing == (if became_leader(s, s_) { ds.term_outgoing.insert(t, s_.outgoing) } else { ds.term_outgoing })
        &&& ds_.term_commit_outgoing == (if became_leader(s, s_) || leader_committed(s, s_) {
                ds.term_commit_outgoing.insert(t, s.outgoing)
            } else {
                ds.term_commit_outgoing
            })
        &&& ds_.term_commit_conf_index == (if became_leader(s, s_) || leader_committed(s, s_) {
                ds.term_commit_conf_index.insert(t, s.conf_index)
            } else {
                ds.term_commit_conf_index
            })
        &&& ds_.conf_certs == (if leader_committed(s, s_) && s_.commit_index > ds.commit_log.len() {
                add_conf_certs(ds.conf_certs, s_.log, ds.commit_log.len() as int, s_.commit_index,
                    LConfCert { term: t, config: s.config, outgoing: s.outgoing, conf_index: s.conf_index, quorum: replicators(s, c, s_.commit_index), commit: s_.commit_index })
            } else {
                ds.conf_certs
            })
        &&& ds_.term_conf_certs == (if leader_committed(s, s_) {
                add_term_conf_certs(ds.term_conf_certs, s_.log, s.commit_index, s_.commit_index,
                    LConfCert { term: t, config: s.config, outgoing: s.outgoing, conf_index: s.conf_index, quorum: replicators(s, c, s_.commit_index), commit: s_.commit_index })
            } else {
                ds.term_conf_certs
            })
        // [S9] the log behind the commit record, and the term's barrier
        &&& ds_.term_commit_log == (if became_leader(s, s_) || leader_committed(s, s_) {
                ds.term_commit_log.insert(t, s.log)
            } else {
                ds.term_commit_log
            })
        &&& ds_.term_barrier == (if leader_committed(s, s_) && !ds.term_barrier.dom().contains(t) {
                ds.term_barrier.insert(t, LConfCert { term: t, config: s.config, outgoing: s.outgoing, conf_index: s.conf_index,
                    quorum: replicators(s, c, s_.commit_index), commit: s_.commit_index })
            } else {
                ds.term_barrier
            })
        &&& ds_.term_barrier_log == (if leader_committed(s, s_) && !ds.term_barrier.dom().contains(t) {
                ds.term_barrier_log.insert(t, s.log)
            } else {
                ds.term_barrier_log
            })
        &&& ds_.commit_log == (if leader_committed(s, s_) && s_.commit_index > ds.commit_log.len() {
                s_.log.take(s_.commit_index)
            } else {
                ds.commit_log
            })
        &&& ds_.vote_log == (match granted_vote_term(sent_packets) {
                Option::Some(vt) => if ds.vote_log.dom().contains((server_id, vt)) {
                    ds.vote_log
                } else {
                    ds.vote_log.insert((server_id, vt), s.log)
                },
                Option::None => if became_leader(s, s_) && !ds.vote_log.dom().contains((server_id, t)) {
                    ds.vote_log.insert((server_id, t), s.log)
                } else {
                    ds.vote_log
                },
            })
        &&& ds_.pre_election_votes == (match granted_vote_term(sent_packets) {
                Option::Some(vt) => if ds.term_log.dom().contains(vt) {
                    ds.pre_election_votes
                } else {
                    ds.pre_election_votes.insert((server_id, vt))
                },
                Option::None => if became_leader(s, s_) {
                    ds.pre_election_votes.insert((server_id, t))
                } else {
                    ds.pre_election_votes
                },
            })
        // [A8] a read queued: its snapshot and blocker recorded; reads answered:
        // recorded with their snapshot.
        &&& ds_.read_snaps == (match queued_read(s, s_) {
                Option::Some(ctx) => ds.read_snaps.insert((server_id, ctx), ds.commit_log.len() as int),
                Option::None => ds.read_snaps,
            })
        &&& ds_.read_blocker == (match queued_read(s, s_) {
                Option::Some(ctx) => ds.read_blocker.insert((server_id, ctx), blocker_of(ds, s)),
                Option::None => ds.read_blocker,
            })
        &&& ds_.ready_reads == ds.ready_reads.union(ready_of(ds, server_id, s, s_))
    }

    /// [S8, RaftOR] The end of the payload a step sent: an append's last entry,
    /// a snapshot's position; 0 for anything else.
    pub open spec fn sent_end(sent: Seq<LRaftMessage>) -> int {
        if sent.len() == 0 {
            0int
        } else {
            match sent[0] {
                LRaftMessage::AppendEntries { prev_index, has_entry, .. } => prev_index + ae_entry_count(has_entry),
                LRaftMessage::Snapshot { index, .. } => index,
                _ => 0int,
            }
        }
    }

    /// [S8, RaftOR] The published prefix of a leader's log after its step: the
    /// longest of the prefix recorded so far (the whole log at election), the
    /// commit index, and the end of the payload the step sent -- what has left
    /// the leader in a message or been committed. The entries beyond it have
    /// left the leader in no way, so a crash may lose them (LRestart) without
    /// anyone noticing; the term's leader log is therefore this prefix, never
    /// the leader's whole log, and it only grows.
    pub open spec fn published_len(ds: RaftDistributedState, s_: LState, sent: Seq<LRaftMessage>) -> int {
        let t = s_.current_term;
        let old = if ds.term_log.dom().contains(t) { ds.term_log[t].len() as int } else { s_.log.len() as int };
        let m1 = if s_.commit_index > old { s_.commit_index } else { old };
        let e = sent_end(sent);
        let m2 = if e > m1 { e } else { m1 };
        if m2 > s_.log.len() { s_.log.len() as int } else { m2 }
    }

    /// [A8] The context of the read this step queued (LReadRequest on a
    /// cluster of more than one server): the queue grew by one.
    pub open spec fn queued_read(s: LState, s_: LState) -> Option<int> {
        if s_.pending_reads.len() > s.pending_reads.len() {
            Option::Some(s_.pending_reads.last().ctx)
        } else {
            Option::<int>::None
        }
    }

    /// [A8] The blocker of a read queued now at leader `s`: when commit_log is
    /// longer than the read index (s.commit_index), the term whose commit
    /// record reached that length (CommitLogOk: one exists); -1 otherwise.
    pub open spec fn blocker_of(ds: RaftDistributedState, s: LState) -> int {
        if ds.commit_log.len() > s.commit_index {
            choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                ds.term_log.dom().contains(t2) && ds.term_commit[t2] == ds.commit_log.len()
        } else {
            -1
        }
    }

    /// [A8] The reads server `i` answered in this step: the contexts that
    /// moved into served_ctxs. One that was pending carries its queued read
    /// index and snapshot; one answered as it was requested (a single-server
    /// cluster) carries the current commit index and commit_log length.
    pub open spec fn ready_of(ds: RaftDistributedState, i: int, s: LState, s_: LState) -> Set<LReadyRead> {
        s_.served_ctxs.filter(|ctx: int| !s.served_ctxs.contains(ctx)).map(|ctx: int| ready_read_of(ds, i, s, ctx))
    }

    /// [A8] The record of the read with context `ctx` that leader `i` (state
    /// `s` before the step) answers.
    pub open spec fn ready_read_of(ds: RaftDistributedState, i: int, s: LState, ctx: int) -> LReadyRead {
        if read_ctxs(s.pending_reads).contains(ctx) {
            let j = read_pos(s.pending_reads, ctx);
            LReadyRead {
                leader: i, term: s.current_term, ctx: ctx, tag: s.pending_reads[j].tag,
                index: s.pending_reads[j].read_index, snap: ds.read_snaps[(i, ctx)],
                forwarded: s.pending_reads[j].has_origin,
            }
        } else {
            LReadyRead {
                leader: i, term: s.current_term, ctx: ctx, tag: 0,
                index: s.commit_index, snap: ds.commit_log.len() as int,
                forwarded: false,
            }
        }
    }

    /// Server step with full network semantics: the stepping server produces
    /// sent_packets via an action, and new packets in the network correspond
    /// to those sent_packets wrapped with src == server_id.
    /// For message-handling actions, response packets are routed back to the
    /// sender of the received packet (received_from). The ghost history
    /// advances per `ghost_step`.
    pub open spec fn RaftServerStepWithNetwork(
        ds: RaftDistributedState, ds_: RaftDistributedState, server_id: int,
    ) -> bool {
        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];
        exists |sent_packets: Seq<LRaftMessage>, received_from: Option<int>, target: Option<int>|
            #![trigger RaftActionProducesT(ds, server_id, s, s_, c, sent_packets, received_from, target)]
        {
            // Action: which branch was taken
            &&& RaftActionProducesT(ds, server_id, s, s_, c, sent_packets, received_from, target)
            // Network monotonicity: old packets preserved
            &&& (forall |pkt: LRaftPacket| ds.network.contains(pkt) ==> ds_.network.contains(pkt))
            // New packets come from sent_packets with routing constraints
            &&& (forall |pkt: LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
                ds_.network.contains(pkt) && !ds.network.contains(pkt) ==> {
                    &&& pkt.src == server_id
                    &&& 0 <= pkt.dst < ds.num_servers
                    &&& (exists |i: int| 0 <= i < sent_packets.len() && pkt.msg == sent_packets[i])
                    // Routing: responses go back to the sender, sends to their target
                    &&& routed_msg(received_from, target, pkt)
                })
            // Ghost history
            &&& ghost_step(ds, ds_, server_id, s, s_, c, sent_packets)
        }
    }

    /// Distributed system step: one server takes a step, with network routing.
    ///
    /// The server takes ONE atomic action (an LNextAtomic branch), either:
    /// (A) spontaneous (LTimeout, LClientRequest, LSendAppendEntries,
    ///     LAdvanceCommitIndex, LBecomeLeader, LStepAside), or
    /// (B) triggered by a message received from the network (RaftMessageAction),
    ///     where the received packet must exist in ds.network with dst == server_id.
    ///
    /// In both cases, the network is monotonic (messages are never removed),
    /// new messages are tagged with src == server_id, and new message payloads
    /// correspond to what the action produced.
    pub open spec fn RaftDistributedNext(ds: RaftDistributedState, ds_: RaftDistributedState) -> bool {
        &&& WellFormedRaftDistributed(ds)
        &&& WellFormedRaftDistributed(ds_)
        &&& ds_.num_servers == ds.num_servers
        &&& ds_.server_constants == ds.server_constants
        &&& exists |server_id: int| #![trigger ds.server_states[server_id]] {
            &&& 0 <= server_id < ds.num_servers
            // All other servers remain unchanged
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != server_id ==>
                ds_.server_states[j] == ds.server_states[j])
            // Server action + network update with message correspondence
            &&& RaftServerStepWithNetwork(ds, ds_, server_id)
        }
    }

    /// RaftDistributedNext without network routing.
    /// Omits sent_packets and recv_from, keeping only the server step
    /// (LNextAtomic) and frame.
    /// Every step of RaftDistributedNext implies a step of RaftDistributedNextLegacy.
    pub open spec fn RaftDistributedNextLegacy(ds: RaftDistributedState, ds_: RaftDistributedState) -> bool {
        &&& WellFormedRaftDistributed(ds)
        &&& WellFormedRaftDistributed(ds_)
        &&& ds_.num_servers == ds.num_servers
        &&& ds_.server_constants == ds.server_constants
        &&& exists |server_id: int| #![trigger ds.server_states[server_id]] #![trigger ds_.server_states[server_id]] #![trigger ds.server_constants[server_id]] {
            &&& 0 <= server_id < ds.num_servers
            // The chosen server transitions (one atomic action)
            &&& LNextAtomic(ds.server_states[server_id], ds_.server_states[server_id], ds.server_constants[server_id])
            // All other servers remain unchanged
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != server_id ==>
                ds_.server_states[j] == ds.server_states[j])
        }
    }

    /// [A8] The step behind a new packet: the stepping server (its sender),
    /// with the action witnesses in the target-free form.
    pub proof fn lemma_new_packet_witness(ds: RaftDistributedState, ds_: RaftDistributedState, p: LRaftPacket)
        -> (w: (int, Seq<LRaftMessage>, Option<int>))
        requires RaftDistributedNext(ds, ds_), ds_.network.contains(p), !ds.network.contains(p),
        ensures ({
            let sid = w.0;
            let s = ds.server_states[sid];
            let s_ = ds_.server_states[sid];
            let c = ds.server_constants[sid];
            &&& 0 <= sid < ds.num_servers
            &&& p.src == sid
            &&& 0 <= p.dst < ds.num_servers
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                    0 <= j < ds.num_servers && j != sid ==> ds_.server_states[j] == ds.server_states[j])
            &&& RaftActionProduces(ds, sid, s, s_, c, w.1, w.2)
            &&& LNextAtomic(s, s_, c)
            &&& (exists |i: int| 0 <= i < w.1.len() && p.msg == #[trigger] w.1[i])
        }),
    {
        let sid = choose |sid: int| #![trigger ds.server_states[sid]] {
            &&& 0 <= sid < ds.num_servers
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != sid ==> ds_.server_states[j] == ds.server_states[j])
            &&& RaftServerStepWithNetwork(ds, ds_, sid)
        };
        let s = ds.server_states[sid];
        let s_ = ds_.server_states[sid];
        let c = ds.server_constants[sid];
        lemma_step_witness_legacy(ds, ds_, sid);
        let (sp, rf) = choose |sp: Seq<LRaftMessage>, rf: Option<int>|
            #![trigger RaftActionProduces(ds, sid, s, s_, c, sp, rf)]
            {
                &&& RaftActionProduces(ds, sid, s, s_, c, sp, rf)
                &&& (forall |pkt: LRaftPacket| ds.network.contains(pkt) ==> ds_.network.contains(pkt))
                &&& (forall |pkt: LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
                    ds_.network.contains(pkt) && !ds.network.contains(pkt) ==> {
                        &&& pkt.src == sid
                        &&& 0 <= pkt.dst < ds.num_servers
                        &&& (exists |i: int| 0 <= i < sp.len() && pkt.msg == sp[i])
                        &&& (pkt.msg is ReadIndexResp || match rf {
                            Some(src) => pkt.dst == src,
                            None => true,
                        })
                    })
            };
        lemma_action_produces_implies_atomic(ds, sid, s, s_, c, sp, rf);
        let i = choose |i: int| 0 <= i < sp.len() && p.msg == sp[i];
        assert(0 <= i < sp.len() && p.msg == sp[i]);
        (sid, sp, rf)
    }

    /// [A8] The read actions leave the election state alone.
    pub proof fn lemma_read_actions_frame(s: LState, s_: LState, c: LConstants)
        ensures
            ((exists |ctx: int, rt: int, ri: int, ho: bool, o: int, sent: Seq<LRaftMessage>| LReadRequest(s, s_, c, ctx, rt, ri, ho, o, sent))
             || (exists |t: int, ctx: int, v: int, lo: int, sent: Seq<LRaftMessage>| LReadRecvAck(s, s_, c, t, ctx, v, lo, sent)))
            ==> (s_.role == s.role && s_.current_term == s.current_term && s_.votes_granted == s.votes_granted
                 && s_.has_voted == s.has_voted && s_.voted_for == s.voted_for && s_.log == s.log
                 && s_.commit_index == s.commit_index && s_.match_index == s.match_index && s_.next_index == s.next_index),
    {
    }

    /// [A8] A read answer triggers no send (a step down or a learned commit).
    pub proof fn lemma_message_action_read_msg(
        s: LState, s_: LState, c: LConstants, msg: LRaftMessage, sent_packets: Seq<LRaftMessage>, i: int,
    )
        requires
            RaftMessageAction(s, s_, c, msg, sent_packets),
            0 <= i < sent_packets.len(),
            msg is ReadIndexResp,
        ensures false,
    {
    }

    /// [A8] The spontaneous read actions send read answers only.
    pub proof fn lemma_read_actions_send_reads(s: LState, s_: LState, c: LConstants, sent: Seq<LRaftMessage>, i: int)
        requires
            0 <= i < sent.len(),
            (exists |ctx: int, rt: int, ri: int, ho: bool, o: int| LReadRequest(s, s_, c, ctx, rt, ri, ho, o, sent))
            || (exists |ctx: int| LReadAnswer(s, s_, c, ctx, sent)),
        ensures sent[i] is ReadIndexResp,
    {
        if exists |ctx: int, rt: int, ri: int, ho: bool, o: int| LReadRequest(s, s_, c, ctx, rt, ri, ho, o, sent) {
            let (ctx, rt, ri, ho, o) = choose |ctx: int, rt: int, ri: int, ho: bool, o: int| LReadRequest(s, s_, c, ctx, rt, ri, ho, o, sent);
            lemma_read_request_sends(s, s_, c, ctx, rt, ri, ho, o, sent, i);
        } else if exists |ctx: int| LReadAnswer(s, s_, c, ctx, sent) {
            let ctx = choose |ctx: int| LReadAnswer(s, s_, c, ctx, sent);
            lemma_read_answer_sends(s, s_, c, ctx, sent, i);
        }
    }

    /// [A8] A step whose sends include a vote or append packet took none of
    /// the read actions, and was not triggered by a read answer: what the
    /// election-side proofs need to keep their case analyses over
    /// RaftActionProduces.
    pub proof fn lemma_produces_not_read(
        ds: RaftDistributedState, server_id: int,
        s: LState, s_: LState, c: LConstants,
        sent: Seq<LRaftMessage>, received_from: Option<int>, i: int,
    )
        requires
            RaftActionProduces(ds, server_id, s, s_, c, sent, received_from),
            0 <= i < sent.len(),
            !(sent[i] is ReadIndexResp),
        ensures
            !(exists |ctx: int, rt: int, ri: int, ho: bool, o: int| LReadRequest(s, s_, c, ctx, rt, ri, ho, o, sent)),
            !(exists |ctx: int| LReadAnswer(s, s_, c, ctx, sent)),
            forall |pkt: LRaftPacket| #![trigger ds.network.contains(pkt)]
                ds.network.contains(pkt) && RaftMessageAction(s, s_, c, pkt.msg, sent)
                ==> !(pkt.msg is ReadIndexResp),
    {
        if (exists |ctx: int, rt: int, ri: int, ho: bool, o: int| LReadRequest(s, s_, c, ctx, rt, ri, ho, o, sent))
            || (exists |ctx: int| LReadAnswer(s, s_, c, ctx, sent)) {
            lemma_read_actions_send_reads(s, s_, c, sent, i);
        }
        assert forall |pkt: LRaftPacket| #![trigger ds.network.contains(pkt)]
            ds.network.contains(pkt) && RaftMessageAction(s, s_, c, pkt.msg, sent)
            implies !(pkt.msg is ReadIndexResp) by {
            if pkt.msg is ReadIndexResp {
                lemma_message_action_read_msg(s, s_, c, pkt.msg, sent, i);
            }
        }
    }

    /// Each RaftMessageAction arm (whose guards repeat the LNextAtomic
    /// disjunct-level guards) is a branch of LNextAtomic.
    pub proof fn lemma_message_action_implies_atomic(
        s: LState, s_: LState, c: LConstants,
        msg: LRaftMessage, sent_packets: Seq<LRaftMessage>,
    )
        requires RaftMessageAction(s, s_, c, msg, sent_packets)
        ensures LNextAtomic(s, s_, c)
    {
        match msg {
            LRaftMessage::RequestVote { .. } => {},
            LRaftMessage::VoteResponse { .. } => {},
            LRaftMessage::AppendEntries { .. } => {},
            LRaftMessage::AppendResponse { .. } => {},
            LRaftMessage::CommitInfo { .. } => {},
            LRaftMessage::ReadIndexResp { .. } => {},
            LRaftMessage::Snapshot { .. } => {},
        }
    }

    /// Each RaftActionProducesT branch is a branch of LNextAtomic.
    pub proof fn lemma_action_produces_t_implies_atomic(
        ds: RaftDistributedState, server_id: int,
        s: LState, s_: LState, c: LConstants,
        sent_packets: Seq<LRaftMessage>, received_from: Option<int>, target: Option<int>,
    )
        requires RaftActionProducesT(ds, server_id, s, s_, c, sent_packets, received_from, target)
        ensures LNextAtomic(s, s_, c)
    {
        if received_from is None {
        } else {
            let pkt = choose |pkt: LRaftPacket| #![trigger ds.network.contains(pkt)] {
                &&& received_from == Some(pkt.src)
                &&& ds.network.contains(pkt)
                &&& pkt.dst == server_id
                &&& RaftMessageAction(s, s_, c, pkt.msg, sent_packets)
            };
            lemma_message_action_implies_atomic(s, s_, c, pkt.msg, sent_packets);
        }
    }

    /// Each RaftActionProduces branch is a branch of LNextAtomic.
    pub proof fn lemma_action_produces_implies_atomic(
        ds: RaftDistributedState, server_id: int,
        s: LState, s_: LState, c: LConstants,
        sent_packets: Seq<LRaftMessage>, received_from: Option<int>,
    )
        requires RaftActionProduces(ds, server_id, s, s_, c, sent_packets, received_from)
        ensures LNextAtomic(s, s_, c)
    {
        if received_from is None {
        } else {
            let pkt = choose |pkt: LRaftPacket| #![trigger ds.network.contains(pkt)] {
                &&& received_from == Some(pkt.src)
                &&& ds.network.contains(pkt)
                &&& pkt.dst == server_id
                &&& RaftMessageAction(s, s_, c, pkt.msg, sent_packets)
            };
            lemma_message_action_implies_atomic(s, s_, c, pkt.msg, sent_packets);
        }
    }

    /// The step witnesses in the form the election-side proofs consume: the
    /// action with the send target abstracted, and the response routing only.
    pub proof fn lemma_step_witness_legacy(ds: RaftDistributedState, ds_: RaftDistributedState, server_id: int)
        requires RaftServerStepWithNetwork(ds, ds_, server_id)
        ensures ({
            let s = ds.server_states[server_id];
            let s_ = ds_.server_states[server_id];
            let c = ds.server_constants[server_id];
            exists |sp: Seq<LRaftMessage>, rf: Option<int>|
                #![trigger RaftActionProduces(ds, server_id, s, s_, c, sp, rf)]
            {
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
            }
        })
    {
        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];
        let (sp, rf, tg) = choose |sp: Seq<LRaftMessage>, rf: Option<int>, tg: Option<int>|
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
        lemma_action_t_implies_action(ds, server_id, s, s_, c, sp, rf, tg);
        assert(RaftActionProduces(ds, server_id, s, s_, c, sp, rf));
        assert forall |pkt: LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
            ds_.network.contains(pkt) && !ds.network.contains(pkt) implies {
                &&& pkt.src == server_id
                &&& 0 <= pkt.dst < ds.num_servers
                &&& (exists |i: int| 0 <= i < sp.len() && pkt.msg == sp[i])
                &&& (pkt.msg is ReadIndexResp || match rf {
                    Some(src) => pkt.dst == src,
                    None => true,
                })
            } by {
            assert(routed_msg(rf, tg, pkt));
        }
    }

    /// RaftDistributedNext implies the legacy version (without network routing).
    /// The same server_id witness works for both. Network update constraints,
    /// ghost history and sent_packets are dropped.
    pub proof fn lemma_distributed_next_implies_legacy(
        ds: RaftDistributedState, ds_: RaftDistributedState,
    )
        requires RaftDistributedNext(ds, ds_)
        ensures RaftDistributedNextLegacy(ds, ds_)
    {
        let server_id = choose |server_id: int| #![trigger ds.server_states[server_id]] {
            &&& 0 <= server_id < ds.num_servers
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != server_id ==>
                ds_.server_states[j] == ds.server_states[j])
            &&& RaftServerStepWithNetwork(ds, ds_, server_id)
        };
        let s = ds.server_states[server_id];
        let s_ = ds_.server_states[server_id];
        let c = ds.server_constants[server_id];
        let (sent_packets, received_from, target) = choose |sp: Seq<LRaftMessage>, rf: Option<int>, tg: Option<int>|
            #![trigger RaftActionProducesT(ds, server_id, s, s_, c, sp, rf, tg)]
            RaftActionProducesT(ds, server_id, s, s_, c, sp, rf, tg);
        lemma_action_produces_t_implies_atomic(ds, server_id, s, s_, c, sent_packets, received_from, target);
        assert(LNextAtomic(ds.server_states[server_id], ds_.server_states[server_id], ds.server_constants[server_id]));
    }

    /// The distributed state with its last server removed (keeps everything
    /// else). Used by the recursive MaxCommitIndex.
    pub open spec fn drop_last_server(ds: RaftDistributedState) -> RaftDistributedState {
        RaftDistributedState {
            server_states: ds.server_states.subrange(0, ds.num_servers - 1),
            server_constants: ds.server_constants.subrange(0, ds.num_servers - 1),
            num_servers: ds.num_servers - 1,
            ..ds
        }
    }

    // =========================================================================
    // Behavior (sequence of distributed states)
    // =========================================================================

    pub type RaftBehavior = Seq<RaftDistributedState>;

    /// A valid Raft behavior: initial state followed by valid transitions
    pub open spec fn IsValidRaftBehavior(b: RaftBehavior) -> bool {
        &&& b.len() > 0
        &&& RaftDistributedInit(b[0])
        &&& (forall |i: int| #![trigger b[i]] 0 <= i < b.len() - 1 ==> RaftDistributedNext(b[i], b[i + 1]))
    }

    // =========================================================================
    // Abstract Sequential State Machine
    // =========================================================================

    /// The abstract state: a simple sequential log of committed values.
    /// This is what the Raft protocol "refines" — a single ordered log
    /// that all correct servers eventually agree on.
    pub struct RaftSystemState {
        pub committed_log: Seq<int>,        // Committed values in order
        pub server_ids: Set<int>,           // The set of server IDs (constant)
    }

    /// Abstract initial state: empty committed log
    pub open spec fn RaftSystemInit(rs: RaftSystemState, server_ids: Set<int>) -> bool {
        &&& rs.committed_log == Seq::<int>::empty()
        &&& rs.server_ids == server_ids
    }

    /// Abstract next step: extend the committed log by one or more entries.
    /// The existing prefix is preserved and at least one new entry is added.
    /// This allows a single distributed step to commit multiple log entries
    /// (e.g., when LAdvanceCommitIndex jumps commit_index by several entries).
    pub open spec fn RaftSystemNextAppendCommitted(
        rs: RaftSystemState,
        rs_: RaftSystemState,
    ) -> bool {
        &&& rs_.committed_log.len() > rs.committed_log.len()
        &&& (forall |k: int| #![trigger rs_.committed_log[k]]
             0 <= k < rs.committed_log.len() ==>
             rs_.committed_log[k] == rs.committed_log[k])
        &&& rs_.server_ids == rs.server_ids
    }

    /// Abstract next-state relation: either stutter or extend committed log
    pub open spec fn RaftSystemNext(rs: RaftSystemState, rs_: RaftSystemState) -> bool {
        ||| rs_ == rs   // stutter
        ||| RaftSystemNextAppendCommitted(rs, rs_)
    }

    // =========================================================================
    // Committed Log Extraction
    // =========================================================================

    /// Extract the committed log prefix from the distributed state.
    /// The committed log at step i is the longest prefix of any server's log
    /// such that every entry up to that point is backed by a majority of servers
    /// having that entry in their logs.
    ///
    /// Formally: entry at index k is committed if there exists a majority quorum Q
    /// such that for every server j in Q, j's log has length > k and j's log[k]
    /// matches the entry. The committed log is the longest prefix of such entries.
    ///
    /// For safety, we use the strongest definition: the committed log is the
    /// prefix up to the minimum commit_index among all servers that are leaders
    /// in the current term, or we look at majority agreement on log entries.
    ///
    /// Simplified definition: extract from the leader's commit_index.
    pub open spec fn GetCommittedLog(ds: RaftDistributedState) -> Seq<int> {
        // [S8-2, RaftOR] the ghost committed log: what the cluster has committed. A
        // server's own commit index is volatile (a lossy restart may lower it); the
        // record only grows (commit_log_ext), and every server's committed prefix
        // agrees with it (ServerCommitPrefix).
        ExtractLogValues(ds.commit_log, ds.commit_log.len() as int)
    }

    /// Maximum commit_index across all servers
    pub open spec fn MaxCommitIndex(ds: RaftDistributedState) -> int
        decreases ds.num_servers
    {
        if ds.num_servers <= 0 {
            0
        } else {
            let last_commit = ds.server_states[ds.num_servers - 1].commit_index;
            let rest_max = MaxCommitIndex(drop_last_server(ds));
            if last_commit > rest_max { last_commit } else { rest_max }
        }
    }

    /// Extract values from log entries up to a given length
    pub open spec fn ExtractLogValues(log: Seq<LLogEntry>, len: int) -> Seq<int>
        decreases len
    {
        if len <= 0 || len > log.len() {
            Seq::<int>::empty()
        } else if len == 1 {
            seq![log[0].value]
        } else {
            ExtractLogValues(log, len - 1).push(log[len - 1].value)
        }
    }

    // =========================================================================
    // Refinement Relation
    // =========================================================================

    /// The refinement relation: a distributed Raft state maps to an abstract state
    /// if the abstract committed log matches the committed log extracted from
    /// the distributed state.
    pub open spec fn RaftSystemRefinement(
        ds: RaftDistributedState,
        rs: RaftSystemState
    ) -> bool {
        &&& rs.server_ids =~= Set::<int>::range(0, ds.num_servers)
        &&& rs.committed_log == GetCommittedLog(ds)
    }

    /// Top-level correctness: the abstract behavior refines the distributed behavior
    pub open spec fn RaftSystemBehaviorRefinementCorrect(
        low_level_behavior: RaftBehavior,
        high_level_behavior: Seq<RaftSystemState>
    ) -> bool {
        &&& high_level_behavior.len() == low_level_behavior.len()
        &&& high_level_behavior.len() > 0
        &&& RaftSystemInit(
            high_level_behavior[0],
            Set::<int>::range(0, low_level_behavior[0].num_servers)
        )
        &&& (forall |i: int| #![trigger low_level_behavior[i]] 0 <= i < low_level_behavior.len() ==>
            RaftSystemRefinement(low_level_behavior[i], high_level_behavior[i]))
        &&& (forall |i: int| #![trigger high_level_behavior[i]] 0 <= i < high_level_behavior.len() - 1 ==>
            RaftSystemNext(high_level_behavior[i], high_level_behavior[i + 1]))
    }

    // =========================================================================
    // Helper: Seq-based max commit index (avoids WellFormedness constraints)
    // =========================================================================

    /// Maximum commit_index across a sequence of server states.
    /// This is equivalent to MaxCommitIndex but takes only the server_states
    /// sequence, avoiding the need for WellFormedRaftDistributed in proofs.
    pub open spec fn max_commit_index_seq(states: Seq<LState>) -> int
        decreases states.len()
    {
        if states.len() <= 0 {
            0
        } else {
            let last_commit = states[states.len() - 1].commit_index;
            let rest_max = max_commit_index_seq(states.subrange(0, states.len() - 1));
            if last_commit > rest_max { last_commit } else { rest_max }
        }
    }

    /// Equivalence: MaxCommitIndex(ds) == max_commit_index_seq(ds.server_states)
    /// when ds.server_states.len() == ds.num_servers
    pub proof fn lemma_max_commit_index_eq_seq(ds: RaftDistributedState)
        requires ds.server_states.len() == ds.num_servers
        ensures MaxCommitIndex(ds) == max_commit_index_seq(ds.server_states)
        decreases ds.num_servers
    {
        if ds.num_servers > 0 {
            let sub_ds = drop_last_server(ds);
            assert(sub_ds.server_states.len() == ds.num_servers - 1);
            lemma_max_commit_index_eq_seq(sub_ds);
        }
    }

    /// max_commit_index_seq is at least each server's commit_index
    pub proof fn lemma_max_commit_seq_ge_server(states: Seq<LState>, j: int)
        requires 0 <= j < states.len()
        ensures max_commit_index_seq(states) >= states[j].commit_index
        decreases states.len()
    {
        if states.len() > 0 {
            if j == states.len() - 1 {
                // j is the last element; directly compared in the definition
            } else {
                // j < states.len() - 1; recurse on subrange
                let sub = states.subrange(0, states.len() - 1);
                assert(sub[j] == states[j]);
                lemma_max_commit_seq_ge_server(sub, j);
                // max_commit_index_seq(sub) >= sub[j].commit_index == states[j].commit_index
                // max_commit_index_seq(states) >= max_commit_index_seq(sub)
            }
        }
    }

    /// max_commit_index_seq is achieved by some server (when commit_indices are non-negative)
    pub proof fn lemma_max_commit_seq_achieved(states: Seq<LState>)
        requires
            states.len() > 0,
            forall |j: int| #![trigger states[j]] 0 <= j < states.len() ==> states[j].commit_index >= 0,
        ensures exists |j: int| #![trigger states[j]] 0 <= j < states.len()
            && states[j].commit_index == max_commit_index_seq(states)
        decreases states.len()
    {
        let n = states.len();
        let sub = states.subrange(0, n - 1);
        let last_commit = states[n - 1].commit_index;
        let rest_max = max_commit_index_seq(sub);

        if n == 1 {
            // max_commit_index_seq(states) = max(states[0].commit_index, 0)
            // Since commit_index >= 0, max(commit_index, 0) == commit_index
            assert(states[0].commit_index >= 0);
            // rest_max = max_commit_index_seq(empty subrange) = 0
            assert(sub.len() == 0);
            // max = if last_commit > rest_max { last_commit } else { rest_max }
            // Since last_commit >= 0 == rest_max, we have max == last_commit
            if last_commit > rest_max {
                assert(max_commit_index_seq(states) == last_commit);
            } else {
                // last_commit <= 0 and last_commit >= 0, so last_commit == 0 == rest_max
                assert(last_commit == 0);
                assert(max_commit_index_seq(states) == rest_max);
                assert(rest_max == 0);
                assert(states[0].commit_index == 0);
            }
        } else {
            if last_commit > rest_max {
                // Last server achieves the max
                assert(states[n - 1].commit_index == max_commit_index_seq(states));
            } else {
                // Some server in sub achieves rest_max
                assert forall |j: int| #![trigger sub[j]] 0 <= j < sub.len()
                implies sub[j].commit_index >= 0 by {
                    assert(sub[j] == states[j]);
                }
                lemma_max_commit_seq_achieved(sub);
                let j = choose |j: int| #![trigger sub[j]] 0 <= j < sub.len()
                    && sub[j].commit_index == max_commit_index_seq(sub);
                assert(states[j] == sub[j]);
                assert(states[j].commit_index == rest_max);
                assert(max_commit_index_seq(states) == rest_max);
            }
        }
    }

    /// MaxCommitIndex(ds) > 0 implies some server has commit_index >= MaxCommitIndex
    /// and log.len() >= MaxCommitIndex (from CommitIndexBounded).
    pub proof fn lemma_max_commit_index_witness(ds: RaftDistributedState)
        requires
            WellFormedRaftDistributed(ds),
            CommitIndexBounded(ds),
            MaxCommitIndex(ds) > 0,
        ensures
            exists |id: int| #![trigger ds.server_states[id]] 0 <= id < ds.num_servers
                && ds.server_states[id].commit_index >= MaxCommitIndex(ds)
                && ds.server_states[id].log.len() >= MaxCommitIndex(ds)
        decreases ds.num_servers
    {
        let n = ds.num_servers;
        let last_commit = ds.server_states[n - 1].commit_index;
        let sub_ds = drop_last_server(ds);
        let rest_max = MaxCommitIndex(sub_ds);
        if last_commit >= MaxCommitIndex(ds) {
            // Last server achieves the max
            assert(ds.server_states[n - 1].commit_index >= MaxCommitIndex(ds));
            assert(CommitIndexBounded(ds));
            assert(ds.server_states[n - 1].log.len() >= last_commit);
        } else {
            // MaxCommitIndex comes from sub_ds
            assert(rest_max >= MaxCommitIndex(ds));
            assert(rest_max > 0);
            // Need WellFormed for sub_ds — establish manually
            // sub_ds has n-1 servers; WellFormedness requires my_id/quorum_size/servers match
            // These are inherited from ds but with wrong values for the sub-state.
            // Instead, prove the witness directly: rest_max == MaxCommitIndex(sub_ds) > 0,
            // so recursively there's a witness in 0..n-1 which is also in 0..n.
            if n - 1 > 0 {
                // The recursive case: find witness in sub_ds
                // We can't recurse directly (need WellFormed(sub_ds)), but we know
                // rest_max > 0 means some server in 0..n-1 has commit_index == rest_max.
                // Use seq-based approach:
                lemma_max_commit_index_eq_seq(ds);
                lemma_max_commit_index_eq_seq(sub_ds);
                // max_commit_index_seq(ds.server_states) == MaxCommitIndex(ds)
                // max_commit_index_seq(sub) == rest_max
                let sub = ds.server_states.subrange(0, n - 1);
                lemma_max_commit_seq_ge_server_reverse(sub, rest_max);
                let j = choose |j: int| #![trigger sub[j]] 0 <= j < sub.len()
                    && sub[j].commit_index >= rest_max;
                assert(ds.server_states[j] == sub[j]);
                assert(ds.server_states[j].commit_index >= MaxCommitIndex(ds));
                assert(CommitIndexBounded(ds));
                assert(ds.server_states[j].log.len() >= ds.server_states[j].commit_index);
            }
        }
    }

    /// If max_commit_index_seq(states) >= threshold > 0, some server achieves >= threshold
    pub proof fn lemma_max_commit_seq_ge_server_reverse(states: Seq<LState>, threshold: int)
        requires
            states.len() > 0,
            max_commit_index_seq(states) >= threshold,
            threshold > 0,
        ensures
            exists |j: int| #![trigger states[j]] 0 <= j < states.len()
                && states[j].commit_index >= threshold
        decreases states.len()
    {
        let n = states.len();
        let last_commit = states[n - 1].commit_index;
        let sub = states.subrange(0, n - 1);
        let rest_max = max_commit_index_seq(sub);
        if last_commit >= threshold {
            // Last server suffices
        } else {
            // rest_max >= threshold (since max(last_commit, rest_max) >= threshold and last_commit < threshold)
            assert(rest_max >= threshold);
            if sub.len() > 0 {
                lemma_max_commit_seq_ge_server_reverse(sub, threshold);
                let j = choose |j: int| #![trigger sub[j]] 0 <= j < sub.len()
                    && sub[j].commit_index >= threshold;
                assert(states[j] == sub[j]);
            }
        }
    }

    /// GetCommittedLog length equals MaxCommitIndex when CommitIndexBounded holds
    pub proof fn lemma_committed_log_len(ds: RaftDistributedState)
        ensures GetCommittedLog(ds).len() == ds.commit_log.len()
    {
        lemma_extract_log_values_len(ds.commit_log, ds.commit_log.len() as int);
    }

    /// If every server's commit_index in states' >= that in states,
    /// then max_commit_index_seq(states') >= max_commit_index_seq(states).
    pub proof fn lemma_max_commit_seq_monotone(
        states: Seq<LState>, states_: Seq<LState>
    )
        requires
            states.len() == states_.len(),
            forall |j: int| 0 <= j < states.len()
                ==> #[trigger] states_[j].commit_index >= states[j].commit_index,
        ensures
            max_commit_index_seq(states_) >= max_commit_index_seq(states)
        decreases states.len()
    {
        if states.len() > 0 {
            let n = states.len();
            let sub = states.subrange(0, n - 1);
            let sub_ = states_.subrange(0, n - 1);

            // Per-element monotonicity for the subrange
            assert forall |j: int| 0 <= j < sub.len()
            implies #[trigger] sub_[j].commit_index >= sub[j].commit_index by {
                assert(sub[j] == states[j]);
                assert(sub_[j] == states_[j]);
            }

            lemma_max_commit_seq_monotone(sub, sub_);
            // max_commit_index_seq(sub_) >= max_commit_index_seq(sub)
            // states_[n-1].commit_index >= states[n-1].commit_index
            // max_commit_index_seq(states_) = max(states_[n-1].commit_index, max_commit_index_seq(sub_))
            //                                >= max(states[n-1].commit_index, max_commit_index_seq(sub))
            //                                = max_commit_index_seq(states)
        }
    }

    // =========================================================================
    // Helper Lemma: ExtractLogValues length
    // =========================================================================

    pub proof fn lemma_extract_log_values_len(log: Seq<LLogEntry>, len: int)
        requires 0 <= len <= log.len()
        ensures ExtractLogValues(log, len).len() == len
        decreases len
    {
        if len > 0 {
            lemma_extract_log_values_len(log, len - 1);
        }
    }

    /// ExtractLogValues(log, len)[k] == log[k].value for 0 <= k < len
    pub proof fn lemma_extract_log_values_index(log: Seq<LLogEntry>, len: int, k: int)
        requires
            0 <= len <= log.len(),
            0 <= k < len,
        ensures
            ExtractLogValues(log, len)[k] == log[k].value
        decreases len
    {
        if len == 1 {
            // ExtractLogValues(log, 1) == seq![log[0].value], k == 0
        } else {
            lemma_extract_log_values_len(log, len - 1);
            if k < len - 1 {
                lemma_extract_log_values_index(log, len - 1, k);
            } else {
                // k == len - 1: pushed element
            }
        }
    }
}
