//! The raw Raft protocol, without proof-only state, and the lift of its
//! behaviors into the proof model.
//!
//! The proof model (`RaftDistributedState`) carries ghost history variables
//! (term logs, vote logs, the global commit log, configuration certificates,
//! read snapshots). A proof over such a model is only as good as the claim
//! that the history variables merely record the protocol's steps. If a step
//! of the model also *constrained* the protocol state through them, some
//! executions of the real protocol would be missing from the model, and a
//! safety theorem about the model would say nothing about them.
//!
//! This module removes that question. `RaftRawState` holds only the servers,
//! their constants and the network. `RawNext` is the protocol step on that
//! state, its action relation copied from `RaftActionProducesT` with the
//! network as a parameter (`lemma_action_raw_equiv` checks the copy). The
//! lift (`lemma_lift_behavior`) builds, for every raw behavior, a behavior of
//! the proof model with the same protocol state at every point, computing the
//! history variables step by step (`ghost_next`). The final theorems,
//! `lemma_raw_behaviors_are_safe` and `lemma_raw_refinement_correct`, are
//! stated over raw behaviors.
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::read_index::*;
use crate::protocol::Raft::membership::*;
use crate::protocol::Raft::raft_composite::*;
use crate::protocol::Raft::refinement_proof::state_machine::*;
use crate::protocol::Raft::refinement_proof::invariants::*;
use crate::protocol::Raft::refinement_proof::induction::*;
use crate::protocol::Raft::refinement_proof::refinement::*;
use vstd::prelude::*;

verus! {

    // =========================================================================
    // The raw protocol
    // =========================================================================

    /// The state of the protocol itself: servers, constants, network.
    pub struct RaftRawState {
        pub server_states: Seq<LState>,
        pub server_constants: Seq<LConstants>,
        pub network: Set<LRaftPacket>,
        pub num_servers: int,
    }

    pub type RaftRawBehavior = Seq<RaftRawState>;

    /// The protocol state of a proof-model state.
    pub open spec fn project(ds: RaftDistributedState) -> RaftRawState {
        RaftRawState {
            server_states: ds.server_states,
            server_constants: ds.server_constants,
            network: ds.network,
            num_servers: ds.num_servers,
        }
    }

pub open spec fn RawWellFormed(rs: RaftRawState) -> bool {
        &&& rs.num_servers > 0
        &&& rs.num_servers <= u64::MAX as int
        &&& rs.server_states.len() == rs.num_servers
        &&& rs.server_constants.len() == rs.num_servers
        &&& (forall |i: int| #![trigger rs.server_constants[i]] 0 <= i < rs.num_servers ==> {
            &&& rs.server_constants[i].my_id == i
            &&& rs.server_constants[i].servers =~= Set::<int>::range(0, rs.num_servers)
            // [A9] the initial configuration: shared, non-empty, inside the universe
            &&& rs.server_constants[i].init_config == rs.server_constants[0].init_config
            &&& rs.server_constants[i].init_config.subset_of(Set::<int>::range(0, rs.num_servers))
            &&& rs.server_constants[i].init_config.len() > 0
        })
    }

    pub open spec fn RawInit(rs: RaftRawState) -> bool {
        &&& RawWellFormed(rs)
        &&& (forall |i: int| #![trigger rs.server_states[i]] #![trigger rs.server_constants[i]] 0 <= i < rs.num_servers ==>
            LInit(rs.server_states[i], rs.server_constants[i]))
        &&& rs.network == Set::<LRaftPacket>::empty()
    }

pub open spec fn RawActionProducesT(
        network: Set<LRaftPacket>, server_id: int,
        s: LState, s_: LState, c: LConstants,
        sent_packets: Seq<LRaftMessage>,
        received_from: Option<int>,
        target: Option<int>,
    ) -> bool {
        {
            // (A) Spontaneous actions -- no message received from network
            ||| (received_from is None && target is None && LTimeout(s, s_, c, sent_packets) && timeout_ok(s, c)) // [A9] guard
            ||| (received_from is None && target is None && (exists |value: int| LClientRequest(s, s_, c, value, sent_packets)))
            ||| (received_from is None && (exists |follower: int, et: int, ev: int, ec: LConfChange, pli: int, plt: int, he: bool, lc: int, rc: int|
                    LSendAppendEntries(s, s_, c, follower, et, ev, ec, pli, plt, he, lc, rc, sent_packets)
                    && target == Some(follower)))
            ||| (received_from is None && target is None && (exists |nci: int| LAdvanceCommitIndex(s, s_, c, nci, sent_packets)))
            ||| (received_from is None && target is None && LBecomeLeader(s, s_, c, sent_packets))
            ||| (received_from is None && target is None && LStepAside(s, s_, c, sent_packets))
            ||| (received_from is None && target is None && (exists |cm: int, ct: int| LShareCommit(s, s_, c, cm, ct, sent_packets))) // broadcast
            // [A8] a read request (local or forwarded: not a modeled packet)
            ||| (received_from is None && target is None && (exists |ctx: int, tg: int, ho: bool, o: int|
                    LReadRequest(s, s_, c, ctx, tg, ho, o, sent_packets)))
            ||| (received_from is None && target is None && (exists |ctx: int| LReadAnswer(s, s_, c, ctx, sent_packets)))
            // [A9] membership: load at construction, one proposed change, one applied change
            ||| (received_from is None && target is None && LLoadConfig(s, s_, c, sent_packets))
            ||| (received_from is None && target is None && (exists |ch: LConfChange| LProposeConfChange(s, s_, c, ch, sent_packets)))
            ||| (received_from is None && target is None && (exists |i: int| LApplyConfChange(s, s_, c, i, sent_packets)))
            // [A10] a snapshot send, to its follower
            ||| (received_from is None && (exists |follower: int, si: int|
                    LSendSnapshot(s, s_, c, follower, si, sent_packets) && target == Some(follower)))
            // (B) Message-triggered actions -- received packet must be in network
            ||| (target is None && exists |pkt: LRaftPacket| #![trigger network.contains(pkt)] {
                    &&& received_from == Some(pkt.src)
                    &&& network.contains(pkt)
                    &&& pkt.dst == server_id
                    &&& RaftMessageAction(s, s_, c, pkt.msg, sent_packets)
                })
        }
    }

    /// One server's step: its action, and the network update (packets are
    /// never removed; new ones come from the action's sends, routed).
    pub open spec fn RawServerStep(
        rs: RaftRawState, rs_: RaftRawState, server_id: int,
        sent_packets: Seq<LRaftMessage>, received_from: Option<int>, target: Option<int>,
    ) -> bool {
        let s = rs.server_states[server_id];
        let s_ = rs_.server_states[server_id];
        let c = rs.server_constants[server_id];
        &&& RawActionProducesT(rs.network, server_id, s, s_, c, sent_packets, received_from, target)
        &&& (forall |pkt: LRaftPacket| rs.network.contains(pkt) ==> rs_.network.contains(pkt))
        &&& (forall |pkt: LRaftPacket| #![trigger rs_.network.contains(pkt)] #![trigger rs.network.contains(pkt)]
            rs_.network.contains(pkt) && !rs.network.contains(pkt) ==> {
                &&& pkt.src == server_id
                &&& 0 <= pkt.dst < rs.num_servers
                &&& (exists |i: int| 0 <= i < sent_packets.len() && pkt.msg == sent_packets[i])
                &&& routed_msg(received_from, target, pkt)
            })
    }

    /// The stepping server, its sends, and the routing choice of one step.
    pub open spec fn raw_step_by(
        rs: RaftRawState, rs_: RaftRawState, w: (int, Seq<LRaftMessage>, Option<int>, Option<int>),
    ) -> bool {
        &&& 0 <= w.0 < rs.num_servers
        &&& (forall |j: int| #![trigger rs_.server_states[j]]
            0 <= j < rs.num_servers && j != w.0 ==> rs_.server_states[j] == rs.server_states[j])
        &&& RawServerStep(rs, rs_, w.0, w.1, w.2, w.3)
    }

    /// The protocol step: one server takes one atomic action.
    pub open spec fn RawNext(rs: RaftRawState, rs_: RaftRawState) -> bool {
        &&& RawWellFormed(rs)
        &&& RawWellFormed(rs_)
        &&& rs_.num_servers == rs.num_servers
        &&& rs_.server_constants == rs.server_constants
        &&& exists |w: (int, Seq<LRaftMessage>, Option<int>, Option<int>)| #![trigger raw_step_by(rs, rs_, w)]
            raw_step_by(rs, rs_, w)
    }

    pub open spec fn IsValidRawBehavior(rb: RaftRawBehavior) -> bool {
        &&& rb.len() > 0
        &&& RawInit(rb[0])
        &&& (forall |i: int| #![trigger rb[i]] 0 <= i < rb.len() - 1 ==> RawNext(rb[i], rb[i + 1]))
    }

    // =========================================================================
    // The safety properties and the refinement, over raw states
    // =========================================================================

pub open spec fn RawElectionSafety(rs: RaftRawState) -> bool {
        forall |i: int, j: int| #![trigger rs.server_states[i], rs.server_states[j]]
            0 <= i < rs.num_servers && 0 <= j < rs.num_servers
            && rs.server_states[i].role is Leader
            && rs.server_states[j].role is Leader
            && rs.server_states[i].current_term == rs.server_states[j].current_term
            ==> i == j
    }

pub open spec fn RawLogMatching(rs: RaftRawState) -> bool {
        forall |i: int, j: int, k: int| #![trigger rs.server_states[i], rs.server_states[j].log[k]] #![trigger rs.server_states[i].log[k], rs.server_states[j]]
            0 <= i < rs.num_servers && 0 <= j < rs.num_servers
            && 0 <= k < rs.server_states[i].log.len()
            && 0 <= k < rs.server_states[j].log.len()
            && rs.server_states[i].log[k].term == rs.server_states[j].log[k].term
            ==> (forall |m: int| 0 <= m <= k
                && m < rs.server_states[i].log.len()
                && m < rs.server_states[j].log.len()
                ==> rs.server_states[i].log[m] == rs.server_states[j].log[m])
    }

pub open spec fn RawStateMachineSafety(rs: RaftRawState) -> bool {
        forall |i: int, j: int, k: int| #![trigger rs.server_states[i], rs.server_states[j].log[k]] #![trigger rs.server_states[j], rs.server_states[i].log[k]]
            0 <= i < rs.num_servers && 0 <= j < rs.num_servers
            && 0 <= k < rs.server_states[i].commit_index
            && 0 <= k < rs.server_states[j].commit_index
            && k < rs.server_states[i].log.len()
            && k < rs.server_states[j].log.len()
            ==> rs.server_states[i].log[k] == rs.server_states[j].log[k]
    }

pub open spec fn RawMaxCommitIndex(rs: RaftRawState) -> int
        decreases rs.num_servers
    {
        if rs.num_servers <= 0 {
            0
        } else {
            let last_commit = rs.server_states[rs.num_servers - 1].commit_index;
            let rest_max = RawMaxCommitIndex(raw_drop_last(rs));
            if last_commit > rest_max { last_commit } else { rest_max }
        }
    }

pub open spec fn RawGetCommittedLog(rs: RaftRawState) -> Seq<int> {
        // The committed log is derived from the longest commit prefix
        // backed by majority agreement. For well-behaved behaviors,
        // this equals the leader's log[0..commit_index].
        //
        // We define it as the log prefix up to the maximum commit_index
        // among all servers, projected through any server's log.
        // Safety invariants ensure all servers agree on committed entries.
        let max_commit = RawMaxCommitIndex(rs);
        if max_commit <= 0 {
            Seq::<int>::empty()
        } else {
            // Use the first server that has commit_index >= max_commit
            // (Safety invariants guarantee all such servers agree)
            let server_id = choose |id: int| #![trigger rs.server_states[id]] 0 <= id < rs.num_servers
                && rs.server_states[id].commit_index >= max_commit
                && rs.server_states[id].log.len() >= max_commit;
            ExtractLogValues(rs.server_states[server_id].log, max_commit)
        }
    }

    pub open spec fn raw_drop_last(rs: RaftRawState) -> RaftRawState {
        RaftRawState {
            server_states: rs.server_states.subrange(0, rs.num_servers - 1),
            server_constants: rs.server_constants.subrange(0, rs.num_servers - 1),
            network: rs.network,
            num_servers: rs.num_servers - 1,
        }
    }

    /// `RaftSystemBehaviorRefinementCorrect` over a raw behavior.
    pub open spec fn RawRefinementCorrect(rb: RaftRawBehavior, h: Seq<RaftSystemState>) -> bool {
        &&& h.len() == rb.len()
        &&& h.len() > 0
        &&& RaftSystemInit(h[0], Set::<int>::range(0, rb[0].num_servers))
        &&& (forall |i: int| #![trigger rb[i]] 0 <= i < rb.len() ==> {
            &&& h[i].server_ids =~= Set::<int>::range(0, rb[i].num_servers)
            &&& h[i].committed_log == RawGetCommittedLog(rb[i])
        })
        &&& (forall |i: int| #![trigger h[i]] 0 <= i < h.len() - 1 ==> RaftSystemNext(h[i], h[i + 1]))
    }

    // =========================================================================
    // The lift
    // =========================================================================

    /// The proof-model initial state over a raw initial state: every history
    /// variable empty.
    pub open spec fn embed_init(rs: RaftRawState) -> RaftDistributedState {
        RaftDistributedState {
            server_states: rs.server_states,
            server_constants: rs.server_constants,
            network: rs.network,
            num_servers: rs.num_servers,
            term_log: Map::empty(),
            term_leader: Map::empty(),
            term_voters: Map::empty(),
            term_commit: Map::empty(),
            term_commit_quorum: Map::empty(),
            vote_log: Map::empty(),
            pre_election_votes: Set::empty(),
            commit_log: Seq::empty(),
            read_snaps: Map::empty(),
            read_blocker: Map::empty(),
            ready_reads: Set::empty(),
            term_config: Map::empty(),
            term_conf_index: Map::empty(),
            term_commit_config: Map::empty(),
            term_commit_conf_index: Map::empty(),
            term_outgoing: Map::empty(),
            term_commit_outgoing: Map::empty(),
            conf_certs: Map::empty(),
            term_conf_certs: Map::empty(),
        }
    }

    /// The next proof-model state: the protocol state of `rs_`, and the
    /// history variables advanced exactly as `ghost_step` prescribes.
    pub open spec fn ghost_next(
        ds: RaftDistributedState, server_id: int, sent_packets: Seq<LRaftMessage>, rs_: RaftRawState,
    ) -> RaftDistributedState {
        let s = ds.server_states[server_id];
        let s_ = rs_.server_states[server_id];
        let c = ds.server_constants[server_id];
        let t = s_.current_term;
        RaftDistributedState {
            server_states: rs_.server_states,
            server_constants: rs_.server_constants,
            network: rs_.network,
            num_servers: rs_.num_servers,
            term_log: (if s_.role is Leader { ds.term_log.insert(t, s_.log) } else { ds.term_log }),
            term_leader: (if s_.role is Leader { ds.term_leader.insert(t, server_id) } else { ds.term_leader }),
            term_voters: (if became_leader(s, s_) { ds.term_voters.insert(t, s_.votes_granted) } else { ds.term_voters }),
            term_commit: (if became_leader(s, s_) {
                ds.term_commit.insert(t, 0int)
            } else if leader_committed(s, s_) {
                ds.term_commit.insert(t, s_.commit_index)
            } else {
                ds.term_commit
            }),
            term_commit_quorum: (if became_leader(s, s_) {
                ds.term_commit_quorum.insert(t, voters_of(s_))
            } else if leader_committed(s, s_) {
                ds.term_commit_quorum.insert(t, replicators(s, c, s_.commit_index))
            } else {
                ds.term_commit_quorum
            }),
            term_config: (if became_leader(s, s_) { ds.term_config.insert(t, s_.config) } else { ds.term_config }),
            term_conf_index: (if became_leader(s, s_) { ds.term_conf_index.insert(t, s_.conf_index) } else { ds.term_conf_index }),
            term_commit_config: (if became_leader(s, s_) || leader_committed(s, s_) {
                ds.term_commit_config.insert(t, s.config)
            } else {
                ds.term_commit_config
            }),
            term_outgoing: (if became_leader(s, s_) { ds.term_outgoing.insert(t, s_.outgoing) } else { ds.term_outgoing }),
            term_commit_outgoing: (if became_leader(s, s_) || leader_committed(s, s_) {
                ds.term_commit_outgoing.insert(t, s.outgoing)
            } else {
                ds.term_commit_outgoing
            }),
            term_commit_conf_index: (if became_leader(s, s_) || leader_committed(s, s_) {
                ds.term_commit_conf_index.insert(t, s.conf_index)
            } else {
                ds.term_commit_conf_index
            }),
            conf_certs: (if leader_committed(s, s_) && s_.commit_index > ds.commit_log.len() {
                add_conf_certs(ds.conf_certs, s_.log, ds.commit_log.len() as int, s_.commit_index,
                    LConfCert { term: t, config: s.config, outgoing: s.outgoing, conf_index: s.conf_index, quorum: replicators(s, c, s_.commit_index), commit: s_.commit_index })
            } else {
                ds.conf_certs
            }),
            term_conf_certs: (if leader_committed(s, s_) {
                add_term_conf_certs(ds.term_conf_certs, s_.log, s.commit_index, s_.commit_index,
                    LConfCert { term: t, config: s.config, outgoing: s.outgoing, conf_index: s.conf_index, quorum: replicators(s, c, s_.commit_index), commit: s_.commit_index })
            } else {
                ds.term_conf_certs
            }),
            commit_log: (if leader_committed(s, s_) && s_.commit_index > ds.commit_log.len() {
                s_.log.take(s_.commit_index)
            } else {
                ds.commit_log
            }),
            vote_log: (match granted_vote_term(sent_packets) {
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
            }),
            pre_election_votes: (match granted_vote_term(sent_packets) {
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
            }),
            read_snaps: (match queued_read(s, s_) {
                Option::Some(ctx) => ds.read_snaps.insert((server_id, ctx), ds.commit_log.len() as int),
                Option::None => ds.read_snaps,
            }),
            read_blocker: (match queued_read(s, s_) {
                Option::Some(ctx) => ds.read_blocker.insert((server_id, ctx), blocker_of(ds, s)),
                Option::None => ds.read_blocker,
            }),
            ready_reads: ds.ready_reads.union(ready_of(ds, server_id, s, s_)),
        }
    }

    pub open spec fn raw_step_witness(rs: RaftRawState, rs_: RaftRawState) -> (int, Seq<LRaftMessage>, Option<int>, Option<int>) {
        choose |w: (int, Seq<LRaftMessage>, Option<int>, Option<int>)| raw_step_by(rs, rs_, w)
    }

    /// The lifted state at position `i` of a raw behavior.
    pub open spec fn lift_state(rb: RaftRawBehavior, i: int) -> RaftDistributedState
        decreases i,
    {
        if i <= 0 {
            embed_init(rb[0])
        } else {
            let w = raw_step_witness(rb[i - 1], rb[i]);
            ghost_next(lift_state(rb, i - 1), w.0, w.1, rb[i])
        }
    }

    /// The copied action relation is the model's, with the network as a parameter.
    pub proof fn lemma_action_raw_equiv(
        ds: RaftDistributedState, server_id: int,
        s: LState, s_: LState, c: LConstants,
        sent_packets: Seq<LRaftMessage>, received_from: Option<int>, target: Option<int>,
    )
        ensures
            RawActionProducesT(ds.network, server_id, s, s_, c, sent_packets, received_from, target)
            == RaftActionProducesT(ds, server_id, s, s_, c, sent_packets, received_from, target),
    {
    }

    /// `ghost_next` takes exactly the history update `ghost_step` prescribes.
    pub proof fn lemma_ghost_next_step(
        ds: RaftDistributedState, server_id: int, sent_packets: Seq<LRaftMessage>, rs_: RaftRawState,
    )
        ensures
            ghost_step(ds, ghost_next(ds, server_id, sent_packets, rs_), server_id,
                ds.server_states[server_id], rs_.server_states[server_id],
                ds.server_constants[server_id], sent_packets),
    {
    }

    /// One raw step lifts: from any proof-model state whose protocol part is
    /// `rs`, the history update of `ghost_next` gives a proof-model step.
    pub proof fn lemma_raw_step_lifts(
        prev: RaftDistributedState, rs: RaftRawState, rs_: RaftRawState,
        w: (int, Seq<LRaftMessage>, Option<int>, Option<int>),
    )
        requires
            project(prev) == rs,
            RawWellFormed(rs),
            RawWellFormed(rs_),
            rs_.num_servers == rs.num_servers,
            rs_.server_constants == rs.server_constants,
            raw_step_by(rs, rs_, w),
        ensures
            project(ghost_next(prev, w.0, w.1, rs_)) == rs_,
            RaftDistributedNext(prev, ghost_next(prev, w.0, w.1, rs_)),
    {
        let cur = ghost_next(prev, w.0, w.1, rs_);
        let sid = w.0;
        let s = prev.server_states[sid];
        let s_ = cur.server_states[sid];
        let c = prev.server_constants[sid];
        assert(prev.network == rs.network);
        assert(prev.server_states == rs.server_states);
        assert(prev.server_constants == rs.server_constants);
        assert(prev.num_servers == rs.num_servers);
        lemma_action_raw_equiv(prev, sid, s, s_, c, w.1, w.2, w.3);
        lemma_ghost_next_step(prev, sid, w.1, rs_);
        assert(RaftActionProducesT(prev, sid, s, s_, c, w.1, w.2, w.3));
        assert(WellFormedRaftDistributed(prev));
        assert(WellFormedRaftDistributed(cur));
        assert(RaftServerStepWithNetwork(prev, cur, sid));
    }

    pub proof fn lemma_lift_state(rb: RaftRawBehavior, i: int)
        requires
            IsValidRawBehavior(rb),
            0 <= i < rb.len(),
        ensures
            project(lift_state(rb, i)) == rb[i],
            i == 0 ==> RaftDistributedInit(lift_state(rb, i)),
            0 < i ==> RaftDistributedNext(lift_state(rb, i - 1), lift_state(rb, i)),
        decreases i,
    {
        if i == 0 {
            let d = lift_state(rb, 0);
            assert(d == embed_init(rb[0]));
            assert(RawInit(rb[0]));
            assert(project(d) == rb[0]);
            assert(RaftDistributedInit(d));
        } else {
            lemma_lift_state(rb, i - 1);
            let rs = rb[i - 1];
            let rs_ = rb[i];
            assert(RawNext(rs, rs_));
            let w = raw_step_witness(rs, rs_);
            assert(raw_step_by(rs, rs_, w));
            assert(lift_state(rb, i) == ghost_next(lift_state(rb, i - 1), w.0, w.1, rs_));
            lemma_raw_step_lifts(lift_state(rb, i - 1), rs, rs_, w);
        }
    }

    /// Every raw behavior is the protocol part of a proof-model behavior.
    pub proof fn lemma_lift_behavior(rb: RaftRawBehavior) -> (b: RaftBehavior)
        requires
            IsValidRawBehavior(rb),
        ensures
            IsValidRaftBehavior(b),
            b.len() == rb.len(),
            forall |i: int| #![trigger b[i]] 0 <= i < rb.len() ==> project(b[i]) == rb[i],
    {
        let b = Seq::new(rb.len(), |i: int| lift_state(rb, i));
        assert forall |i: int| #![trigger b[i]] 0 <= i < rb.len() implies project(b[i]) == rb[i] by {
            lemma_lift_state(rb, i);
        }
        lemma_lift_state(rb, 0);
        assert forall |i: int| #![trigger b[i]] 0 <= i < b.len() - 1 implies RaftDistributedNext(b[i], b[i + 1]) by {
            lemma_lift_state(rb, i + 1);
        }
        b
    }

    pub proof fn lemma_raw_safety_transfer(ds: RaftDistributedState)
        ensures
            ElectionSafety(ds) ==> RawElectionSafety(project(ds)),
            LogMatching(ds) ==> RawLogMatching(project(ds)),
            StateMachineSafety(ds) ==> RawStateMachineSafety(project(ds)),
    {
    }

    pub proof fn lemma_raw_max_commit(ds: RaftDistributedState)
        ensures RawMaxCommitIndex(project(ds)) == MaxCommitIndex(ds),
        decreases ds.num_servers,
    {
        if ds.num_servers > 0 {
            lemma_raw_max_commit(drop_last_server(ds));
            assert(project(drop_last_server(ds)) == raw_drop_last(project(ds)));
        }
    }

    pub proof fn lemma_raw_committed_log(ds: RaftDistributedState)
        ensures RawGetCommittedLog(project(ds)) == GetCommittedLog(ds),
    {
        lemma_raw_max_commit(ds);
    }

    // =========================================================================
    // The final theorems, over raw behaviors
    // =========================================================================

    /// Election safety, log matching and state machine safety hold at every
    /// point of every raw behavior.
    pub proof fn lemma_raw_behaviors_are_safe(rb: RaftRawBehavior, idx: int)
        requires
            IsValidRawBehavior(rb),
            0 <= idx < rb.len(),
        ensures
            RawElectionSafety(rb[idx]),
            RawLogMatching(rb[idx]),
            RawStateMachineSafety(rb[idx]),
    {
        let b = lemma_lift_behavior(rb);
        lemma_invariant_holds_throughout_behavior(b, idx);
        lemma_raw_safety_transfer(b[idx]);
        assert(project(b[idx]) == rb[idx]);
    }

    /// Every raw behavior refines the abstract sequential log.
    pub proof fn lemma_raw_refinement_correct(rb: RaftRawBehavior)
        requires
            IsValidRawBehavior(rb),
        ensures
            exists |h: Seq<RaftSystemState>| #![trigger RawRefinementCorrect(rb, h)] RawRefinementCorrect(rb, h),
    {
        let b = lemma_lift_behavior(rb);
        lemma_refinement_correct(b);
        let h = choose |h: Seq<RaftSystemState>| RaftSystemBehaviorRefinementCorrect(b, h);
        assert(project(b[0]) == rb[0]);
        assert forall |i: int| #![trigger rb[i]] 0 <= i < rb.len() implies {
            &&& h[i].server_ids =~= Set::<int>::range(0, rb[i].num_servers)
            &&& h[i].committed_log == RawGetCommittedLog(rb[i])
        } by {
            assert(project(b[i]) == rb[i]);
            assert(RaftSystemRefinement(b[i], h[i]));
            lemma_raw_committed_log(b[i]);
        }
        assert(RawRefinementCorrect(rb, h));
    }
}
