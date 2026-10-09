//! The composition theorem (A4): N per-node ghost-log certificates, run
//! under any causal schedule, form a behavior of the distributed model
//! (`refinement_proof/state_machine.rs`), and therefore satisfy the
//! cluster-level safety invariant.
//!
//! Per node, the ghost-log method delivers a certificate about the node's
//! log only (`node_cert`): every closed segment is one atomic action of the
//! spec (`log_inv`), every close is justified by its group's trigger
//! (`wf`), and every send is routed by the action that made it (`routed`).
//! `theorem_log_refines` already turns one such log into a single-node
//! behavior. This module interleaves N logs:
//!
//!   * a schedule `sched` says which node runs its next segment at each
//!     step; the distributed state after `k` steps is `ds_at(.., k)`,
//!     built by folding the segments (`ds_step`), with the history
//!     variables advanced by the `ghost_step` equations and the network
//!     extended by the segment's packets (`seg_pkts`);
//!   * the one environment assumption is causality (`causal`): a segment
//!     triggered by a received message ran only after that packet was in
//!     the model's network, i.e. the transport delivered only messages some
//!     verified node had put on the wire (raft-rs emission rule E1 makes
//!     every wire message a copy of a logged `Send`).
//!
//! Under those premises `behavior_of` is an `IsValidRaftBehavior`, and the
//! distributed safety proof (`lemma_invariant_holds_throughout_behavior`)
//! applies unchanged: `RaftSafetyInvariant` at every step.
//!
//! Everything here is ghost.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::read_index::*;
use crate::protocol::RaftOR::membership::*;
use crate::protocol::RaftOR::ghost_log::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::{
    published_len, sent_end,
    RaftDistributedState, RaftDistributedInit, RaftDistributedNext, RaftServerStepWithNetwork,
    RaftActionProducesT, RaftMessageAction, ghost_step, WellFormedRaftDistributed,
    IsValidRaftBehavior, RaftBehavior, LReadyRead, routed as pkt_routed, routed_msg as pkt_routed_msg, became_leader, leader_committed,
    queued_read, blocker_of, ready_of,
    replicators, granted_vote_term,
    LConfCert, add_conf_certs, add_term_conf_certs,
};
use crate::protocol::RaftOR::refinement_proof::invariants::RaftSafetyInvariant;
use crate::protocol::RaftOR::refinement_proof::induction::lemma_invariant_holds_throughout_behavior;

verus! {

// ---------------------------------------------------------------
// Cluster constants and per-node certificates
// ---------------------------------------------------------------

/// The constants of server `i` in an `n`-server cluster: the distributed
/// model's index space (`WellFormedRaftDistributed`).
pub open spec fn cluster_c(n: int, cfg0: Set<int>, i: int) -> LConstants {
    LConstants { servers: Set::<int>::range(0, n), init_config: cfg0, my_id: i, conf_eager: true }   // [S9] openraft's discipline
}

/// What a verified node certifies about its ghost log (raft-rs: `Raft::inv`
/// at every handler boundary, with `c_bound` binding `c` to `cluster_c`).
pub open spec fn node_cert(log: Seq<Entry>, n: int, cfg0: Set<int>, i: int) -> bool {
    &&& log_inv(log, cluster_c(n, cfg0, i))
    &&& fully_closed(log)
    &&& wf(log)
    &&& routed(log)
}

/// [A9] The initial configuration of the cluster: non-empty, inside the
/// index space, the same at every node (it is what every node's store holds).
pub open spec fn cfg0_ok(n: int, cfg0: Set<int>) -> bool {
    &&& cfg0.subset_of(Set::<int>::range(0, n))
    &&& cfg0.len() > 0
}

pub open spec fn certs_ok(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>) -> bool {
    &&& 0 < n <= u64::MAX as int
    &&& cfg0_ok(n, cfg0)
    &&& logs.len() == n
    &&& forall|i: int| 0 <= i < n ==> node_cert(#[trigger] logs[i], n, cfg0, i)
}

// ---------------------------------------------------------------
// Segments of a closed log
// ---------------------------------------------------------------

/// The number of closed segments.
pub open spec fn nsegs(log: Seq<Entry>) -> int {
    boundaries(log).len() - 1
}

pub open spec fn seg_lo(log: Seq<Entry>, k: int) -> int {
    boundaries(log)[k]
}

pub open spec fn seg_hi(log: Seq<Entry>, k: int) -> int {
    boundaries(log)[k + 1]
}

pub open spec fn seg_label(log: Seq<Entry>, k: int) -> ActionLabel {
    close_label(log[seg_hi(log, k) - 1])
}

pub open spec fn seg_pre(log: Seq<Entry>, k: int) -> LState {
    replay(log.take(seg_lo(log, k)))
}

pub open spec fn seg_post(log: Seq<Entry>, k: int) -> LState {
    replay(log.take(seg_hi(log, k)))
}

pub open spec fn seg_sent(log: Seq<Entry>, k: int) -> Seq<LRaftMessage> {
    sends_between(log, seg_lo(log, k), seg_hi(log, k))
}

pub open spec fn seg_trig(log: Seq<Entry>, k: int) -> Option<Entry> {
    group_trigger(log, seg_hi(log, k) - 1)
}

/// The actions the distributed model takes without a received packet.
pub open spec fn spontaneous(label: ActionLabel) -> bool {
    ||| label is Timeout
    ||| label is ClientRequest
    ||| label is SendAppendEntries
    ||| label is AdvanceCommitIndex
    ||| label is BecomeLeader
    ||| label is StepAside
    ||| label is ShareCommit // a broadcast, like Timeout
    ||| label is ReadRequest // [A8] a local/forwarded message the model does not see
    ||| label is ReadAnswer // the answers, routed by the origin each names
    ||| label is LoadConfig // [A9] construction, proposal (a local message), the host's apply
    ||| label is ProposeConfChange
    ||| label is ApplyConfChange
    ||| label is Flush // [S8] a storage completion the model does not see
    ||| label is Restart // [S8-2] a crash and a restart
    ||| label is SendSnapshot // [A10] a leader-driven send, like SendAppendEntries
}

/// `received_from` of the segment's distributed step.
pub open spec fn seg_recv(log: Seq<Entry>, k: int) -> Option<int> {
    if spontaneous(seg_label(log, k)) {
        Option::<int>::None
    } else {
        match seg_trig(log, k) {
            Option::Some(Entry::Recv(src, _)) => Option::Some(src),
            _ => Option::<int>::None,
        }
    }
}

/// `target` of the segment's distributed step.
pub open spec fn seg_target(log: Seq<Entry>, k: int) -> Option<int> {
    match seg_label(log, k) {
        ActionLabel::SendAppendEntries { follower, .. } => Option::Some(follower),
        ActionLabel::SendSnapshot { follower, .. } => Option::Some(follower), // [A10]
        _ => Option::<int>::None,
    }
}

/// The packet a message-triggered segment of server `i` consumes.
pub open spec fn seg_pkt(log: Seq<Entry>, k: int, i: int) -> LRaftPacket {
    match seg_trig(log, k) {
        Option::Some(Entry::Recv(src, m)) => LRaftPacket { src: src, dst: i, msg: m },
        _ => arbitrary(),
    }
}

// ---------------------------------------------------------------
// The packets a segment puts on the network
// ---------------------------------------------------------------

/// The sends in positions `[lo, hi)` of server `i`'s log, each to its
/// recorded destination.
pub open spec fn dir_pkts(i: int, log: Seq<Entry>, lo: int, hi: int) -> Set<LRaftPacket>
    decreases hi - lo,
{
    if lo >= hi {
        Set::<LRaftPacket>::empty()
    } else {
        let rest = dir_pkts(i, log, lo, hi - 1);
        match log[hi - 1] {
            Entry::Send(d, m) => rest.insert(LRaftPacket { src: i, dst: pkt_dst(d, m), msg: m }),
            _ => rest,
        }
    }
}

/// [A8] Where a recorded send goes: to the recorded destination, except that
/// a read answer goes to the follower the message names as the read's
/// origin (its destination is otherwise unconstrained by the certificate:
/// the leader answers reads while counting an echo from someone else).
pub open spec fn pkt_dst(d: int, m: LRaftMessage) -> int {
    if m is ReadIndexResp { m->ReadIndexResp_origin } else { d }
}

/// A broadcast: every message to every server (a Timeout's RequestVote).
pub open spec fn bcast_pkts(i: int, n: int, sent: Seq<LRaftMessage>) -> Set<LRaftPacket>
    decreases sent.len(),
{
    if sent.len() == 0 {
        Set::<LRaftPacket>::empty()
    } else {
        bcast_pkts(i, n, sent.drop_last()).union(
            Set::<int>::range(0, n).map(|j: int| LRaftPacket { src: i, dst: j, msg: sent.last() })
        )
    }
}

pub open spec fn seg_pkts(i: int, n: int, log: Seq<Entry>, k: int) -> Set<LRaftPacket> {
    if seg_label(log, k) is Timeout || seg_label(log, k) is ShareCommit {
        bcast_pkts(i, n, seg_sent(log, k))
    } else {
        dir_pkts(i, log, seg_lo(log, k), seg_hi(log, k))
    }
}

// ---------------------------------------------------------------
// Schedules and the folded distributed state
// ---------------------------------------------------------------

/// How many of the first `k` schedule steps belong to server `i`: the
/// index of the segment server `i` runs at its next step.
pub open spec fn count(sched: Seq<int>, i: int, k: int) -> int
    decreases k,
{
    if k <= 0 {
        0int
    } else {
        count(sched, i, k - 1) + (if sched[k - 1] == i { 1int } else { 0int })
    }
}

pub proof fn lemma_count_nonneg(sched: Seq<int>, i: int, k: int)
    ensures count(sched, i, k) >= 0,
    decreases k,
{
    if k > 0 { lemma_count_nonneg(sched, i, k - 1); }
}

/// [A13] A segment triggered by a read answer's receipt is a receive: no spontaneous
/// label closes such a group (W2 of `wf`, through `label_compatible`).
pub proof fn lemma_read_answer_not_spontaneous(log: Seq<Entry>, k0: int)
    requires wf(log), 0 <= k0 < nsegs(log), seg_trig(log, k0) is Some, read_answer_trigger(seg_trig(log, k0).unwrap()),
    ensures !spontaneous(seg_label(log, k0)),
{
    lemma_boundaries_adjacent(log, k0);
    let k = seg_hi(log, k0) - 1;
    assert(is_close(log[k]));
    assert(label_compatible(close_label(log[k]), group_trigger(log, k)));
    assert(seg_label(log, k0) == close_label(log[k]));
    assert(group_trigger(log, k) == seg_trig(log, k0));
    let t = seg_trig(log, k0).unwrap();
    if spontaneous(seg_label(log, k0)) {
        assert(!(t is Tick));
        assert(false);
    }
}

/// [A13] A segment a server has run by step `k` ran at some earlier step.
pub proof fn lemma_count_scheduled(sched: Seq<int>, i: int, k: int, k0: int)
    requires 0 <= k <= sched.len(), 0 <= k0 < count(sched, i, k),
    ensures exists|k1: int| 0 <= k1 < k && #[trigger] sched[k1] == i && count(sched, i, k1) == k0,
    decreases k,
{
    if k > 0 {
        if sched[k - 1] == i && count(sched, i, k - 1) == k0 {
            assert(0 <= k - 1 < k && sched[k - 1] == i && count(sched, i, k - 1) == k0);
        } else {
            lemma_count_scheduled(sched, i, k - 1, k0);
        }
    }
}

/// Every step names a server that still has a segment to run.
pub open spec fn sched_ok(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() ==>
        0 <= #[trigger] sched[k] < n && count(sched, sched[k], k) < nsegs(logs[sched[k]])
}

pub open spec fn ds_init(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>) -> RaftDistributedState {
    RaftDistributedState {
        server_states: Seq::new(n as nat, |i: int| init_state()),
        server_constants: Seq::new(n as nat, |i: int| cluster_c(n, cfg0, i)),
        network: Set::<LRaftPacket>::empty(),
        num_servers: n,
        term_log: Map::<int, Seq<LLogEntry>>::empty(),
        term_leader: Map::<int, int>::empty(),
        term_voters: Map::<int, Set<int>>::empty(),
        term_commit: Map::<int, int>::empty(),
        term_commit_quorum: Map::<int, Set<int>>::empty(),
        term_vouched: Map::<int, int>::empty(),
        term_config: Map::<int, Set<int>>::empty(),
        term_conf_index: Map::<int, int>::empty(),
        term_commit_config: Map::<int, Set<int>>::empty(),
        term_commit_conf_index: Map::<int, int>::empty(),
        term_outgoing: Map::<int, Set<int>>::empty(),
        term_commit_outgoing: Map::<int, Set<int>>::empty(),
        conf_certs: Map::<int, LConfCert>::empty(),
        term_conf_certs: Map::<(int, int), LConfCert>::empty(),
        term_commit_log: Map::<int, Seq<LLogEntry>>::empty(),
        term_barrier: Map::<int, LConfCert>::empty(),
        term_barrier_log: Map::<int, Seq<LLogEntry>>::empty(),
        vote_log: Map::<(int, int), Seq<LLogEntry>>::empty(),
        pre_election_votes: Set::<(int, int)>::empty(),
        commit_log: Seq::<LLogEntry>::empty(),
        read_snaps: Map::<(int, int), int>::empty(),
        read_blocker: Map::<(int, int), int>::empty(),
        ready_reads: Set::<LReadyRead>::empty(),
    }
}

/// The history variables after one step (the `ghost_step` equations,
/// solved for the post-state).
pub open spec fn hist_step(
    ds: RaftDistributedState, i: int, s: LState, s_: LState, c: LConstants, sent: Seq<LRaftMessage>,
) -> RaftDistributedState {
    let t = s_.current_term;
    RaftDistributedState {
        // [S8] the term log is the published prefix while leading; a leader leaving
        // its term publishes the rest of its log
        term_log: if s_.role is Leader {
                ds.term_log.insert(t, s_.log.take(published_len(ds, s_, sent)))
            } else if s.role is Leader {
                ds.term_log.insert(s.current_term, s.log)
            } else {
                ds.term_log
            },
        term_leader: if s_.role is Leader { ds.term_leader.insert(t, i) } else { ds.term_leader },
        term_voters: if became_leader(s, s_) { ds.term_voters.insert(t, s_.votes_granted) } else { ds.term_voters },
        term_commit: if became_leader(s, s_) {
                ds.term_commit.insert(t, 0int)
            } else if leader_committed(s, s_) {
                ds.term_commit.insert(t, s_.commit_index)
            } else {
                ds.term_commit
            },
        term_commit_quorum: if became_leader(s, s_) {
                ds.term_commit_quorum.insert(t, voters_of(s_))
            } else if leader_committed(s, s_) {
                ds.term_commit_quorum.insert(t, replicators(s, c, s_.commit_index))
            } else {
                ds.term_commit_quorum
            },
        term_vouched: if became_leader(s, s_) {
                ds.term_vouched.insert(t, 0int)
            } else if leader_committed(s, s_) && replicators(s, c, s_.commit_index).contains(c.my_id) {
                ds.term_vouched.insert(t, s_.commit_index)
            } else {
                ds.term_vouched
            },
        term_config: if became_leader(s, s_) { ds.term_config.insert(t, s_.config) } else { ds.term_config },
        term_conf_index: if became_leader(s, s_) { ds.term_conf_index.insert(t, s_.conf_index) } else { ds.term_conf_index },
        term_commit_config: if became_leader(s, s_) || leader_committed(s, s_) { ds.term_commit_config.insert(t, s.config) } else { ds.term_commit_config },
        term_commit_conf_index: if became_leader(s, s_) || leader_committed(s, s_) { ds.term_commit_conf_index.insert(t, s.conf_index) } else { ds.term_commit_conf_index },
        term_outgoing: if became_leader(s, s_) { ds.term_outgoing.insert(t, s_.outgoing) } else { ds.term_outgoing },
        term_commit_outgoing: if became_leader(s, s_) || leader_committed(s, s_) { ds.term_commit_outgoing.insert(t, s.outgoing) } else { ds.term_commit_outgoing },
        conf_certs: if leader_committed(s, s_) && s_.commit_index > ds.commit_log.len() {
                add_conf_certs(ds.conf_certs, s_.log, ds.commit_log.len() as int, s_.commit_index,
                    LConfCert { term: t, config: s.config, outgoing: s.outgoing, conf_index: s.conf_index, quorum: replicators(s, c, s_.commit_index), commit: s_.commit_index })
            } else {
                ds.conf_certs
            },
        term_conf_certs: if leader_committed(s, s_) {
                add_term_conf_certs(ds.term_conf_certs, s_.log, s.commit_index, s_.commit_index,
                    LConfCert { term: t, config: s.config, outgoing: s.outgoing, conf_index: s.conf_index, quorum: replicators(s, c, s_.commit_index), commit: s_.commit_index })
            } else {
                ds.term_conf_certs
            },
        term_commit_log: if became_leader(s, s_) || leader_committed(s, s_) { ds.term_commit_log.insert(t, s.log) } else { ds.term_commit_log },
        term_barrier: if leader_committed(s, s_) && !ds.term_barrier.dom().contains(t) {
                ds.term_barrier.insert(t, LConfCert { term: t, config: s.config, outgoing: s.outgoing, conf_index: s.conf_index,
                    quorum: replicators(s, c, s_.commit_index), commit: s_.commit_index })
            } else {
                ds.term_barrier
            },
        term_barrier_log: if leader_committed(s, s_) && !ds.term_barrier.dom().contains(t) { ds.term_barrier_log.insert(t, s.log) } else { ds.term_barrier_log },
        commit_log: if leader_committed(s, s_) && s_.commit_index > ds.commit_log.len() {
                s_.log.take(s_.commit_index)
            } else {
                ds.commit_log
            },
        vote_log: match granted_vote_term(sent) {
                Option::Some(vt) => if ds.vote_log.dom().contains((i, vt)) {
                    ds.vote_log
                } else {
                    ds.vote_log.insert((i, vt), s.log)
                },
                Option::None => if became_leader(s, s_) && !ds.vote_log.dom().contains((i, t)) {
                    ds.vote_log.insert((i, t), s.log)
                } else {
                    ds.vote_log
                },
            },
        pre_election_votes: match granted_vote_term(sent) {
                Option::Some(vt) => if ds.term_log.dom().contains(vt) {
                    ds.pre_election_votes
                } else {
                    ds.pre_election_votes.insert((i, vt))
                },
                Option::None => if became_leader(s, s_) {
                    ds.pre_election_votes.insert((i, t))
                } else {
                    ds.pre_election_votes
                },
            },
        // [A8] the read records
        read_snaps: match queued_read(s, s_) {
                Option::Some(ctx) => ds.read_snaps.insert((i, ctx), ds.commit_log.len() as int),
                Option::None => ds.read_snaps,
            },
        read_blocker: match queued_read(s, s_) {
                Option::Some(ctx) => ds.read_blocker.insert((i, ctx), blocker_of(ds, s)),
                Option::None => ds.read_blocker,
            },
        ready_reads: ds.ready_reads.union(ready_of(ds, i, s, s_)),
        ..ds
    }
}

/// Server `i` runs segment `k` of its log.
pub open spec fn ds_step(
    ds: RaftDistributedState, logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, i: int, k: int,
) -> RaftDistributedState {
    let log = logs[i];
    let h = hist_step(ds, i, seg_pre(log, k), seg_post(log, k), cluster_c(n, cfg0, i), seg_sent(log, k));
    RaftDistributedState {
        server_states: ds.server_states.update(i, seg_post(log, k)),
        network: ds.network.union(seg_pkts(i, n, log, k)),
        ..h
    }
}

/// The distributed state after the first `k` schedule steps.
pub open spec fn ds_at(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int) -> RaftDistributedState
    decreases k,
{
    if k <= 0 {
        ds_init(logs, n, cfg0)
    } else {
        ds_step(ds_at(logs, n, cfg0, sched, k - 1), logs, n, cfg0, sched[k - 1], count(sched, sched[k - 1], k - 1))
    }
}

pub open spec fn behavior_of(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>) -> RaftBehavior {
    Seq::new((sched.len() + 1) as nat, |k: int| ds_at(logs, n, cfg0, sched, k))
}

/// The environment assumption: a message-triggered segment ran only after
/// its packet was in the network (the transport delivers only what some
/// node sent, to the node it was addressed to).
pub open spec fn causal(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() ==>
        (#[trigger] seg_recv(logs[sched[k]], count(sched, sched[k], k))) is Some ==>
            ds_at(logs, n, cfg0, sched, k).network.contains(
                seg_pkt(logs[sched[k]], count(sched, sched[k], k), sched[k]))
}

// ---------------------------------------------------------------
// Segment structure
// ---------------------------------------------------------------

/// Consecutive boundaries delimit a closed segment.
pub proof fn lemma_boundaries_adjacent(log: Seq<Entry>, k: int)
    requires 0 <= k < nsegs(log),
    ensures
        adjacent_boundaries(log, seg_lo(log, k), seg_hi(log, k)),
        seg_lo(log, k) < seg_hi(log, k),
    decreases log.len(),
{
    lemma_boundaries_basic(log);
    let b = boundaries(log);
    if log.len() == 0 {
        assert(b =~= seq![0int]);
        assert(false);
    } else {
        let dl = log.drop_last();
        lemma_boundaries_basic(dl);
        let bd = boundaries(dl);
        if !is_close(log.last()) {
            assert(b == bd);
            lemma_boundaries_adjacent(dl, k);
            let lo = bd[k];
            let hi = bd[k + 1];
            assert(hi <= dl.len());
            assert(adjacent_boundaries(log, lo, hi)) by {
                if lo > 0 { assert(log[lo - 1] == dl[lo - 1]); }
                assert(log[hi - 1] == dl[hi - 1]);
                assert forall|t: int| lo <= t < hi - 1 implies !is_close(#[trigger] log[t]) by {
                    assert(log[t] == dl[t]);
                }
            }
        } else {
            assert(b == bd.push(log.len() as int));
            if k + 1 < bd.len() {
                lemma_boundaries_adjacent(dl, k);
                let lo = bd[k];
                let hi = bd[k + 1];
                assert(b[k] == lo && b[k + 1] == hi);
                assert(hi <= dl.len());
                assert(adjacent_boundaries(log, lo, hi)) by {
                    if lo > 0 { assert(log[lo - 1] == dl[lo - 1]); }
                    assert(log[hi - 1] == dl[hi - 1]);
                    assert forall|t: int| lo <= t < hi - 1 implies !is_close(#[trigger] log[t]) by {
                        assert(log[t] == dl[t]);
                    }
                }
            } else {
                assert(k + 1 == bd.len());
                let lo = bd[k];
                assert(lo == last_boundary(dl));
                let hi = log.len() as int;
                assert(b[k] == lo && b[k + 1] == hi);
                lemma_last_boundary_is_boundary(dl);
                lemma_no_close_after_last_boundary(dl);
                assert(adjacent_boundaries(log, lo, hi)) by {
                    if lo > 0 { assert(log[lo - 1] == dl[lo - 1]); }
                    assert forall|t: int| lo <= t < hi - 1 implies !is_close(#[trigger] log[t]) by {
                        assert(log[t] == dl[t]);
                    }
                }
            }
        }
    }
}

/// A segment of a certified log is one atomic action with a compatible
/// label and routed sends.
pub proof fn lemma_seg_facts(log: Seq<Entry>, n: int, cfg0: Set<int>, i: int, k: int)
    requires node_cert(log, n, cfg0, i), 0 <= k < nsegs(log),
    ensures
        seg_lo(log, k) < seg_hi(log, k) <= log.len(),
        0 <= seg_lo(log, k),
        is_close(log[seg_hi(log, k) - 1]),
        action_holds(seg_label(log, k), seg_pre(log, k), seg_post(log, k), cluster_c(n, cfg0, i), seg_sent(log, k)),
        label_compatible(seg_label(log, k), seg_trig(log, k)),
        forall|t: int| seg_lo(log, k) <= t < seg_hi(log, k) - 1 && (#[trigger] log[t]) is Send ==>
            dst_ok(seg_label(log, k), seg_trig(log, k), log[t]->Send_0),
{
    lemma_boundaries_basic(log);
    lemma_boundaries_adjacent(log, k);
    let lo = seg_lo(log, k);
    let hi = seg_hi(log, k);
    assert(log.take(last_boundary(log)) =~= log);
    assert(refines(log, cluster_c(n, cfg0, i)));
    assert(segment_refines(log, lo, hi, cluster_c(n, cfg0, i)));
    assert(segment_routed(log, lo, hi));
}

// ---------------------------------------------------------------
// Packet lemmas
// ---------------------------------------------------------------

pub proof fn lemma_send_in_sends_between(log: Seq<Entry>, lo: int, hi: int, t: int, d: int, m: LRaftMessage)
    requires lo <= t < hi, log[t] == Entry::Send(d, m),
    ensures exists|x: int| 0 <= x < sends_between(log, lo, hi).len() && #[trigger] sends_between(log, lo, hi)[x] == m,
    decreases hi - lo,
{
    if t == hi - 1 {
        let sb = sends_between(log, lo, hi);
        assert(sb[sb.len() - 1] == m);
    } else {
        lemma_send_in_sends_between(log, lo, hi - 1, t, d, m);
        let x = choose|x: int| 0 <= x < sends_between(log, lo, hi - 1).len() && #[trigger] sends_between(log, lo, hi - 1)[x] == m;
        assert(sends_between(log, lo, hi)[x] == m);
    }
}

pub proof fn lemma_dir_pkts_contains(i: int, log: Seq<Entry>, lo: int, hi: int, pkt: LRaftPacket)
    requires dir_pkts(i, log, lo, hi).contains(pkt),
    ensures
        pkt.src == i,
        exists|t: int| lo <= t < hi && (#[trigger] log[t]) is Send && log[t]->Send_1 == pkt.msg
            && pkt.dst == pkt_dst(log[t]->Send_0, pkt.msg),
    decreases hi - lo,
{
    if lo < hi {
        let rest = dir_pkts(i, log, lo, hi - 1);
        match log[hi - 1] {
            Entry::Send(d, m) => {
                if pkt == (LRaftPacket { src: i, dst: pkt_dst(d, m), msg: m }) {
                    assert(log[hi - 1] is Send && log[hi - 1]->Send_1 == pkt.msg);
                } else {
                    lemma_dir_pkts_contains(i, log, lo, hi - 1, pkt);
                }
            },
            _ => { lemma_dir_pkts_contains(i, log, lo, hi - 1, pkt); },
        }
    }
}

pub proof fn lemma_bcast_pkts_contains(i: int, n: int, sent: Seq<LRaftMessage>, pkt: LRaftPacket)
    requires bcast_pkts(i, n, sent).contains(pkt),
    ensures
        pkt.src == i,
        0 <= pkt.dst < n,
        exists|x: int| 0 <= x < sent.len() && #[trigger] sent[x] == pkt.msg,
    decreases sent.len(),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    if sent.len() > 0 {
        let rest = bcast_pkts(i, n, sent.drop_last());
        let last = Set::<int>::range(0, n).map(|j: int| LRaftPacket { src: i, dst: j, msg: sent.last() });
        if rest.contains(pkt) {
            lemma_bcast_pkts_contains(i, n, sent.drop_last(), pkt);
            let x = choose|x: int| 0 <= x < sent.drop_last().len() && #[trigger] sent.drop_last()[x] == pkt.msg;
            assert(sent[x] == pkt.msg);
        } else {
            assert(last.contains(pkt));
            let j = choose|j: int| #[trigger] Set::<int>::range(0, n).contains(j) && pkt == (LRaftPacket { src: i, dst: j, msg: sent.last() });
            vstd::set_lib::lemma_int_range(0, n);
            assert(sent[sent.len() - 1] == pkt.msg);
        }
    }
}

// ---------------------------------------------------------------
// One segment is one distributed step
// ---------------------------------------------------------------

/// The segment's action, in the distributed model's terms.
pub proof fn lemma_seg_action(
    ds: RaftDistributedState, log: Seq<Entry>, n: int, cfg0: Set<int>, i: int, k: int,
)
    requires
        node_cert(log, n, cfg0, i), 0 <= k < nsegs(log),
        seg_recv(log, k) is Some ==> ds.network.contains(seg_pkt(log, k, i)),
    ensures
        RaftActionProducesT(ds, i, seg_pre(log, k), seg_post(log, k), cluster_c(n, cfg0, i),
            seg_sent(log, k), seg_recv(log, k), seg_target(log, k)),
{
    lemma_seg_facts(log, n, cfg0, i, k);
    let label = seg_label(log, k);
    let s = seg_pre(log, k);
    let s_ = seg_post(log, k);
    let c = cluster_c(n, cfg0, i);
    let sent = seg_sent(log, k);
    let trig = seg_trig(log, k);
    match label {
        ActionLabel::Timeout => {
            assert(LTimeout(s, s_, c, s_.current_term, sent));
        },
        ActionLabel::ClientRequest { value } => {
            assert(LClientRequest(s, s_, c, value, sent));
        },
        ActionLabel::SendAppendEntries { follower, entry_term, entry_value, entry_change, prev_log_index, prev_log_term, has_entry, leader_commit, read_ctx } => {
            assert(LSendAppendEntries(s, s_, c, follower, entry_term, entry_value, entry_change, prev_log_index, prev_log_term, has_entry, leader_commit, read_ctx, sent));
            assert(seg_target(log, k) == Option::Some(follower));
        },
        ActionLabel::AdvanceCommitIndex { new_commit_index } => {
            assert(LAdvanceCommitIndex(s, s_, c, new_commit_index, sent));
        },
        ActionLabel::BecomeLeader => {
            assert(LBecomeLeader(s, s_, c, sent));
        },
        ActionLabel::StepAside => {
            assert(LStepAside(s, s_, c, sent));
        },
        ActionLabel::ReadRequest { ctx, read_index, has_origin, origin } => {
            assert(LReadRequest(s, s_, c, ctx, read_index, has_origin, origin, sent));
        },
        ActionLabel::LoadConfig => { assert(LLoadConfig(s, s_, c, sent)); },
        ActionLabel::ProposeConfChange { change } => { assert(LProposeConfChange(s, s_, c, change, sent)); },
        ActionLabel::ApplyConfChange { conf_index } => { assert(LApplyConfChange(s, s_, c, conf_index, sent)); },
        ActionLabel::ShareCommit { commit, commit_term } => {
            assert(LShareCommit(s, s_, c, commit, commit_term, sent));
        },
        ActionLabel::ReadAnswer { ctx } => {
            assert(LReadAnswer(s, s_, c, ctx, sent));
        },
        ActionLabel::SendSnapshot { follower, snap_index } => {
            assert(LSendSnapshot(s, s_, c, follower, snap_index, sent));
            assert(seg_target(log, k) == Option::Some(follower));
        },
        ActionLabel::Flush { new_len } => { assert(LFlush(s, s_, c, new_len, sent)); }, // [S8]
        ActionLabel::Restart { resume, new_commit } => { assert(LRestart(s, s_, c, resume, new_commit, sent)); }, // [S8-2]
        _ => {
            // message-triggered: the label's compatibility pins the trigger
            // to a Recv whose payload carries the label's parameters
            assert(!spontaneous(label));
            let src = seg_recv(log, k)->0;
            let pkt = seg_pkt(log, k, i);
            let m = pkt.msg;
            assert(trig == Option::Some(Entry::Recv(src, m)));
            assert(ds.network.contains(pkt));
            assert(pkt.dst == i);
            assert(RaftMessageAction(s, s_, c, m, sent)) by {
                match label {
                    ActionLabel::StepDown { new_term } => {
                        assert(LStepDown(s, s_, c, new_term, sent));
                        assert(msg_term(m) == new_term);
                    },
                    ActionLabel::GrantVote { candidate_term, candidate_last_log_term, candidate_last_log_index, candidate_id } => {
                        assert(LGrantVote(s, s_, c, candidate_term, candidate_last_log_term, candidate_last_log_index, candidate_id, sent));
                    },
                    ActionLabel::RejectVote { candidate_term, candidate_last_log_term, candidate_last_log_index, candidate_id } => {
                        assert(LRejectVote(s, s_, c, candidate_term, candidate_last_log_term, candidate_last_log_index, candidate_id, sent));
                    },
                    ActionLabel::LearnCommit { info_term, commit, commit_term } => {
                        assert(LLearnCommit(s, s_, c, info_term, commit, commit_term, sent));
                    },
                    ActionLabel::ReceiveVoteGranted { vote_term, vote_granted, voter } => {
                        assert(LReceiveVoteGranted(s, s_, c, vote_term, vote_granted, voter, sent));
                    },
                    ActionLabel::HandleAppendResponse { resp_term, resp_success, resp_match_index, resp_follower, follower, new_match_index } => {
                        assert(LHandleAppendResponse(s, s_, c, resp_term, resp_success, resp_match_index, resp_follower, follower, new_match_index, sent));
                    },
                    ActionLabel::HandleAppendReject { resp_term, resp_success, resp_match_index, resp_follower, follower, new_next_index } => {
                        assert(LHandleAppendReject(s, s_, c, resp_term, resp_success, resp_match_index, resp_follower, follower, new_next_index, sent));
                    },
                    ActionLabel::FollowerAppendEntries { ae_term, ae_leader, ae_prev_index, ae_prev_term, ae_entry_term, ae_value, ae_change, ae_has_entry, ae_leader_commit } => {
                        assert(LFollowerAppendEntries(s, s_, c, ae_term, ae_leader, ae_prev_index, ae_prev_term, ae_entry_term, ae_value, ae_change, ae_has_entry, ae_leader_commit, sent));
                    },
                    ActionLabel::FollowerHeartbeat { ae_term, ae_leader_commit, ae_read_ctx } => {
                        assert(LFollowerHeartbeat(s, s_, c, ae_term, ae_leader_commit, ae_read_ctx, sent));
                    },
                    ActionLabel::FollowerStaleAppend { ae_term, ae_prev_index } => {
                        assert(LFollowerStaleAppend(s, s_, c, ae_term, ae_prev_index, sent));
                    },
                    ActionLabel::RejectAppendEntries { ae_term, ae_prev_index, ae_prev_term, ae_has_entry, ae_read_ctx, reply_ctx } => {
                        assert(LRejectAppendEntries(s, s_, c, ae_term, ae_prev_index, ae_prev_term, ae_has_entry, ae_read_ctx, reply_ctx, sent));
                    },
                    ActionLabel::ReadRecvAck { ack_term, ctx, voter, lo } => {
                        assert(LReadRecvAck(s, s_, c, ack_term, ctx, voter, lo, sent));
                    },
                    ActionLabel::TakeReadAnswer => {
                        assert(LTakeReadAnswer(s, s_, c, sent));
                        assert(m is ReadIndexResp);
                    },
                    ActionLabel::InstallSnapshot { term, index, snap_term, prefix } => {
                        assert(LInstallSnapshot(s, s_, c, term, index, snap_term, prefix, sent));
                    },
                    _ => { assert(false); },
                }
            }
        },
    }
}

/// The distributed states the fold produces, and what holds of them.
pub open spec fn ds_props(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int, ds: RaftDistributedState) -> bool {
    &&& ds.num_servers == n
    &&& ds.server_states.len() == n
    &&& ds.server_constants == Seq::new(n as nat, |i: int| cluster_c(n, cfg0, i))
    &&& forall|i: int| 0 <= i < n ==> #[trigger] count(sched, i, k) <= nsegs(logs[i])
    &&& forall|i: int| 0 <= i < n ==>
            #[trigger] ds.server_states[i] == replay(logs[i].take(seg_lo(logs[i], count(sched, i, k))))
    &&& forall|pkt: LRaftPacket| #[trigger] ds.network.contains(pkt) ==> 0 <= pkt.src < n && 0 <= pkt.dst < n
}

pub proof fn lemma_ds_props_wf(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int, ds: RaftDistributedState)
    requires 0 < n <= u64::MAX as int, cfg0_ok(n, cfg0), ds_props(logs, n, cfg0, sched, k, ds),
    ensures WellFormedRaftDistributed(ds),
{
    assert(ds.server_constants[0] == cluster_c(n, cfg0, 0));
    assert forall|i: int| #![trigger ds.server_constants[i]] 0 <= i < n implies {
        &&& ds.server_constants[i].my_id == i
        &&& ds.server_constants[i].servers =~= Set::<int>::range(0, n)
        &&& ds.server_constants[i].init_config == ds.server_constants[0].init_config
        &&& ds.server_constants[i].init_config.subset_of(Set::<int>::range(0, n))
        &&& ds.server_constants[i].init_config.len() > 0
    } by {
        assert(ds.server_constants[i] == cluster_c(n, cfg0, i));
    }
}

pub proof fn lemma_ds_init_ok(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>)
    requires certs_ok(logs, n, cfg0),
    ensures
        RaftDistributedInit(ds_init(logs, n, cfg0)),
        ds_props(logs, n, cfg0, sched, 0, ds_init(logs, n, cfg0)),
{
    let ds = ds_init(logs, n, cfg0);
    assert forall|i: int| 0 <= i < n implies #[trigger] count(sched, i, 0) <= nsegs(logs[i]) by {
        lemma_boundaries_basic(logs[i]);
    }
    assert forall|i: int| 0 <= i < n implies
        #[trigger] ds.server_states[i] == replay(logs[i].take(seg_lo(logs[i], count(sched, i, 0)))) by {
        lemma_boundaries_basic(logs[i]);
        assert(logs[i].take(0) =~= Seq::<Entry>::empty());
    }
    assert(ds_props(logs, n, cfg0, sched, 0, ds));
    lemma_ds_props_wf(logs, n, cfg0, sched, 0, ds);
    assert forall|i: int| #![trigger ds.server_states[i]] #![trigger ds.server_constants[i]] 0 <= i < n implies
        LInit(ds.server_states[i], ds.server_constants[i]) by {
        lemma_init_state_satisfies_linit(cluster_c(n, cfg0, i));
    }
}

/// One schedule step is one `RaftDistributedNext`, and keeps the fold's
/// invariants.
pub proof fn lemma_ds_step_next(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int)
    requires
        certs_ok(logs, n, cfg0), sched_ok(logs, n, cfg0, sched), causal(logs, n, cfg0, sched),
        0 <= k < sched.len(),
        ds_props(logs, n, cfg0, sched, k, ds_at(logs, n, cfg0, sched, k)),
    ensures
        RaftDistributedNext(ds_at(logs, n, cfg0, sched, k), ds_at(logs, n, cfg0, sched, k + 1)),
        ds_props(logs, n, cfg0, sched, k + 1, ds_at(logs, n, cfg0, sched, k + 1)),
{
    let ds = ds_at(logs, n, cfg0, sched, k);
    let i = sched[k];
    assert(0 <= sched[k] < n && count(sched, sched[k], k) < nsegs(logs[sched[k]]));
    let seg = count(sched, i, k);
    lemma_count_nonneg(sched, i, k);
    let log = logs[i];
    let c = cluster_c(n, cfg0, i);
    let ds_ = ds_at(logs, n, cfg0, sched, k + 1);
    assert(ds_ == ds_step(ds, logs, n, cfg0, i, seg));
    let s = seg_pre(log, seg);
    let s_ = seg_post(log, seg);
    let sent = seg_sent(log, seg);
    let rf = seg_recv(log, seg);
    let target = seg_target(log, seg);
    lemma_seg_facts(log, n, cfg0, i, seg);
    lemma_boundaries_basic(log);

    // -- the fold's invariants after the step --
    assert forall|j: int| 0 <= j < n implies #[trigger] count(sched, j, k + 1) <= nsegs(logs[j]) by {
        if j == i {
            assert(count(sched, i, k + 1) == seg + 1);
        } else {
            assert(count(sched, j, k + 1) == count(sched, j, k));
        }
    }
    assert forall|j: int| 0 <= j < n implies
        #[trigger] ds_.server_states[j] == replay(logs[j].take(seg_lo(logs[j], count(sched, j, k + 1)))) by {
        if j == i {
            assert(count(sched, i, k + 1) == seg + 1);
            assert(ds_.server_states[i] == s_);
        } else {
            assert(count(sched, j, k + 1) == count(sched, j, k));
            assert(ds_.server_states[j] == ds.server_states[j]);
        }
    }
    // -- the new packets --
    if rf is Some {
        assert(ds.network.contains(seg_pkt(log, seg, i)));
    }
    assert forall|pkt: LRaftPacket| #![trigger ds_.network.contains(pkt)] #![trigger ds.network.contains(pkt)]
        ds_.network.contains(pkt) && !ds.network.contains(pkt) implies {
            &&& pkt.src == i
            &&& 0 <= pkt.dst < n
            &&& (exists|x: int| 0 <= x < sent.len() && pkt.msg == #[trigger] sent[x])
            &&& pkt_routed_msg(rf, target, pkt)
        } by {
        assert(seg_pkts(i, n, log, seg).contains(pkt));
        let label = seg_label(log, seg);
        if label is Timeout || label is ShareCommit {
            lemma_bcast_pkts_contains(i, n, sent, pkt);
        } else {
            lemma_dir_pkts_contains(i, log, seg_lo(log, seg), seg_hi(log, seg), pkt);
            let t = choose|t: int| seg_lo(log, seg) <= t < seg_hi(log, seg) && (#[trigger] log[t]) is Send && log[t]->Send_1 == pkt.msg
                && pkt.dst == pkt_dst(log[t]->Send_0, pkt.msg);
            let d = log[t]->Send_0;
            assert(log[t] == Entry::Send(d, pkt.msg));
            assert(t < seg_hi(log, seg) - 1);
            lemma_send_in_sends_between(log, seg_lo(log, seg), seg_hi(log, seg), t, d, pkt.msg);
            assert(dst_ok(label, seg_trig(log, seg), d));
            match label {
                ActionLabel::SendAppendEntries { follower, entry_term, entry_value, entry_change, prev_log_index, prev_log_term, has_entry, leader_commit, read_ctx } => {
                    assert(LSendAppendEntries(s, s_, c, follower, entry_term, entry_value, entry_change, prev_log_index, prev_log_term, has_entry, leader_commit, read_ctx, sent));
                    vstd::set_lib::lemma_int_range(0, n);
                    assert(c.servers.contains(follower));
                    assert(!(pkt.msg is ReadIndexResp));
                    assert(pkt.dst == follower);
                },
                // [A10] a snapshot goes to its follower, like an append
                ActionLabel::SendSnapshot { follower, snap_index } => {
                    assert(LSendSnapshot(s, s_, c, follower, snap_index, sent));
                    vstd::set_lib::lemma_int_range(0, n);
                    assert(c.servers.contains(follower));
                    assert(!(pkt.msg is ReadIndexResp));
                    assert(pkt.dst == follower);
                },
                ActionLabel::ClientRequest { .. } | ActionLabel::AdvanceCommitIndex { .. }
                | ActionLabel::BecomeLeader | ActionLabel::StepAside | ActionLabel::Flush { .. } | ActionLabel::Restart { .. } => {
                    // no sends
                    assert(sent == Seq::<LRaftMessage>::empty());
                    assert(false);
                },
                // [A8] a read's answers are ReadIndexResp packets, routed freely;
                // a request and an echo count send nothing
                ActionLabel::ReadAnswer { ctx } => {
                    assert(LReadAnswer(s, s_, c, ctx, sent));
                    assert(rf is None);
                    assert(target is None);
                    assert(pkt_routed(rf, target, pkt.dst));
                    let x = choose|x: int| 0 <= x < sent.len() && pkt.msg == #[trigger] sent[x];
                    lemma_read_answer_origin(s, s_, c, ctx, sent, x);
                    vstd::set_lib::lemma_int_range(0, n);
                    assert(c.servers.contains(pkt.msg->ReadIndexResp_origin));
                },
                ActionLabel::ReadRequest { ctx, read_index, has_origin, origin } => {
                    assert(LReadRequest(s, s_, c, ctx, read_index, has_origin, origin, sent));
                    assert(sent == Seq::<LRaftMessage>::empty());
                    assert(false);
                },
                ActionLabel::ReadRecvAck { ack_term, ctx, voter, lo } => {
                    assert(LReadRecvAck(s, s_, c, ack_term, ctx, voter, lo, sent));
                    assert(sent == Seq::<LRaftMessage>::empty());
                    assert(false);
                },
                ActionLabel::TakeReadAnswer => {
                    assert(LTakeReadAnswer(s, s_, c, sent));
                    assert(sent == Seq::<LRaftMessage>::empty());
                    assert(false);
                },
                _ => {
                    let src = rf->0;
                    assert(seg_trig(log, seg) == Option::Some(Entry::Recv(src, seg_pkt(log, seg, i).msg)));
                    // the message-triggered labels answer with vote / append / echo messages
                    assert(!(pkt.msg is ReadIndexResp));
                    assert(pkt.dst == src);
                    assert(ds.network.contains(seg_pkt(log, seg, i)));
                    assert(seg_pkt(log, seg, i).src == src);
                },
            }
        }
        assert(pkt.src == i);
        assert(0 <= pkt.dst < n);
        assert(exists|x: int| 0 <= x < sent.len() && pkt.msg == #[trigger] sent[x]);
        assert(pkt_routed_msg(rf, target, pkt));
    }
    assert forall|pkt: LRaftPacket| #[trigger] ds_.network.contains(pkt) implies 0 <= pkt.src < n && 0 <= pkt.dst < n by {
        if !ds.network.contains(pkt) {
            assert(0 <= pkt.src < n);
        }
    }
    assert(ds_props(logs, n, cfg0, sched, k + 1, ds_));

    // -- the distributed step --
    lemma_ds_props_wf(logs, n, cfg0, sched, k, ds);
    lemma_ds_props_wf(logs, n, cfg0, sched, k + 1, ds_);
    lemma_seg_action(ds, log, n, cfg0, i, seg);
    assert(ds.server_states[i] == s);
    assert(ds.server_constants[i] == c);
    assert(ds_.server_states[i] == s_);
    assert(RaftActionProducesT(ds, i, s, s_, c, sent, rf, target));
    assert(ghost_step(ds, ds_, i, s, s_, c, sent));
    assert(forall|pkt: LRaftPacket| ds.network.contains(pkt) ==> ds_.network.contains(pkt));
    assert(RaftServerStepWithNetwork(ds, ds_, i));
    assert forall|j: int| #![trigger ds_.server_states[j]]
        0 <= j < n && j != i implies ds_.server_states[j] == ds.server_states[j] by {}
    assert(exists|sid: int| #![trigger ds.server_states[sid]] {
        &&& 0 <= sid < n
        &&& (forall|j: int| #![trigger ds_.server_states[j]] 0 <= j < n && j != sid ==> ds_.server_states[j] == ds.server_states[j])
        &&& RaftServerStepWithNetwork(ds, ds_, sid)
    }) by {
        assert(ds.server_states[i] == s);
    }
}

// ---------------------------------------------------------------
// The composition theorem
// ---------------------------------------------------------------

pub proof fn lemma_ds_at_props(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int)
    requires
        certs_ok(logs, n, cfg0), sched_ok(logs, n, cfg0, sched), causal(logs, n, cfg0, sched),
        0 <= k <= sched.len(),
    ensures
        ds_props(logs, n, cfg0, sched, k, ds_at(logs, n, cfg0, sched, k)),
        k > 0 ==> RaftDistributedNext(ds_at(logs, n, cfg0, sched, k - 1), ds_at(logs, n, cfg0, sched, k)),
    decreases k,
{
    if k == 0 {
        lemma_ds_init_ok(logs, n, cfg0, sched);
    } else {
        lemma_ds_at_props(logs, n, cfg0, sched, k - 1);
        lemma_ds_step_next(logs, n, cfg0, sched, k - 1);
    }
}

/// [A13] What a step adds to the ready reads: the segment's `ready_of`.
pub proof fn lemma_ds_step_ready_reads(d: RaftDistributedState, logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, i: int, k: int)
    ensures ds_step(d, logs, n, cfg0, i, k).ready_reads
        == d.ready_reads.union(ready_of(d, i, seg_pre(logs[i], k), seg_post(logs[i], k))),
{
}

/// [A13] The ready reads only grow along the schedule.
pub proof fn lemma_ready_reads_monotone(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k1: int, k2: int)
    requires 0 <= k1 <= k2,
    ensures ds_at(logs, n, cfg0, sched, k1).ready_reads.subset_of(ds_at(logs, n, cfg0, sched, k2).ready_reads),
    decreases k2 - k1,
{
    if k2 > k1 {
        lemma_ready_reads_monotone(logs, n, cfg0, sched, k1, k2 - 1);
        let d = ds_at(logs, n, cfg0, sched, k2 - 1);
        let i = sched[k2 - 1];
        let k = count(sched, i, k2 - 1);
        let log = logs[i];
        assert(ds_at(logs, n, cfg0, sched, k2) == ds_step(d, logs, n, cfg0, i, k));
        assert(ds_step(d, logs, n, cfg0, i, k).ready_reads
            == d.ready_reads.union(ready_of(d, i, seg_pre(log, k), seg_post(log, k))));
        assert(d.ready_reads.subset_of(ds_at(logs, n, cfg0, sched, k2).ready_reads));
    }
}

/// THE COMPOSITION THEOREM: N certified ghost logs, interleaved by any
/// schedule under which every received message had been sent, form a
/// behavior of the distributed Raft model.
pub proof fn theorem_compose(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>)
    requires
        certs_ok(logs, n, cfg0),
        sched_ok(logs, n, cfg0, sched),
        causal(logs, n, cfg0, sched),
    ensures
        IsValidRaftBehavior(behavior_of(logs, n, cfg0, sched)),
{
    let b = behavior_of(logs, n, cfg0, sched);
    lemma_ds_init_ok(logs, n, cfg0, sched);
    assert(b[0] == ds_init(logs, n, cfg0));
    assert forall|k: int| #![trigger b[k]] 0 <= k < b.len() - 1 implies RaftDistributedNext(b[k], b[k + 1]) by {
        lemma_ds_at_props(logs, n, cfg0, sched, k + 1);
        assert(b[k] == ds_at(logs, n, cfg0, sched, k));
        assert(b[k + 1] == ds_at(logs, n, cfg0, sched, k + 1));
    }
}

/// Cluster safety, end to end: the distributed safety invariant holds
/// after every step of every causal schedule of certified nodes.
pub proof fn theorem_compose_safety(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int)
    requires
        certs_ok(logs, n, cfg0),
        sched_ok(logs, n, cfg0, sched),
        causal(logs, n, cfg0, sched),
        0 <= k <= sched.len(),
    ensures
        RaftSafetyInvariant(ds_at(logs, n, cfg0, sched, k)),
{
    theorem_compose(logs, n, cfg0, sched);
    let b = behavior_of(logs, n, cfg0, sched);
    lemma_invariant_holds_throughout_behavior(b, k);
    assert(b[k] == ds_at(logs, n, cfg0, sched, k));
}

} // verus!
