//! The composition theorem (A4) at Raft: N per-node ghost-log certificates, run
//! under any causal schedule, form a behavior of the distributed model
//! (`refinement_proof/state_machine.rs`), and therefore satisfy the
//! cluster-level safety invariant.
//!
//! [A14 T6] The skeleton (segments of a closed log, the schedule, the fold of
//! the segments into distributed states and its invariant, the theorem) is the
//! library's (`protocol::ghost_log_compose`); this module is its Raft instance
//! (`impl ComposeProtocol for RaftOrP`): the cluster constants and the per-node
//! certificate (`node_cert`), the packets a segment puts on the network
//! (`seg_pkts`: the recorded destinations, broadcasts for a Timeout and a
//! ShareCommit), the history variables of the distributed model (`hist_step`),
//! the environment premise (a message-triggered segment ran only after its
//! packet was in the network), and the one lemma that is Raft's reasoning:
//! a certified segment is one `RaftDistributedNext` (`lemma_seg_action` and
//! the routing of its packets). The names raft-rs and Mako use (`certs_ok`,
//! `sched_ok`, `causal`, `ds_at`, `theorem_compose_safety`, ...) are kept, as
//! wrappers of the library's.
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
use crate::protocol::ghost_log_compose as gc; // [A14 T6] the library's composition skeleton
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::protocol::ghost_log_run as gr;
use crate::protocol::ghost_log_run::RunProtocol;
pub use crate::protocol::ghost_log_compose::{count, lemma_count_nonneg, lemma_count_scheduled};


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
// Segments of a closed log: the library's views, at Raft
// ---------------------------------------------------------------

/// [A14 T6] The cluster's configuration, for the library.
pub struct RaftCfg {
    pub n: int,
    pub cfg0: Set<int>,
}

pub open spec fn raft_cfg(n: int, cfg0: Set<int>) -> RaftCfg {
    RaftCfg { n, cfg0 }
}

/// The number of closed segments.
pub open spec fn nsegs(log: Seq<Entry>) -> int { gc::nsegs::<RaftOrP>(log) }

pub open spec fn seg_lo(log: Seq<Entry>, k: int) -> int { gc::seg_lo::<RaftOrP>(log, k) }

pub open spec fn seg_hi(log: Seq<Entry>, k: int) -> int { gc::seg_hi::<RaftOrP>(log, k) }

pub open spec fn seg_label(log: Seq<Entry>, k: int) -> ActionLabel { gc::seg_label::<RaftOrP>(log, k) }

pub open spec fn seg_pre(log: Seq<Entry>, k: int) -> LState { gc::seg_pre_from::<RaftOrP>(init_state(), log, k) }

pub open spec fn seg_post(log: Seq<Entry>, k: int) -> LState { gc::seg_post_from::<RaftOrP>(init_state(), log, k) }

pub open spec fn seg_sent(log: Seq<Entry>, k: int) -> Seq<LRaftMessage> { gc::seg_sent::<RaftOrP>(log, k) }

pub open spec fn seg_trig(log: Seq<Entry>, k: int) -> Option<Entry> { gc::seg_trig::<RaftOrP>(log, k) }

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

// `count`, `lemma_count_nonneg` and `lemma_count_scheduled` are the library's (re-exported above).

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

/// Every step names a server that still has a segment to run.
pub open spec fn sched_ok(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>) -> bool {
    gc::sched_ok::<RaftOrP>(raft_cfg(n, cfg0), logs, sched)
}

/// The distributed model's initial state for an `n`-server cluster.
pub open spec fn ds_init_c(n: int, cfg0: Set<int>) -> RaftDistributedState {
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
pub open spec fn ds_init(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>) -> RaftDistributedState {
    ds_init_c(n, cfg0)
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

/// Server `i` runs segment `k` of its log `log`.
pub open spec fn ds_step_log(
    ds: RaftDistributedState, n: int, cfg0: Set<int>, i: int, log: Seq<Entry>, k: int,
) -> RaftDistributedState {
    let h = hist_step(ds, i, seg_pre(log, k), seg_post(log, k), cluster_c(n, cfg0, i), seg_sent(log, k));
    RaftDistributedState {
        server_states: ds.server_states.update(i, seg_post(log, k)),
        network: ds.network.union(seg_pkts(i, n, log, k)),
        ..h
    }
}

/// Server `i` runs segment `k` of its log.
pub open spec fn ds_step(
    ds: RaftDistributedState, logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, i: int, k: int,
) -> RaftDistributedState {
    ds_step_log(ds, n, cfg0, i, logs[i], k)
}

/// The distributed state after the first `k` schedule steps.
pub open spec fn ds_at(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int) -> RaftDistributedState {
    gc::ds_at::<RaftOrP>(raft_cfg(n, cfg0), logs, sched, k)
}

pub open spec fn behavior_of(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>) -> RaftBehavior {
    gc::behavior_of::<RaftOrP>(raft_cfg(n, cfg0), logs, sched)
}

/// The environment assumption: a message-triggered segment ran only after
/// its packet was in the network (the transport delivers only what some
/// node sent, to the node it was addressed to). `RaftOrP::admits` is the
/// condition at one step; this is the library's `causal` over the fold.
pub open spec fn causal(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>) -> bool {
    gc::causal::<RaftOrP>(raft_cfg(n, cfg0), logs, sched)
}

// ---------------------------------------------------------------
// Segment structure: the library's lemmas, at Raft
// ---------------------------------------------------------------

/// Consecutive boundaries delimit a closed segment.
pub proof fn lemma_boundaries_adjacent(log: Seq<Entry>, k: int)
    requires 0 <= k < nsegs(log),
    ensures
        adjacent_boundaries(log, seg_lo(log, k), seg_hi(log, k)),
        seg_lo(log, k) < seg_hi(log, k),
{
    gc::lemma_boundaries_adjacent::<RaftOrP>(log, k);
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
    assert(gc::node_cert_from::<RaftOrP>(init_state(), log, cluster_c(n, cfg0, i)));
    gc::lemma_seg_facts::<RaftOrP>(init_state(), log, cluster_c(n, cfg0, i), k);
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
        ActionLabel::ReadRequest { ctx, tag, read_index, has_origin, origin } => {
            assert(LReadRequest(s, s_, c, ctx, tag, read_index, has_origin, origin, sent));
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
        ActionLabel::Restart { resume, new_commit, new_applied } => { assert(LRestart(s, s_, c, resume, new_commit, new_applied, sent)); }, // [S8-2]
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

/// [A14 T6] Raft's part of the fold invariant: the cluster's shape and the
/// network's index bounds (the node projection is the library's).
pub open spec fn ds_inv(n: int, cfg0: Set<int>, ds: RaftDistributedState) -> bool {
    &&& ds.num_servers == n
    &&& ds.server_states.len() == n
    &&& ds.server_constants == Seq::new(n as nat, |i: int| cluster_c(n, cfg0, i))
    &&& forall|pkt: LRaftPacket| #[trigger] ds.network.contains(pkt) ==> 0 <= pkt.src < n && 0 <= pkt.dst < n
}

/// The distributed states the fold produces, and what holds of them.
pub open spec fn ds_props(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int, ds: RaftDistributedState) -> bool {
    gc::ds_props::<RaftOrP>(raft_cfg(n, cfg0), logs, sched, k, ds)
}

pub proof fn lemma_inv_wf(n: int, cfg0: Set<int>, ds: RaftDistributedState)
    requires 0 < n <= u64::MAX as int, cfg0_ok(n, cfg0), ds_inv(n, cfg0, ds),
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

/// What the fold keeps of server `i`, in Raft's terms: its state is its log replayed to the
/// start of the segment it runs next.
pub proof fn lemma_ds_props_node(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int, ds: RaftDistributedState, i: int)
    requires ds_props(logs, n, cfg0, sched, k, ds), 0 <= i < n,
    ensures
        count(sched, i, k) <= nsegs(logs[i]),
        ds.server_states[i] == replay(logs[i].take(seg_lo(logs[i], count(sched, i, k)))),
{
    assert(RaftOrP::node_of(ds, i) == ds.server_states[i]);
}

pub proof fn lemma_ds_props_wf(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int, ds: RaftDistributedState)
    requires 0 < n <= u64::MAX as int, cfg0_ok(n, cfg0), ds_props(logs, n, cfg0, sched, k, ds),
    ensures WellFormedRaftDistributed(ds),
{
    lemma_inv_wf(n, cfg0, ds);
}

/// Raft's `certs_ok` is the library's.
pub proof fn lemma_certs_ok(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>)
    requires certs_ok(logs, n, cfg0),
    ensures gc::certs_ok::<RaftOrP>(raft_cfg(n, cfg0), logs),
{
    assert forall|i: int| 0 <= i < n implies
        gc::node_cert_from::<RaftOrP>(init_state(), #[trigger] logs[i], cluster_c(n, cfg0, i)) by {
        assert(node_cert(logs[i], n, cfg0, i));
    }
}

pub proof fn lemma_ds_init_ok(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>)
    requires certs_ok(logs, n, cfg0),
    ensures
        RaftDistributedInit(ds_init(logs, n, cfg0)),
        ds_props(logs, n, cfg0, sched, 0, ds_init(logs, n, cfg0)),
{
    let ds = ds_init(logs, n, cfg0);
    lemma_certs_ok(logs, n, cfg0);
    gc::lemma_ds_init_props::<RaftOrP>(raft_cfg(n, cfg0), logs, sched);
    lemma_inv_wf(n, cfg0, ds);
    assert forall|i: int| #![trigger ds.server_states[i]] #![trigger ds.server_constants[i]] 0 <= i < n implies
        LInit(ds.server_states[i], ds.server_constants[i]) by {
        lemma_init_state_satisfies_linit(cluster_c(n, cfg0, i));
    }
}

// ---------------------------------------------------------------
// [A14 T6] Raft as an instance of the library's composition
// ---------------------------------------------------------------

impl ComposeProtocol for RaftOrP {
    type Cfg = RaftCfg;
    type DState = RaftDistributedState;

    open spec fn n(cfg: RaftCfg) -> int { cfg.n }
    open spec fn cfg_ok(cfg: RaftCfg) -> bool { 0 < cfg.n <= u64::MAX as int && cfg0_ok(cfg.n, cfg.cfg0) }
    open spec fn consts(cfg: RaftCfg, i: int) -> LConstants { cluster_c(cfg.n, cfg.cfg0, i) }
    open spec fn init_of(cfg: RaftCfg, i: int) -> LState { init_state() }
    open spec fn node_of(ds: RaftDistributedState, i: int) -> LState { ds.server_states[i] }
    open spec fn dinit(cfg: RaftCfg) -> RaftDistributedState { ds_init_c(cfg.n, cfg.cfg0) }
    open spec fn dstep(cfg: RaftCfg, ds: RaftDistributedState, i: int, log: Seq<Entry>, k: int) -> RaftDistributedState {
        ds_step_log(ds, cfg.n, cfg.cfg0, i, log, k)
    }
    open spec fn dnext(cfg: RaftCfg, ds: RaftDistributedState, ds_: RaftDistributedState) -> bool { RaftDistributedNext(ds, ds_) }
    open spec fn dinv(cfg: RaftCfg, ds: RaftDistributedState) -> bool { ds_inv(cfg.n, cfg.cfg0, ds) }
    /// A message-triggered segment's packet is in the network.
    open spec fn admits(cfg: RaftCfg, ds: RaftDistributedState, i: int, log: Seq<Entry>, k: int) -> bool {
        seg_recv(log, k) is Some ==> ds.network.contains(seg_pkt(log, k, i))
    }

    proof fn lemma_init(cfg: RaftCfg) {
        let ds = ds_init_c(cfg.n, cfg.cfg0);
        assert forall|i: int| 0 <= i < cfg.n implies #[trigger] ds.server_states[i] == init_state() by {}
    }

    /// One segment is one `RaftDistributedNext`: the segment's action
    /// (`lemma_seg_action`), its packets' routing, the history variables.
    proof fn lemma_step(cfg: RaftCfg, ds: RaftDistributedState, i: int, log: Seq<Entry>, seg: int) {
        let n = cfg.n;
        let cfg0 = cfg.cfg0;
        let c = cluster_c(n, cfg0, i);
        let ds_ = ds_step_log(ds, n, cfg0, i, log, seg);
        let s = seg_pre(log, seg);
        let s_ = seg_post(log, seg);
        let sent = seg_sent(log, seg);
        let rf = seg_recv(log, seg);
        let target = seg_target(log, seg);
        assert(node_cert(log, n, cfg0, i));
        lemma_seg_facts(log, n, cfg0, i, seg);
        lemma_boundaries_basic(log);
        assert(ds.server_states[i] == s);
        assert(ds_.server_states[i] == s_);
        assert forall|j: int| 0 <= j < n && j != i implies #[trigger] ds_.server_states[j] == ds.server_states[j] by {}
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
                    | ActionLabel::BecomeLeader | ActionLabel::StepAside => {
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
                    ActionLabel::ReadRequest { ctx, tag, read_index, has_origin, origin } => {
                        assert(LReadRequest(s, s_, c, ctx, tag, read_index, has_origin, origin, sent));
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
        assert(ds_inv(n, cfg0, ds_));
        // -- the distributed step --
        lemma_inv_wf(n, cfg0, ds);
        lemma_inv_wf(n, cfg0, ds_);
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
}

/// One schedule step is one `RaftDistributedNext`, and keeps the fold's
/// invariants (the library's lemma, at Raft).
pub proof fn lemma_ds_step_next(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int)
    requires
        certs_ok(logs, n, cfg0), sched_ok(logs, n, cfg0, sched), causal(logs, n, cfg0, sched),
        0 <= k < sched.len(),
        ds_props(logs, n, cfg0, sched, k, ds_at(logs, n, cfg0, sched, k)),
    ensures
        RaftDistributedNext(ds_at(logs, n, cfg0, sched, k), ds_at(logs, n, cfg0, sched, k + 1)),
        ds_props(logs, n, cfg0, sched, k + 1, ds_at(logs, n, cfg0, sched, k + 1)),
{
    lemma_certs_ok(logs, n, cfg0);
    gc::lemma_ds_step_next::<RaftOrP>(raft_cfg(n, cfg0), logs, sched, k);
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
{
    lemma_certs_ok(logs, n, cfg0);
    gc::lemma_ds_at_props::<RaftOrP>(raft_cfg(n, cfg0), logs, sched, k);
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
/// behavior of the distributed Raft model (the library's theorem, at Raft).
pub proof fn theorem_compose(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, sched: Seq<int>)
    requires
        certs_ok(logs, n, cfg0),
        sched_ok(logs, n, cfg0, sched),
        causal(logs, n, cfg0, sched),
    ensures
        IsValidRaftBehavior(behavior_of(logs, n, cfg0, sched)),
{
    let b = behavior_of(logs, n, cfg0, sched);
    lemma_certs_ok(logs, n, cfg0);
    lemma_ds_init_ok(logs, n, cfg0, sched);
    gc::theorem_compose::<RaftOrP>(raft_cfg(n, cfg0), logs, sched);
    assert(b[0] == ds_init(logs, n, cfg0));
    assert forall|k: int| #![trigger b[k]] 0 <= k < b.len() - 1 implies RaftDistributedNext(b[k], b[k + 1]) by {
        assert(gc::behavior_of::<RaftOrP>(raft_cfg(n, cfg0), logs, sched)[k] == b[k]);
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

// ---------------------------------------------------------------
// [A18-5] RaftOR as an instance of the run theorem
// ---------------------------------------------------------------

impl RunProtocol for RaftOrP {
    type Pkt = LRaftPacket;

    open spec fn consumed(cfg: RaftCfg, i: int, log: Seq<Entry>, k: int) -> Option<LRaftPacket> {
        if seg_recv(log, k) is Some { Option::Some(seg_pkt(log, k, i)) } else { Option::<LRaftPacket>::None }
    }
    open spec fn emits(cfg: RaftCfg, j: int, log: Seq<Entry>, k: int, p: LRaftPacket) -> bool {
        seg_pkts(j, cfg.n, log, k).contains(p)
    }
    open spec fn in_net(cfg: RaftCfg, ds: RaftDistributedState, p: LRaftPacket) -> bool {
        ds.network.contains(p)
    }
    open spec fn node_scope(cfg: RaftCfg, i: int, log: Seq<Entry>) -> bool { true }

    proof fn lemma_emits_in_net(cfg: RaftCfg, ds: RaftDistributedState, j: int, log: Seq<Entry>, k: int, p: LRaftPacket) {
    }

    proof fn lemma_in_net_kept(cfg: RaftCfg, ds: RaftDistributedState, j: int, log: Seq<Entry>, k: int, p: LRaftPacket) {
    }

    proof fn lemma_admits(cfg: RaftCfg, ds: RaftDistributedState, i: int, log: Seq<Entry>, k: int) {
    }
}

/// [A18-5] Cluster safety for every run: certified logs of a run in which every server runs one segment
/// at a time and every packet a segment consumed was emitted to its server by a segment that began
/// earlier (`ghost_log_run::run_ok`) have a schedule that runs every closed segment once, and the
/// distributed safety invariant holds after every step of it.
pub proof fn theorem_run_safety(logs: Seq<Seq<Entry>>, n: int, cfg0: Set<int>, stamp: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires
        certs_ok(logs, n, cfg0),
        gr::run_ok::<RaftOrP>(raft_cfg(n, cfg0), logs, stamp),
    ensures
        sched_ok(logs, n, cfg0, sched),
        causal(logs, n, cfg0, sched),
        forall|i: int| 0 <= i < n ==> #[trigger] count(sched, i, sched.len() as int) == nsegs(logs[i]),
        forall|k: int| 0 <= k <= sched.len() ==> RaftSafetyInvariant(#[trigger] ds_at(logs, n, cfg0, sched, k)),
{
    lemma_certs_ok(logs, n, cfg0);
    let sched = gr::theorem_run::<RaftOrP>(raft_cfg(n, cfg0), logs, stamp);
    assert forall|k: int| 0 <= k <= sched.len() implies RaftSafetyInvariant(#[trigger] ds_at(logs, n, cfg0, sched, k)) by {
        theorem_compose_safety(logs, n, cfg0, sched, k);
    }
    sched
}

} // verus!
