//! [A14 T6] The composition theorem, for any protocol: N per-node ghost-log certificates, run
//! under any schedule that respects the protocol's environment premise, form a behavior of the
//! protocol's distributed model.
//!
//! What is the same for every protocol, and lives here: the segments of a closed log (`seg_lo`,
//! `seg_hi`, `seg_pre_from`, `seg_post_from`, `seg_label`, `seg_sent`, `seg_trig`, with
//! `lemma_seg_facts`: a segment of a certified log is one action with a compatible label and routed
//! sends); the schedule (`count`, `sched_ok`); the fold of the segments into distributed states
//! (`ds_at`) and its invariant (`ds_props`: every node's component is its log replayed to the start
//! of the segment it runs next); the environment premise as a predicate over the fold (`causal`);
//! and the theorem (`theorem_compose`): every schedule step is one step of the distributed model.
//!
//! What a protocol supplies (`ComposeProtocol`): its cluster configuration and per-node constants
//! and initial state; its distributed state, with the node projection, its initial state, how one
//! segment of one node extends it (`dstep`: the node's new state, the packets, the history
//! variables) and its step relation (`dnext`); the part of the fold invariant that is its own
//! (`dinv`: well-formedness, network bounds); what the environment must guarantee before a
//! segment runs (`admits`: the consumed packet is in the network, in time); and the one lemma that
//! carries the protocol's reasoning: a certified segment whose premise the environment met is one
//! `dnext` step (`lemma_step`), with `lemma_init` for the initial state.
//!
//! The bodies come from Raft's composition (`Raft/ghost_log_compose.rs`, A4), generalized; Raft's
//! module is an instance of this one, and so is Kademlia's.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay_from, log_inv_from, refines_from, segment_refines_from,
    fully_closed, boundaries, close_label, sends_between, group_trigger, adjacent_boundaries, is_boundary, is_close,
    last_boundary, lemma_boundaries_basic, lemma_boundaries_closes, lemma_is_boundary_push, lemma_last_boundary_is_boundary,
    is_mark, lemma_replay_over_marks_from, lemma_replay_from_push_passive};
use crate::protocol::ghost_log_local::{LocalInv, wf, routed, segment_routed};

verus! {

// ---------------------------------------------------------------
// Per-node certificates
// ---------------------------------------------------------------

/// What a verified node certifies about its ghost log, from its initial state `s0`: every closed
/// segment is one action (`log_inv_from`), the log is fully closed at the boundary, every close is
/// justified by its trigger (`wf`), every send is routed (`routed`).
pub open spec fn node_cert_from<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, c: P::Consts) -> bool {
    &&& log_inv_from::<P>(s0, log, c)
    &&& fully_closed::<P>(log)
    &&& wf::<P>(log)
    &&& routed::<P>(log)
}

// ---------------------------------------------------------------
// Segments of a closed log
// ---------------------------------------------------------------

/// The number of closed segments.
pub open spec fn nsegs<P: LogProtocol>(log: Seq<Entry<P>>) -> int {
    boundaries::<P>(log).len() - 1
}

pub open spec fn seg_lo<P: LogProtocol>(log: Seq<Entry<P>>, k: int) -> int {
    boundaries::<P>(log)[k]
}

pub open spec fn seg_hi<P: LogProtocol>(log: Seq<Entry<P>>, k: int) -> int {
    boundaries::<P>(log)[k + 1]
}

pub open spec fn seg_label<P: LogProtocol>(log: Seq<Entry<P>>, k: int) -> P::Label {
    close_label::<P>(log[seg_hi::<P>(log, k) - 1])
}

pub open spec fn seg_pre_from<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>, k: int) -> P::State {
    replay_from::<P>(s0, log.take(seg_lo::<P>(log, k)))
}

pub open spec fn seg_post_from<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>, k: int) -> P::State {
    replay_from::<P>(s0, log.take(seg_hi::<P>(log, k)))
}

pub open spec fn seg_sent<P: LogProtocol>(log: Seq<Entry<P>>, k: int) -> Seq<P::Msg> {
    sends_between::<P>(log, seg_lo::<P>(log, k), seg_hi::<P>(log, k))
}

pub open spec fn seg_trig<P: LogProtocol>(log: Seq<Entry<P>>, k: int) -> Option<Entry<P>> {
    group_trigger::<P>(log, seg_hi::<P>(log, k) - 1)
}

/// Consecutive boundaries delimit a closed segment.
pub proof fn lemma_boundaries_adjacent<P: LogProtocol>(log: Seq<Entry<P>>, k: int)
    requires 0 <= k < nsegs::<P>(log),
    ensures
        adjacent_boundaries::<P>(log, seg_lo::<P>(log, k), seg_hi::<P>(log, k)),
        seg_lo::<P>(log, k) < seg_hi::<P>(log, k),
    decreases log.len(),
{
    lemma_boundaries_basic::<P>(log);
    let b = boundaries::<P>(log);
    if log.len() == 0 {
        assert(b =~= seq![0int]);
        assert(false);
    } else {
        let dl = log.drop_last();
        lemma_boundaries_basic::<P>(dl);
        let bd = boundaries::<P>(dl);
        if !is_close(log.last()) {
            assert(b == bd);
            lemma_boundaries_adjacent::<P>(dl, k);
            let lo = bd[k];
            let hi = bd[k + 1];
            assert(hi <= dl.len());
            assert(adjacent_boundaries::<P>(log, lo, hi)) by {
                assert(log =~= dl.push(log.last()));
                lemma_is_boundary_push::<P>(dl, log.last(), lo);
                assert(log[hi - 1] == dl[hi - 1]);
                assert forall|t: int| lo <= t < hi - 1 implies !is_close(#[trigger] log[t]) by {
                    assert(log[t] == dl[t]);
                }
            }
        } else {
            assert(b == bd.push(log.len() as int));
            if k + 1 < bd.len() {
                lemma_boundaries_adjacent::<P>(dl, k);
                let lo = bd[k];
                let hi = bd[k + 1];
                assert(b[k] == lo && b[k + 1] == hi);
                assert(hi <= dl.len());
                assert(adjacent_boundaries::<P>(log, lo, hi)) by {
                    assert(log =~= dl.push(log.last()));
                    lemma_is_boundary_push::<P>(dl, log.last(), lo);
                    assert(log[hi - 1] == dl[hi - 1]);
                    assert forall|t: int| lo <= t < hi - 1 implies !is_close(#[trigger] log[t]) by {
                        assert(log[t] == dl[t]);
                    }
                }
            } else {
                assert(k + 1 == bd.len());
                let lo = bd[k];
                let hi = log.len() as int;
                assert(b[k] == lo && b[k + 1] == hi);
                assert(log =~= dl.push(log.last()));
                assert(is_boundary::<P>(dl, lo)) by {
                    if lo == dl.len() as int { lemma_last_boundary_is_boundary::<P>(dl); assert(lo == last_boundary::<P>(dl)); }
                    else { assert(is_close(dl[lo - 1]) || lo == 0) by { lemma_boundaries_closes::<P>(dl); } }
                }
                lemma_is_boundary_push::<P>(dl, log.last(), lo);
                assert(adjacent_boundaries::<P>(log, lo, hi)) by {
                    assert forall|t: int| lo <= t < hi - 1 implies !is_close(#[trigger] log[t]) by {
                        assert(log[t] == dl[t]);
                    }
                }
            }
        }
    }
}

/// A segment of a certified log is one atomic action with a compatible label and routed sends.
pub proof fn lemma_seg_facts<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, c: P::Consts, k: int)
    requires node_cert_from::<P>(s0, log, c), 0 <= k < nsegs::<P>(log),
    ensures
        seg_lo::<P>(log, k) < seg_hi::<P>(log, k) <= log.len(),
        0 <= seg_lo::<P>(log, k),
        is_close(log[seg_hi::<P>(log, k) - 1]),
        P::action_holds(seg_label::<P>(log, k), seg_pre_from::<P>(s0, log, k), seg_post_from::<P>(s0, log, k), c, seg_sent::<P>(log, k)),
        P::label_compatible(seg_label::<P>(log, k), seg_trig::<P>(log, k)),
        forall|t: int| seg_lo::<P>(log, k) <= t < seg_hi::<P>(log, k) - 1 && (#[trigger] log[t]) is Send ==>
            P::dst_ok(seg_label::<P>(log, k), seg_trig::<P>(log, k), log[t]->Send_0),
{
    reveal(refines_from);
    lemma_boundaries_basic::<P>(log);
    lemma_boundaries_adjacent::<P>(log, k);
    let lo = seg_lo::<P>(log, k);
    let hi = seg_hi::<P>(log, k);
    assert(log.take(last_boundary::<P>(log)) =~= log);
    assert(refines_from::<P>(s0, log, c));
    assert(segment_refines_from::<P>(s0, log, lo, hi, c));
    assert(segment_routed::<P>(log, lo, hi));
}

// ---------------------------------------------------------------
// Schedules
// ---------------------------------------------------------------

/// How many of the first `k` schedule steps belong to node `i`: the index of the segment node `i`
/// runs at its next step.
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

/// A segment a node has run by step `k` ran at some earlier step.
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

// ---------------------------------------------------------------
// What a protocol supplies
// ---------------------------------------------------------------

/// A protocol with a distributed model its per-node logs compose into.
pub trait ComposeProtocol: LocalInv {
    /// The cluster's configuration (its size and whatever else every node is bound to).
    type Cfg;
    /// The distributed model's state.
    type DState;

    spec fn n(cfg: Self::Cfg) -> int;
    spec fn cfg_ok(cfg: Self::Cfg) -> bool;
    /// The constants of node `i`.
    spec fn consts(cfg: Self::Cfg, i: int) -> Self::Consts;
    /// The initial state of node `i` (what its log replays from).
    spec fn init_of(cfg: Self::Cfg, i: int) -> Self::State;

    /// Node `i`'s state in a distributed state.
    spec fn node_of(ds: Self::DState, i: int) -> Self::State;
    /// The distributed model's initial state.
    spec fn dinit(cfg: Self::Cfg) -> Self::DState;
    /// Node `i` runs segment `k` of its log: the node's new state, the packets it put on the
    /// network, the history variables.
    spec fn dstep(cfg: Self::Cfg, ds: Self::DState, i: int, log: Seq<Entry<Self>>, k: int) -> Self::DState;
    /// The distributed model's step relation.
    spec fn dnext(cfg: Self::Cfg, ds: Self::DState, ds_: Self::DState) -> bool;
    /// The protocol's part of the fold invariant (the node projection is the library's).
    spec fn dinv(cfg: Self::Cfg, ds: Self::DState) -> bool;
    /// What the environment guarantees before node `i` runs segment `k` from `ds`: the packet the
    /// segment consumes is in the network (in time, if the model is timed).
    spec fn admits(cfg: Self::Cfg, ds: Self::DState, i: int, log: Seq<Entry<Self>>, k: int) -> bool;

    proof fn lemma_init(cfg: Self::Cfg)
        requires Self::cfg_ok(cfg),
        ensures
            Self::dinv(cfg, Self::dinit(cfg)),
            forall|i: int| 0 <= i < Self::n(cfg) ==> #[trigger] Self::node_of(Self::dinit(cfg), i) == Self::init_of(cfg, i);

    /// A certified segment whose premise the environment met is one step of the model.
    proof fn lemma_step(cfg: Self::Cfg, ds: Self::DState, i: int, log: Seq<Entry<Self>>, k: int)
        requires
            Self::cfg_ok(cfg),
            Self::dinv(cfg, ds),
            0 <= i < Self::n(cfg),
            node_cert_from::<Self>(Self::init_of(cfg, i), log, Self::consts(cfg, i)),
            0 <= k < nsegs::<Self>(log),
            Self::node_of(ds, i) == seg_pre_from::<Self>(Self::init_of(cfg, i), log, k),
            Self::admits(cfg, ds, i, log, k),
        ensures
            Self::dinv(cfg, Self::dstep(cfg, ds, i, log, k)),
            Self::dnext(cfg, ds, Self::dstep(cfg, ds, i, log, k)),
            Self::node_of(Self::dstep(cfg, ds, i, log, k), i) == seg_post_from::<Self>(Self::init_of(cfg, i), log, k),
            forall|j: int| 0 <= j < Self::n(cfg) && j != i ==>
                #[trigger] Self::node_of(Self::dstep(cfg, ds, i, log, k), j) == Self::node_of(ds, j);
}

// ---------------------------------------------------------------
// The fold
// ---------------------------------------------------------------

pub open spec fn certs_ok<Q: ComposeProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>) -> bool {
    &&& Q::cfg_ok(cfg)
    &&& logs.len() == Q::n(cfg)
    &&& forall|i: int| 0 <= i < Q::n(cfg) ==> node_cert_from::<Q>(Q::init_of(cfg, i), #[trigger] logs[i], Q::consts(cfg, i))
}

/// Every step names a node that still has a segment to run.
pub open spec fn sched_ok<Q: ComposeProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() ==>
        0 <= #[trigger] sched[k] < Q::n(cfg) && count(sched, sched[k], k) < nsegs::<Q>(logs[sched[k]])
}

/// The distributed state after the first `k` schedule steps.
pub open spec fn ds_at<Q: ComposeProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>, k: int) -> Q::DState
    decreases k,
{
    if k <= 0 {
        Q::dinit(cfg)
    } else {
        Q::dstep(cfg, ds_at::<Q>(cfg, logs, sched, k - 1), sched[k - 1], logs[sched[k - 1]], count(sched, sched[k - 1], k - 1))
    }
}

pub open spec fn behavior_of<Q: ComposeProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>) -> Seq<Q::DState> {
    Seq::new((sched.len() + 1) as nat, |k: int| ds_at::<Q>(cfg, logs, sched, k))
}

/// The environment assumption: every scheduled segment is admitted by the state it runs from.
pub open spec fn causal<Q: ComposeProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() ==>
        Q::admits(cfg, ds_at::<Q>(cfg, logs, sched, k), #[trigger] sched[k], logs[sched[k]], count(sched, sched[k], k))
}

/// What the fold keeps: the protocol's invariant, and every node's component is its log replayed
/// to the start of the segment it runs next.
pub open spec fn ds_props<Q: ComposeProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>, k: int, ds: Q::DState) -> bool {
    &&& Q::dinv(cfg, ds)
    &&& forall|i: int| 0 <= i < Q::n(cfg) ==> #[trigger] count(sched, i, k) <= nsegs::<Q>(logs[i])
    &&& forall|i: int| 0 <= i < Q::n(cfg) ==>
            #[trigger] Q::node_of(ds, i) == replay_from::<Q>(Q::init_of(cfg, i), logs[i].take(seg_lo::<Q>(logs[i], count(sched, i, k))))
}

pub proof fn lemma_ds_init_props<Q: ComposeProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>)
    requires certs_ok::<Q>(cfg, logs),
    ensures ds_props::<Q>(cfg, logs, sched, 0, Q::dinit(cfg)),
{
    Q::lemma_init(cfg);
    let ds = Q::dinit(cfg);
    assert forall|i: int| 0 <= i < Q::n(cfg) implies #[trigger] count(sched, i, 0) <= nsegs::<Q>(logs[i]) by {
        lemma_boundaries_basic::<Q>(logs[i]);
    }
    assert forall|i: int| 0 <= i < Q::n(cfg) implies
        #[trigger] Q::node_of(ds, i) == replay_from::<Q>(Q::init_of(cfg, i), logs[i].take(seg_lo::<Q>(logs[i], count(sched, i, 0)))) by {
        lemma_boundaries_basic::<Q>(logs[i]);
        assert(logs[i].take(0) =~= Seq::<Entry<Q>>::empty());
    }
}

/// One schedule step is one step of the model, and keeps the fold's invariant.
pub proof fn lemma_ds_step_next<Q: ComposeProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>, k: int)
    requires
        certs_ok::<Q>(cfg, logs), sched_ok::<Q>(cfg, logs, sched), causal::<Q>(cfg, logs, sched),
        0 <= k < sched.len(),
        ds_props::<Q>(cfg, logs, sched, k, ds_at::<Q>(cfg, logs, sched, k)),
    ensures
        Q::dnext(cfg, ds_at::<Q>(cfg, logs, sched, k), ds_at::<Q>(cfg, logs, sched, k + 1)),
        ds_props::<Q>(cfg, logs, sched, k + 1, ds_at::<Q>(cfg, logs, sched, k + 1)),
{
    let ds = ds_at::<Q>(cfg, logs, sched, k);
    let i = sched[k];
    assert(0 <= sched[k] < Q::n(cfg) && count(sched, sched[k], k) < nsegs::<Q>(logs[sched[k]]));
    let seg = count(sched, i, k);
    lemma_count_nonneg(sched, i, k);
    let log = logs[i];
    let s0 = Q::init_of(cfg, i);
    let ds_ = ds_at::<Q>(cfg, logs, sched, k + 1);
    assert(ds_ == Q::dstep(cfg, ds, i, log, seg));
    assert(Q::admits(cfg, ds, i, log, seg));
    assert(node_cert_from::<Q>(s0, log, Q::consts(cfg, i)));
    Q::lemma_step(cfg, ds, i, log, seg);
    assert forall|j: int| 0 <= j < Q::n(cfg) implies #[trigger] count(sched, j, k + 1) <= nsegs::<Q>(logs[j]) by {
        if j == i {
            assert(count(sched, i, k + 1) == seg + 1);
        } else {
            assert(count(sched, j, k + 1) == count(sched, j, k));
        }
    }
    assert forall|j: int| 0 <= j < Q::n(cfg) implies
        #[trigger] Q::node_of(ds_, j) == replay_from::<Q>(Q::init_of(cfg, j), logs[j].take(seg_lo::<Q>(logs[j], count(sched, j, k + 1)))) by {
        if j == i {
            assert(count(sched, i, k + 1) == seg + 1);
            assert(seg_lo::<Q>(log, seg + 1) == seg_hi::<Q>(log, seg));
            assert(Q::node_of(ds_, i) == seg_post_from::<Q>(s0, log, seg));
        } else {
            assert(count(sched, j, k + 1) == count(sched, j, k));
            assert(Q::node_of(ds_, j) == Q::node_of(ds, j));
        }
    }
}

/// [TIO-5] The same step, with the environment's admission of this one segment in place of the whole schedule's: what
/// a run theorem needs when it proves `causal` along the schedule, one position at a time.
pub proof fn lemma_ds_step_at<Q: ComposeProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>, k: int)
    requires
        certs_ok::<Q>(cfg, logs), sched_ok::<Q>(cfg, logs, sched),
        0 <= k < sched.len(),
        ds_props::<Q>(cfg, logs, sched, k, ds_at::<Q>(cfg, logs, sched, k)),
        Q::admits(cfg, ds_at::<Q>(cfg, logs, sched, k), sched[k], logs[sched[k]], count(sched, sched[k], k)),
    ensures
        Q::dnext(cfg, ds_at::<Q>(cfg, logs, sched, k), ds_at::<Q>(cfg, logs, sched, k + 1)),
        ds_props::<Q>(cfg, logs, sched, k + 1, ds_at::<Q>(cfg, logs, sched, k + 1)),
{
    let ds = ds_at::<Q>(cfg, logs, sched, k);
    let i = sched[k];
    assert(0 <= sched[k] < Q::n(cfg) && count(sched, sched[k], k) < nsegs::<Q>(logs[sched[k]]));
    let seg = count(sched, i, k);
    lemma_count_nonneg(sched, i, k);
    let log = logs[i];
    let s0 = Q::init_of(cfg, i);
    let ds_ = ds_at::<Q>(cfg, logs, sched, k + 1);
    assert(ds_ == Q::dstep(cfg, ds, i, log, seg));
    assert(node_cert_from::<Q>(s0, log, Q::consts(cfg, i)));
    Q::lemma_step(cfg, ds, i, log, seg);
    assert forall|j: int| 0 <= j < Q::n(cfg) implies #[trigger] count(sched, j, k + 1) <= nsegs::<Q>(logs[j]) by {
        if j == i {
            assert(count(sched, i, k + 1) == seg + 1);
        } else {
            assert(count(sched, j, k + 1) == count(sched, j, k));
        }
    }
    assert forall|j: int| 0 <= j < Q::n(cfg) implies
        #[trigger] Q::node_of(ds_, j) == replay_from::<Q>(Q::init_of(cfg, j), logs[j].take(seg_lo::<Q>(logs[j], count(sched, j, k + 1)))) by {
        if j == i {
            assert(count(sched, i, k + 1) == seg + 1);
            assert(seg_lo::<Q>(log, seg + 1) == seg_hi::<Q>(log, seg));
            assert(Q::node_of(ds_, i) == seg_post_from::<Q>(s0, log, seg));
        } else {
            assert(count(sched, j, k + 1) == count(sched, j, k));
            assert(Q::node_of(ds_, j) == Q::node_of(ds, j));
        }
    }
}

pub proof fn lemma_ds_at_props<Q: ComposeProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>, k: int)
    requires
        certs_ok::<Q>(cfg, logs), sched_ok::<Q>(cfg, logs, sched), causal::<Q>(cfg, logs, sched),
        0 <= k <= sched.len(),
    ensures
        ds_props::<Q>(cfg, logs, sched, k, ds_at::<Q>(cfg, logs, sched, k)),
        k > 0 ==> Q::dnext(cfg, ds_at::<Q>(cfg, logs, sched, k - 1), ds_at::<Q>(cfg, logs, sched, k)),
    decreases k,
{
    if k == 0 {
        lemma_ds_init_props::<Q>(cfg, logs, sched);
    } else {
        lemma_ds_at_props::<Q>(cfg, logs, sched, k - 1);
        lemma_ds_step_next::<Q>(cfg, logs, sched, k - 1);
    }
}

/// THE COMPOSITION THEOREM: N certified ghost logs, interleaved by any schedule the environment
/// admits, form a behavior of the protocol's distributed model: the initial state, then one
/// `dnext` step per schedule entry, with the fold's invariant at every point.
pub proof fn theorem_compose<Q: ComposeProtocol>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>)
    requires certs_ok::<Q>(cfg, logs), sched_ok::<Q>(cfg, logs, sched), causal::<Q>(cfg, logs, sched),
    ensures
        behavior_of::<Q>(cfg, logs, sched).len() == sched.len() + 1,
        behavior_of::<Q>(cfg, logs, sched)[0] == Q::dinit(cfg),
        forall|k: int| #![trigger behavior_of::<Q>(cfg, logs, sched)[k]] 0 <= k < sched.len() ==>
            Q::dnext(cfg, behavior_of::<Q>(cfg, logs, sched)[k], behavior_of::<Q>(cfg, logs, sched)[k + 1]),
        forall|k: int| 0 <= k <= sched.len() ==> ds_props::<Q>(cfg, logs, sched, k, #[trigger] ds_at::<Q>(cfg, logs, sched, k)),
{
    let b = behavior_of::<Q>(cfg, logs, sched);
    assert forall|k: int| #![trigger b[k]] 0 <= k < sched.len() implies Q::dnext(cfg, b[k], b[k + 1]) by {
        lemma_ds_at_props::<Q>(cfg, logs, sched, k + 1);
        assert(b[k] == ds_at::<Q>(cfg, logs, sched, k));
        assert(b[k + 1] == ds_at::<Q>(cfg, logs, sched, k + 1));
    }
    assert forall|k: int| 0 <= k <= sched.len() implies ds_props::<Q>(cfg, logs, sched, k, #[trigger] ds_at::<Q>(cfg, logs, sched, k)) by {
        lemma_ds_at_props::<Q>(cfg, logs, sched, k);
    }
}

// ---------------------------------------------------------------
// [env 2026-10-16] Events: segments and environment marks
// ---------------------------------------------------------------

/// A protocol whose nodes' logs also carry environment events: marks a trusted hook records when a
/// component outside the verified region performs a step of the model (Timely's `RecvCap`, the
/// arrival of a data message at an operator, and `Deliver`, the parent's record on a scope input).
/// The composition schedules these marks as steps of their own: `estep` is the model's step,
/// `eadmits` what the state must satisfy for it (the environment premise: what a verified version of
/// that component would prove), and the lemma says an admitted environment step is one `dnext` that
/// moves no node's component. Marks that are not environment events (outputs, `Ready`, persistence)
/// stay passive: `is_env` is false of them.
pub trait ComposeProtocolEnv: ComposeProtocol {
    spec fn is_env(m: Self::Mark) -> bool;
    spec fn estep(cfg: Self::Cfg, ds: Self::DState, i: int, m: Self::Mark) -> Self::DState;
    spec fn eadmits(cfg: Self::Cfg, ds: Self::DState, i: int, m: Self::Mark) -> bool;
    proof fn lemma_estep(cfg: Self::Cfg, ds: Self::DState, i: int, m: Self::Mark)
        requires Self::cfg_ok(cfg), Self::dinv(cfg, ds), 0 <= i < Self::n(cfg), Self::is_env(m), Self::eadmits(cfg, ds, i, m),
        ensures
            Self::dinv(cfg, Self::estep(cfg, ds, i, m)),
            Self::dnext(cfg, ds, Self::estep(cfg, ds, i, m)),
            forall|j: int| 0 <= j < Self::n(cfg) ==> #[trigger] Self::node_of(Self::estep(cfg, ds, i, m), j) == Self::node_of(ds, j);
}

pub open spec fn is_env_mark<Q: ComposeProtocolEnv>(e: Entry<Q>) -> bool {
    is_mark::<Q>(e) && Q::is_env(crate::protocol::ghost_log_core::mark_of::<Q>(e))
}

/// An event record: a Close, or an environment mark.
pub open spec fn is_event<Q: ComposeProtocolEnv>(e: Entry<Q>) -> bool {
    is_close(e) || is_env_mark::<Q>(e)
}

/// The positions of the event records, in order.
pub open spec fn events<Q: ComposeProtocolEnv>(log: Seq<Entry<Q>>) -> Seq<int>
    decreases log.len(),
{
    if log.len() == 0 {
        Seq::<int>::empty()
    } else if is_event::<Q>(log.last()) {
        events::<Q>(log.drop_last()).push(log.len() - 1)
    } else {
        events::<Q>(log.drop_last())
    }
}

pub open spec fn nevents<Q: ComposeProtocolEnv>(log: Seq<Entry<Q>>) -> int { events::<Q>(log).len() as int }

pub open spec fn ev_pos<Q: ComposeProtocolEnv>(log: Seq<Entry<Q>>, k: int) -> int { events::<Q>(log)[k] }

pub open spec fn ev_is_close<Q: ComposeProtocolEnv>(log: Seq<Entry<Q>>, k: int) -> bool { is_close(log[ev_pos::<Q>(log, k)]) }

/// The segment a Close event closes: the segments closed before it.
pub open spec fn segno<Q: ComposeProtocolEnv>(log: Seq<Entry<Q>>, k: int) -> int {
    boundaries::<Q>(log.take(ev_pos::<Q>(log, k))).len() - 1
}

/// The mark of a mark event.
pub open spec fn ev_mark<Q: ComposeProtocolEnv>(log: Seq<Entry<Q>>, k: int) -> Q::Mark
    recommends is_mark::<Q>(log[ev_pos::<Q>(log, k)]),
{
    crate::protocol::ghost_log_core::mark_of::<Q>(log[ev_pos::<Q>(log, k)])
}

/// The position a node's component is replayed to before event `k`: a Close event's segment start, a
/// mark event's own position, the log's end once every event has run.
pub open spec fn ev_lo<Q: ComposeProtocolEnv>(log: Seq<Entry<Q>>, k: int) -> int {
    if k >= nevents::<Q>(log) {
        log.len() as int
    } else if ev_is_close::<Q>(log, k) {
        boundaries::<Q>(log.take(ev_pos::<Q>(log, k))).last()
    } else {
        ev_pos::<Q>(log, k)
    }
}

/// The position after event `k - 1` (0 before the first).
pub open spec fn prev_end<Q: ComposeProtocolEnv>(log: Seq<Entry<Q>>, k: int) -> int {
    if k <= 0 { 0int } else { ev_pos::<Q>(log, k - 1) + 1 }
}

/// Environment marks sit at closed points: the hook records one only between segments (the
/// certificate's extra condition for a protocol with environment events).
pub open spec fn env_ok<Q: ComposeProtocolEnv>(log: Seq<Entry<Q>>) -> bool {
    forall|q: int| 0 <= q < log.len() && is_env_mark::<Q>(#[trigger] log[q]) ==> fully_closed::<Q>(log.take(q))
}

// ---- structural facts about the event positions

/// `take(p + 1)` is `take(p)` with `log[p]` pushed.
pub proof fn lemma_take_push<Q: LogProtocol>(log: Seq<Entry<Q>>, p: int)
    requires 0 <= p < log.len(),
    ensures
        log.take(p + 1) == log.take(p).push(log[p]),
        log.take(p + 1).drop_last() == log.take(p),
        log.take(p + 1).last() == log[p],
        log.take(p + 1).len() == p + 1,
{
    assert(log.take(p + 1) =~= log.take(p).push(log[p]));
    assert(log.take(p).push(log[p]).drop_last() =~= log.take(p));
}

/// An element of a prefix is the element of the whole.
pub proof fn lemma_prefix_index(a: Seq<int>, b: Seq<int>, j: int)
    requires a.is_prefix_of(b), 0 <= j < a.len(),
    ensures a[j] == b[j],
{
    assert(a[j] == b.subrange(0, a.len() as int)[j]);
}

/// The bounds of an event's position and what stands there.
pub proof fn lemma_ev_bounds<Q: ComposeProtocolEnv>(log: Seq<Entry<Q>>, k: int)
    requires 0 <= k < nevents::<Q>(log),
    ensures 0 <= ev_pos::<Q>(log, k) < log.len(), is_event::<Q>(log[ev_pos::<Q>(log, k)]),
{
    lemma_events_basic::<Q>(log);
}

pub proof fn lemma_events_basic<Q: ComposeProtocolEnv>(log: Seq<Entry<Q>>)
    ensures
        forall|k: int| 0 <= k < nevents::<Q>(log) ==> 0 <= #[trigger] ev_pos::<Q>(log, k) < log.len() && is_event::<Q>(log[ev_pos::<Q>(log, k)]),
        forall|k: int| 0 <= k < nevents::<Q>(log) - 1 ==> #[trigger] ev_pos::<Q>(log, k) < ev_pos::<Q>(log, k + 1),
        forall|t: int| 0 <= t < log.len() && is_event::<Q>(#[trigger] log[t]) ==> exists|k: int| 0 <= k < nevents::<Q>(log) && #[trigger] ev_pos::<Q>(log, k) == t,
    decreases log.len(),
{
    if log.len() > 0 {
        let dl = log.drop_last();
        lemma_events_basic::<Q>(dl);
        let ed = events::<Q>(dl);
        let e = events::<Q>(log);
        assert forall|k: int| 0 <= k < ed.len() implies #[trigger] ev_pos::<Q>(log, k) == ed[k] by {}
        assert forall|k: int| 0 <= k < nevents::<Q>(log) implies 0 <= #[trigger] ev_pos::<Q>(log, k) < log.len() && is_event::<Q>(log[ev_pos::<Q>(log, k)]) by {
            if k < ed.len() {
                assert(ev_pos::<Q>(dl, k) == ed[k]);
                assert(log[ed[k]] == dl[ed[k]]);
            }
        }
        assert forall|k: int| 0 <= k < nevents::<Q>(log) - 1 implies #[trigger] ev_pos::<Q>(log, k) < ev_pos::<Q>(log, k + 1) by {
            if k + 1 < ed.len() {
                assert(ev_pos::<Q>(dl, k) < ev_pos::<Q>(dl, k + 1));
            } else {
                // the new event, at len - 1, after every event of dl
                assert(ev_pos::<Q>(dl, k) < dl.len());
                assert(ev_pos::<Q>(log, k + 1) == log.len() - 1);
            }
        }
        assert forall|t: int| 0 <= t < log.len() && is_event::<Q>(#[trigger] log[t]) implies exists|k: int| 0 <= k < nevents::<Q>(log) && #[trigger] ev_pos::<Q>(log, k) == t by {
            if t < log.len() - 1 {
                assert(dl[t] == log[t]);
                let k = choose|k: int| 0 <= k < nevents::<Q>(dl) && #[trigger] ev_pos::<Q>(dl, k) == t;
                assert(ev_pos::<Q>(log, k) == t);
            } else {
                assert(ev_pos::<Q>(log, e.len() - 1) == t);
            }
        }
    }
}

/// Event positions increase with the index.
pub proof fn lemma_events_increasing<Q: ComposeProtocolEnv>(log: Seq<Entry<Q>>, m: int, k: int)
    requires 0 <= m < k < nevents::<Q>(log),
    ensures ev_pos::<Q>(log, m) < ev_pos::<Q>(log, k),
    decreases k - m,
{
    lemma_events_basic::<Q>(log);
    if m + 1 < k { lemma_events_increasing::<Q>(log, m + 1, k); }
}

/// No event record lies strictly between consecutive events, before the first, or after the last.
pub proof fn lemma_events_gap<Q: ComposeProtocolEnv>(log: Seq<Entry<Q>>, k: int, t: int)
    requires 0 <= k <= nevents::<Q>(log), prev_end::<Q>(log, k) <= t < log.len(),
        k < nevents::<Q>(log) ==> t < ev_pos::<Q>(log, k),
    ensures !is_event::<Q>(log[t]),
{
    lemma_events_basic::<Q>(log);
    if is_event::<Q>(log[t]) {
        let m = choose|m: int| 0 <= m < nevents::<Q>(log) && #[trigger] ev_pos::<Q>(log, m) == t;
        if m < k { if m < k - 1 { lemma_events_increasing::<Q>(log, m, k - 1); } assert(false); }
        else { if m > k { lemma_events_increasing::<Q>(log, k, m); } assert(false); }
    }
}

/// The boundaries of a prefix are a prefix of the boundaries.
pub proof fn lemma_boundaries_take<Q: LogProtocol>(log: Seq<Entry<Q>>, q: int)
    requires 0 <= q <= log.len(),
    ensures boundaries::<Q>(log.take(q)).is_prefix_of(boundaries::<Q>(log)),
    decreases log.len(),
{
    if q == log.len() {
        assert(log.take(q) =~= log);
        assert(boundaries::<Q>(log) =~= boundaries::<Q>(log).subrange(0, boundaries::<Q>(log).len() as int));
    } else {
        let dl = log.drop_last();
        assert(log.take(q) =~= dl.take(q));
        lemma_boundaries_take::<Q>(dl, q);
        let bq = boundaries::<Q>(dl.take(q));
        let bd = boundaries::<Q>(dl);
        let b = boundaries::<Q>(log);
        if is_close(log.last()) {
            assert(b == bd.push(log.len() as int));
        } else {
            assert(b == bd);
        }
        assert(bq =~= b.subrange(0, bq.len() as int));
    }
}

/// With the last Close before `q` at `p`, the prefix's last boundary is `p + 1`.
pub proof fn lemma_boundaries_last_close<Q: LogProtocol>(log: Seq<Entry<Q>>, q: int, p: int)
    requires 0 <= p < q <= log.len(), is_close(log[p]), forall|t: int| p < t < q ==> !is_close(#[trigger] log[t]),
    ensures boundaries::<Q>(log.take(q)).last() == p + 1, boundaries::<Q>(log.take(q)).len() >= 2,
    decreases q,
{
    if q == p + 1 {
        lemma_take_push::<Q>(log, p);
        lemma_boundaries_basic::<Q>(log.take(p));
        assert(boundaries::<Q>(log.take(q)) == boundaries::<Q>(log.take(p)).push(p + 1));
    } else {
        lemma_boundaries_last_close::<Q>(log, q - 1, p);
        lemma_take_push::<Q>(log, q - 1);
        assert(!is_close(log[q - 1]));
        assert(boundaries::<Q>(log.take(q)) == boundaries::<Q>(log.take(q - 1)));
    }
}

/// With no Close before `q`, the prefix has the one boundary 0.
pub proof fn lemma_boundaries_no_close<Q: LogProtocol>(log: Seq<Entry<Q>>, q: int)
    requires 0 <= q <= log.len(), forall|t: int| 0 <= t < q ==> !is_close(#[trigger] log[t]),
    ensures boundaries::<Q>(log.take(q)) =~= seq![0int],
    decreases q,
{
    if q == 0 {
        assert(log.take(0) =~= Seq::<Entry<Q>>::empty());
    } else {
        lemma_boundaries_no_close::<Q>(log, q - 1);
        lemma_take_push::<Q>(log, q - 1);
        assert(!is_close(log[q - 1]));
        assert(boundaries::<Q>(log.take(q)) == boundaries::<Q>(log.take(q - 1)));
    }
}

/// A Close event is a segment of the log: its number is below `nsegs`, its segment ends right after
/// the Close and starts at `ev_lo`.
pub proof fn lemma_close_event_segment<Q: ComposeProtocolEnv>(log: Seq<Entry<Q>>, k: int)
    requires 0 <= k < nevents::<Q>(log), ev_is_close::<Q>(log, k),
    ensures
        0 <= segno::<Q>(log, k) < nsegs::<Q>(log),
        seg_hi::<Q>(log, segno::<Q>(log, k)) == ev_pos::<Q>(log, k) + 1,
        seg_lo::<Q>(log, segno::<Q>(log, k)) == ev_lo::<Q>(log, k),
{
    lemma_ev_bounds::<Q>(log, k);
    let p = ev_pos::<Q>(log, k);
    let bp = boundaries::<Q>(log.take(p));
    lemma_boundaries_basic::<Q>(log.take(p));
    let j = bp.len() - 1;
    lemma_take_push::<Q>(log, p);
    assert(boundaries::<Q>(log.take(p + 1)) == bp.push(p + 1));
    lemma_boundaries_take::<Q>(log, p + 1);
    let b = boundaries::<Q>(log);
    assert(bp.push(p + 1).is_prefix_of(b));
    lemma_prefix_index(bp.push(p + 1), b, j);
    lemma_prefix_index(bp.push(p + 1), b, j + 1);
    assert(b[j] == bp[j] && b[j + 1] == p + 1);
    assert(j + 1 < b.len());
}

/// The prefix before event `k` (or the whole log past the last event) is closed and holds no Close
/// after the previous event's end.
proof fn lemma_ev_frame<Q: ComposeProtocolEnv>(log: Seq<Entry<Q>>, k: int) -> (q: int)
    requires fully_closed::<Q>(log), env_ok::<Q>(log), 0 <= k <= nevents::<Q>(log),
    ensures
        q == (if k < nevents::<Q>(log) { ev_pos::<Q>(log, k) } else { log.len() as int }),
        0 <= prev_end::<Q>(log, k) <= q <= log.len(),
        !(k < nevents::<Q>(log) && ev_is_close::<Q>(log, k)) ==> fully_closed::<Q>(log.take(q)),
        forall|t: int| prev_end::<Q>(log, k) <= t < q ==> !is_close(#[trigger] log[t]),
        k < nevents::<Q>(log) && !ev_is_close::<Q>(log, k) ==> is_env_mark::<Q>(log[q]),
        k > 0 ==> 0 <= ev_pos::<Q>(log, k - 1) < log.len(),
{
    let q: int = if k < nevents::<Q>(log) { ev_pos::<Q>(log, k) } else { log.len() as int };
    if k < nevents::<Q>(log) { lemma_ev_bounds::<Q>(log, k); }
    if k > 0 { lemma_ev_bounds::<Q>(log, k - 1); if k < nevents::<Q>(log) { lemma_events_increasing::<Q>(log, k - 1, k); } }
    if k < nevents::<Q>(log) {
        if !ev_is_close::<Q>(log, k) { assert(is_env_mark::<Q>(log[q])); assert(fully_closed::<Q>(log.take(q))); }
    } else { assert(log.take(q) =~= log); }
    assert forall|t: int| prev_end::<Q>(log, k) <= t < q implies !is_close(#[trigger] log[t]) by { lemma_events_gap::<Q>(log, k, t); }
    q
}

/// Between the end of event `k - 1` and the start of event `k` the log holds marks only (on a
/// closed log whose environment marks sit at closed points), so the replay is the same at both.
pub proof fn lemma_ev_state<Q: ComposeProtocolEnv>(s0: Q::State, log: Seq<Entry<Q>>, k: int)
    requires fully_closed::<Q>(log), env_ok::<Q>(log), 0 <= k <= nevents::<Q>(log),
    ensures replay_from::<Q>(s0, log.take(ev_lo::<Q>(log, k))) == replay_from::<Q>(s0, log.take(prev_end::<Q>(log, k))),
{
    if k == 0 {
        lemma_ev_state_first::<Q>(s0, log);
    } else if ev_is_close::<Q>(log, k - 1) {
        lemma_ev_state_close_before::<Q>(s0, log, k);
    } else {
        lemma_ev_state_mark_before::<Q>(s0, log, k);
    }
}

/// `lemma_ev_state` for the first event: nothing but marks before it.
proof fn lemma_ev_state_first<Q: ComposeProtocolEnv>(s0: Q::State, log: Seq<Entry<Q>>)
    requires fully_closed::<Q>(log), env_ok::<Q>(log),
    ensures replay_from::<Q>(s0, log.take(ev_lo::<Q>(log, 0))) == replay_from::<Q>(s0, log.take(0)),
{
    let q = lemma_ev_frame::<Q>(log, 0);
    lemma_boundaries_no_close::<Q>(log, q);
    if 0 < nevents::<Q>(log) && ev_is_close::<Q>(log, 0) {
        assert(ev_lo::<Q>(log, 0) == 0);
    } else {
        // a mark event, or no event: the closed prefix take(q) has the one boundary 0, so [0, q) are marks
        let lq = log.take(q);
        lemma_boundaries_basic::<Q>(lq);
        assert(boundaries::<Q>(lq).last() == 0);
        assert(last_boundary::<Q>(lq) == q);
        assert forall|t: int| 0 <= t < q implies is_mark(#[trigger] log[t]) by { assert(lq[t] == log[t]); }
        lemma_replay_over_marks_from::<Q>(s0, log, 0, q);
        assert(ev_lo::<Q>(log, 0) == q);
    }
}

/// `lemma_ev_state` when event `k - 1` is a Close at `pp`: the next segment starts at `pp + 1`, or
/// the entries from `pp + 1` to the mark (or the end) are marks.
proof fn lemma_ev_state_close_before<Q: ComposeProtocolEnv>(s0: Q::State, log: Seq<Entry<Q>>, k: int)
    requires fully_closed::<Q>(log), env_ok::<Q>(log), 1 <= k <= nevents::<Q>(log), ev_is_close::<Q>(log, k - 1),
    ensures replay_from::<Q>(s0, log.take(ev_lo::<Q>(log, k))) == replay_from::<Q>(s0, log.take(prev_end::<Q>(log, k))),
{
    let q = lemma_ev_frame::<Q>(log, k);
    let pp = ev_pos::<Q>(log, k - 1);
    let a = pp + 1;
    assert(is_close(log[pp]));
    lemma_boundaries_last_close::<Q>(log, q, pp);
    if k < nevents::<Q>(log) && ev_is_close::<Q>(log, k) {
        // consecutive Closes: the segment starts right after the previous one
        assert(ev_lo::<Q>(log, k) == a);
    } else {
        let lq = log.take(q);
        lemma_boundaries_basic::<Q>(lq);
        assert(last_boundary::<Q>(lq) == q);
        assert(boundaries::<Q>(lq).last() == a);
        assert forall|t: int| a <= t < q implies is_mark(#[trigger] log[t]) by { assert(lq[t] == log[t]); }
        lemma_replay_over_marks_from::<Q>(s0, log, a, q);
        assert(ev_lo::<Q>(log, k) == q);
    }
}

/// `lemma_ev_state` when event `k - 1` is a mark: the entries from the segment start before it up to
/// `q` are marks, so the replay at the segment start, at the mark's end and at `ev_lo(k)` agree.
proof fn lemma_ev_state_mark_before<Q: ComposeProtocolEnv>(s0: Q::State, log: Seq<Entry<Q>>, k: int)
    requires fully_closed::<Q>(log), env_ok::<Q>(log), 1 <= k <= nevents::<Q>(log), !ev_is_close::<Q>(log, k - 1),
    ensures replay_from::<Q>(s0, log.take(ev_lo::<Q>(log, k))) == replay_from::<Q>(s0, log.take(prev_end::<Q>(log, k))),
{
    let q = lemma_ev_frame::<Q>(log, k);
    lemma_ev_bounds::<Q>(log, k - 1);
    let pp = ev_pos::<Q>(log, k - 1);
    let a = pp + 1;
    assert(is_env_mark::<Q>(log[pp]));
    assert(fully_closed::<Q>(log.take(pp)));
    // the prefix before pp is closed: from its last boundary up to pp, marks
    let lpp = log.take(pp);
    lemma_boundaries_basic::<Q>(lpp);
    let lb = boundaries::<Q>(lpp).last();
    assert(last_boundary::<Q>(lpp) == pp);
    assert(0 <= lb <= pp);
    assert forall|t: int| lb <= t < pp implies is_mark(#[trigger] log[t]) by { assert(lpp[t] == log[t]); }
    assert(is_mark(log[pp]));
    // no Close in [lb, q)
    assert forall|t: int| lb <= t < q implies !is_close(#[trigger] log[t]) by {
        if t <= pp { assert(is_mark(log[t])); }
    }
    // so take(q)'s last boundary is lb too
    lemma_boundaries_closes::<Q>(lpp);
    if lb == 0 {
        lemma_boundaries_no_close::<Q>(log, q);
    } else {
        assert(is_close(lpp[lb - 1]));
        assert(log[lb - 1] == lpp[lb - 1]);
        lemma_boundaries_last_close::<Q>(log, q, lb - 1);
    }
    assert(boundaries::<Q>(log.take(q)).last() == lb);
    if k < nevents::<Q>(log) && ev_is_close::<Q>(log, k) {
        assert(ev_lo::<Q>(log, k) == lb);
        lemma_replay_over_marks_from::<Q>(s0, log, lb, a);
    } else {
        let lq = log.take(q);
        lemma_boundaries_basic::<Q>(lq);
        assert(last_boundary::<Q>(lq) == q);
        assert forall|t: int| a <= t < q implies is_mark(#[trigger] log[t]) by { assert(lq[t] == log[t]); }
        lemma_replay_over_marks_from::<Q>(s0, log, a, q);
        assert(ev_lo::<Q>(log, k) == q);
    }
}

// ---- the fold over events

/// A certificate with environment marks: the node's certificate, and its marks at closed points.
pub open spec fn certs_ok_env<Q: ComposeProtocolEnv>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>) -> bool {
    &&& certs_ok::<Q>(cfg, logs)
    &&& forall|i: int| 0 <= i < Q::n(cfg) ==> env_ok::<Q>(#[trigger] logs[i])
}

/// Every step names a node that still has an event to run.
pub open spec fn sched_ok_env<Q: ComposeProtocolEnv>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() ==>
        0 <= #[trigger] sched[k] < Q::n(cfg) && count(sched, sched[k], k) < nevents::<Q>(logs[sched[k]])
}

/// Node `i` runs its event `k`: a segment through `dstep`, an environment mark through `estep`.
pub open spec fn dstep_env<Q: ComposeProtocolEnv>(cfg: Q::Cfg, ds: Q::DState, i: int, log: Seq<Entry<Q>>, k: int) -> Q::DState {
    if ev_is_close::<Q>(log, k) { Q::dstep(cfg, ds, i, log, segno::<Q>(log, k)) } else { Q::estep(cfg, ds, i, ev_mark::<Q>(log, k)) }
}

pub open spec fn admits_env<Q: ComposeProtocolEnv>(cfg: Q::Cfg, ds: Q::DState, i: int, log: Seq<Entry<Q>>, k: int) -> bool {
    if ev_is_close::<Q>(log, k) { Q::admits(cfg, ds, i, log, segno::<Q>(log, k)) } else { Q::eadmits(cfg, ds, i, ev_mark::<Q>(log, k)) }
}

pub open spec fn ds_at_env<Q: ComposeProtocolEnv>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>, k: int) -> Q::DState
    decreases k,
{
    if k <= 0 {
        Q::dinit(cfg)
    } else {
        dstep_env::<Q>(cfg, ds_at_env::<Q>(cfg, logs, sched, k - 1), sched[k - 1], logs[sched[k - 1]], count(sched, sched[k - 1], k - 1))
    }
}

pub open spec fn behavior_of_env<Q: ComposeProtocolEnv>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>) -> Seq<Q::DState> {
    Seq::new((sched.len() + 1) as nat, |k: int| ds_at_env::<Q>(cfg, logs, sched, k))
}

/// The environment assumption: every scheduled event is admitted by the state it runs from.
pub open spec fn causal_env<Q: ComposeProtocolEnv>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() ==>
        admits_env::<Q>(cfg, ds_at_env::<Q>(cfg, logs, sched, k), #[trigger] sched[k], logs[sched[k]], count(sched, sched[k], k))
}

pub open spec fn ds_props_env<Q: ComposeProtocolEnv>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>, k: int, ds: Q::DState) -> bool {
    &&& Q::dinv(cfg, ds)
    &&& forall|i: int| 0 <= i < Q::n(cfg) ==> #[trigger] count(sched, i, k) <= nevents::<Q>(logs[i])
    &&& forall|i: int| 0 <= i < Q::n(cfg) ==>
            #[trigger] Q::node_of(ds, i) == replay_from::<Q>(Q::init_of(cfg, i), logs[i].take(ev_lo::<Q>(logs[i], count(sched, i, k))))
}

pub proof fn lemma_ds_init_props_env<Q: ComposeProtocolEnv>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>)
    requires certs_ok_env::<Q>(cfg, logs),
    ensures ds_props_env::<Q>(cfg, logs, sched, 0, Q::dinit(cfg)),
{
    Q::lemma_init(cfg);
    let ds = Q::dinit(cfg);
    assert forall|i: int| 0 <= i < Q::n(cfg) implies
        #[trigger] Q::node_of(ds, i) == replay_from::<Q>(Q::init_of(cfg, i), logs[i].take(ev_lo::<Q>(logs[i], count(sched, i, 0)))) by {
        assert(count(sched, i, 0) == 0);
        lemma_ev_state::<Q>(Q::init_of(cfg, i), logs[i], 0);
        assert(logs[i].take(0) =~= Seq::<Entry<Q>>::empty());
    }
}

/// One schedule step is one step of the model, and keeps the fold's invariant.
pub proof fn lemma_ds_step_next_env<Q: ComposeProtocolEnv>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>, k: int)
    requires
        certs_ok_env::<Q>(cfg, logs), sched_ok_env::<Q>(cfg, logs, sched), causal_env::<Q>(cfg, logs, sched),
        0 <= k < sched.len(),
        ds_props_env::<Q>(cfg, logs, sched, k, ds_at_env::<Q>(cfg, logs, sched, k)),
    ensures
        Q::dnext(cfg, ds_at_env::<Q>(cfg, logs, sched, k), ds_at_env::<Q>(cfg, logs, sched, k + 1)),
        ds_props_env::<Q>(cfg, logs, sched, k + 1, ds_at_env::<Q>(cfg, logs, sched, k + 1)),
{
    let ds = ds_at_env::<Q>(cfg, logs, sched, k);
    let i = sched[k];
    assert(0 <= sched[k] < Q::n(cfg) && count(sched, sched[k], k) < nevents::<Q>(logs[sched[k]]));
    let ev = count(sched, i, k);
    lemma_count_nonneg(sched, i, k);
    let log = logs[i];
    let s0 = Q::init_of(cfg, i);
    let ds_ = ds_at_env::<Q>(cfg, logs, sched, k + 1);
    assert(ds_ == dstep_env::<Q>(cfg, ds, i, log, ev));
    assert(admits_env::<Q>(cfg, ds, i, log, ev));
    assert(node_cert_from::<Q>(s0, log, Q::consts(cfg, i)));
    lemma_events_basic::<Q>(log);
    let p = ev_pos::<Q>(log, ev);
    lemma_ev_state::<Q>(s0, log, ev + 1);
    assert(prev_end::<Q>(log, ev + 1) == p + 1);
    if ev_is_close::<Q>(log, ev) {
        lemma_close_event_segment::<Q>(log, ev);
        let j = segno::<Q>(log, ev);
        assert(Q::node_of(ds, i) == seg_pre_from::<Q>(s0, log, j));
        Q::lemma_step(cfg, ds, i, log, j);
        assert(Q::node_of(ds_, i) == seg_post_from::<Q>(s0, log, j));
        assert(seg_post_from::<Q>(s0, log, j) == replay_from::<Q>(s0, log.take(p + 1)));
    } else {
        let m = ev_mark::<Q>(log, ev);
        assert(Q::is_env(m));
        Q::lemma_estep(cfg, ds, i, m);
        assert(Q::node_of(ds_, i) == Q::node_of(ds, i));
        assert(log.take(p + 1) =~= log.take(p).push(log[p]));
        lemma_replay_from_push_passive::<Q>(s0, log.take(p), log[p]);
        assert(ev_lo::<Q>(log, ev) == p);
    }
    assert forall|j: int| 0 <= j < Q::n(cfg) implies #[trigger] count(sched, j, k + 1) <= nevents::<Q>(logs[j]) by {
        if j == i { assert(count(sched, i, k + 1) == ev + 1); } else { assert(count(sched, j, k + 1) == count(sched, j, k)); }
    }
    assert forall|j: int| 0 <= j < Q::n(cfg) implies
        #[trigger] Q::node_of(ds_, j) == replay_from::<Q>(Q::init_of(cfg, j), logs[j].take(ev_lo::<Q>(logs[j], count(sched, j, k + 1)))) by {
        if j == i {
            assert(count(sched, i, k + 1) == ev + 1);
        } else {
            assert(count(sched, j, k + 1) == count(sched, j, k));
            assert(Q::node_of(ds_, j) == Q::node_of(ds, j));
        }
    }
}

pub proof fn lemma_ds_at_props_env<Q: ComposeProtocolEnv>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>, k: int)
    requires
        certs_ok_env::<Q>(cfg, logs), sched_ok_env::<Q>(cfg, logs, sched), causal_env::<Q>(cfg, logs, sched),
        0 <= k <= sched.len(),
    ensures
        ds_props_env::<Q>(cfg, logs, sched, k, ds_at_env::<Q>(cfg, logs, sched, k)),
        k > 0 ==> Q::dnext(cfg, ds_at_env::<Q>(cfg, logs, sched, k - 1), ds_at_env::<Q>(cfg, logs, sched, k)),
    decreases k,
{
    if k == 0 {
        lemma_ds_init_props_env::<Q>(cfg, logs, sched);
    } else {
        lemma_ds_at_props_env::<Q>(cfg, logs, sched, k - 1);
        lemma_ds_step_next_env::<Q>(cfg, logs, sched, k - 1);
    }
}

/// THE COMPOSITION THEOREM WITH ENVIRONMENT EVENTS: N certified ghost logs whose environment marks
/// sit at closed points, interleaved by any schedule of their events the environment admits, form a
/// behavior of the protocol's distributed model.
pub proof fn theorem_compose_env<Q: ComposeProtocolEnv>(cfg: Q::Cfg, logs: Seq<Seq<Entry<Q>>>, sched: Seq<int>)
    requires certs_ok_env::<Q>(cfg, logs), sched_ok_env::<Q>(cfg, logs, sched), causal_env::<Q>(cfg, logs, sched),
    ensures
        behavior_of_env::<Q>(cfg, logs, sched).len() == sched.len() + 1,
        behavior_of_env::<Q>(cfg, logs, sched)[0] == Q::dinit(cfg),
        forall|k: int| #![trigger behavior_of_env::<Q>(cfg, logs, sched)[k]] 0 <= k < sched.len() ==>
            Q::dnext(cfg, behavior_of_env::<Q>(cfg, logs, sched)[k], behavior_of_env::<Q>(cfg, logs, sched)[k + 1]),
        forall|k: int| 0 <= k <= sched.len() ==> ds_props_env::<Q>(cfg, logs, sched, k, #[trigger] ds_at_env::<Q>(cfg, logs, sched, k)),
{
    let b = behavior_of_env::<Q>(cfg, logs, sched);
    assert forall|k: int| #![trigger b[k]] 0 <= k < sched.len() implies Q::dnext(cfg, b[k], b[k + 1]) by {
        lemma_ds_at_props_env::<Q>(cfg, logs, sched, k + 1);
        assert(b[k] == ds_at_env::<Q>(cfg, logs, sched, k));
        assert(b[k + 1] == ds_at_env::<Q>(cfg, logs, sched, k + 1));
    }
    assert forall|k: int| 0 <= k <= sched.len() implies ds_props_env::<Q>(cfg, logs, sched, k, #[trigger] ds_at_env::<Q>(cfg, logs, sched, k)) by {
        lemma_ds_at_props_env::<Q>(cfg, logs, sched, k);
    }
}

} // verus!
