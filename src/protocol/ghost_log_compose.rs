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
    last_boundary, lemma_boundaries_basic, lemma_boundaries_closes, lemma_is_boundary_push, lemma_last_boundary_is_boundary};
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

} // verus!
