//! [B45, M5-4] The run of crashing raft-rs nodes, folded by hand: the fold, its invariant, and the induction
//! (docs/ghost-log/raftrs/b45.md §3d). Verification only: declared from `ports/mod.rs`.
//!
//! A schedule names, at each step, the node whose next event runs (`crash_fold::evs`). The fold applies the event
//! as a Raft⁺ step (`act_next`, `restart_next`). The invariant: the prefix is a clean Raft⁺ run; each node is in the
//! state before its next event; every state a node has passed in its current incarnation has RaftOR's facts
//! (`node_ok`, read at the run state where it was there); and a node between its persisted certificate and its cut
//! has durable length within the certificate's log. RaftOR's invariant at every state follows (M3).

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::ghost_log::{Entry as GEntry, RaftP, replay, init_state};
use crate::protocol::Raft::crash::{pre_at, terms_bounded, restart_global_ok};
use crate::protocol::Raft::ghost_log_compose as rc;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::RaftOR::subsumption::plus::{PlusState, PlusStep, plus_step_ok, durable_inv, plus_run, plus_clean, plus_init};
use crate::protocol::RaftOR::subsumption::plus_step::{sim_plus, theorem_subsumption_plus_safety};
use crate::protocol::RaftOR::refinement_proof::state_machine as OS;
use crate::protocol::RaftOR::refinement_proof::invariants as OI;
use crate::ports::raftrs_crash_fold::*;

verus! {

// ---------------------------------------------------------------
// The fold
// ---------------------------------------------------------------

pub open spec fn loaded_rs(s: LState) -> bool { s.conf_index > 0 || s.config != Set::<int>::empty() }

/// RaftOR's facts at a state a node was in.
pub open spec fn node_ok(s: LState, c: LConstants) -> bool {
    &&& terms_bounded(s)
    &&& s.commit_index <= s.log.len()
    &&& s.config.finite() && s.outgoing.finite()
    &&& (loaded_rs(s) ==> restart_global_ok(s, c))
}

/// Every state node `h` has passed in its current incarnation, up to the one before its event `e`, has them.
pub open spec fn passed_ok(h: Hist, c: LConstants, e: int) -> bool {
    forall|k2: int| 0 <= k2 <= pos_of(h, e).1 ==> node_ok(#[trigger] pre_at(h.incs[pos_of(h, e).0], k2), c)
}

/// The segment count up to incarnation `j`'s persisted certificate.
pub open spec fn kp_of(h: Hist, j: int) -> int { gc::nsegs::<RaftP>(h.incs[j].take(p_of(h, j))) }

/// Between its persisted certificate and its cut, a crashed incarnation's durable length lies within the
/// certificate's log.
pub open spec fn stretch_ok(h: Hist, e: int, d: int) -> bool {
    crashed(h, pos_of(h, e).0) && pos_of(h, e).1 >= kp_of(h, pos_of(h, e).0) ==> d <= p_view(h, pos_of(h, e).0).log.len()
}

pub open spec fn plus_init_state(n: int, cfg0: Set<int>) -> PlusState {
    PlusState { ds: rc::ds_init_c(n, cfg0), durable: Seq::new(n as nat, |j: int| 0int) }
}

pub open spec fn ev_next(hs: Seq<Hist>, n: int, cfg0: Set<int>, p: PlusState, i: int, e: int) -> PlusState {
    match evs(hs[i])[e] {
        Ev::Seg { j, k } => act_next(p, n, cfg0, i, hs[i].incs[j], k),
        Ev::Restart { j } => restart_next(p, hs[i], i, j),
    }
}

pub open spec fn ev_step(hs: Seq<Hist>, n: int, cfg0: Set<int>, p: PlusState, i: int, e: int) -> PlusStep {
    match evs(hs[i])[e] {
        Ev::Seg { j, k } => act_plus_step(p, n, cfg0, i, hs[i].incs[j], k),
        Ev::Restart { j } => restart_plus_step(hs[i], i, j),
    }
}

/// The state after the first `k` schedule steps.
pub open spec fn pst(hs: Seq<Hist>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int) -> PlusState
    decreases k,
{
    if k <= 0 {
        plus_init_state(n, cfg0)
    } else {
        ev_next(hs, n, cfg0, pst(hs, n, cfg0, sched, k - 1), sched[k - 1], gc::count(sched, sched[k - 1], k - 1))
    }
}

pub open spec fn psteps(hs: Seq<Hist>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int) -> Seq<PlusStep> {
    Seq::new(k as nat, |m: int| ev_step(hs, n, cfg0, pst(hs, n, cfg0, sched, m), sched[m], gc::count(sched, sched[m], m)))
}

pub open spec fn pbeh(hs: Seq<Hist>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int) -> Seq<PlusState> {
    Seq::new((k + 1) as nat, |m: int| pst(hs, n, cfg0, sched, m))
}

// ---------------------------------------------------------------
// The premises
// ---------------------------------------------------------------

/// Every node's history is valid, and a crashed incarnation's persisted certificate has loaded a configuration
/// (raft-rs loads it at construction, before any Ready: the bridge's).
pub open spec fn hists_ok(hs: Seq<Hist>, n: int, cfg0: Set<int>, u: Set<u64>) -> bool {
    &&& 0 < n <= u64::MAX as int
    &&& rc::cfg0_ok(n, cfg0)
    &&& hs.len() == n
    &&& forall|i: int| 0 <= i < n ==> hist_ok(#[trigger] hs[i], rc::cluster_c(n, cfg0, i), u)
    &&& forall|i: int, j: int| 0 <= i < n && 0 <= j < hs[i].cuts.len() ==> loaded_rs(#[trigger] p_view(hs[i], j))
}

/// Every step names a node with an event left.
pub open spec fn sched_ok(hs: Seq<Hist>, n: int, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() ==>
        0 <= #[trigger] sched[k] < n && gc::count(sched, sched[k], k) < evs(hs[sched[k]]).len()
}

/// The packet a message-triggered segment consumes is in the network when it runs.
pub open spec fn admitted(hs: Seq<Hist>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int) -> bool {
    let i = sched[k];
    let h = hs[i];
    let e = gc::count(sched, i, k);
    match evs(h)[e] {
        Ev::Seg { j, k: kk } => rc::seg_recv(h.incs[j], kk) is Some ==>
            pst(hs, n, cfg0, sched, k).ds.network.contains(rc::seg_pkt(h.incs[j], kk, i)),
        Ev::Restart { .. } => true,
    }
}

pub open spec fn causal(hs: Seq<Hist>, n: int, cfg0: Set<int>, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() ==> #[trigger] admitted(hs, n, cfg0, sched, k)
}

// ---------------------------------------------------------------
// The invariant
// ---------------------------------------------------------------

pub open spec fn fold_inv(hs: Seq<Hist>, n: int, cfg0: Set<int>, u: Set<u64>, sched: Seq<int>, k: int) -> bool {
    let p = pst(hs, n, cfg0, sched, k);
    &&& plus_run(pbeh(hs, n, cfg0, sched, k), psteps(hs, n, cfg0, sched, k))
    &&& plus_clean(psteps(hs, n, cfg0, sched, k))
    &&& rc::ds_inv(n, cfg0, p.ds)
    &&& durable_inv(p)
    &&& forall|i: int| 0 <= i < n ==> #[trigger] p.ds.server_states[i] == state_before(hs[i], gc::count(sched, i, k))
    &&& forall|i: int| 0 <= i < n ==> #[trigger] passed_ok(hs[i], rc::cluster_c(n, cfg0, i), gc::count(sched, i, k))
    &&& forall|i: int| 0 <= i < n ==> #[trigger] stretch_ok(hs[i], gc::count(sched, i, k), p.durable[i])
}

/// A node's first position is its first incarnation's start.
pub proof fn lemma_first_pos(h: Hist, c: LConstants, u: Set<u64>)
    requires hist_ok(h, c, u),
    ensures pos_of(h, 0) == (0int, 0int),
{
    lemma_own_bounds(h, c, u, 0);
    if evs(h).len() > 0 {
        assert(inc_evs(h, 0).len() > 0) by {
            if inc_evs(h, 0).len() == 0 {
                // no event in incarnation 0: it did not crash and ran nothing, so it is the only one
                assert(!crashed(h, 0));
                assert(h.incs.len() == 1);
                assert(evs(h) == evs_upto(h, 0) + inc_evs(h, 0));
            }
        }
        lemma_evs_at(h, 0, 0);
    } else {
        if crashed(h, 0) {
            lemma_evs_at(h, 0, nown(h, 0));
        }
        assert(h.incs.len() == 1);
    }
}

/// The fold's invariant holds at the start.
pub proof fn lemma_fold_init(hs: Seq<Hist>, n: int, cfg0: Set<int>, u: Set<u64>, sched: Seq<int>)
    requires hists_ok(hs, n, cfg0, u),
    ensures fold_inv(hs, n, cfg0, u, sched, 0),
{
    let p = pst(hs, n, cfg0, sched, 0);
    lemma_plus_init_ok(n, cfg0);
    assert(p == plus_init_state(n, cfg0));
    assert(plus_init(p));
    assert(pbeh(hs, n, cfg0, sched, 0) =~= seq![p]);
    assert(psteps(hs, n, cfg0, sched, 0) =~= Seq::<PlusStep>::empty());
    assert(plus_run(pbeh(hs, n, cfg0, sched, 0), psteps(hs, n, cfg0, sched, 0)));
    assert(plus_clean(psteps(hs, n, cfg0, sched, 0)));
    assert(rc::ds_inv(n, cfg0, p.ds));
    assert(durable_inv(p));
    assert forall|i: int| 0 <= i < n implies #[trigger] p.ds.server_states[i] == state_before(hs[i], gc::count(sched, i, 0)) by {
        lemma_fold_init_node(hs, n, cfg0, u, sched, i);
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] passed_ok(hs[i], rc::cluster_c(n, cfg0, i), gc::count(sched, i, 0)) by {
        lemma_fold_init_node(hs, n, cfg0, u, sched, i);
    }
    assert forall|i: int| 0 <= i < n implies #[trigger] stretch_ok(hs[i], gc::count(sched, i, 0), p.durable[i]) by {
        lemma_fold_init_node(hs, n, cfg0, u, sched, i);
    }
}

proof fn lemma_fold_init_node(hs: Seq<Hist>, n: int, cfg0: Set<int>, u: Set<u64>, sched: Seq<int>, i: int)
    requires hists_ok(hs, n, cfg0, u), 0 <= i < n,
    ensures ({
        let p = pst(hs, n, cfg0, sched, 0);
        &&& p.ds.server_states[i] == state_before(hs[i], gc::count(sched, i, 0))
        &&& passed_ok(hs[i], rc::cluster_c(n, cfg0, i), gc::count(sched, i, 0))
        &&& stretch_ok(hs[i], gc::count(sched, i, 0), p.durable[i])
    }),
{
    let p = pst(hs, n, cfg0, sched, 0);
    let h = hs[i];
    assert(hist_ok(h, rc::cluster_c(n, cfg0, i), u));
    lemma_first_pos(h, rc::cluster_c(n, cfg0, i), u);
    let l = h.incs[0];
    assert(l.take(0) =~= Seq::<GEntry>::empty());
    core_boundaries_zero(l);
    assert(pre_at(l, 0) == init_state());
    assert forall|k2: int| 0 <= k2 <= pos_of(h, 0).1 implies node_ok(#[trigger] pre_at(h.incs[pos_of(h, 0).0], k2), rc::cluster_c(n, cfg0, i)) by {
        assert(k2 == 0);
        assert(init_state().log =~= Seq::<LLogEntry>::empty());
    }
    assert(gc::count(sched, i, 0) == 0);
    assert(p.ds.server_states[i] == init_state());
}

proof fn core_boundaries_zero(l: Seq<GEntry>)
    ensures gc::seg_lo::<RaftP>(l, 0) == 0,
{
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<RaftP>(l);
}

} // verus!
