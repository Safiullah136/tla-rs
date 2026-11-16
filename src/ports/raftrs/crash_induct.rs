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
use crate::ports::raftrs_crash_run::{lemma_flush_bound, lemma_stretch, lemma_cert_at_closed, lemma_closed_pos,
    lemma_kpos_mono, lemma_seg_lo_closed, cut_ok, restarted};
use crate::protocol::ghost_log_core as core;
use crate::protocol::ghost_log_run as gr;
use crate::protocol::Raft::crash::{lemma_range_monotone, lemma_chain, campaigning};
use crate::protocol::Raft::refinement_proof::step_kinds as SK;
use crate::protocol::Raft::raft as RA;
use crate::protocol::RaftOR::subsumption::plus::{act_ok, durable_after};
use crate::protocol::RaftOR::subsumption::plus_facts::{lemma_plus_terms_bounded, lemma_plus_restart_global,
    lemma_plus_configs_finite, lemma_plus_commit_bounded};
use crate::protocol::RaftOR::subsumption::map::lifted;
use crate::protocol::RaftOR::refinement_proof::membership_invariants as OMB;
use crate::ports::raftrs::certs::{durable_pos, cert_at, covered, certs_ok_of};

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

/// Every node's history is valid, and a crashed incarnation's persisted certificate is not at its log's start (a node
/// builds its log at construction before any Ready: the certificate's view has loaded a configuration).
pub open spec fn hists_ok(hs: Seq<Hist>, n: int, cfg0: Set<int>, u: Set<u64>) -> bool {
    &&& 0 < n <= u64::MAX as int
    &&& rc::cfg0_ok(n, cfg0)
    &&& hs.len() == n
    &&& forall|i: int| 0 <= i < n ==> hist_ok(#[trigger] hs[i], rc::cluster_c(n, cfg0, i), u)
    &&& forall|i: int, j: int| 0 <= i < n && 0 <= j < hs[i].cuts.len() ==> #[trigger] p_of(hs[i], j) > 0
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

/// The run half of the invariant: a clean Raft⁺ run, and the shape.
pub open spec fn fold_run(hs: Seq<Hist>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int) -> bool {
    let p = pst(hs, n, cfg0, sched, k);
    &&& plus_run(pbeh(hs, n, cfg0, sched, k), psteps(hs, n, cfg0, sched, k))
    &&& plus_clean(psteps(hs, n, cfg0, sched, k))
    &&& rc::ds_inv(n, cfg0, p.ds)
    &&& durable_inv(p)
}

/// The node half: positions, passed states, stretches.
pub open spec fn fold_nodes(hs: Seq<Hist>, n: int, cfg0: Set<int>, u: Set<u64>, sched: Seq<int>, k: int) -> bool {
    let p = pst(hs, n, cfg0, sched, k);
    &&& forall|i: int| 0 <= i < n ==> #[trigger] p.ds.server_states[i] == state_before(hs[i], gc::count(sched, i, k))
    &&& forall|i: int| 0 <= i < n ==> #[trigger] passed_ok(hs[i], rc::cluster_c(n, cfg0, i), gc::count(sched, i, k))
    &&& forall|i: int| 0 <= i < n ==> #[trigger] stretch_ok(hs[i], gc::count(sched, i, k), p.durable[i])
}

pub open spec fn fold_inv(hs: Seq<Hist>, n: int, cfg0: Set<int>, u: Set<u64>, sched: Seq<int>, k: int) -> bool {
    &&& fold_run(hs, n, cfg0, sched, k)
    &&& fold_nodes(hs, n, cfg0, u, sched, k)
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

// ---------------------------------------------------------------
// The step
// ---------------------------------------------------------------

/// The run so far, one step longer.
proof fn lemma_run_extend(hs: Seq<Hist>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int)
    requires
        plus_run(pbeh(hs, n, cfg0, sched, k), psteps(hs, n, cfg0, sched, k)),
        plus_clean(psteps(hs, n, cfg0, sched, k)),
        0 <= k < sched.len(),
        plus_step_ok(pst(hs, n, cfg0, sched, k), pst(hs, n, cfg0, sched, k + 1),
            ev_step(hs, n, cfg0, pst(hs, n, cfg0, sched, k), sched[k], gc::count(sched, sched[k], k))),
        ev_step(hs, n, cfg0, pst(hs, n, cfg0, sched, k), sched[k], gc::count(sched, sched[k], k)) matches PlusStep::Act { st, .. }
            ==> st.target != Some(st.server_id),
    ensures
        plus_run(pbeh(hs, n, cfg0, sched, k + 1), psteps(hs, n, cfg0, sched, k + 1)),
        plus_clean(psteps(hs, n, cfg0, sched, k + 1)),
{
    let b = pbeh(hs, n, cfg0, sched, k);
    let b1 = pbeh(hs, n, cfg0, sched, k + 1);
    let t = psteps(hs, n, cfg0, sched, k);
    let t1 = psteps(hs, n, cfg0, sched, k + 1);
    assert(b1[0] == b[0]);
    assert forall|m: int| #![trigger t1[m]] 0 <= m < t1.len() implies plus_step_ok(b1[m], b1[m + 1], t1[m]) by {
        if m < k {
            assert(b1[m] == b[m] && b1[m + 1] == b[m + 1] && t1[m] == t[m]);
        }
    }
    assert forall|m: int| #![trigger t1[m]] 0 <= m < t1.len() implies (match t1[m] {
        PlusStep::Act { st, .. } => st.target != Some(st.server_id),
        _ => true,
    }) by {
        if m < k {
            assert(t1[m] == t[m]);
        }
    }
}

/// RaftOR's invariant at the run's state `k`.
proof fn lemma_or_at(hs: Seq<Hist>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int) -> (DS: OS::RaftDistributedState)
    requires
        plus_run(pbeh(hs, n, cfg0, sched, k), psteps(hs, n, cfg0, sched, k)),
        plus_clean(psteps(hs, n, cfg0, sched, k)),
        k >= 0,
    ensures sim_plus(pst(hs, n, cfg0, sched, k), DS), OI::RaftSafetyInvariant(DS),
{
    let DS = theorem_subsumption_plus_safety(pbeh(hs, n, cfg0, sched, k), psteps(hs, n, cfg0, sched, k), k);
    assert(pbeh(hs, n, cfg0, sched, k)[k] == pst(hs, n, cfg0, sched, k));
    DS
}

/// RaftOR's facts of a node at a run state.
proof fn lemma_node_ok_at(p: PlusState, DS: OS::RaftDistributedState, n: int, cfg0: Set<int>, i: int)
    requires sim_plus(p, DS), OI::RaftSafetyInvariant(DS), 0 < n <= u64::MAX as int, rc::cfg0_ok(n, cfg0),
        rc::ds_inv(n, cfg0, p.ds), 0 <= i < n,
    ensures node_ok(p.ds.server_states[i], rc::cluster_c(n, cfg0, i)),
{
    let s = p.ds.server_states[i];
    lemma_plus_terms_bounded(p, DS, i);
    lemma_plus_commit_bounded(p, DS, i);
    lemma_plus_configs_finite(p, DS, i);
    assert(p.ds.server_constants[i] == rc::cluster_c(n, cfg0, i));
    assert(p.ds.server_constants[0] == rc::cluster_c(n, cfg0, 0));
    if loaded_rs(s) {
        assert(lifted(DS.server_states[i], s));
        assert(OMB::loaded(DS.server_states[i]));
        lemma_plus_restart_global(p, DS, i);
    }
}

/// The count of a node's steps after one more step.
proof fn lemma_count_step(sched: Seq<int>, k: int, i: int)
    requires 0 <= k < sched.len(),
    ensures gc::count(sched, i, k + 1) == gc::count(sched, i, k) + (if sched[k] == i { 1int } else { 0int }),
{
}

/// The covered marks of a crashed incarnation lie at states the node has passed by its persisted certificate.
proof fn lemma_covered_passed(h: Hist, c: LConstants, u: Set<u64>, j: int, kk: int)
    requires
        hist_ok(h, c, u), 0 <= j < h.cuts.len(), kp_of(h, j) <= kk,
        forall|k2: int| 0 <= k2 <= kk ==> node_ok(#[trigger] pre_at(h.incs[j], k2), c),
    ensures forall|q: int| 0 <= q < h.incs[j].len() && covered(h.incs[j], q) ==> terms_bounded(#[trigger] cert_at(h.incs[j], q).view),
{
    let l = h.incs[j];
    assert(inc_ok(l, c, u));
    assert forall|q: int| 0 <= q < l.len() && covered(l, q) implies terms_bounded(#[trigger] cert_at(l, q).view) by {
        crate::ports::raftrs::certs::lemma_durable_pos_bounds(l, l.len() as int);
        crate::protocol::ghost_log_certs::lemma_durable_pos_ge::<RaftP>(l, l.len() as int, q);
        let p = durable_pos(l);
        assert(q <= p);
        lemma_cert_at_closed(c, u, l, q);
        lemma_closed_pos(l, q);
        lemma_cert_at_closed(c, u, l, p);
        lemma_kpos_mono(l, q, p);
        assert(node_ok(pre_at(l, gc::nsegs::<RaftP>(l.take(q))), c));
    }
}

/// Between a crashed incarnation's persisted certificate and its cut, consecutive states campaign in one term.
proof fn lemma_stretch_steps(h: Hist, c: LConstants, u: Set<u64>, j: int, kk: int)
    requires hist_ok(h, c, u), 0 <= j < h.cuts.len(), 0 <= kk, kp_of(h, j) <= kk < own_hi(h, j),
    ensures
        campaigning(pre_at(h.incs[j], kk)), campaigning(pre_at(h.incs[j], kk + 1)),
        pre_at(h.incs[j], kk + 1).current_term == pre_at(h.incs[j], kk).current_term,
        kk + 1 <= gc::nsegs::<RaftP>(h.incs[j]),
{
    let l = h.incs[j];
    let x = h.cuts[j];
    assert(inc_ok(l, c, u));
    assert(crash_ok(h, j));
    lemma_own_bounds(h, c, u, j);
    let pp = durable_pos(l);
    let kp = kp_of(h, j);
    let kx = own_hi(h, j);
    crate::ports::raftrs::certs::lemma_durable_pos_bounds(l, l.len() as int);
    lemma_cert_at_closed(c, u, l, pp);
    lemma_closed_pos(l, pp);
    lemma_cert_at_closed(c, u, l, x);
    lemma_closed_pos(l, x);
    assert(x != pp);
    lemma_stretch(l, c, u, x, x);
    lemma_range_monotone(l, c, kp, kk);
    lemma_range_monotone(l, c, kk, kk + 1);
    lemma_range_monotone(l, c, kk + 1, kx);
    lemma_chain(l, c, kk, kx);
    lemma_chain(l, c, kk + 1, kx);
}

/// A commit's flush between a crashed incarnation's persisted certificate and its cut stays within the
/// certificate's log (`lemma_flush_bound`, with the term bound at the covered marks from the passed states).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)] // [B45, M5-4] lemma_flush_bound's premises, each from the history
proof fn lemma_commit_flush(n: int, cfg0: Set<int>, u: Set<u64>, i: int, h: Hist, j: int, kk: int, nci: int)
    requires
        0 < n, 0 <= i < n,
        hist_ok(h, rc::cluster_c(n, cfg0, i), u), 0 <= j < h.cuts.len(),
        0 <= kk, kp_of(h, j) <= kk < own_hi(h, j),
        forall|k2: int| 0 <= k2 <= kk ==> node_ok(#[trigger] pre_at(h.incs[j], k2), rc::cluster_c(n, cfg0, i)),
        RA::LAdvanceCommitIndex(pre_at(h.incs[j], kk), pre_at(h.incs[j], kk + 1), rc::cluster_c(n, cfg0, i), nci,
            rc::seg_sent(h.incs[j], kk)),
        wit_d(h.incs[j], rc::cluster_c(n, cfg0, i), kk) > pre_at(h.incs[j], kk).commit_index >= 0,
    ensures wit_d(h.incs[j], rc::cluster_c(n, cfg0, i), kk) <= p_view(h, j).log.len(),
{
    let c = rc::cluster_c(n, cfg0, i);
    let l = h.incs[j];
    let x = h.cuts[j];
    assert(inc_ok(l, c, u));
    assert(crash_ok(h, j));
    lemma_own_bounds(h, c, u, j);
    assert(kk < gc::nsegs::<RaftP>(l));
    lemma_wit(l, n, cfg0, u, i, kk, nci);
    let cc = gc::seg_hi::<RaftP>(l, kk) - 1;
    lemma_seg_lo_closed(l, kk);
    gc::lemma_boundaries_adjacent::<RaftP>(l, kk);
    let lo = gc::seg_lo::<RaftP>(l, kk);
    lemma_covered_passed(h, c, u, j, kk);
    let pp = durable_pos(l);
    crate::ports::raftrs::certs::lemma_durable_pos_bounds(l, l.len() as int);
    lemma_cert_at_closed(c, u, l, pp);
    lemma_cert_at_closed(c, u, l, x);
    lemma_closed_pos(l, x);
    assert(x != pp) by {
        lemma_closed_pos(l, pp);
    }
    let w = wit_d(l, c, kk);
    lemma_flush_bound(l, c, u, x, lo, cc, w as u64);
}

/// [M5-4] A segment between a crashed incarnation's persisted certificate and its cut keeps the durable length
/// within the certificate's log: the step is the leader's, in one term, so it keeps the durable length or flushes a
/// commit's witnessed count (`lemma_commit_flush`).
proof fn lemma_seg_stretch(p: PlusState, n: int, cfg0: Set<int>, u: Set<u64>, i: int, h: Hist, j: int, kk: int)
    requires
        0 < n <= u64::MAX as int, 0 <= i < n,
        hist_ok(h, rc::cluster_c(n, cfg0, i), u), 0 <= j < h.cuts.len(),
        0 <= kk, kp_of(h, j) <= kk < own_hi(h, j),
        i < p.durable.len(),
        p.durable[i] <= p_view(h, j).log.len(),
        pre_at(h.incs[j], kk).commit_index >= 0,
        forall|k2: int| 0 <= k2 <= kk ==> node_ok(#[trigger] pre_at(h.incs[j], k2), rc::cluster_c(n, cfg0, i)),
        kind_ok(act_step(p.ds, n, cfg0, i, h.incs[j], kk).kind, p.ds, i, pre_at(h.incs[j], kk), pre_at(h.incs[j], kk + 1),
            rc::cluster_c(n, cfg0, i), rc::seg_sent(h.incs[j], kk), rc::seg_recv(h.incs[j], kk), rc::seg_target(h.incs[j], kk)),
    ensures act_next(p, n, cfg0, i, h.incs[j], kk).durable[i] <= p_view(h, j).log.len(),
{
    let c = rc::cluster_c(n, cfg0, i);
    let l = h.incs[j];
    lemma_stretch_steps(h, c, u, j, kk);
    let s = pre_at(l, kk);
    let s_ = pre_at(l, kk + 1);
    let st = act_step(p.ds, n, cfg0, i, l, kk);
    let d = p.durable[i];
    let w = wit_d(l, c, kk);
    let pre = act_pre(d, s, st.kind, w);
    lemma_stretch_kind(st.kind, p.ds, i, s, s_, c, rc::seg_sent(l, kk), pre);
    if let SK::StepKind::AdvanceCommit { nci } = st.kind {
        if w > s.commit_index && w > d {
            assert(RA::LAdvanceCommitIndex(s, s_, c, nci, rc::seg_sent(l, kk)));
            lemma_commit_flush(n, cfg0, u, i, h, j, kk, nci);
        }
    }
}

// ---------------------------------------------------------------
// One schedule step, by its event
// ---------------------------------------------------------------

/// The run half of one schedule step: a clean Raft⁺ step, and the shape.
pub open spec fn step_run_post(hs: Seq<Hist>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int) -> bool {
    let i = sched[k];
    let e = gc::count(sched, i, k);
    let p = pst(hs, n, cfg0, sched, k);
    let p_ = pst(hs, n, cfg0, sched, k + 1);
    let ps = ev_step(hs, n, cfg0, p, i, e);
    &&& plus_step_ok(p, p_, ps)
    &&& (ps matches PlusStep::Act { st, .. } ==> st.target != Some(st.server_id))
    &&& rc::ds_inv(n, cfg0, p_.ds)
    &&& durable_inv(p_)
}

/// What one schedule step gives: a clean Raft⁺ step, the shape, the other nodes untouched, the stepping node in the
/// state before its next event, the states it passed before it with RaftOR's facts, and the stretch bound.
pub open spec fn step_post(hs: Seq<Hist>, n: int, cfg0: Set<int>, sched: Seq<int>, k: int) -> bool {
    let i = sched[k];
    let h = hs[i];
    let e = gc::count(sched, i, k);
    let c = rc::cluster_c(n, cfg0, i);
    let p = pst(hs, n, cfg0, sched, k);
    let p_ = pst(hs, n, cfg0, sched, k + 1);
    let ps = ev_step(hs, n, cfg0, p, i, e);
    &&& step_run_post(hs, n, cfg0, sched, k)
    &&& (forall|jj: int| 0 <= jj < n && jj != i ==>
            #[trigger] p_.ds.server_states[jj] == p.ds.server_states[jj] && p_.durable[jj] == p.durable[jj])
    &&& p_.ds.server_states[i] == state_before(h, e + 1)
    &&& (forall|k2: int| 0 <= k2 < pos_of(h, e + 1).1 ==> node_ok(#[trigger] pre_at(h.incs[pos_of(h, e + 1).0], k2), c))
    &&& stretch_ok(h, e + 1, p_.durable[i])
}

/// The commit index is never negative along a certified log.
proof fn lemma_commit_nonneg(l: Seq<GEntry>, c: LConstants, k: int)
    requires gc::node_cert_from::<RaftP>(init_state(), l, c), 0 <= k <= gc::nsegs::<RaftP>(l),
    ensures pre_at(l, k).commit_index >= 0,
{
    lemma_range_monotone(l, c, 0, k);
    core_boundaries_zero(l);
    assert(l.take(0) =~= Seq::<GEntry>::empty());
}

/// A segment event.
#[verifier::spinoff_prover]
proof fn lemma_step_seg(hs: Seq<Hist>, n: int, cfg0: Set<int>, u: Set<u64>, sched: Seq<int>, k: int)
    requires
        hists_ok(hs, n, cfg0, u), sched_ok(hs, n, sched), causal(hs, n, cfg0, sched),
        fold_inv(hs, n, cfg0, u, sched, k), 0 <= k < sched.len(),
        evs(hs[sched[k]])[gc::count(sched, sched[k], k)] is Seg,
    ensures step_post(hs, n, cfg0, sched, k),
{
    let i = sched[k];
    let h = hs[i];
    let e = gc::count(sched, i, k);
    let c = rc::cluster_c(n, cfg0, i);
    let p = pst(hs, n, cfg0, sched, k);
    let p_ = pst(hs, n, cfg0, sched, k + 1);
    gc::lemma_count_nonneg(sched, i, k);
    assert(0 <= i < n && 0 <= e < evs(h).len());
    assert(hist_ok(h, c, u));
    let j = evs(h)[e]->Seg_j;
    let kk = evs(h)[e]->Seg_k;
    lemma_next_state(h, c, u, e);
    let l = h.incs[j];
    assert(inc_ok(l, c, u));
    lemma_own_bounds(h, c, u, j);
    assert(pos_of(h, e) == (j, kk));
    assert(p.ds.server_states[i] == state_before(h, e));
    assert(passed_ok(h, c, e));
    assert(node_ok(pre_at(l, kk), c));
    lemma_commit_nonneg(l, c, kk);
    assert(admitted(hs, n, cfg0, sched, k));
    lemma_act(p, n, cfg0, u, i, l, kk);
    assert(p_ == act_next(p, n, cfg0, i, l, kk));
    // the stretch
    if crashed(h, j) && kk + 1 >= kp_of(h, j) {
        if kk >= kp_of(h, j) {
            assert(stretch_ok(h, e, p.durable[i]));
            lemma_seg_stretch(p, n, cfg0, u, i, h, j, kk);
        } else {
            lemma_p_facts(h, c, u, j);
            assert(pre_at(l, kk + 1) == p_view(h, j));
        }
    }
}

/// Incarnation `j`'s persisted certificate is the state before segment `kp_of`, at or before its cut.
proof fn lemma_p_facts(h: Hist, c: LConstants, u: Set<u64>, j: int)
    requires hist_ok(h, c, u), 0 <= j < h.cuts.len(),
    ensures
        0 <= kp_of(h, j) <= own_hi(h, j),
        pre_at(h.incs[j], kp_of(h, j)) == p_view(h, j),
        core::fully_closed::<RaftP>(h.incs[j].take(p_of(h, j))),
        0 <= p_of(h, j) < h.incs[j].len(),
{
    let l = h.incs[j];
    let pp = p_of(h, j);
    assert(inc_ok(l, c, u));
    assert(crash_ok(h, j));
    lemma_own_bounds(h, c, u, j);
    crate::ports::raftrs::certs::lemma_durable_pos_bounds(l, l.len() as int);
    lemma_cert_at_closed(c, u, l, pp);
    lemma_closed_pos(l, pp);
    lemma_cert_at_closed(c, u, l, h.cuts[j]);
    lemma_kpos_mono(l, pp, h.cuts[j]);
}

/// A crashed incarnation's persisted certificate past its log's start has loaded a configuration (the Raft
/// certificate's local conditions).
proof fn lemma_p_loaded(h: Hist, c: LConstants, u: Set<u64>, j: int)
    requires hist_ok(h, c, u), 0 <= j < h.cuts.len(), p_of(h, j) > 0,
    ensures loaded_rs(p_view(h, j)),
{
    let l = h.incs[j];
    let pp = p_of(h, j);
    assert(inc_ok(l, c, u));
    assert(crash_ok(h, j));
    crate::ports::raftrs::certs::lemma_durable_pos_bounds(l, l.len() as int);
    assert(covered(l, pp));
    crate::ports::raftrs_crash_run::lemma_cert_at_ok(c, u, l, pp);
    assert(cert_at(l, pp).log.len() > 0);
}

/// The next incarnation's restart prefix: `P`'s segments, the same states, then the step-aside; and if it crashes,
/// its persisted certificate is no earlier than its own part, so a stretch starting there starts at the restarted
/// state.
proof fn lemma_next_prefix(h: Hist, c: LConstants, u: Set<u64>, j: int)
    requires hist_ok(h, c, u), 0 <= j < h.cuts.len(),
    ensures
        own_lo(h, j + 1) == kp_of(h, j) + 1,
        forall|k2: int| 0 <= k2 <= kp_of(h, j) ==> #[trigger] pre_at(h.incs[j + 1], k2) == pre_at(h.incs[j], k2),
        pre_at(h.incs[j + 1], own_lo(h, j + 1)) == restarted(p_view(h, j)),
        crashed(h, j + 1) && own_lo(h, j + 1) >= kp_of(h, j + 1) ==>
            p_view(h, j + 1).log.len() == p_view(h, j).log.len(),
{
    let l = h.incs[j];
    let l1 = h.incs[j + 1];
    let pp = p_of(h, j);
    lemma_p_facts(h, c, u, j);
    lemma_restart_prefix_state(h, c, u, j);
    lemma_nsegs_restart_log(l.take(pp), crate::ports::raftrs::certs::mark_hs(l[pp]));
    let rl = rl_of(h, j);
    assert(rl.take(pp) =~= l.take(pp));
    assert(l1.take(pp) =~= l.take(pp)) by {
        assert(l1.take(rl.len() as int) == rl);
        assert(l1.take(pp) =~= l1.take(rl.len() as int).take(pp));
    }
    assert forall|k2: int| 0 <= k2 <= kp_of(h, j) implies #[trigger] pre_at(l1, k2) == pre_at(l, k2) by {
        lemma_pre_at_common(l, l1, pp, k2);
    }
    if crashed(h, j + 1) && own_lo(h, j + 1) >= kp_of(h, j + 1) {
        assert(crash_ok(h, j + 1));
        assert(inc_ok(l1, c, u));
        let pp1 = p_of(h, j + 1);
        crate::ports::raftrs::certs::lemma_durable_pos_bounds(l1, l1.len() as int);
        lemma_cert_at_closed(c, u, l1, pp1);
        lemma_closed_pos(l1, pp1);
        lemma_kpos_mono(l1, rl.len() as int, pp1);
        assert(kp_of(h, j + 1) == own_lo(h, j + 1));
        assert(p_view(h, j + 1) == pre_at(l1, own_lo(h, j + 1)));
    }
}

/// A restart event.
#[verifier::spinoff_prover]
proof fn lemma_step_restart(hs: Seq<Hist>, n: int, cfg0: Set<int>, u: Set<u64>, sched: Seq<int>, k: int)
    requires
        hists_ok(hs, n, cfg0, u), sched_ok(hs, n, sched),
        fold_inv(hs, n, cfg0, u, sched, k), 0 <= k < sched.len(),
        evs(hs[sched[k]])[gc::count(sched, sched[k], k)] is Restart,
    ensures step_post(hs, n, cfg0, sched, k),
{
    let i = sched[k];
    let h = hs[i];
    let e = gc::count(sched, i, k);
    let c = rc::cluster_c(n, cfg0, i);
    let p = pst(hs, n, cfg0, sched, k);
    let p_ = pst(hs, n, cfg0, sched, k + 1);
    gc::lemma_count_nonneg(sched, i, k);
    assert(0 <= i < n && 0 <= e < evs(h).len());
    assert(hist_ok(h, c, u));
    let j = evs(h)[e]->Restart_j;
    lemma_next_state(h, c, u, e);
    let l = h.incs[j];
    let v = p_view(h, j);
    lemma_own_bounds(h, c, u, j);
    lemma_p_facts(h, c, u, j);
    assert(pos_of(h, e) == (j, own_hi(h, j)));
    assert(p.ds.server_states[i] == state_before(h, e));
    assert(stretch_ok(h, e, p.durable[i]));
    assert(passed_ok(h, c, e));
    assert(node_ok(pre_at(l, kp_of(h, j)), c));
    assert(p_of(hs[i], j) > 0);
    lemma_p_loaded(h, c, u, j);
    lemma_restart(p, n, cfg0, u, i, h, j);
    assert(p_ == restart_next(p, h, i, j));
    lemma_next_prefix(h, c, u, j);
    assert forall|k2: int| 0 <= k2 < own_lo(h, j + 1) implies node_ok(#[trigger] pre_at(h.incs[j + 1], k2), c) by {
        assert(pre_at(h.incs[j + 1], k2) == pre_at(l, k2));
    }
}

// ---------------------------------------------------------------
// The induction and the theorem
// ---------------------------------------------------------------

/// One schedule step keeps the node half (given the step's facts and RaftOR's at the new state).
#[verifier::spinoff_prover]
proof fn lemma_fold_nodes_step(hs: Seq<Hist>, n: int, cfg0: Set<int>, u: Set<u64>, sched: Seq<int>, k: int)
    requires
        hists_ok(hs, n, cfg0, u), sched_ok(hs, n, sched),
        fold_nodes(hs, n, cfg0, u, sched, k), 0 <= k < sched.len(),
        step_post(hs, n, cfg0, sched, k),
        node_ok(pst(hs, n, cfg0, sched, k + 1).ds.server_states[sched[k]], rc::cluster_c(n, cfg0, sched[k])),
    ensures fold_nodes(hs, n, cfg0, u, sched, k + 1),
{
    hide(step_run_post);
    let i = sched[k];
    let h = hs[i];
    let e = gc::count(sched, i, k);
    let c = rc::cluster_c(n, cfg0, i);
    let p = pst(hs, n, cfg0, sched, k);
    let p_ = pst(hs, n, cfg0, sched, k + 1);
    assert(0 <= i < n);
    assert forall|jj: int| 0 <= jj < n implies #[trigger] p_.ds.server_states[jj] == state_before(hs[jj], gc::count(sched, jj, k + 1)) by {
        lemma_count_step(sched, k, jj);
        if jj != i {
            assert(p.ds.server_states[jj] == state_before(hs[jj], gc::count(sched, jj, k)));
        }
    }
    assert forall|jj: int| 0 <= jj < n implies #[trigger] passed_ok(hs[jj], rc::cluster_c(n, cfg0, jj), gc::count(sched, jj, k + 1)) by {
        lemma_count_step(sched, k, jj);
        if jj != i {
            assert(passed_ok(hs[jj], rc::cluster_c(n, cfg0, jj), gc::count(sched, jj, k)));
        } else {
            let q = pos_of(h, e + 1);
            assert forall|k2: int| 0 <= k2 <= q.1 implies node_ok(#[trigger] pre_at(h.incs[q.0], k2), c) by {
                if k2 == q.1 {
                    assert(pre_at(h.incs[q.0], k2) == state_before(h, e + 1));
                }
            }
        }
    }
    assert forall|jj: int| 0 <= jj < n implies #[trigger] stretch_ok(hs[jj], gc::count(sched, jj, k + 1), p_.durable[jj]) by {
        lemma_count_step(sched, k, jj);
        if jj != i {
            assert(stretch_ok(hs[jj], gc::count(sched, jj, k), p.durable[jj]));
        }
    }
}

/// One schedule step keeps the fold's invariant.
#[verifier::spinoff_prover]
pub proof fn lemma_fold_step(hs: Seq<Hist>, n: int, cfg0: Set<int>, u: Set<u64>, sched: Seq<int>, k: int)
    requires
        hists_ok(hs, n, cfg0, u), sched_ok(hs, n, sched), causal(hs, n, cfg0, sched),
        fold_inv(hs, n, cfg0, u, sched, k), 0 <= k < sched.len(),
    ensures fold_inv(hs, n, cfg0, u, sched, k + 1),
{
    let i = sched[k];
    let h = hs[i];
    let e = gc::count(sched, i, k);
    let p_ = pst(hs, n, cfg0, sched, k + 1);
    gc::lemma_count_nonneg(sched, i, k);
    assert(0 <= i < n && 0 <= e < evs(h).len());
    if evs(h)[e] is Seg {
        lemma_step_seg(hs, n, cfg0, u, sched, k);
    } else {
        lemma_step_restart(hs, n, cfg0, u, sched, k);
    }
    assert(step_run_post(hs, n, cfg0, sched, k));
    lemma_run_extend(hs, n, cfg0, sched, k);
    let DS = lemma_or_at(hs, n, cfg0, sched, k + 1);
    lemma_node_ok_at(p_, DS, n, cfg0, i);
    lemma_fold_nodes_step(hs, n, cfg0, u, sched, k);
}

/// The fold's invariant at every step of the schedule.
pub proof fn lemma_fold_inv(hs: Seq<Hist>, n: int, cfg0: Set<int>, u: Set<u64>, sched: Seq<int>, k: int)
    requires
        hists_ok(hs, n, cfg0, u), sched_ok(hs, n, sched), causal(hs, n, cfg0, sched),
        0 <= k <= sched.len(),
    ensures fold_inv(hs, n, cfg0, u, sched, k),
    decreases k,
{
    if k == 0 {
        lemma_fold_init(hs, n, cfg0, u, sched);
    } else {
        lemma_fold_inv(hs, n, cfg0, u, sched, k - 1);
        lemma_fold_step(hs, n, cfg0, u, sched, k - 1);
    }
}

/// [B45, M5-4] THE CRASH RUN, schedule form: crashing raft-rs nodes, each with valid history of certified
/// incarnations (the port's logs, cut where their messages last left), interleaved by a schedule under which every
/// consumed packet is in the network, form a clean Raft⁺ run, and RaftOR's safety invariant holds at the lift of
/// every state of it.
pub proof fn theorem_crash_run_safety(hs: Seq<Hist>, n: int, cfg0: Set<int>, u: Set<u64>, sched: Seq<int>, k: int)
    -> (DS: OS::RaftDistributedState)
    requires
        hists_ok(hs, n, cfg0, u), sched_ok(hs, n, sched), causal(hs, n, cfg0, sched),
        0 <= k <= sched.len(),
    ensures
        plus_run(pbeh(hs, n, cfg0, sched, k), psteps(hs, n, cfg0, sched, k)),
        plus_clean(psteps(hs, n, cfg0, sched, k)),
        sim_plus(pst(hs, n, cfg0, sched, k), DS),
        OI::RaftSafetyInvariant(DS),
{
    lemma_fold_inv(hs, n, cfg0, u, sched, k);
    lemma_or_at(hs, n, cfg0, sched, k)
}

// ---------------------------------------------------------------
// [M5-5] The schedule from the stamps (C1, C2 on events)
// ---------------------------------------------------------------

pub open spec fn ev_counts(hs: Seq<Hist>) -> Seq<int> {
    Seq::new(hs.len(), |i: int| evs(hs[i]).len() as int)
}

/// The packet event `e` of node `i` consumes, if any (a restart consumes none).
pub open spec fn ev_consumed(hs: Seq<Hist>, i: int, e: int) -> Option<LRaftPacket> {
    match evs(hs[i])[e] {
        Ev::Seg { j, k } => if rc::seg_recv(hs[i].incs[j], k) is Some {
            Some(rc::seg_pkt(hs[i].incs[j], k, i))
        } else {
            None
        },
        Ev::Restart { .. } => None,
    }
}

/// Event `e` of node `i` emits `pkt` (a restart emits none).
pub open spec fn ev_emits(hs: Seq<Hist>, n: int, i: int, e: int, pkt: LRaftPacket) -> bool {
    match evs(hs[i])[e] {
        Ev::Seg { j, k } => rc::seg_pkts(i, n, hs[i].incs[j], k).contains(pkt),
        Ev::Restart { .. } => false,
    }
}

/// The run as the trusted contracts describe it, on events: C1 (a stamp per event, not decreasing along a node's
/// events; a restart's stamp is the new incarnation's start) and C2 (every consumed packet was emitted by an event
/// that began earlier).
pub open spec fn crash_run_ok(hs: Seq<Hist>, n: int, stamp: Seq<Seq<int>>) -> bool {
    &&& gr::stamps_ok(ev_counts(hs), stamp)
    &&& forall|i: int, e: int| 0 <= i < n && 0 <= e < evs(hs[i]).len() && (#[trigger] ev_consumed(hs, i, e)) is Some ==>
            exists|j: int, e1: int| 0 <= j < n && 0 <= e1 < evs(hs[j]).len()
                && #[trigger] ev_emits(hs, n, j, e1, ev_consumed(hs, i, e)->Some_0)
                && stamp[j][e1] < stamp[i][e]
}

/// The network only grows along the fold.
proof fn lemma_net_grows(hs: Seq<Hist>, n: int, cfg0: Set<int>, sched: Seq<int>, m1: int, m2: int, pkt: LRaftPacket)
    requires 0 <= m1 <= m2 <= sched.len(), pst(hs, n, cfg0, sched, m1).ds.network.contains(pkt),
    ensures pst(hs, n, cfg0, sched, m2).ds.network.contains(pkt),
    decreases m2 - m1,
{
    if m1 < m2 {
        lemma_net_grows(hs, n, cfg0, sched, m1, m2 - 1, pkt);
        let p = pst(hs, n, cfg0, sched, m2 - 1);
        let i = sched[m2 - 1];
        let e = gc::count(sched, i, m2 - 1);
        match evs(hs[i])[e] {
            Ev::Seg { j, k } => {
                assert(act_next(p, n, cfg0, i, hs[i].incs[j], k).ds == rc::ds_step_log(p.ds, n, cfg0, i, hs[i].incs[j], k));
            },
            Ev::Restart { j } => {},
        }
    }
}

/// [M5-5] Every consumed packet is in the network when its event runs, under the stamps' schedule.
proof fn lemma_causal(hs: Seq<Hist>, n: int, cfg0: Set<int>, stamp: Seq<Seq<int>>)
    requires hs.len() == n, crash_run_ok(hs, n, stamp),
    ensures causal(hs, n, cfg0, gr::stamp_sched(ev_counts(hs), stamp)),
{
    let ns = ev_counts(hs);
    let sched = gr::stamp_sched(ns, stamp);
    gr::lemma_stamp_sched(ns, stamp);
    assert forall|k: int| 0 <= k < sched.len() implies #[trigger] admitted(hs, n, cfg0, sched, k) by {
        let i = sched[k];
        let e = gc::count(sched, i, k);
        assert(0 <= i < ns.len() && e < ns[i]);
        gc::lemma_count_nonneg(sched, i, k);
        if let Some(pkt) = ev_consumed(hs, i, e) {
            let (j, e1) = choose|j: int, e1: int| 0 <= j < n && 0 <= e1 < evs(hs[j]).len()
                && #[trigger] ev_emits(hs, n, j, e1, pkt) && stamp[j][e1] < stamp[i][e];
            assert(stamp[j][e1] < stamp[sched[k]][gc::count(sched, sched[k], k)]);
            assert(gc::count(sched, j, k) > e1);
            gc::lemma_count_scheduled(sched, j, k, e1);
            let m1 = choose|m1: int| 0 <= m1 < k && #[trigger] sched[m1] == j && gc::count(sched, j, m1) == e1;
            let p1 = pst(hs, n, cfg0, sched, m1);
            match evs(hs[j])[e1] {
                Ev::Seg { j: jj, k: kk } => {
                    assert(pst(hs, n, cfg0, sched, m1 + 1).ds == rc::ds_step_log(p1.ds, n, cfg0, j, hs[j].incs[jj], kk));
                    assert(pst(hs, n, cfg0, sched, m1 + 1).ds.network.contains(pkt));
                },
                Ev::Restart { .. } => {},
            }
            lemma_net_grows(hs, n, cfg0, sched, m1 + 1, k, pkt);
        }
    }
}

/// RaftOR's safety invariant holds at a lift of the Raft⁺ state.
pub open spec fn or_safe(p: PlusState) -> bool {
    exists|DS: OS::RaftDistributedState| #![trigger sim_plus(p, DS)] sim_plus(p, DS) && OI::RaftSafetyInvariant(DS)
}

/// [B45, M5-5] THE CRASH RUN THEOREM: crashing raft-rs nodes, each with a valid history (the port's certified
/// incarnations, cut where their messages last left), in a run that meets the trusted contracts (C1, C2 on their
/// events), have a schedule that runs every event once, in the order the events began; it is a clean Raft⁺ run, and
/// RaftOR's safety invariant holds at the lift of every state of it.
pub proof fn theorem_crash_run(hs: Seq<Hist>, n: int, cfg0: Set<int>, u: Set<u64>, stamp: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires hists_ok(hs, n, cfg0, u), crash_run_ok(hs, n, stamp),
    ensures
        sched_ok(hs, n, sched),
        causal(hs, n, cfg0, sched),
        forall|i: int| 0 <= i < n ==> #[trigger] gc::count(sched, i, sched.len() as int) == evs(hs[i]).len(),
        plus_run(pbeh(hs, n, cfg0, sched, sched.len() as int), psteps(hs, n, cfg0, sched, sched.len() as int)),
        plus_clean(psteps(hs, n, cfg0, sched, sched.len() as int)),
        forall|k: int| 0 <= k <= sched.len() ==> or_safe(#[trigger] pst(hs, n, cfg0, sched, k)),
{
    let ns = ev_counts(hs);
    let sched = gr::stamp_sched(ns, stamp);
    gr::lemma_stamp_sched(ns, stamp);
    assert(sched_ok(hs, n, sched));
    lemma_causal(hs, n, cfg0, stamp);
    assert forall|i: int| 0 <= i < n implies #[trigger] gc::count(sched, i, sched.len() as int) == evs(hs[i]).len() by {
        assert(ns[i] == evs(hs[i]).len());
    }
    let DS = theorem_crash_run_safety(hs, n, cfg0, u, sched, sched.len() as int);
    assert forall|k: int| 0 <= k <= sched.len() implies or_safe(#[trigger] pst(hs, n, cfg0, sched, k)) by {
        let DSk = theorem_crash_run_safety(hs, n, cfg0, u, sched, k);
    }
    sched
}

} // verus!
