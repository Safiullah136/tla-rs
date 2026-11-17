//! [QD5c-3] P3's run over a node's committed entries (host.md §3). `p3_run` is the compared part after a run of
//! completed applications; `apply_entries` states that a node's storage ends there.
//!
//! [QD9, 2026-11-17] The theorem that stood here (`theorem_p3`: two peers that applied the same queued range, under
//! R-Agree, end with the same compared part) is removed (the user asked). Agreement is now
//! `dist_bridge.rs::theorem_exec_qdrant`: the peers' agreement logs composed by the library into a behavior of the
//! apply layer's distributed spec, with the committed log as one contract node in R-Agree's place. Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use super::entry::{entry_ops, op_at};
use crate::ports::qdrant::agree;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::csm::{ClusterState, NodeContext, ctx_shared};
use crate::ports::qdrant::ops::ConsensusOperations;

verus! {

/// A cluster state with compared part `h` (the operations' effects depend on the compared part only:
/// `agree::lemma_p3_same_hview`).
pub open spec fn some_state(h: HView) -> ClusterState {
    choose|s: ClusterState| hview(s) == h
}

/// The compared part after a run of completed applications of `ops`, from compared part `h`.
pub open spec fn p3_run(h: HView, ctx: NodeContext, ops: Seq<ConsensusOperations>) -> HView
    decreases ops.len(),
{
    if ops.len() == 0 { h } else { agree::p3_next(some_state(p3_run(h, ctx, ops.drop_last())), ctx, ops.last()) }
}

/// Every operation of the run is in P3's scope where it is applied.
pub open spec fn p3_scoped(h: HView, ctx: NodeContext, ops: Seq<ConsensusOperations>) -> bool
    decreases ops.len(),
{
    if ops.len() == 0 {
        true
    } else {
        p3_scoped(h, ctx, ops.drop_last()) && agree::p3_scope(some_state(p3_run(h, ctx, ops.drop_last())), ctx, ops.last())
    }
}

/// One more operation, at a state whose compared part is the run's.
pub proof fn lemma_p3_run_push(h: HView, ctx: NodeContext, ops: Seq<ConsensusOperations>, o: ConsensusOperations,
    s: ClusterState)
    requires hview(s) == p3_run(h, ctx, ops),
    ensures
        p3_run(h, ctx, ops.push(o)) == agree::p3_next(s, ctx, o),
        p3_scoped(h, ctx, ops.push(o)) == (p3_scoped(h, ctx, ops) && agree::p3_scope(s, ctx, o)),
{
    assert(ops.push(o).drop_last() =~= ops);
    let w = some_state(p3_run(h, ctx, ops));
    assert(hview(w) == p3_run(h, ctx, ops));
    agree::lemma_p3_same_hview(w, s, ctx, o);
}

/// A run's prefix is scoped if the run is.
pub proof fn lemma_p3_scoped_prefix(h: HView, ctx: NodeContext, a: Seq<ConsensusOperations>, b: Seq<ConsensusOperations>)
    requires p3_scoped(h, ctx, a + b),
    ensures p3_scoped(h, ctx, a),
    decreases b.len(),
{
    if b.len() > 0 {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_p3_scoped_prefix(h, ctx, a, b.drop_last());
    } else {
        assert(a + b =~= a);
    }
}

/// The entries' operations split at any index.
pub proof fn lemma_entry_ops_split(w: ConsensusOpWal, lo: int, mid: int, hi: int)
    requires lo <= mid <= hi, hi <= u64::MAX + 1,
    ensures entry_ops(w, lo, hi) == entry_ops(w, lo, mid) + entry_ops(w, mid, hi),
    decreases hi - mid,
{
    if hi == mid {
        assert(entry_ops(w, mid, hi) == Seq::<ConsensusOperations>::empty());
        assert(entry_ops(w, lo, mid) + Seq::<ConsensusOperations>::empty() =~= entry_ops(w, lo, mid));
    } else {
        lemma_entry_ops_split(w, lo, mid, hi - 1);
        assert(entry_ops(w, lo, mid) + entry_ops(w, mid, hi - 1) + op_at(w, (hi - 1) as u64)
            =~= entry_ops(w, lo, mid) + (entry_ops(w, mid, hi - 1) + op_at(w, (hi - 1) as u64)));
    }
}

} // verus!
