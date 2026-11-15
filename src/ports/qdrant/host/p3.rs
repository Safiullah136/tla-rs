//! [QD5c-3] P3, agreement, over a node's run of committed entries (host.md §3). `p3_run` is the compared part after
//! a run of completed applications; `apply_entries` states that a node's storage ends there. `theorem_p3`: two peers
//! that applied the same queued range, from the same compared part, with contexts that differ in `peer_id` only (L5),
//! and whose WALs agree on the range (R-Agree), end with the same compared part. Port-owned.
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

/// R-Agree: two WALs that hold the same entries on a range contribute the same operations.
pub proof fn lemma_entry_ops_agree(wa: ConsensusOpWal, wb: ConsensusOpWal, lo: int, hi: int)
    requires 0 <= lo, forall|i: u64| lo <= i < hi ==> #[trigger] spec_wal_entry(wa, i) == spec_wal_entry(wb, i),
    ensures entry_ops(wa, lo, hi) == entry_ops(wb, lo, hi),
    decreases hi - lo,
{
    if hi > lo && hi - 1 <= u64::MAX {
        lemma_entry_ops_agree(wa, wb, lo, hi - 1);
        let j = (hi - 1) as u64;
        assert(lo <= j < hi);
        assert(spec_wal_entry(wa, j) == spec_wal_entry(wb, j));
    }
}

/// L5: contexts that differ in `peer_id` only give the same run.
pub proof fn lemma_p3_run_ctx(h: HView, a: NodeContext, b: NodeContext, ops: Seq<ConsensusOperations>)
    requires ctx_shared(a) == ctx_shared(b),
    ensures p3_run(h, a, ops) == p3_run(h, b, ops), p3_scoped(h, a, ops) == p3_scoped(h, b, ops),
    decreases ops.len(),
{
    if ops.len() > 0 {
        lemma_p3_run_ctx(h, a, b, ops.drop_last());
        agree::lemma_p3_ctx(some_state(p3_run(h, a, ops.drop_last())), a, b, ops.last());
    }
}

/// [QD5c-3] P3. Two peers applied the queued range `first..=last` in full from the same compared part `h`, peer a with
/// WAL `wa` and context `ca`, peer b with `wb` and `cb`. If their contexts differ in `peer_id` only (L5) and their WALs
/// agree on the range (R-Agree), the two runs are the same run: the same operations and the same compared part after
/// them. With `apply_entries`'s postcondition (each peer's storage ends at its run), the two peers' storage agrees on
/// the compared part.
pub proof fn theorem_p3(h: HView, ca: NodeContext, cb: NodeContext, wa: ConsensusOpWal, wb: ConsensusOpWal, first: u64,
    last: u64)
    requires
        ctx_shared(ca) == ctx_shared(cb),
        forall|i: u64| first <= i <= last ==> #[trigger] spec_wal_entry(wa, i) == spec_wal_entry(wb, i),
    ensures
        entry_ops(wa, first as int, last + 1) == entry_ops(wb, first as int, last + 1),
        p3_scoped(h, ca, entry_ops(wa, first as int, last + 1)) == p3_scoped(h, cb, entry_ops(wb, first as int, last + 1)),
        p3_run(h, ca, entry_ops(wa, first as int, last + 1)) == p3_run(h, cb, entry_ops(wb, first as int, last + 1)),
{
    lemma_entry_ops_agree(wa, wb, first as int, last + 1);
    lemma_p3_run_ctx(h, ca, cb, entry_ops(wa, first as int, last + 1));
}

} // verus!
