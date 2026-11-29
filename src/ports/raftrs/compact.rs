//! [A23] Host compaction keeps the coupling. Between two calls of a node the host may
//! drop a front part of the stored log (`MemStorageCore::compact`; raft-rs never calls
//! it itself). The view reads a compacted position from the replay of the ghost log
//! (`RaftLog::entry_view_at`), so the coupling says nothing there afterwards; what makes
//! that reading right is that the view does not move when the entries go
//! (`lemma_compact_keeps_view`), and with it the whole boundary invariant stays
//! (`theorem_compact_keeps_wf`). The host's side is two inequalities (`compact_host_ok`).
//! Proof only. Port-owned.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::ghost_log::replay;
use crate::protocol::Raft::committed_prefix::{prefix_kept, installed_after, theorem_committed_prefix_kept};
use crate::ports::raftrs::raft::{Raft, RaftCore};
use crate::ports::raftrs::raft_log::RaftLog;
use crate::ports::raftrs::raw_node::RawNode;
use crate::ports::raftrs::storage::{Storage, store_compacted};
use crate::ports::raftrs_exec_bridge::{rn_call, rn_fresh, rn_run, rn_runs, rs_cfg, RaftRsWire, theorem_exec_raftrs};
use crate::ports::raftrs::coupling::rank;
use crate::ports::raftrs::surface::views::idx_view;
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::Raft::ghost_log::RaftP;
use crate::protocol::Raft::ghost_log_compose::{cfg0_ok, certs_ok, sched_ok, causal, ds_at, count, nsegs};
use crate::protocol::Raft::refinement_proof::invariants::RaftSafetyInvariant;

verus! {

/// Log `b` is log `a` with a compacted store, nothing else changed.
pub open spec fn log_compacted<T: Storage>(a: RaftLog<T>, b: RaftLog<T>) -> bool {
    &&& store_compacted(a.store, b.store)
    &&& b == (RaftLog { store: b.store, ..a })
}

/// Node `b` is node `a` after the host compacted its store, nothing else changed.
pub open spec fn raft_compacted<T: Storage>(a: Raft<T>, b: Raft<T>) -> bool {
    &&& log_compacted(a.r.raft_log, b.r.raft_log)
    &&& b == (Raft { r: RaftCore { raft_log: b.r.raft_log, ..a.r }, ..a })
}

pub open spec fn node_compacted<T: Storage>(a: RawNode<T>, b: RawNode<T>) -> bool {
    &&& raft_compacted(a.raft, b.raft)
    &&& b == (RawNode { raft: b.raft, ..a })
}

/// The host's side of a compaction (raft-rs: "it is the application's responsibility to
/// not attempt to compact an index greater than RaftLog.applied"; host contract B42): the
/// window's new start is an applied position, and at or below the persisted commit index.
/// A compaction that moves nothing needs neither.
pub open spec fn compact_host_ok<T: Storage>(a: Raft<T>, b: Raft<T>) -> bool {
    let f = b.r.raft_log.store.spec_first_index();
    f == a.r.raft_log.store.spec_first_index() || {
        &&& f <= a.r.raft_log.applied
        &&& f <= a.r.raft_log.store.spec_hard_state().commit
    }
}

/// [A23, F2] The view does not move at a compaction: over the replay of the ghost log,
/// the compacted log reads as the log before did, and the coupling is kept.
pub proof fn lemma_compact_keeps_view<T: Storage>(a: Raft<T>, b: Raft<T>)
    requires
        a.r.raft_log.wf(),
        a.coupled(),
        raft_compacted(a, b),
        b.r.raft_log.store.spec_first_index() <= a.r.raft_log.unstable.offset,
    ensures
        b.log_view() == a.log_view(),
        b.state_view() == a.state_view(),
        b.coupled(),
{
    let la = a.r.raft_log;
    let lb = b.r.raft_log;
    let base = a.base();
    assert(b.base() == base);
    assert(la.log_view_over(base) == base);
    la.store.lemma_index_facts();
    lb.store.lemma_index_facts();
    assert(lb.spec_last_index() == la.spec_last_index());
    assert forall|k: int| 0 <= k < la.spec_last_index() implies #[trigger] lb.log_view_over(base)[k] == la.log_view_over(base)[k] by {
        let idx = k + 1;
        assert(la.log_view_over(base)[k] == la.entry_view_at(base, idx));
        assert(lb.log_view_over(base)[k] == lb.entry_view_at(base, idx));
        if la.unstable.snapshot is None && la.compacted_floor() < idx <= lb.compacted_floor() {
            // a position the compaction dropped: the view read the stored entry, the
            // coupling made it the replay's, and the replay is what the view reads now
            assert(la.entry_view_at(base, idx) == base[k]);
        }
    }
    assert(lb.log_view_over(base) =~= la.log_view_over(base));
}

/// [A23, F2] A host compaction between two calls keeps the boundary invariant: the node
/// after it is a node the next call may start from, with the same ghost log and I/O records.
pub proof fn theorem_compact_keeps_wf<T: Storage>(a: RawNode<T>, b: RawNode<T>)
    requires
        a.wf(),
        node_compacted(a, b),
        compact_host_ok(a.raft, b.raft),
    ensures
        b.wf(),
        b.raft.log@@ == a.raft.log@@,
        b.raft.log_view() == a.raft.log_view(),
        b.raft.state_view() == a.raft.state_view(),
        crate::ports::raftrs_exec_bridge::rn_call(a, b),
{
    lemma_compact_keeps_view(a.raft, b.raft);
    crate::protocol::Raft::ghost_log::lemma_log_grows_refl(a.raft.log@@);
    crate::protocol::ghost_log_exec::lemma_grows_refl(a.sent@@);
    crate::protocol::ghost_log_exec::lemma_grows_refl(a.recvd@@);
}

/// Sequence `y` has the first `n` entries of `x`.
pub open spec fn kept_below(x: Seq<LLogEntry>, y: Seq<LLogEntry>, n: int) -> bool {
    &&& n <= y.len()
    &&& forall|k: int| 0 <= k < n ==> #[trigger] y[k] == x[k]
}

/// [A23, F3] No call rewrites what the view reads from the replay. After any call of a
/// node, the replayed spec log is, at every position the node had compacted when the call
/// began, what it was; or the call installed a snapshot and the replayed log starts with
/// that snapshot's prefix (`installed_after`). From the specification's actions
/// (`theorem_committed_prefix_kept`): the compacted positions are committed ones.
pub proof fn theorem_step_keeps_compacted<T: Storage>(a: RawNode<T>, b: RawNode<T>)
    requires
        a.wf(),
        crate::ports::raftrs_exec_bridge::rn_call(a, b),
    ensures
        kept_below(a.raft.base(), b.raft.base(), a.raft.r.raft_log.compacted_floor())
            || installed_after(a.raft.log@@, b.raft.log@@, replay(b.raft.log@@)),
{
    a.raft.r.raft_log.store.lemma_index_facts();
    theorem_committed_prefix_kept(a.raft.log@@, b.raft.log@@, b.raft.c@);
    let sa = replay(a.raft.log@@);
    let sb = replay(b.raft.log@@);
    let f = a.raft.r.raft_log.compacted_floor();
    // the floor is a committed position of the log (`RaftLog::wf`), and the coupling reads both off the replay
    assert(sa == a.raft.state_view());
    assert(f <= sa.commit_index);
    assert(f <= sa.log.len());
    if prefix_kept(sa, sb) {
        if f > 0 {
            assert(sb.log[f - 1] == sa.log[f - 1]);
        }
        assert forall|k: int| 0 <= k < f implies #[trigger] sb.log[k] == sa.log[k] by {}
    }
}

// ---------------------------------------------------------------
// [A23-3, A26-3] Compaction in the run theorem
// ---------------------------------------------------------------

/// [A23-3] What the host may do to a node between two calls: nothing, or compact its store within the bounds
/// (`compact_host_ok`). A compaction is the host's write to its own store: the node is not called, so no event of
/// the ghost log records it; its condition is a premise of the run.
pub open spec fn rn_host<T: Storage>(a: RawNode<T>, b: RawNode<T>) -> bool {
    b == a || (node_compacted(a, b) && compact_host_ok(a.raft, b.raft))
}

/// [A23-3] One call of a node, the host having compacted (or not) since the call before.
pub open spec fn rn_call_h<T: Storage>(a: RawNode<T>, b: RawNode<T>) -> bool {
    exists|m: RawNode<T>| #[trigger] rn_host(a, m) && rn_call(m, b)
}

/// [A23-3] `rn_run_ok` for a host that compacts between calls: `st[c + 1]` is the node after a call that began
/// from `st[c]` or from `st[c]` with its store compacted.
pub open spec fn rn_run_ok_h<T: Storage>(u: Set<u64>, i: int, st: Seq<RawNode<T>>, ts: Seq<int>, te: Seq<int>) -> bool {
    &&& st.len() == ts.len() + 1
    &&& te.len() == ts.len()
    &&& rn_fresh(st[0])
    &&& st[0].raft.universe() == u
    &&& rank(u, st[0].raft.r.id) == i
    &&& forall|c: int| 0 <= c < ts.len() ==> #[trigger] rn_call_h(st[c], st[c + 1])
    &&& gx::timing_ok(rn_run(st, ts, te))
}

/// [A23-3] A compaction before a call is absorbed by the call: the compacted node has the same ghost log, records
/// and constants, and the invariant (`theorem_compact_keeps_wf`).
pub proof fn lemma_host_then_call<T: Storage>(a: RawNode<T>, b: RawNode<T>)
    requires a.wf(), rn_call_h(a, b),
    ensures rn_call(a, b),
{
    let m = choose|m: RawNode<T>| #[trigger] rn_host(a, m) && rn_call(m, b);
    if m != a {
        theorem_compact_keeps_wf(a, m);
    }
}

proof fn lemma_run_h_wf<T: Storage>(u: Set<u64>, i: int, st: Seq<RawNode<T>>, ts: Seq<int>, te: Seq<int>, c: int)
    requires rn_run_ok_h(u, i, st, ts, te), 0 <= c < st.len(),
    ensures st[c].wf(),
    decreases c,
{
    if c > 0 {
        lemma_run_h_wf(u, i, st, ts, te, c - 1);
        assert(rn_call_h(st[c - 1], st[c - 1 + 1]));
        lemma_host_then_call(st[c - 1], st[c]);
    }
}

/// [A23-3] A run with compactions between the calls is a run the run theorem covers.
pub proof fn lemma_run_h<T: Storage>(u: Set<u64>, i: int, st: Seq<RawNode<T>>, ts: Seq<int>, te: Seq<int>)
    requires rn_run_ok_h(u, i, st, ts, te),
    ensures crate::ports::raftrs_exec_bridge::rn_run_ok(u, i, st, ts, te),
{
    assert forall|c: int| 0 <= c < ts.len() implies #[trigger] rn_call(st[c], st[c + 1]) by {
        lemma_run_h_wf(u, i, st, ts, te, c);
        assert(rn_call_h(st[c], st[c + 1]));
        lemma_host_then_call(st[c], st[c + 1]);
    }
}

/// [A23-3] `theorem_exec_raftrs` for hosts that compact: in every run of fresh nodes of one universe in which each
/// call is a wrapped step and, between calls, each host leaves its node alone or compacts its store within the
/// bounds (`rn_host`), under P1-P3, the schedule exists and the safety invariant holds after every step of it.
pub proof fn theorem_exec_raftrs_compact<T: Storage>(u: Set<u64>, sts: Seq<Seq<RawNode<T>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires
        0 < u.len() <= u64::MAX,
        cfg0_ok(u.len() as int, idx_view(u, u)),
        sts.len() == u.len(), ts.len() == u.len(), te.len() == u.len(),
        forall|i: int| 0 <= i < u.len() ==> rn_run_ok_h(u, i, #[trigger] sts[i], ts[i], te[i]),
        gx::net_ok::<RaftP, RaftRsWire>(RaftRsWire { u: u }, rs_cfg(u), rn_runs(sts, ts, te)),
    ensures
        certs_ok(gx::finals(rn_runs(sts, ts, te)), u.len() as int, idx_view(u, u)),
        sched_ok(gx::finals(rn_runs(sts, ts, te)), u.len() as int, idx_view(u, u), sched),
        causal(gx::finals(rn_runs(sts, ts, te)), u.len() as int, idx_view(u, u), sched),
        forall|i: int| 0 <= i < u.len() ==> #[trigger] count(sched, i, sched.len() as int) == nsegs(gx::finals(rn_runs(sts, ts, te))[i]),
        forall|k: int| 0 <= k <= sched.len() ==>
            RaftSafetyInvariant(#[trigger] ds_at(gx::finals(rn_runs(sts, ts, te)), u.len() as int, idx_view(u, u), sched, k)),
{
    assert forall|i: int| 0 <= i < u.len() implies crate::ports::raftrs_exec_bridge::rn_run_ok(u, i, #[trigger] sts[i], ts[i], te[i]) by {
        lemma_run_h(u, i, sts[i], ts[i], te[i]);
    }
    theorem_exec_raftrs(u, sts, ts, te)
}

} // verus!
