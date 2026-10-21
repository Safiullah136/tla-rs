//! [T-slice] Extending a composed run by one segment (acceptance point 1 of roadmap §5). A run is the stores' and
//! the environment node's logs with a causal schedule (`compose.rs`, `theorem_compose_tikv`); here a run is kept
//! *complete* (every segment of every log scheduled) and extended one segment at a time: appending `action_seg`
//! to one node's log and that node to the schedule keeps the run composed, provided the new segment is certified
//! (the node's `log_inv`) and its evidence holds in the run's final state (`ev_ok`). This is what the store
//! contract's appends (`ports/tikv/surface/store.rs`) are checked against, segment by segment, so that any run a
//! driver produces is a behaviour of the spec.

use vstd::prelude::*;
use super::model::*;
use super::ghost_log::*;
use super::compose::*;
use super::t0_instance::{lemma_action_seg_prefix, lemma_action_seg_boundaries};
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::protocol::ghost_log_core::{boundaries, last_boundary, lemma_boundaries_basic, replay_from};

verus! {

/// Every segment of every log has been scheduled.
pub open spec fn complete(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> bool {
    forall|i: int| 0 <= i < cfg.n + 1 ==> #[trigger] gc::count(sched, i, sched.len() as int) == gc::nsegs::<TikvP>(logs[i])
}

/// A log that ends at a segment's close (or is empty): no marks after its last segment, so its last boundary
/// is its length (the logs the drivers build, from `action_seg`).
pub open spec fn ends_closed(log: Seq<Entry>) -> bool {
    log.len() == 0 || crate::protocol::ghost_log_core::is_close(log.last())
}

/// A composed run: certified logs ending at closes, a causal schedule, complete. Opaque: the drivers carry it
/// without unfolding it; the lemmas here reveal it.
#[verifier::opaque]
pub open spec fn composed(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> bool {
    &&& gc::certs_ok::<TikvP>(cfg, logs)
    &&& gc::sched_ok::<TikvP>(cfg, logs, sched)
    &&& gc::causal::<TikvP>(cfg, logs, sched)
    &&& complete(cfg, logs, sched)
    &&& forall|i: int| 0 <= i < cfg.n + 1 ==> ends_closed(#[trigger] logs[i])
}

/// The composed state at the end of the run.
pub open spec fn final_state(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> DState {
    gc::ds_at::<TikvP>(cfg, logs, sched, sched.len() as int)
}

// ---------------------------------------------------------------------------------------------------
// Counting over a pushed schedule
// ---------------------------------------------------------------------------------------------------

pub proof fn lemma_count_push(sched: Seq<int>, i: int, j: int, k: int)
    requires 0 <= k <= sched.len(),
    ensures gc::count(sched.push(i), j, k) == gc::count(sched, j, k),
    decreases k,
{
    if k > 0 {
        lemma_count_push(sched, i, j, k - 1);
        assert(sched.push(i)[k - 1] == sched[k - 1]);
    }
}

pub proof fn lemma_count_push_last(sched: Seq<int>, i: int, j: int)
    ensures gc::count(sched.push(i), j, sched.len() as int + 1) == gc::count(sched, j, sched.len() as int) + (if i == j { 1int } else { 0int }),
{
    lemma_count_push(sched, i, j, sched.len() as int);
    assert(sched.push(i)[sched.len() as int] == i);
}

// ---------------------------------------------------------------------------------------------------
// The segments of a log with one segment appended
// ---------------------------------------------------------------------------------------------------

/// A log ending at a close has its length as its last boundary, and is fully closed.
pub proof fn lemma_closed_last_boundary(log: Seq<Entry>)
    requires ends_closed(log),
    ensures
        boundaries::<TikvP>(log).last() == log.len(), gc::seg_lo::<TikvP>(log, gc::nsegs::<TikvP>(log)) == log.len(),
        fully_closed(log),
{
    lemma_boundaries_basic::<TikvP>(log);
    if log.len() == 0 {
        assert(boundaries::<TikvP>(log) =~= seq![0int]);
    } else {
        assert(boundaries::<TikvP>(log) == boundaries::<TikvP>(log.drop_last()).push(log.len() as int));
    }
}

/// `action_seg` appends one segment: the earlier segments are as they were; the new one is labelled by `label`,
/// starts at the log's replay and ends at the new log's.
pub proof fn lemma_action_seg_segs(cfg: TCfg, log: Seq<Entry>, label: TLabel)
    requires ends_closed(log),
    ensures
        gc::nsegs::<TikvP>(action_seg(cfg, log, label)) == gc::nsegs::<TikvP>(log) + 1,
        forall|k: int| 0 <= k < gc::nsegs::<TikvP>(log) ==>
            #[trigger] gc::seg_label::<TikvP>(action_seg(cfg, log, label), k) == gc::seg_label::<TikvP>(log, k),
        forall|k: int| 0 <= k < gc::nsegs::<TikvP>(log) ==>
            #[trigger] gc::seg_post_from::<TikvP>(proj_init(), action_seg(cfg, log, label), k) == gc::seg_post_from::<TikvP>(proj_init(), log, k),
        gc::seg_label::<TikvP>(action_seg(cfg, log, label), gc::nsegs::<TikvP>(log)) == label,
        gc::seg_post_from::<TikvP>(proj_init(), action_seg(cfg, log, label), gc::nsegs::<TikvP>(log)) == replay(action_seg(cfg, log, label)),
{
    let seg = action_seg(cfg, log, label);
    let n = gc::nsegs::<TikvP>(log);
    lemma_boundaries_basic::<TikvP>(log);
    lemma_action_seg_boundaries(cfg, log, label);
    lemma_action_seg_prefix(cfg, log, label);
    let b = boundaries::<TikvP>(log);
    let b2 = boundaries::<TikvP>(seg);
    assert(b2 == b.push(seg.len() as int));
    assert(b2.len() == b.len() + 1);
    assert forall|k: int| 0 <= k < n implies #[trigger] gc::seg_label::<TikvP>(seg, k) == gc::seg_label::<TikvP>(log, k) by {
        assert(b2[k + 1] == b[k + 1]);
        gc::lemma_boundaries_adjacent::<TikvP>(log, k);
        lemma_closed_last_boundary(log);
        lemma_boundaries_sorted(log, k + 1);
        lemma_boundaries_sorted(log, k);
        assert(0 < b[k + 1] <= log.len());
        assert(seg[b[k + 1] - 1] == log[b[k + 1] - 1]);
    }
    assert forall|k: int| 0 <= k < n implies #[trigger] gc::seg_post_from::<TikvP>(proj_init(), seg, k) == gc::seg_post_from::<TikvP>(proj_init(), log, k) by {
        assert(b2[k + 1] == b[k + 1]);
        lemma_closed_last_boundary(log);
        lemma_boundaries_sorted(log, k + 1);
        assert(seg.take(b[k + 1]) =~= log.take(b[k + 1]));
    }
    assert(b2[n + 1] == seg.len());
    assert(seg[seg.len() - 1] == Entry::Close(label));
    assert(seg.take(seg.len() as int) =~= seg);
}

/// Boundaries are non-decreasing: a boundary is at most the last.
pub proof fn lemma_boundaries_sorted(log: Seq<Entry>, k: int)
    requires 0 <= k < boundaries::<TikvP>(log).len(),
    ensures boundaries::<TikvP>(log)[k] <= boundaries::<TikvP>(log).last(), 0 <= boundaries::<TikvP>(log)[k] <= log.len(),
    decreases log.len(),
{
    lemma_boundaries_basic::<TikvP>(log);
    if log.len() > 0 {
        let b = boundaries::<TikvP>(log);
        let bd = boundaries::<TikvP>(log.drop_last());
        lemma_boundaries_basic::<TikvP>(log.drop_last());
        if crate::protocol::ghost_log_core::is_close(log.last()) {
            assert(b == bd.push(log.len() as int));
            if k < bd.len() {
                lemma_boundaries_sorted(log.drop_last(), k);
            }
        } else {
            assert(b == bd);
            lemma_boundaries_sorted(log.drop_last(), k);
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// Extending a run
// ---------------------------------------------------------------------------------------------------

/// The run with node `i`'s log extended by one segment and `i` appended to the schedule.
pub open spec fn ext_logs(cfg: TCfg, logs: Seq<Seq<Entry>>, i: int, label: TLabel) -> Seq<Seq<Entry>> {
    logs.update(i, action_seg(cfg, logs[i], label))
}

/// The composed states of the extended run agree with the run's up to its length.
pub proof fn lemma_ds_at_extend(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, i: int, label: TLabel, k: int)
    requires
        gc::sched_ok::<TikvP>(cfg, logs, sched), ends_closed(logs[i]), 0 <= i < cfg.n + 1, logs.len() == cfg.n + 1, 0 <= k <= sched.len(),
    ensures gc::ds_at::<TikvP>(cfg, ext_logs(cfg, logs, i, label), sched.push(i), k) == gc::ds_at::<TikvP>(cfg, logs, sched, k),
    decreases k,
{
    let logs2 = ext_logs(cfg, logs, i, label);
    let sched2 = sched.push(i);
    if k > 0 {
        lemma_ds_at_extend(cfg, logs, sched, i, label, k - 1);
        let j = sched[k - 1];
        assert(sched2[k - 1] == j);
        assert(0 <= j < cfg.n + 1 && gc::count(sched, j, k - 1) < gc::nsegs::<TikvP>(logs[j]));
        lemma_count_push(sched, i, j, k - 1);
        gc::lemma_count_nonneg(sched, j, k - 1);
        let c = gc::count(sched, j, k - 1);
        if j == i {
            lemma_action_seg_segs(cfg, logs[i], label);
            assert(logs2[i] == action_seg(cfg, logs[i], label));
            assert(c < gc::nsegs::<TikvP>(logs[i]));
            assert(gc::seg_post_from::<TikvP>(proj_init(), action_seg(cfg, logs[i], label), c) == gc::seg_post_from::<TikvP>(proj_init(), logs[i], c));
        } else {
            assert(logs2[j] == logs[j]);
        }
    }
}

/// The extended logs are certified.
proof fn lemma_extend_certs(cfg: TCfg, logs: Seq<Seq<Entry>>, i: int, label: TLabel)
    requires
        gc::certs_ok::<TikvP>(cfg, logs), 0 <= i < cfg.n + 1,
        log_inv(cfg, i, action_seg(cfg, logs[i], label)), fully_closed(action_seg(cfg, logs[i], label)),
    ensures gc::certs_ok::<TikvP>(cfg, ext_logs(cfg, logs, i, label)),
{
    let logs2 = ext_logs(cfg, logs, i, label);
    assert forall|j: int| 0 <= j < cfg.n + 1 implies gc::node_cert_from::<TikvP>(proj_init(), #[trigger] logs2[j], (cfg, j)) by {
        if j == i { assert(log_inv(cfg, i, action_seg(cfg, logs[i], label))); } else { assert(logs2[j] == logs[j]); }
    }
}

/// The extended schedule names segments that exist.
proof fn lemma_extend_sched(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, i: int, label: TLabel)
    requires
        gc::sched_ok::<TikvP>(cfg, logs, sched), 0 <= i < cfg.n + 1, logs.len() == cfg.n + 1, ends_closed(logs[i]),
        gc::count(sched, i, sched.len() as int) == gc::nsegs::<TikvP>(logs[i]),
    ensures gc::sched_ok::<TikvP>(cfg, ext_logs(cfg, logs, i, label), sched.push(i)),
{
    let logs2 = ext_logs(cfg, logs, i, label);
    let sched2 = sched.push(i);
    let len = sched.len() as int;
    let n = gc::nsegs::<TikvP>(logs[i]);
    lemma_action_seg_segs(cfg, logs[i], label);
    assert(logs2[i] == action_seg(cfg, logs[i], label));
    assert forall|k: int| 0 <= k < sched2.len() implies
        0 <= #[trigger] sched2[k] < cfg.n + 1 && gc::count(sched2, sched2[k], k) < gc::nsegs::<TikvP>(logs2[sched2[k]]) by {
        if k < len {
            lemma_count_push(sched, i, sched[k], k);
            if sched[k] == i { assert(gc::nsegs::<TikvP>(logs2[i]) == n + 1); } else { assert(logs2[sched[k]] == logs[sched[k]]); }
        } else {
            lemma_count_push(sched, i, i, len);
        }
    }
}

/// An admitted segment, read through its label (keeps the composed state's unfolding out of the schedule proof).
proof fn lemma_admits_unfold(cfg: TCfg, ds: DState, i: int, log: Seq<Entry>, k: int)
    requires TikvP::admits(cfg, ds, i, log, k),
    ensures ev_ok(cfg, global(cfg, ds), gc::seg_label::<TikvP>(log, k)),
{
}

proof fn lemma_admits_fold(cfg: TCfg, ds: DState, i: int, log: Seq<Entry>, k: int, label: TLabel)
    requires gc::seg_label::<TikvP>(log, k) == label, ev_ok(cfg, global(cfg, ds), label),
    ensures TikvP::admits(cfg, ds, i, log, k),
{
}

/// One step of the extended schedule is admitted: an earlier step runs the same segment from the same state, the
/// new step runs the appended segment from the run's final state.
proof fn lemma_extend_causal_step(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, i: int, label: TLabel, k: int)
    requires
        gc::sched_ok::<TikvP>(cfg, logs, sched), gc::causal::<TikvP>(cfg, logs, sched), 0 <= i < cfg.n + 1, logs.len() == cfg.n + 1, ends_closed(logs[i]),
        gc::count(sched, i, sched.len() as int) == gc::nsegs::<TikvP>(logs[i]),
        ev_ok(cfg, global(cfg, final_state(cfg, logs, sched)), label),
        0 <= k < sched.len() + 1,
    ensures
        TikvP::admits(cfg, gc::ds_at::<TikvP>(cfg, ext_logs(cfg, logs, i, label), sched.push(i), k), sched.push(i)[k],
            ext_logs(cfg, logs, i, label)[sched.push(i)[k]], gc::count(sched.push(i), sched.push(i)[k], k)),
{
    let seg = action_seg(cfg, logs[i], label);
    let logs2 = ext_logs(cfg, logs, i, label);
    let sched2 = sched.push(i);
    let len = sched.len() as int;
    let n = gc::nsegs::<TikvP>(logs[i]);
    lemma_action_seg_segs(cfg, logs[i], label);
    assert(logs2[i] == seg);
    lemma_ds_at_extend(cfg, logs, sched, i, label, k);
    let ds = gc::ds_at::<TikvP>(cfg, logs, sched, k);
    if k < len {
        assert(sched2[k] == sched[k]);
        lemma_count_push(sched, i, sched[k], k);
        gc::lemma_count_nonneg(sched, sched[k], k);
        let c = gc::count(sched, sched[k], k);
        assert(TikvP::admits(cfg, ds, sched[k], logs[sched[k]], c));
        lemma_admits_unfold(cfg, ds, sched[k], logs[sched[k]], c);
        if sched[k] == i {
            assert(c < n);
            assert(gc::seg_label::<TikvP>(seg, c) == gc::seg_label::<TikvP>(logs[i], c));
            lemma_admits_fold(cfg, ds, i, seg, c, gc::seg_label::<TikvP>(logs[i], c));
        } else {
            assert(logs2[sched[k]] == logs[sched[k]]);
        }
    } else {
        assert(sched2[k] == i);
        lemma_count_push(sched, i, i, len);
        assert(gc::count(sched2, i, len) == n);
        assert(gc::seg_label::<TikvP>(seg, n) == label);
        lemma_admits_fold(cfg, ds, i, seg, n, label);
    }
}

/// The extended schedule is causal.
proof fn lemma_extend_causal(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, i: int, label: TLabel)
    requires
        gc::sched_ok::<TikvP>(cfg, logs, sched), gc::causal::<TikvP>(cfg, logs, sched), 0 <= i < cfg.n + 1, logs.len() == cfg.n + 1, ends_closed(logs[i]),
        gc::count(sched, i, sched.len() as int) == gc::nsegs::<TikvP>(logs[i]),
        ev_ok(cfg, global(cfg, final_state(cfg, logs, sched)), label),
    ensures gc::causal::<TikvP>(cfg, ext_logs(cfg, logs, i, label), sched.push(i)),
{
    let logs2 = ext_logs(cfg, logs, i, label);
    let sched2 = sched.push(i);
    assert forall|k: int| 0 <= k < sched2.len() implies
        TikvP::admits(cfg, gc::ds_at::<TikvP>(cfg, logs2, sched2, k), #[trigger] sched2[k], logs2[sched2[k]], gc::count(sched2, sched2[k], k)) by {
        lemma_extend_causal_step(cfg, logs, sched, i, label, k);
    }
}

/// Appending a certified, admitted segment keeps the run composed; the final state moves to the segment's
/// post-state at node `i`.
pub proof fn lemma_extend(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, i: int, label: TLabel)
    requires
        composed(cfg, logs, sched), 0 <= i < cfg.n + 1,
        log_inv(cfg, i, action_seg(cfg, logs[i], label)), fully_closed(action_seg(cfg, logs[i], label)),
        ev_ok(cfg, global(cfg, final_state(cfg, logs, sched)), label),
    ensures
        composed(cfg, ext_logs(cfg, logs, i, label), sched.push(i)),
        final_state(cfg, ext_logs(cfg, logs, i, label), sched.push(i))
            == update_node(final_state(cfg, logs, sched), i, replay(action_seg(cfg, logs[i], label))),
{
    reveal(composed);
    let seg = action_seg(cfg, logs[i], label);
    let logs2 = ext_logs(cfg, logs, i, label);
    let sched2 = sched.push(i);
    let len = sched.len() as int;
    let n = gc::nsegs::<TikvP>(logs[i]);
    assert(ends_closed(logs[i]));
    lemma_action_seg_segs(cfg, logs[i], label);
    lemma_action_seg_prefix(cfg, logs[i], label);
    assert(ends_closed(seg));
    assert forall|j: int| 0 <= j < cfg.n + 1 implies ends_closed(#[trigger] logs2[j]) by {
        if j != i { assert(logs2[j] == logs[j]); }
    }
    lemma_extend_certs(cfg, logs, i, label);
    lemma_extend_sched(cfg, logs, sched, i, label);
    lemma_extend_causal(cfg, logs, sched, i, label);
    // complete
    assert forall|j: int| 0 <= j < cfg.n + 1 implies #[trigger] gc::count(sched2, j, sched2.len() as int) == gc::nsegs::<TikvP>(logs2[j]) by {
        lemma_count_push_last(sched, i, j);
        if j != i { assert(logs2[j] == logs[j]); } else { assert(logs2[i] == seg); }
    }
    // the final state
    lemma_ds_at_extend(cfg, logs, sched, i, label, len);
    lemma_count_push(sched, i, i, len);
    assert(logs2[i] == seg);
    assert(final_state(cfg, logs2, sched2) == TikvP::dstep(cfg, final_state(cfg, logs, sched), i, seg, n));
}

/// In a composed run's final state every node's component is its log's full replay.
pub proof fn lemma_final_replay(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>)
    requires composed(cfg, logs, sched),
    ensures
        forall|i: int| 0 <= i < cfg.n + 1 ==> #[trigger] node_at(final_state(cfg, logs, sched), i) == replay(logs[i]),
        final_state(cfg, logs, sched).stores.len() == cfg.n,
{
    reveal(composed);
    let len = sched.len() as int;
    let ds = final_state(cfg, logs, sched);
    gc::lemma_ds_at_props::<TikvP>(cfg, logs, sched, len);
    assert(gc::ds_props::<TikvP>(cfg, logs, sched, len, ds));
    assert(partition_ok(cfg, ds));
    assert forall|i: int| 0 <= i < cfg.n + 1 implies #[trigger] node_at(ds, i) == replay(logs[i]) by {
        assert(TikvP::node_of(ds, i) == node_at(ds, i));
        assert(gc::count(sched, i, len) == gc::nsegs::<TikvP>(logs[i]));
        assert(ends_closed(logs[i]));
        lemma_closed_last_boundary(logs[i]);
        assert(gc::seg_lo::<TikvP>(logs[i], gc::count(sched, i, len)) == logs[i].len());
        assert(logs[i].take(logs[i].len() as int) =~= logs[i]);
    }
}

/// A composed run's final state carries the spec's invariant (the partition and `inv`).
pub proof fn lemma_final_inv(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>)
    requires composed(cfg, logs, sched),
    ensures partition_ok(cfg, final_state(cfg, logs, sched)), inv(cfg.c, global(cfg, final_state(cfg, logs, sched))),
{
    reveal(composed);
    let len = sched.len() as int;
    gc::lemma_ds_at_props::<TikvP>(cfg, logs, sched, len);
    assert(gc::ds_props::<TikvP>(cfg, logs, sched, len, final_state(cfg, logs, sched)));
}

/// The empty run is composed.
pub proof fn lemma_composed_init(cfg: TCfg)
    requires tcfg_ok(cfg),
    ensures composed(cfg, Seq::new((cfg.n + 1) as nat, |i: int| Seq::<Entry>::empty()), Seq::<int>::empty()),
{
    reveal(composed);
    let logs = Seq::new((cfg.n + 1) as nat, |i: int| Seq::<Entry>::empty());
    assert forall|i: int| 0 <= i < cfg.n + 1 implies gc::node_cert_from::<TikvP>(proj_init(), #[trigger] logs[i], (cfg, i)) by {
        lemma_empty_log(cfg, i);
    }
    assert forall|i: int| 0 <= i < cfg.n + 1 implies #[trigger] gc::count(Seq::<int>::empty(), i, 0) == gc::nsegs::<TikvP>(logs[i]) by {
        assert(boundaries::<TikvP>(Seq::<Entry>::empty()) =~= seq![0int]);
    }
}

} // verus!
