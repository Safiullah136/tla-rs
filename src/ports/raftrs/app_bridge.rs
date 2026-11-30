//! [A26-1] The application channel, end to end: what any two nodes of a run deliver to their applications agrees.
//! A delivery is recorded by an `Expose(Deliver)` mark at a boundary of its node's log and reads the replay there
//! (`delivered_ok`, `surface/bindings.rs`). That replay is the node's state at a point of the composed behavior
//! (`lemma_closed_pos`, `ds_props`), and an entry committed at one point of a behavior is the entry committed at
//! that index at every other (`theorem_committed_stable`). So State Machine Safety, a statement about the
//! specification's logs, reaches the entries the applications are actually handed. Proof only. Port-owned.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::ghost_log::{Entry as GEntry, RaftP, replay};
use crate::protocol::Raft::ghost_log_compose::{certs_ok, sched_ok, causal, count, nsegs, seg_lo, ds_at, behavior_of, theorem_compose, lemma_ds_at_props, lemma_ds_props_node};
use crate::protocol::Raft::refinement_proof::committed::theorem_committed_stable;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_core as gk;
use crate::ports::raftrs::surface::bindings::{Delivery, delivery_to, delivery_reads, delivery_at, delivery_recorded, delivered_ok};
use crate::ports::raftrs::surface::views::entry_view;
use crate::ports::raftrs::eraftpb::Entry;
use crate::ports::raftrs::raw_node::RawNode;
use crate::ports::raftrs::storage::Storage;
use crate::ports::raftrs::surface::views::idx_view;
use crate::protocol::Raft::ghost_log_compose::cfg0_ok;
use crate::protocol::ghost_log_exec as gx;
use crate::ports::raftrs_exec_bridge::{rn_run_ok, rn_runs, rs_cfg, RaftRsWire, lemma_rn_kept, theorem_exec_raftrs};

verus! {

/// A node's count of scheduled segments takes every value up to its last.
pub proof fn lemma_count_reaches(sched: Seq<int>, i: int, c: int, m: int) -> (k: int)
    requires 0 <= m <= sched.len(), 0 <= c <= count(sched, i, m),
    ensures 0 <= k <= m, count(sched, i, k) == c,
    decreases m,
{
    if count(sched, i, m) == c {
        m
    } else {
        lemma_count_reaches(sched, i, c, m - 1)
    }
}

/// A boundary of a node's log is where the node stands at some step of the schedule.
pub proof fn lemma_boundary_state(logs: Seq<Seq<GEntry>>, n: int, cfg0: Set<int>, sched: Seq<int>, i: int, p: int) -> (k: int)
    requires
        certs_ok(logs, n, cfg0), sched_ok(logs, n, cfg0, sched), causal(logs, n, cfg0, sched),
        count(sched, i, sched.len() as int) == nsegs(logs[i]),
        0 <= i < n,
        0 <= p <= logs[i].len(), gk::fully_closed::<RaftP>(logs[i].take(p)),
    ensures
        0 <= k <= sched.len(),
        ds_at(logs, n, cfg0, sched, k).num_servers == n,
        ds_at(logs, n, cfg0, sched, k).server_states[i] == replay(logs[i].take(p)),
{
    crate::ports::raftrs_crash_run::lemma_closed_pos(logs[i], p);
    let c = gc::nsegs::<RaftP>(logs[i].take(p));
    let k = lemma_count_reaches(sched, i, c, sched.len() as int);
    lemma_ds_at_props(logs, n, cfg0, sched, k);
    lemma_ds_props_node(logs, n, cfg0, sched, k, ds_at(logs, n, cfg0, sched, k), i);
    k
}

/// Two steps of the composed behavior: what a server holds committed at one, any server holds committed at the
/// other (`theorem_committed_stable` at the schedule's behavior).
pub proof fn lemma_committed_at_steps(logs: Seq<Seq<GEntry>>, n: int, cfg0: Set<int>, sched: Seq<int>, k1: int, k2: int, i: int, j: int, x: int)
    requires
        certs_ok(logs, n, cfg0), sched_ok(logs, n, cfg0, sched), causal(logs, n, cfg0, sched),
        0 <= k1 <= sched.len(), 0 <= k2 <= sched.len(),
        0 <= i < ds_at(logs, n, cfg0, sched, k1).num_servers, 0 <= j < ds_at(logs, n, cfg0, sched, k2).num_servers,
        0 <= x < ds_at(logs, n, cfg0, sched, k1).server_states[i].commit_index,
        x < ds_at(logs, n, cfg0, sched, k2).server_states[j].commit_index,
    ensures
        x < ds_at(logs, n, cfg0, sched, k1).server_states[i].log.len(), x < ds_at(logs, n, cfg0, sched, k2).server_states[j].log.len(),
        ds_at(logs, n, cfg0, sched, k1).server_states[i].log[x] == ds_at(logs, n, cfg0, sched, k2).server_states[j].log[x],
{
    let b = behavior_of(logs, n, cfg0, sched);
    theorem_compose(logs, n, cfg0, sched);
    assert(b.len() == sched.len() + 1);
    assert(b[k1] == ds_at(logs, n, cfg0, sched, k1));
    assert(b[k2] == ds_at(logs, n, cfg0, sched, k2));
    theorem_committed_stable(b, k1, k2, i, j, x);
}

/// [A26-1] Entries committed at two boundaries of two certified logs of one run agree at every common index.
#[verifier::rlimit(100)] // the composition's definitions in scope (default 10 exceeded; passes at 100 in its own solver)
#[verifier::spinoff_prover]
pub proof fn theorem_committed_at_boundaries(logs: Seq<Seq<GEntry>>, n: int, cfg0: Set<int>, sched: Seq<int>, i: int, j: int, p1: int, p2: int, idx: int)
    requires
        certs_ok(logs, n, cfg0), sched_ok(logs, n, cfg0, sched), causal(logs, n, cfg0, sched),
        forall|x: int| 0 <= x < n ==> #[trigger] count(sched, x, sched.len() as int) == nsegs(logs[x]),
        0 <= i < n, 0 <= j < n,
        0 <= p1 <= logs[i].len(), gk::fully_closed::<RaftP>(logs[i].take(p1)),
        0 <= p2 <= logs[j].len(), gk::fully_closed::<RaftP>(logs[j].take(p2)),
        1 <= idx <= replay(logs[i].take(p1)).commit_index,
        idx <= replay(logs[j].take(p2)).commit_index,
    ensures
        idx <= replay(logs[i].take(p1)).log.len(), idx <= replay(logs[j].take(p2)).log.len(),
        replay(logs[i].take(p1)).log[idx - 1] == replay(logs[j].take(p2)).log[idx - 1],
{
    assert(count(sched, i, sched.len() as int) == nsegs(logs[i]));
    assert(count(sched, j, sched.len() as int) == nsegs(logs[j]));
    let k1 = lemma_boundary_state(logs, n, cfg0, sched, i, p1);
    let k2 = lemma_boundary_state(logs, n, cfg0, sched, j, p2);
    lemma_committed_at_steps(logs, n, cfg0, sched, k1, k2, i, j, idx - 1);
}

/// The specification's entry a delivery hands the application at `idx`, if it covers that index.
pub open spec fn delivered_at(u: Set<u64>, d: Delivery, idx: int) -> Option<LLogEntry> {
    match d {
        Delivery::Entries(es) => {
            if es.len() > 0 && es[0].index as int <= idx < es[0].index + es.len() { Some(entry_view(u, es[idx - es[0].index])) } else { None }
        }
        Delivery::Snapshot(sn) => {
            if 1 <= idx <= sn.spec_metadata().index { Some(sn.prefix@[idx - 1]) } else { None }
        }
    }
}

/// [A26-1] What two nodes of a run delivered to their applications agrees: two deliveries, each recorded in its
/// node's certified log, hand out the same entry at every index both cover.
pub proof fn theorem_deliveries_agree(logs: Seq<Seq<GEntry>>, n: int, cfg0: Set<int>, sched: Seq<int>, u: Set<u64>, i: int, j: int, a: Delivery, b: Delivery, idx: int)
    requires
        certs_ok(logs, n, cfg0), sched_ok(logs, n, cfg0, sched), causal(logs, n, cfg0, sched),
        forall|x: int| 0 <= x < n ==> #[trigger] count(sched, x, sched.len() as int) == nsegs(logs[x]),
        0 <= i < n, 0 <= j < n,
        delivery_recorded(u, a, logs[i]), delivery_recorded(u, b, logs[j]),
        // the entries of a batch follow one another (`delivery_follows`)
        a is Entries ==> forall|t: int| 0 <= t < a->Entries_0.len() ==> #[trigger] a->Entries_0[t].index as int == a->Entries_0[0].index + t,
        b is Entries ==> forall|t: int| 0 <= t < b->Entries_0.len() ==> #[trigger] b->Entries_0[t].index as int == b->Entries_0[0].index + t,
        delivered_at(u, a, idx) is Some, delivered_at(u, b, idx) is Some,
    ensures
        delivered_at(u, a, idx) == delivered_at(u, b, idx),
{
    let p1 = choose|p: int| #[trigger] delivery_at(u, a, logs[i], p);
    let p2 = choose|p: int| #[trigger] delivery_at(u, b, logs[j], p);
    let s1 = replay(logs[i].take(p1));
    let s2 = replay(logs[j].take(p2));
    // each delivery's entry at `idx` is its mark's replayed entry there, committed
    assert(1 <= idx <= s1.commit_index && idx <= s1.log.len() && delivered_at(u, a, idx) == Some(s1.log[idx - 1])) by {
        match a {
            Delivery::Entries(es) => {
                let t = idx - es[0].index;
                assert(es[t].index as int == idx);
            }
            Delivery::Snapshot(sn) => {
                assert(sn.prefix@[idx - 1] == s1.log.take(sn.spec_metadata().index as int)[idx - 1]);
            }
        }
    }
    assert(1 <= idx <= s2.commit_index && idx <= s2.log.len() && delivered_at(u, b, idx) == Some(s2.log[idx - 1])) by {
        match b {
            Delivery::Entries(es) => {
                let t = idx - es[0].index;
                assert(es[t].index as int == idx);
            }
            Delivery::Snapshot(sn) => {
                assert(sn.prefix@[idx - 1] == s2.log.take(sn.spec_metadata().index as int)[idx - 1]);
            }
        }
    }
    theorem_committed_at_boundaries(logs, n, cfg0, sched, i, j, p1, p2, idx);
}

/// [A26-1] raft-rs, end to end, for the applications: in every run of fresh nodes of one universe (each call a
/// wrapped step, under P1-P3, as `theorem_exec_raftrs`), any two deliveries any two nodes made to their applications
/// hand out the same entry at every index both cover. What the host is handed is what `deliver` recorded
/// (`RawNode::delivered`), so this is about the entries and snapshots the applications really received.
pub proof fn theorem_exec_raftrs_app<T: Storage>(u: Set<u64>, sts: Seq<Seq<RawNode<T>>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>, i: int, j: int, ka: int, kb: int, idx: int)
    requires
        0 < u.len() <= u64::MAX,
        cfg0_ok(u.len() as int, idx_view(u, u)),
        sts.len() == u.len(), ts.len() == u.len(), te.len() == u.len(),
        forall|x: int| 0 <= x < u.len() ==> rn_run_ok(u, x, #[trigger] sts[x], ts[x], te[x]),
        gx::net_ok::<RaftP, RaftRsWire>(RaftRsWire { u: u }, rs_cfg(u), rn_runs(sts, ts, te)),
        0 <= i < u.len(), 0 <= j < u.len(),
        0 <= ka < sts[i].last().delivered@@.len(), 0 <= kb < sts[j].last().delivered@@.len(),
        delivered_at(u, sts[i].last().delivered@@[ka], idx) is Some,
        delivered_at(u, sts[j].last().delivered@@[kb], idx) is Some,
    ensures
        delivered_at(u, sts[i].last().delivered@@[ka], idx) == delivered_at(u, sts[j].last().delivered@@[kb], idx),
{
    let n = u.len() as int;
    let cfg0 = idx_view(u, u);
    let runs = rn_runs(sts, ts, te);
    let logs = gx::finals(runs);
    let sched = theorem_exec_raftrs(u, sts, ts, te);
    let si = sts[i].last();
    let sj = sts[j].last();
    assert(rn_run_ok(u, i, sts[i], ts[i], te[i]));
    assert(rn_run_ok(u, j, sts[j], ts[j], te[j]));
    lemma_rn_kept(u, i, sts[i], ts[i], te[i], sts[i].len() - 1);
    lemma_rn_kept(u, j, sts[j], ts[j], te[j], sts[j].len() - 1);
    assert(logs[i] == gx::final_log(runs[i]));
    assert(logs[j] == gx::final_log(runs[j]));
    assert(logs[i] == si.raft.log@@);
    assert(logs[j] == sj.raft.log@@);
    crate::ports::raftrs::outputs::lemma_delivered_member(si.delivered@@, si.deliver_base@, si.commit_since_index as int, u, si.raft.log@@, ka);
    crate::ports::raftrs::outputs::lemma_delivered_member(sj.delivered@@, sj.deliver_base@, sj.commit_since_index as int, u, sj.raft.log@@, kb);
    theorem_deliveries_agree(logs, n, cfg0, sched, u, i, j, si.delivered@@[ka], sj.delivered@@[kb], idx);
}

} // verus!
