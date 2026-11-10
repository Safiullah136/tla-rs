//! [B45, M5-4] The run of crashing raft-rs nodes, folded by hand (docs/ghost-log/raftrs/b45.md §3d).
//! Verification only: declared from `ports/mod.rs` like the compose bridge.
//!
//! A node's history is its incarnations' certified logs and the cuts of the crashed ones (`Hist`). Its events are
//! the segments each incarnation ran before its cut and, for a crashed one, the restart (`evs`). This part: the
//! events and where an event sits.

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::ghost_log::{Entry as GEntry, RaftP, replay, init_state};
use crate::protocol::Raft::crash::pre_at;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_core as core;
use crate::ports::raftrs::certs::{durable_pos, mark_hs, restart_log, cert_at, certs_ok_of, commits_ok, no_self_sends};
use crate::ports::raftrs_crash_run::{cut_ok, restarted, lemma_closed_pos, lemma_kpos_mono, lemma_cert_at_closed,
    lemma_restart_log_replay};

verus! {

/// A node's history: its incarnations' logs, and for each crashed one (all but the last) its cut.
pub struct Hist {
    pub incs: Seq<Seq<GEntry>>,
    pub cuts: Seq<int>,
}

/// A node's event: segment `k` of incarnation `j`, or incarnation `j`'s restart.
pub enum Ev {
    Seg { j: int, k: int },
    Restart { j: int },
}

pub open spec fn crashed(h: Hist, j: int) -> bool { j + 1 < h.incs.len() }

/// Incarnation `j`'s persisted certificate at its crash.
pub open spec fn p_of(h: Hist, j: int) -> int { durable_pos(h.incs[j]) }

/// The log incarnation `j + 1` starts with.
pub open spec fn rl_of(h: Hist, j: int) -> Seq<GEntry> {
    restart_log(h.incs[j].take(p_of(h, j)), mark_hs(h.incs[j][p_of(h, j)]))
}

/// Incarnation `j`'s first own segment (after its restart prefix).
pub open spec fn own_lo(h: Hist, j: int) -> int {
    if j <= 0 { 0 } else { gc::nsegs::<RaftP>(rl_of(h, j - 1)) }
}

/// The end of incarnation `j`'s run: the segments before its cut, or all of them.
pub open spec fn own_hi(h: Hist, j: int) -> int {
    if crashed(h, j) { gc::nsegs::<RaftP>(h.incs[j].take(h.cuts[j])) } else { gc::nsegs::<RaftP>(h.incs[j]) }
}

pub open spec fn nown(h: Hist, j: int) -> int {
    if own_hi(h, j) >= own_lo(h, j) { own_hi(h, j) - own_lo(h, j) } else { 0 }
}

/// Incarnation `j`'s events.
pub open spec fn inc_evs(h: Hist, j: int) -> Seq<Ev> {
    Seq::new(nown(h, j) as nat, |t: int| Ev::Seg { j, k: own_lo(h, j) + t })
        + if crashed(h, j) { seq![Ev::Restart { j }] } else { Seq::<Ev>::empty() }
}

/// The events of incarnations `0 .. j`.
pub open spec fn evs_upto(h: Hist, j: int) -> Seq<Ev>
    decreases j,
{
    if j <= 0 { Seq::<Ev>::empty() } else { evs_upto(h, j - 1) + inc_evs(h, j - 1) }
}

pub open spec fn evs(h: Hist) -> Seq<Ev> { evs_upto(h, h.incs.len() as int) }

pub open spec fn nevs_upto(h: Hist, j: int) -> int { evs_upto(h, j).len() as int }

/// The events of the first incarnations are a prefix of those of more.
pub proof fn lemma_evs_prefix(h: Hist, j1: int, j2: int)
    requires 0 <= j1 <= j2,
    ensures
        evs_upto(h, j1).len() <= evs_upto(h, j2).len(),
        forall|e: int| 0 <= e < evs_upto(h, j1).len() ==> #[trigger] evs_upto(h, j2)[e] == evs_upto(h, j1)[e],
    decreases j2 - j1,
{
    if j1 < j2 {
        lemma_evs_prefix(h, j1, j2 - 1);
        let a = evs_upto(h, j2 - 1);
        assert(evs_upto(h, j2) == a + inc_evs(h, j2 - 1));
        assert forall|e: int| 0 <= e < evs_upto(h, j1).len() implies #[trigger] evs_upto(h, j2)[e] == evs_upto(h, j1)[e] by {
            assert(evs_upto(h, j2)[e] == a[e]);
        }
    }
}

/// The event at offset `t` of incarnation `j`'s events.
pub proof fn lemma_evs_at(h: Hist, j: int, t: int)
    requires 0 <= j < h.incs.len(), 0 <= t < inc_evs(h, j).len(),
    ensures
        nevs_upto(h, j) + t < evs(h).len(),
        evs(h)[nevs_upto(h, j) + t] == inc_evs(h, j)[t],
{
    lemma_evs_prefix(h, j + 1, h.incs.len() as int);
    assert(evs_upto(h, j + 1) == evs_upto(h, j) + inc_evs(h, j));
    assert(evs_upto(h, j + 1)[nevs_upto(h, j) + t] == inc_evs(h, j)[t]);
}

/// Every event sits in one incarnation, at one offset.
pub proof fn lemma_evs_where(h: Hist, e: int) -> (jt: (int, int))
    requires 0 <= e < evs(h).len(),
    ensures
        0 <= jt.0 < h.incs.len(), 0 <= jt.1 < inc_evs(h, jt.0).len(),
        e == nevs_upto(h, jt.0) + jt.1,
{
    lemma_evs_where_upto(h, h.incs.len() as int, e)
}

proof fn lemma_evs_where_upto(h: Hist, j: int, e: int) -> (jt: (int, int))
    requires 0 <= j, 0 <= e < evs_upto(h, j).len(),
    ensures
        0 <= jt.0 < j, 0 <= jt.1 < inc_evs(h, jt.0).len(),
        e == nevs_upto(h, jt.0) + jt.1,
    decreases j,
{
    assert(j > 0);
    assert(evs_upto(h, j) == evs_upto(h, j - 1) + inc_evs(h, j - 1));
    if e < evs_upto(h, j - 1).len() {
        lemma_evs_where_upto(h, j - 1, e)
    } else {
        (j - 1, e - nevs_upto(h, j - 1))
    }
}

/// The incarnation and segment index of the state a node is in before its event `e`: the segment's, the cut's for
/// a restart, the last incarnation's end after its last event.
pub open spec fn pos_of(h: Hist, e: int) -> (int, int) {
    if 0 <= e < evs(h).len() {
        match evs(h)[e] {
            Ev::Seg { j, k } => (j, k),
            Ev::Restart { j } => (j, own_hi(h, j)),
        }
    } else {
        (h.incs.len() - 1, own_hi(h, h.incs.len() - 1))
    }
}

/// The state a node is in before its event `e`.
pub open spec fn state_before(h: Hist, e: int) -> LState {
    pre_at(h.incs[pos_of(h, e).0], pos_of(h, e).1)
}

// ---------------------------------------------------------------
// A valid history
// ---------------------------------------------------------------

/// An incarnation's log is a certificate of the port: certified, its Readies certified, its commits witnessed, no
/// append or snapshot sent to itself.
pub open spec fn inc_ok(l: Seq<GEntry>, c: LConstants, u: Set<u64>) -> bool {
    &&& gc::node_cert_from::<RaftP>(init_state(), l, c)
    &&& certs_ok_of(c, u, l)
    &&& commits_ok(l, c)
    &&& no_self_sends(l, c.my_id)
}

/// Incarnation `j` crashed at its cut, after persisting something of its own (one that persisted nothing of its own
/// emitted nothing and is left out: the next starts from the same log), and the next starts from its persisted
/// certificate.
pub open spec fn crash_ok(h: Hist, j: int) -> bool {
    &&& cut_ok(h.incs[j], h.cuts[j])
    &&& (j >= 1 ==> p_of(h, j) >= rl_of(h, j - 1).len())
    &&& h.incs[j + 1].len() >= rl_of(h, j).len()
    &&& h.incs[j + 1].take(rl_of(h, j).len() as int) == rl_of(h, j)
}

pub open spec fn hist_ok(h: Hist, c: LConstants, u: Set<u64>) -> bool {
    &&& h.incs.len() >= 1
    &&& h.cuts.len() + 1 == h.incs.len()
    &&& forall|j: int| 0 <= j < h.incs.len() ==> inc_ok(#[trigger] h.incs[j], c, u)
    &&& forall|j: int| 0 <= j < h.cuts.len() ==> #[trigger] crash_ok(h, j)
}

/// The state at the start of incarnation `j + 1`'s own part: the restarted persisted certificate of `j`.
pub proof fn lemma_restart_prefix_state(h: Hist, c: LConstants, u: Set<u64>, j: int)
    requires hist_ok(h, c, u), 0 <= j < h.cuts.len(),
    ensures
        h.incs[j + 1].len() >= rl_of(h, j).len(),
        h.incs[j + 1].take(rl_of(h, j).len() as int) == rl_of(h, j),
        core::fully_closed::<RaftP>(h.incs[j + 1].take(rl_of(h, j).len() as int)),
        own_lo(h, j + 1) == gc::nsegs::<RaftP>(h.incs[j + 1].take(rl_of(h, j).len() as int)),
        own_lo(h, j + 1) <= gc::nsegs::<RaftP>(h.incs[j + 1]),
        pre_at(h.incs[j + 1], own_lo(h, j + 1)) == restarted(cert_at(h.incs[j], p_of(h, j)).view),
{
    assert(crash_ok(h, j));
    let l = h.incs[j];
    let p = p_of(h, j);
    let rl = rl_of(h, j);
    let l1 = h.incs[j + 1];
    assert(l1.take(rl.len() as int) == rl);
    assert(core::fully_closed::<RaftP>(rl)) by {
        assert(core::is_close(rl.last()));
    }
    lemma_closed_pos(l1, rl.len() as int);
    lemma_restart_log_replay(l.take(p), mark_hs(l[p]));
}

/// Incarnation `j`'s own segments lie within its log, and a crashed one's end is its cut's state.
pub proof fn lemma_own_bounds(h: Hist, c: LConstants, u: Set<u64>, j: int)
    requires hist_ok(h, c, u), 0 <= j < h.incs.len(),
    ensures
        0 <= own_lo(h, j) <= own_hi(h, j) <= gc::nsegs::<RaftP>(h.incs[j]),
        nown(h, j) == own_hi(h, j) - own_lo(h, j),
        crashed(h, j) ==> pre_at(h.incs[j], own_hi(h, j)) == replay(h.incs[j].take(h.cuts[j])),
{
    let l = h.incs[j];
    assert(inc_ok(l, c, u));
    assert(l.take(l.len() as int) =~= l);
    core::lemma_boundaries_basic::<RaftP>(l);
    if j >= 1 {
        lemma_restart_prefix_state(h, c, u, j - 1);
    }
    if crashed(h, j) {
        assert(crash_ok(h, j));
        let x = h.cuts[j];
        lemma_cert_at_closed(c, u, l, x);
        lemma_closed_pos(l, x);
        if j >= 1 {
            lemma_kpos_mono(l, rl_of(h, j - 1).len() as int, x);
        }
    } else if j >= 1 {
        lemma_kpos_mono(l, rl_of(h, j - 1).len() as int, l.len() as int);
    }
}

/// The state after event `e`.
pub open spec fn state_after(h: Hist, e: int) -> LState {
    match evs(h)[e] {
        Ev::Seg { j, k } => pre_at(h.incs[j], k + 1),
        Ev::Restart { j } => restarted(cert_at(h.incs[j], p_of(h, j)).view),
    }
}

/// The state after an event is the state before the next.
pub proof fn lemma_next_state(h: Hist, c: LConstants, u: Set<u64>, e: int)
    requires hist_ok(h, c, u), 0 <= e < evs(h).len(),
    ensures state_after(h, e) == state_before(h, e + 1),
{
    let (j, t) = lemma_evs_where(h, e);
    lemma_evs_at(h, j, t);
    lemma_own_bounds(h, c, u, j);
    let m = h.incs.len() as int;
    if t < nown(h, j) {
        assert(evs(h)[e] == Ev::Seg { j, k: own_lo(h, j) + t });
        if t + 1 < nown(h, j) {
            lemma_evs_at(h, j, t + 1);
        } else if crashed(h, j) {
            lemma_evs_at(h, j, t + 1);
            assert(inc_evs(h, j)[t + 1] == Ev::Restart { j });
        } else {
            assert(j == m - 1);
            assert(nevs_upto(h, j + 1) == e + 1);
            assert(evs(h).len() == e + 1);
        }
    } else {
        assert(crashed(h, j) && t == nown(h, j));
        assert(evs(h)[e] == Ev::Restart { j });
        lemma_restart_prefix_state(h, c, u, j);
        lemma_own_bounds(h, c, u, j + 1);
        assert(nevs_upto(h, j + 1) == e + 1);
        if nown(h, j + 1) > 0 || crashed(h, j + 1) {
            lemma_evs_at(h, j + 1, 0);
            if nown(h, j + 1) == 0 {
                assert(inc_evs(h, j + 1)[0] == Ev::Restart { j: j + 1 });
            }
        } else {
            assert(j + 1 == m - 1);
            assert(evs(h).len() == e + 1) by {
                lemma_evs_prefix(h, j + 2, m);
            }
        }
    }
}

} // verus!
