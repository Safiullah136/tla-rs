//! [B45, M5] raft-rs with crashes: the composition of nodes that crash and restart, read off the
//! port's certificates (docs/ghost-log/raftrs/b45.md §3c, §3d). Verification only: declared from
//! `ports/mod.rs` like the compose bridge, so that the port does not depend on it.
//!
//! M5-2 (this part): the restart step a crash takes at its cut, read off the crashed incarnation's
//! log. K13 and the restored configuration are premises here: they are RaftOR's invariant at the
//! persisted certificate's state, an earlier state of the same run (M5-4).

use vstd::prelude::*;
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::ghost_log::{Entry as GEntry, RaftP, replay, init_state, LogField, LogValue, apply_set};
use crate::protocol::Raft::raft::{prefix_config, last_conf_index};
use crate::protocol::Raft::crash::{LRestartRS, superseded_conf_committed_rs, pre_at, lemma_chain, campaigning, log_prefix,
    lemma_chain_tail, lemma_chain_candidate, lemma_range_monotone, terms_bounded, restart_global_ok};
use crate::protocol::Raft::ghost_log::ActionLabel;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_core as core;
use crate::ports::raftrs::certs::{
    is_ready_mark, covered, durable_pos, cert_at, cert_ok_of, certs_ok_of, mark_hs, tv_early_ok, tv_from,
    durable_pos_upto, last_ready_pos, has_ready, durable_cert, restart_log, lemma_durable_pos_bounds,
    persisted_ok_log, lead_witness, persisted_witness,
};
use crate::ports::raftrs::eraftpb::HardState;

verus! {

// ---------------------------------------------------------------
// Positions of a certified log
// ---------------------------------------------------------------

/// Marks change no state: the replay at `b` is the replay at `a` when only marks lie between.
pub proof fn lemma_replay_marks(l: Seq<GEntry>, a: int, b: int)
    requires 0 <= a <= b <= l.len(), forall|t: int| a <= t < b ==> core::is_mark(#[trigger] l[t]),
    ensures replay(l.take(b)) == replay(l.take(a)),
    decreases b - a,
{
    if a < b {
        lemma_replay_marks(l, a, b - 1);
        assert(l.take(b) =~= l.take(b - 1).push(l[b - 1]));
        crate::protocol::Raft::ghost_log::lemma_replay_push_passive(l.take(b - 1), l[b - 1]);
    }
}

/// A closed position: the state there is the state before the segment that follows it.
pub proof fn lemma_closed_pos(l: Seq<GEntry>, p: int)
    requires 0 <= p <= l.len(), core::fully_closed::<RaftP>(l.take(p)),
    ensures
        0 <= gc::nsegs::<RaftP>(l.take(p)) <= gc::nsegs::<RaftP>(l),
        replay(l.take(p)) == pre_at(l, gc::nsegs::<RaftP>(l.take(p))),
{
    let lp = l.take(p);
    gc::lemma_boundaries_take::<RaftP>(l, p);
    core::lemma_boundaries_basic::<RaftP>(lp);
    core::lemma_boundaries_basic::<RaftP>(l);
    let bs = core::boundaries::<RaftP>(lp);
    let b = core::boundaries::<RaftP>(l);
    let k = bs.len() - 1;
    assert(b[k] == bs[k]);
    let lo = bs.last();
    assert(0 <= lo <= p);
    assert forall|t: int| lo <= t < p implies core::is_mark(#[trigger] l[t]) by {
        assert(lp[t] == l[t]);
    }
    lemma_replay_marks(l, lo, p);
    assert(gc::seg_lo::<RaftP>(l, k) == lo);
    assert(l.take(lo) =~= l.take(lo));
}

/// Segment starts increase strictly.
pub proof fn lemma_seg_lo_mono(l: Seq<GEntry>, k1: int, k2: int)
    requires 0 <= k1 < k2 <= gc::nsegs::<RaftP>(l),
    ensures gc::seg_lo::<RaftP>(l, k1) < gc::seg_lo::<RaftP>(l, k2),
    decreases k2 - k1,
{
    gc::lemma_boundaries_adjacent::<RaftP>(l, k1);
    if k1 + 1 < k2 {
        lemma_seg_lo_mono(l, k1 + 1, k2);
    }
}

/// A segment's start is a closed position, with as many segments before it as its index.
pub proof fn lemma_seg_lo_closed(l: Seq<GEntry>, k: int)
    requires 0 <= k <= gc::nsegs::<RaftP>(l),
    ensures
        0 <= gc::seg_lo::<RaftP>(l, k) <= l.len(),
        core::fully_closed::<RaftP>(l.take(gc::seg_lo::<RaftP>(l, k))),
        gc::nsegs::<RaftP>(l.take(gc::seg_lo::<RaftP>(l, k))) == k,
        replay(l.take(gc::seg_lo::<RaftP>(l, k))) == pre_at(l, k),
{
    let b = gc::seg_lo::<RaftP>(l, k);
    core::lemma_boundaries_basic::<RaftP>(l);
    core::lemma_boundaries_closes::<RaftP>(l);
    let bl = core::boundaries::<RaftP>(l);
    if b == 0 {
        assert(l.take(0) =~= Seq::<GEntry>::empty());
        assert(core::boundaries::<RaftP>(l.take(0)) =~= seq![0int]);
        if k > 0 {
            lemma_seg_lo_mono(l, 0, k);
        }
    } else {
        assert(core::is_close(l[b - 1]));
        let lb = l.take(b);
        assert(lb.last() == l[b - 1]);
        gc::lemma_boundaries_last_close::<RaftP>(l, b, b - 1);
        gc::lemma_boundaries_take::<RaftP>(l, b);
        let bs = core::boundaries::<RaftP>(lb);
        let m = bs.len() - 1;
        assert(bl[m] == b);
        if m < k {
            lemma_seg_lo_mono(l, m, k);
        } else if m > k {
            lemma_seg_lo_mono(l, k, m);
        }
    }
}

/// The durable position only grows with the log.
pub proof fn lemma_durable_pos_take(l: Seq<GEntry>, n: int)
    requires 0 <= n <= l.len(),
    ensures durable_pos(l.take(n)) <= durable_pos(l),
{
    let ln = l.take(n);
    lemma_durable_pos_bounds(ln, ln.len() as int);
    lemma_durable_pos_bounds(l, l.len() as int);
    let q = durable_pos(ln);
    if q >= 0 {
        assert(covered(ln, q));
        assert(crate::protocol::ghost_log_core::log_grows::<RaftP>(ln, l)) by { assert(l.take(ln.len() as int) =~= ln); }
        crate::protocol::ghost_log_certs::lemma_covered_grow::<RaftP>(ln, l, q);
        crate::protocol::ghost_log_certs::lemma_durable_pos_ge::<RaftP>(l, l.len() as int, q);
    }
}

// ---------------------------------------------------------------
// [M5-2] The restart step
// ---------------------------------------------------------------

/// The state a restart starts from: the persisted certificate's, stepped aside.
pub open spec fn restarted(v: LState) -> LState {
    LState {
        role: LServerRole::Follower,
        votes_granted: Set::<int>::empty(),
        pending_reads: Seq::<LReadReq>::empty(),
        served_ctxs: Set::<int>::empty(),
        ..v
    }
}

pub proof fn lemma_restart_log_replay(prev: Seq<GEntry>, hs: HardState)
    ensures replay(restart_log(prev, hs)) == restarted(replay(prev)),
{
    use crate::protocol::Raft::ghost_log::{lemma_replay_push_passive, lemma_replay_push_set};
    let l1 = prev.push(crate::ports::raftrs::certs::ready_mark_of(hs, 0));
    let l2 = l1.push(crate::ports::raftrs::certs::persisted_mark_of(0));
    let l3 = l2.push(GEntry::Tick);
    let l4 = l3.push(GEntry::Set(LogField::Role, LogValue::VRole(LServerRole::Follower)));
    let l5 = l4.push(GEntry::Set(LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty())));
    let l6 = l5.push(GEntry::Set(LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty())));
    let l7 = l6.push(GEntry::Set(LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty())));
    lemma_replay_push_passive(prev, crate::ports::raftrs::certs::ready_mark_of(hs, 0));
    lemma_replay_push_passive(l1, crate::ports::raftrs::certs::persisted_mark_of(0));
    lemma_replay_push_passive(l2, GEntry::Tick);
    lemma_replay_push_set(l3, LogField::Role, LogValue::VRole(LServerRole::Follower));
    lemma_replay_push_set(l4, LogField::VotesGranted, LogValue::VIntSet(Set::<int>::empty()));
    lemma_replay_push_set(l5, LogField::PendingReads, LogValue::VReads(Seq::<LReadReq>::empty()));
    lemma_replay_push_set(l6, LogField::ServedCtxs, LogValue::VIntSet(Set::<int>::empty()));
    lemma_replay_push_passive(l7, GEntry::Close(crate::protocol::Raft::ghost_log::ActionLabel::StepAside));
    assert(restart_log(prev, hs) == l7.push(GEntry::Close(crate::protocol::Raft::ghost_log::ActionLabel::StepAside)));
}

/// What a crash at position `x` of a certified incarnation log `l` leaves the cut to: the durable position, or a
/// later `Ready` the leader handed early messages with (`tv_early_ok` at its mark, `ready()`).
pub open spec fn cut_ok(l: Seq<GEntry>, x: int) -> bool {
    let p = durable_pos(l);
    &&& 0 <= p <= x < l.len()
    &&& is_ready_mark(l[x])
    &&& (x == p || (tv_early_ok(l.take(x + 1)) && replay(l.take(x)).role is Leader))
}

/// [M5-2] A crash at cut `x` of incarnation `l` and the restart from its persisted certificate `P` are one
/// `LRestartRS` step from the state at `x`: the log cut to `P`'s, `P`'s commit and configuration index, the term
/// and vote kept (between `P` and `x` the leader's Readies all carry `x`'s, and within that term it only appended).
pub proof fn lemma_restart_step(l: Seq<GEntry>, c: LConstants, u: Set<u64>, x: int)
    requires
        gc::node_cert_from::<RaftP>(init_state(), l, c),
        certs_ok_of(c, u, l),
        cut_ok(l, x),
        restart_global_ok(cert_at(l, durable_pos(l)).view, c),
    ensures ({
        let p = durable_pos(l);
        let v = cert_at(l, p).view;
        LRestartRS(replay(l.take(x)), replay(restart_log(l.take(p), mark_hs(l[p]))), c,
            v.log.len() as int, v.commit_index, v.conf_index, Seq::<LRaftMessage>::empty())
    }),
{
    let p = durable_pos(l);
    let kp = cert_at(l, p);
    let kx = cert_at(l, x);
    let v = kp.view;
    let s = replay(l.take(x));
    lemma_durable_pos_bounds(l, l.len() as int);
    assert(covered(l, p));
    reveal(crate::protocol::ghost_log_certs::certs_ok);
    assert(cert_ok_of(kp, c, u));
    assert(cert_ok_of(kx, c, u));
    assert(kx.view == s);
    lemma_restart_log_replay(l.take(p), mark_hs(l[p]));
    let s_ = restarted(v);
    if x == p {
        assert(s == v);
        assert(v.log.take(v.log.len() as int) =~= v.log);
    } else {
        // the term and vote: every Ready from the durable one on carries x's
        let lx = l.take(x + 1);
        let hx = mark_hs(l[x]);
        assert(lx[x] == l[x]);
        assert(last_ready_pos(lx) == x);
        lemma_durable_pos_take(l, x + 1);
        assert(tv_from(lx, durable_pos(lx), hx.term, hx.vote));
        assert(lx[p] == l[p]);
        assert(mark_hs(l[p]).term == hx.term && mark_hs(l[p]).vote == hx.vote);
        assert(v.current_term == s.current_term);
        assert(v.has_voted == s.has_voted && v.voted_for == s.voted_for);
        // the chain from p to x
        lemma_closed_pos(l, p);
        lemma_closed_pos(l, x);
        let k1 = gc::nsegs::<RaftP>(l.take(p));
        let k2 = gc::nsegs::<RaftP>(l.take(x));
        assert(k1 <= k2) by {
            gc::lemma_boundaries_take::<RaftP>(l.take(x), p);
            assert(l.take(x).take(p) =~= l.take(p));
        }
        lemma_chain(l, c, k1, k2);
        assert(log_prefix(v.log, s.log));
        assert(s.log.take(v.log.len() as int) =~= v.log);
    }
    assert(s_ == LState { match_index: s_.match_index, next_index: s_.next_index, ..s_ });
}

// ---------------------------------------------------------------
// [M5-3] A commit's flush between the persisted certificate and the cut
// ---------------------------------------------------------------

/// The segment count of a prefix grows with it.
pub proof fn lemma_kpos_mono(l: Seq<GEntry>, p1: int, p2: int)
    requires 0 <= p1 <= p2 <= l.len(),
    ensures gc::nsegs::<RaftP>(l.take(p1)) <= gc::nsegs::<RaftP>(l.take(p2)),
{
    gc::lemma_boundaries_take::<RaftP>(l.take(p2), p1);
    assert(l.take(p2).take(p1) =~= l.take(p1));
}

/// The state just after a `BecomeLeader` close at `b` is the candidate's that won, with its log.
pub proof fn lemma_become_leader_at(l: Seq<GEntry>, c: LConstants, b: int)
    requires gc::node_cert_from::<RaftP>(init_state(), l, c), 0 <= b < l.len(), l[b] == GEntry::Close(ActionLabel::BecomeLeader),
    ensures ({
        let kb = gc::nsegs::<RaftP>(l.take(b + 1));
        &&& 1 <= kb <= gc::nsegs::<RaftP>(l)
        &&& core::fully_closed::<RaftP>(l.take(b + 1))
        &&& replay(l.take(b + 1)) == pre_at(l, kb)
        &&& pre_at(l, kb - 1).role is Candidate
        &&& pre_at(l, kb - 1).log == pre_at(l, kb).log
        &&& pre_at(l, kb - 1).current_term == pre_at(l, kb).current_term
    }),
{
    let lb = l.take(b + 1);
    assert(lb.last() == l[b]);
    assert(core::fully_closed::<RaftP>(lb)) by {
        assert(core::is_close(lb.last()));
    }
    lemma_closed_pos(l, b + 1);
    let kb = gc::nsegs::<RaftP>(lb);
    gc::lemma_boundaries_last_close::<RaftP>(l, b + 1, b);
    gc::lemma_boundaries_take::<RaftP>(l, b + 1);
    core::lemma_boundaries_basic::<RaftP>(l);
    let bs = core::boundaries::<RaftP>(lb);
    assert(bs.last() == b + 1 && bs.len() >= 2);
    assert(kb >= 1);
    assert(core::boundaries::<RaftP>(l)[kb] == b + 1);
    assert(gc::seg_hi::<RaftP>(l, kb - 1) == b + 1);
    gc::lemma_seg_facts::<RaftP>(init_state(), l, c, kb - 1);
    assert(gc::seg_label::<RaftP>(l, kb - 1) == ActionLabel::BecomeLeader);
    assert(gc::seg_post_from::<RaftP>(init_state(), l, kb - 1) == pre_at(l, kb));
}

/// A `Ready` mark of a log with certificates carries one: closed, and replaying to its view.
pub proof fn lemma_cert_at_ok(c: LConstants, u: Set<u64>, l: Seq<GEntry>, q: int)
    requires certs_ok_of(c, u, l), 0 <= q < l.len(), is_ready_mark(l[q]),
    ensures
        cert_ok_of(cert_at(l, q), c, u),
        core::fully_closed::<RaftP>(l.take(q)),
        replay(l.take(q)) == cert_at(l, q).view,
        cert_at(l, q).view.current_term == mark_hs(l[q]).term as int,
{
    reveal(crate::protocol::ghost_log_certs::certs_ok);
}

/// A `Ready` mark's certificate is closed, replays to its view, and has the mark's term (the light form).
pub proof fn lemma_cert_at_closed(c: LConstants, u: Set<u64>, l: Seq<GEntry>, q: int)
    requires certs_ok_of(c, u, l), 0 <= q < l.len(), is_ready_mark(l[q]),
    ensures
        core::fully_closed::<RaftP>(l.take(q)),
        replay(l.take(q)) == cert_at(l, q).view,
        cert_at(l, q).view.current_term == mark_hs(l[q]).term as int,
{
    lemma_cert_at_ok(c, u, l, q);
}

/// The stretch from the persisted certificate `P` to an early cut `x`, at a closed position `lo` between them: one
/// term, campaigning, `P`'s log a prefix of the log at `lo`, whose later entries carry the term.
pub proof fn lemma_stretch(l: Seq<GEntry>, c: LConstants, u: Set<u64>, x: int, lo: int)
    requires
        gc::node_cert_from::<RaftP>(init_state(), l, c),
        certs_ok_of(c, u, l),
        cut_ok(l, x), x > durable_pos(l),
        0 <= lo <= l.len(), core::fully_closed::<RaftP>(l.take(lo)),
        gc::nsegs::<RaftP>(l.take(durable_pos(l))) <= gc::nsegs::<RaftP>(l.take(lo)) <= gc::nsegs::<RaftP>(l.take(x)),
    ensures ({
        let p = durable_pos(l);
        let v = cert_at(l, p).view;
        let s = replay(l.take(lo));
        &&& is_ready_mark(l[p])
        &&& v == replay(l.take(p))
        &&& v == pre_at(l, gc::nsegs::<RaftP>(l.take(p)))
        &&& s == pre_at(l, gc::nsegs::<RaftP>(l.take(lo)))
        &&& 0 <= gc::nsegs::<RaftP>(l.take(p)) <= gc::nsegs::<RaftP>(l.take(lo)) <= gc::nsegs::<RaftP>(l)
        &&& core::fully_closed::<RaftP>(l.take(p))
        &&& v.current_term == s.current_term
        &&& campaigning(v) && campaigning(s)
        &&& log_prefix(v.log, s.log)
        &&& forall|k: int| v.log.len() <= k < s.log.len() ==> (#[trigger] s.log[k]).term == s.current_term
    }),
{
    let p = durable_pos(l);
    let v = cert_at(l, p).view;
    let s = replay(l.take(lo));
    let sx = replay(l.take(x));
    lemma_durable_pos_bounds(l, l.len() as int);
    assert(covered(l, p));
    lemma_cert_at_ok(c, u, l, p);
    lemma_cert_at_ok(c, u, l, x);
    // P carries x's term (as in `lemma_restart_step`)
    let lx = l.take(x + 1);
    let hx = mark_hs(l[x]);
    assert(lx[x] == l[x]);
    assert(last_ready_pos(lx) == x);
    lemma_durable_pos_take(l, x + 1);
    assert(tv_from(lx, durable_pos(lx), hx.term, hx.vote));
    assert(lx[p] == l[p]);
    assert(v.current_term == sx.current_term);
    lemma_closed_pos(l, p);
    lemma_closed_pos(l, lo);
    lemma_closed_pos(l, x);
    let kp = gc::nsegs::<RaftP>(l.take(p));
    let klo = gc::nsegs::<RaftP>(l.take(lo));
    let kx = gc::nsegs::<RaftP>(l.take(x));
    lemma_range_monotone(l, c, kp, klo);
    lemma_range_monotone(l, c, klo, kx);
    lemma_chain(l, c, klo, kx);
    lemma_chain(l, c, kp, klo);
    lemma_chain_tail(l, c, kp, klo);
}

/// [M5-3] The election-log witness: a `BecomeLeader` close at the term, before `lo`, has a log within `P`'s (it is
/// `P`'s, or a prefix of it).
pub proof fn lemma_flush_lead(l: Seq<GEntry>, c: LConstants, u: Set<u64>, x: int, lo: int, b: int)
    requires
        gc::node_cert_from::<RaftP>(init_state(), l, c),
        certs_ok_of(c, u, l),
        cut_ok(l, x), x > durable_pos(l),
        0 <= lo <= l.len(), core::fully_closed::<RaftP>(l.take(lo)),
        gc::nsegs::<RaftP>(l.take(durable_pos(l))) <= gc::nsegs::<RaftP>(l.take(lo)) <= gc::nsegs::<RaftP>(l.take(x)),
        0 <= b < lo, l[b] == GEntry::Close(ActionLabel::BecomeLeader),
        replay(l.take(b + 1)).current_term == replay(l.take(lo)).current_term,
    ensures replay(l.take(b + 1)).log.len() <= cert_at(l, durable_pos(l)).view.log.len(),
{
    let p = durable_pos(l);
    lemma_stretch(l, c, u, x, lo);
    let kp = gc::nsegs::<RaftP>(l.take(p));
    lemma_become_leader_at(l, c, b);
    let kb = gc::nsegs::<RaftP>(l.take(b + 1));
    if kb <= kp {
        lemma_range_monotone(l, c, kb, kp);
        lemma_chain(l, c, kb, kp);
    } else {
        if kp < kb {
            lemma_range_monotone(l, c, kp, kb - 1);
            lemma_chain_candidate(l, c, kp, kb - 1);
        }
    }
}

/// [M5-3] The covered-mark witness: a covered mark's log reaching `d`, agreeing with the log at `lo` there, reaches
/// within `P`'s log: at the term, the mark lies on the chain; below it, its entry is older than the term, and the
/// entries past `P`'s log at `lo` carry the term.
pub proof fn lemma_flush_covered(l: Seq<GEntry>, c: LConstants, u: Set<u64>, x: int, lo: int, q: int, d: int)
    requires
        gc::node_cert_from::<RaftP>(init_state(), l, c),
        certs_ok_of(c, u, l),
        cut_ok(l, x), x > durable_pos(l),
        0 <= lo <= l.len(), core::fully_closed::<RaftP>(l.take(lo)),
        gc::nsegs::<RaftP>(l.take(durable_pos(l))) <= gc::nsegs::<RaftP>(l.take(lo)) <= gc::nsegs::<RaftP>(l.take(x)),
        0 <= q < l.len(), covered(l, q), terms_bounded(cert_at(l, q).view),
        1 <= d <= cert_at(l, q).view.log.len(), d <= replay(l.take(lo)).log.len(),
        cert_at(l, q).view.log[d - 1].term == replay(l.take(lo)).log[d - 1].term,
    ensures d <= cert_at(l, durable_pos(l)).view.log.len(),
{
    let p = durable_pos(l);
    let v = cert_at(l, p).view;
    let s = replay(l.take(lo));
    lemma_stretch(l, c, u, x, lo);
    lemma_durable_pos_bounds(l, l.len() as int);
    crate::protocol::ghost_log_certs::lemma_durable_pos_ge::<RaftP>(l, l.len() as int, q);
    assert(q <= p);
    let sq = cert_at(l, q).view;
    lemma_cert_at_closed(c, u, l, q);
    lemma_closed_pos(l, q);
    let kq = gc::nsegs::<RaftP>(l.take(q));
    let kp = gc::nsegs::<RaftP>(l.take(p));
    lemma_kpos_mono(l, q, p);
    lemma_range_monotone(l, c, kq, kp);
    if sq.current_term == v.current_term {
        lemma_chain(l, c, kq, kp);
    } else {
        assert(sq.log[d - 1].term <= sq.current_term);
        if d - 1 >= v.log.len() {
            assert(s.log[d - 1].term == s.current_term);
            assert(false);
        }
    }
}

/// [M5-3] Between the persisted certificate `P` and an early cut `x`, a commit's witnessed count `d` lies within
/// `P`'s log (given the term bound at the covered marks' states: RaftOR's invariant there, M5-4).
#[verifier::spinoff_prover]
pub proof fn lemma_flush_bound(l: Seq<GEntry>, c: LConstants, u: Set<u64>, x: int, lo: int, cc: int, d: u64)
    requires
        gc::node_cert_from::<RaftP>(init_state(), l, c),
        certs_ok_of(c, u, l),
        cut_ok(l, x), x > durable_pos(l),
        0 <= lo <= l.len(), core::fully_closed::<RaftP>(l.take(lo)),
        gc::nsegs::<RaftP>(l.take(durable_pos(l))) <= gc::nsegs::<RaftP>(l.take(lo)) <= gc::nsegs::<RaftP>(l.take(x)),
        lo <= cc < l.len(), forall|t: int| lo <= t < cc ==> !core::is_close(#[trigger] l[t]),
        1 <= d as int <= replay(l.take(lo)).log.len(),
        persisted_ok_log(l.take(cc), d, replay(l.take(lo)).current_term, replay(l.take(lo)).log[d - 1].term),
        forall|q: int| 0 <= q < l.len() && covered(l, q) ==> terms_bounded(#[trigger] cert_at(l, q).view),
    ensures d as int <= cert_at(l, durable_pos(l)).view.log.len(),
{
    let s = replay(l.take(lo));
    let t = s.current_term;
    let lc = l.take(cc);
    reveal(persisted_ok_log);
    if lead_witness(lc, d, t) {
        reveal(lead_witness);
        let b = choose|b: int| #![trigger lc[b]] 0 <= b < lc.len() && lc[b] == GEntry::Close(ActionLabel::BecomeLeader)
            && replay(lc.take(b + 1)).current_term == t && d as int <= replay(lc.take(b + 1)).log.len();
        assert(lc[b] == l[b]);
        assert(b < lo);
        assert(lc.take(b + 1) =~= l.take(b + 1));
        lemma_flush_lead(l, c, u, x, lo, b);
    } else {
        reveal(persisted_witness);
        let q = choose|q: int| #![trigger lc[q]] covered(lc, q) && 1 <= d && d as int <= cert_at(lc, q).view.log.len()
            && cert_at(lc, q).view.log[d - 1].term == s.log[d - 1].term;
        assert(lc.take(q) =~= l.take(q));
        assert(cert_at(lc, q).view == cert_at(l, q).view);
        assert(crate::protocol::ghost_log_core::log_grows::<RaftP>(lc, l)) by { assert(l.take(lc.len() as int) =~= lc); }
        crate::protocol::ghost_log_certs::lemma_covered_grow::<RaftP>(lc, l, q);
        lemma_flush_covered(l, c, u, x, lo, q, d as int);
    }
}

} // verus!
