//! [O13-2] What a restart keeps, by position (`docs/ghost-log/openraft/roadmap.md` §0.6).
//!
//! `keep.rs` proves that every message sent is in the restart's certificate. A run needs more: the certificate
//! must keep the *record* through which the message left, not some other record of the same message (the
//! receiver's segment is ordered after the one that emitted, and a later record would be ordered too late).
//!
//! - `out_at(tl, p)`: position `p` of the view is out: in the certified log, or in the group of an open ticket
//!   whose sends are recorded.
//! - `keep_pos(tl, io)`: the positions of the view the certificate keeps, in order: the kept prefix, then the
//!   groups of the released early tickets. `keep_log` is the view read at them (`reads_at`, `lemma_keep_pos`).
//! - `theorem_out_kept`: under R1, `keep_ok` and the residue row by position (`residue_none`), every out position
//!   that holds a `Send` is one of `keep_pos`.

use vstd::prelude::*;
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::ghost_log::{Entry, LogField, LogValue, RaftOrP};
use crate::protocol::ghost_log_tickets_bridge::{seg_entries, set_entries, send_entries, lemma_group_is_concat};
use crate::ports::openraft::coupling::tickets::{TLog, open_at, view, view_upto, cert, tl_ok, deps_mono, dep_le, releasable, lemma_releasable_below,
    group_ok_at, lemma_fold_ok, lemma_fold_opens_take};
use crate::ports::openraft::coupling::segment::segment;
use crate::ports::openraft::coupling::keep::{claims, plain, sent_claim, keep_ok, out_claims_durable, theorem_plain_kept, keep_count, lemma_keep_count,
    lemma_view_upto_prefix, early_out, with_early, keep_log};
use crate::ports::openraft::raft_state::IOId;

verus! {

/// Position `p` of the view is out: certified, or in the group of an open ticket whose sends are recorded.
/// Opaque: `raw_grows` carries its stability through every step as one atom per position.
#[verifier::opaque]
pub open spec fn out_at(tl: TLog, p: int) -> bool {
    0 <= p < cert(tl).len()
    || exists|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).sent is Some && view_upto(tl, i).len() <= p < view_upto(tl, i + 1).len()
}

/// A certified position is out.
pub proof fn lemma_out_cert(tl: TLog, p: int)
    requires 0 <= p < cert(tl).len(),
    ensures out_at(tl, p),
{
    reveal(out_at);
}

/// [O13-6] An out position stays out: what every ticket operation keeps (a clause of `RaftState::raw_grows`).
pub open spec fn outs_stay(tl: TLog, r: TLog) -> bool {
    forall|p: int| #[trigger] out_at(tl, p) ==> out_at(r, p)
}

/// A recording, a release or a mark: the old tickets keep their groups at their places, and the sends that were
/// recorded stay recorded.
pub proof fn lemma_outs_front(tl: TLog, r: TLog)
    requires crate::ports::openraft::coupling::keep::front_out(tl, r),
    ensures outs_stay(tl, r),
{
    reveal(out_at);
    assert forall|p: int| #[trigger] out_at(tl, p) implies out_at(r, p) by {
        if !(0 <= p < cert(tl).len()) {
            let i = choose|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).sent is Some && view_upto(tl, i).len() <= p < view_upto(tl, i + 1).len();
            crate::ports::openraft::coupling::cover::lemma_front_views(tl, r, i);
            crate::ports::openraft::coupling::cover::lemma_front_views(tl, r, i + 1);
            assert(open_at(r, i).sent is Some);
        }
    }
}

/// The first `n` open tickets closed: their positions are certified, the others' tickets stay.
pub proof fn lemma_outs_closed(tl: TLog, c: LConstants, r: TLog, n: int)
    requires tl_ok(tl, c), crate::ports::openraft::coupling::ahead::closed_front(tl, r, n),
    ensures outs_stay(tl, r),
{
    reveal(out_at);
    lemma_fold_ok(tl, c, n);
    assert forall|p: int| #[trigger] out_at(tl, p) implies out_at(r, p) by {
        if !(0 <= p < cert(tl).len()) {
            let i = choose|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).sent is Some && view_upto(tl, i).len() <= p < view_upto(tl, i + 1).len();
            if i < n {
                lemma_view_upto_prefix(tl, c, i + 1, n);
            } else {
                crate::ports::openraft::coupling::ahead::lemma_closed_front_views(tl, r, n, i - n);
                crate::ports::openraft::coupling::ahead::lemma_closed_front_views(tl, r, n, i - n + 1);
                assert(open_at(r, i - n) == open_at(tl, i));
            }
        }
    }
}

/// A settle: a release, then the leading tickets closed.
pub proof fn lemma_outs_settle(tl: TLog, r1: TLog, r: TLog, c: LConstants, n: int)
    requires
        crate::ports::openraft::coupling::keep::front_out(tl, r1),
        tl_ok(r1, c), crate::ports::openraft::coupling::ahead::closed_front(r1, r, n),
    ensures outs_stay(tl, r),
{
    lemma_outs_front(tl, r1);
    lemma_outs_closed(r1, c, r, n);
}

/// The positions `[lo, hi)`.
pub open spec fn span(lo: int, hi: int) -> Seq<int> {
    Seq::new((hi - lo) as nat, |x: int| lo + x)
}

/// `q` with the positions of the groups of the released early tickets among the open tickets `[a, b)` appended.
pub open spec fn early_pos(tl: TLog, q: Seq<int>, a: int, b: int) -> Seq<int>
    decreases b - a,
{
    if b <= a { q } else {
        let p = early_pos(tl, q, a, b - 1);
        if early_out(open_at(tl, b - 1)) { p + span(view_upto(tl, b - 1).len() as int, view_upto(tl, b).len() as int) } else { p }
    }
}

/// [O13-2] The positions of the view a restart keeps: the kept prefix, then the released early tickets' groups.
pub open spec fn keep_pos(tl: TLog, io: Option<IOId>) -> Seq<int> {
    early_pos(tl, span(0, view_upto(tl, keep_count(tl, io)).len() as int), keep_count(tl, io), tl.opens.len() as int)
}

/// The view up to the `b`-th open ticket is the view up to the one before with that ticket's entries appended.
pub proof fn lemma_view_step(tl: TLog, b: int)
    requires 0 < b <= tl.opens.len(),
    ensures ({
        let o = open_at(tl, b - 1);
        &&& view_upto(tl, b) == segment(view_upto(tl, b - 1), o.opener, o.sets, o.sends, o.label)
        &&& view_upto(tl, b) == view_upto(tl, b - 1) + seg_entries::<RaftOrP>(o.opener, o.sets, o.sends) + seq![Entry::Close(o.label)]
    }),
{
    let o = open_at(tl, b - 1);
    lemma_fold_opens_take(cert(tl), tl.open, tl.opens, b - 1);
    lemma_group_is_concat::<RaftOrP>(view_upto(tl, b - 1), o.opener, o.sets, o.sends, o.label);
}

/// `l` is `v` read at the positions `q`, which increase.
pub open spec fn reads_at(l: Seq<Entry>, q: Seq<int>, v: Seq<Entry>) -> bool {
    &&& q.len() == l.len()
    &&& forall|x: int| 0 <= x < q.len() ==> 0 <= #[trigger] q[x] < v.len() && l[x] == v[q[x]]
    &&& forall|x: int, y: int| #![trigger q[x], q[y]] 0 <= x < y < q.len() ==> q[x] < q[y]
}

/// A log read at all of its positions.
pub proof fn lemma_reads_all(v: Seq<Entry>)
    ensures reads_at(v, span(0, v.len() as int), v),
{
}

/// The read log under a longer view.
pub proof fn lemma_reads_longer(l: Seq<Entry>, q: Seq<int>, vp: Seq<Entry>, e: Seq<Entry>)
    requires reads_at(l, q, vp),
    ensures reads_at(l, q, vp + e),
{
    let v = vp + e;
    assert forall|x: int| 0 <= x < q.len() implies 0 <= #[trigger] q[x] < v.len() && l[x] == v[q[x]] by {
        assert(v[q[x]] == vp[q[x]]);
    }
}

/// The view's new entries appended to the read log, with their positions.
pub proof fn lemma_reads_append(lp: Seq<Entry>, qp: Seq<int>, vp: Seq<Entry>, e: Seq<Entry>)
    requires reads_at(lp, qp, vp),
    ensures reads_at(lp + e, qp + span(vp.len() as int, (vp + e).len() as int), vp + e),
{
    let v = vp + e;
    let l = lp + e;
    let s = span(vp.len() as int, v.len() as int);
    let q = qp + s;
    assert(s.len() == e.len());
    assert forall|x: int| 0 <= x < q.len() implies 0 <= #[trigger] q[x] < v.len() && l[x] == v[q[x]] by {
        if x < qp.len() {
            assert(q[x] == qp[x]);
            assert(l[x] == lp[x]);
            assert(v[qp[x]] == vp[qp[x]]);
        } else {
            let d = x - qp.len();
            assert(q[x] == s[d]);
            assert(l[x] == e[d]);
            assert(v[vp.len() + d] == e[d]);
        }
    }
    assert forall|x: int, y: int| #![trigger q[x], q[y]] 0 <= x < y < q.len() implies q[x] < q[y] by {
        if y < qp.len() {
            assert(q[x] == qp[x] && q[y] == qp[y]);
        } else if x < qp.len() {
            assert(q[x] == qp[x]);
            assert(q[y] == s[y - qp.len()]);
        } else {
            assert(q[x] == s[x - qp.len()]);
            assert(q[y] == s[y - qp.len()]);
        }
    }
}

/// The certificate built up to the `b`-th open ticket is the view up to it read at the kept positions.
pub proof fn lemma_early_pos(tl: TLog, n: int, b: int)
    requires 0 <= n <= b <= tl.opens.len(),
    ensures reads_at(with_early(tl, view_upto(tl, n), n, b), early_pos(tl, span(0, view_upto(tl, n).len() as int), n, b), view_upto(tl, b)),
    decreases b - n,
{
    let base = view_upto(tl, n);
    if b == n {
        lemma_reads_all(base);
    } else {
        lemma_early_pos(tl, n, b - 1);
        let lp = with_early(tl, base, n, b - 1);
        let qp = early_pos(tl, span(0, base.len() as int), n, b - 1);
        let vp = view_upto(tl, b - 1);
        let o = open_at(tl, b - 1);
        lemma_view_step(tl, b);
        let e = seg_entries::<RaftOrP>(o.opener, o.sets, o.sends) + seq![Entry::Close(o.label)];
        assert(view_upto(tl, b) =~= vp + e);
        if early_out(o) {
            lemma_group_is_concat::<RaftOrP>(lp, o.opener, o.sets, o.sends, o.label);
            assert(with_early(tl, base, n, b) =~= lp + e);
            lemma_reads_append(lp, qp, vp, e);
        } else {
            lemma_reads_longer(lp, qp, vp, e);
        }
    }
}

/// The kept prefix's positions stay, at their places.
pub proof fn lemma_early_pos_front(tl: TLog, q0: Seq<int>, n: int, b: int, x: int)
    requires 0 <= n <= b, 0 <= x < q0.len(),
    ensures x < early_pos(tl, q0, n, b).len(), early_pos(tl, q0, n, b)[x] == q0[x],
    decreases b - n,
{
    if b > n { lemma_early_pos_front(tl, q0, n, b - 1, x); }
}

/// A released early ticket's positions are among the kept ones.
pub proof fn lemma_early_pos_has(tl: TLog, q0: Seq<int>, n: int, b: int, i: int, p: int)
    requires n <= i < b, early_out(open_at(tl, i)), view_upto(tl, i).len() <= p < view_upto(tl, i + 1).len(),
    ensures early_pos(tl, q0, n, b).contains(p),
    decreases b - n,
{
    let qp = early_pos(tl, q0, n, b - 1);
    let q = early_pos(tl, q0, n, b);
    if i < b - 1 {
        lemma_early_pos_has(tl, q0, n, b - 1, i, p);
        let x = choose|x: int| 0 <= x < qp.len() && qp[x] == p;
        assert(q[x] == p);
    } else {
        let s = span(view_upto(tl, i).len() as int, view_upto(tl, i + 1).len() as int);
        assert(q == qp + s);
        assert(q[qp.len() + (p - view_upto(tl, i).len())] == s[p - view_upto(tl, i).len()]);
    }
}

/// [O13-2] The restart's certificate is the crashed view read at `keep_pos`, an increasing sequence of its
/// positions.
pub proof fn lemma_keep_pos(tl: TLog, io: Option<IOId>)
    ensures reads_at(keep_log(tl, io), keep_pos(tl, io), view(tl)),
{
    lemma_keep_count(tl, io);
    lemma_early_pos(tl, keep_count(tl, io), tl.opens.len() as int);
    assert(tl.opens.take(tl.opens.len() as int) =~= tl.opens);
}

/// The writes' entries are writes.
pub proof fn lemma_set_entries(sets: Seq<(LogField, LogValue)>)
    ensures
        set_entries::<RaftOrP>(sets).len() == sets.len(),
        forall|x: int| 0 <= x < sets.len() ==> (#[trigger] set_entries::<RaftOrP>(sets)[x]) is Set,
    decreases sets.len(),
{
    if sets.len() > 0 { lemma_set_entries(sets.drop_last()); }
}

pub proof fn lemma_send_entries_len(sends: Seq<(int, LRaftMessage)>)
    ensures send_entries::<RaftOrP>(sends).len() == sends.len(),
    decreases sends.len(),
{
    if sends.len() > 0 { lemma_send_entries_len(sends.drop_last()); }
}

/// A `Send` in an open ticket's group is one of the ticket's sends: the ticket has some.
pub proof fn lemma_group_send(tl: TLog, c: LConstants, i: int, p: int)
    requires
        tl_ok(tl, c), 0 <= i < tl.opens.len(),
        view_upto(tl, i).len() <= p < view_upto(tl, i + 1).len(),
        view_upto(tl, i + 1)[p] is Send,
    ensures open_at(tl, i).sends.len() > 0,
{
    let o = open_at(tl, i);
    lemma_view_step(tl, i + 1);
    lemma_set_entries(o.sets);
    lemma_send_entries_len(o.sends);
    assert(group_ok_at(tl, c, i));
    let v0 = view_upto(tl, i);
    let v1 = view_upto(tl, i + 1);
    let se = seg_entries::<RaftOrP>(o.opener, o.sets, o.sends);
    let x = p - v0.len();
    if o.sends.len() == 0 {
        assert(se.len() == 1 + o.sets.len());
        if x == 0 {
            assert(v1[p] == o.opener);
        } else if x <= o.sets.len() {
            assert(v1[p] == set_entries::<RaftOrP>(o.sets)[x - 1]);
        } else {
            assert(v1[p] == Entry::Close(o.label));
        }
    }
}

/// The residue row, by position: no open ticket beyond the kept prefix whose sends are recorded and that is
/// neither claiming, plain nor early has a send. These are the snapshot refusal (released ahead on the vote's
/// io) and a follower's sends at the step that write nothing (an append refusal, the snapshot reply, the
/// pre-vote's commit share): a crash after one of them left behind an uncovered claiming ticket is excluded.
pub open spec fn residue_none(tl: TLog, io: Option<IOId>) -> bool {
    forall|i: int| keep_count(tl, io) <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).sent is Some && !plain(open_at(tl, i)) && !claims(open_at(tl, i)) && !open_at(tl, i).early
        ==> open_at(tl, i).sends.len() == 0
}

/// [O13-2] Every out position that holds a `Send` is kept by the restart, given R1 and the residue row: the
/// certified log and the tickets before the first uncovered claiming one are the kept prefix; beyond it, a
/// claiming ticket whose sends are out is covered (R1), a plain one has only covered claiming tickets before it
/// (`theorem_plain_kept`), a released early one is appended, and the residue has no send.
pub proof fn theorem_out_kept(tl: TLog, c: LConstants, io: Option<IOId>, p: int)
    requires
        tl_ok(tl, c), keep_ok(tl), out_claims_durable(tl, io), residue_none(tl, io),
        0 <= p < view(tl).len(), out_at(tl, p), view(tl)[p] is Send,
    ensures keep_pos(tl, io).contains(p),
{
    reveal(out_at);
    let n = keep_count(tl, io);
    let m = tl.opens.len() as int;
    let q0 = span(0, view_upto(tl, n).len() as int);
    lemma_keep_count(tl, io);
    if p < cert(tl).len() {
        lemma_fold_ok(tl, c, n);
        lemma_early_pos_front(tl, q0, n, m, p);
    } else {
        let i = choose|i: int| 0 <= i < tl.opens.len() && (#[trigger] open_at(tl, i)).sent is Some && view_upto(tl, i).len() <= p < view_upto(tl, i + 1).len();
        let o = open_at(tl, i);
        if i < n {
            lemma_view_upto_prefix(tl, c, i + 1, n);
            lemma_early_pos_front(tl, q0, n, m, p);
        } else {
            assert(view_upto(tl, i + 1)[p] is Send) by {
                lemma_view_upto_prefix(tl, c, i + 1, m);
                assert(tl.opens.take(m) =~= tl.opens);
            }
            lemma_group_send(tl, c, i, p);
            if claims(o) {
                assert(sent_claim(tl, i));
                assert(releasable(o.dep, io));
                assert(deps_mono(tl));
                if n < i { assert(dep_le(open_at(tl, n).dep, o.dep)); lemma_releasable_below(open_at(tl, n).dep, o.dep, io); }
                assert(false);
            }
            if plain(o) {
                theorem_plain_kept(tl, c, io, i);
                assert(claims(open_at(tl, n)));
                assert(false);
            }
            assert(early_out(o));
            lemma_early_pos_has(tl, q0, n, m, i, p);
        }
    }
}

} // verus!
