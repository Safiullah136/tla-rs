//! [A24, 2026-11-21] The I/O record: what really crossed a node's boundary.
//!
//! The statements about messages (IOMatch, the run theorem's network premise) are over a node's log and its I/O
//! records `sent` and `recvd`. What connects those to the messages the code really hands out and is handed is
//! the *I/O wrapper*: the one function through which messages leave (it forwards a call to a network interface,
//! or it is the point where a queue or a return value crosses to the host), and the one through which they enter.
//! This module is the wrapper's contract, once, for every case (`docs/ghost-log/theory/contract-framework.md` §8.5):
//!
//! - `IoRec<M>`: the record. It only grows, by `cross`, and is never taken back (a message that left cannot be
//!   unsent). `cross` is called in a case's wrappers only; `scripts/io_boundary_lint.py` lists them and fails the
//!   gate on a call anywhere else, and on a record made anywhere but a constructor it lists.
//! - `sent_gains(sent0, sent1, out)`: what a step that hands messages out states of its send record, in terms of
//!   what it returns (or pushes to the network): the record gained exactly those, in that order.
//! - `recvd_gains(recvd0, recvd1, inp)`: the same for a step that is handed messages.
//! - `sent_same(sent0, sent1)`, `recvd_same(recvd0, recvd1)`: a step that does no I/O in that direction. Every step
//!   states one of the two forms for each direction; `scripts/locality/step_contracts.py` checks it.
//!
//! That what leaves is recorded in the log as a `Send` before it leaves is the case's premise on its send wrapper
//! (`ghost_log_wire::comps_recorded`, `ghost_log_bind::bound`); that every `Recv` the log gains reads a message of
//! the receive record is the run model's `bound_ok` (`ghost_log_exec`). The equations here are the third part:
//! the record is the real I/O, no more and no less.
use vstd::prelude::*;

verus! {

/// A node's record of the messages that crossed its boundary in one direction.
#[verifier::reject_recursive_types(M)]
pub tracked struct IoRec<M> {
    ghost h: Seq<M>,
}

impl<M> IoRec<M> {
    /// The messages, in the order they crossed.
    pub closed spec fn view(&self) -> Seq<M> { self.h }

    /// The record with messages `l` (specifications only).
    pub closed spec fn spec_of(l: Seq<M>) -> Self { IoRec { h: l } }

    pub broadcast proof fn lemma_spec_of(l: Seq<M>)
        ensures (#[trigger] Self::spec_of(l))@ == l,
    {
    }

    /// A record is its messages.
    pub broadcast proof fn lemma_of_view(a: Self)
        ensures #[trigger] Self::spec_of(a@) == a,
    {
    }

    /// A fresh node's record: nothing crossed. (Its callers are listed in `scripts/io_boundary_lint.py`.)
    pub proof fn new() -> (tracked r: Self)
        ensures r@ == Seq::<M>::empty(), r == Self::spec_of(Seq::<M>::empty()),
    {
        IoRec { h: Seq::empty() }
    }

    /// The messages `ms` cross the boundary. Called by a case's I/O wrappers only (`scripts/io_boundary_lint.py`).
    pub proof fn cross(tracked &mut self, ms: Seq<M>)
        ensures crossed(old(self)@, self@, ms), *self == Self::spec_of(old(self)@ + ms),
    {
        self.h = self.h + ms;
    }
}

/// The record went from `r0` to `r1` by exactly the messages `ms`, in order.
pub open spec fn crossed<M>(r0: Seq<M>, r1: Seq<M>, ms: Seq<M>) -> bool {
    r1 == r0 + ms
}

/// IOMatch at a step that hands messages out: its send record gained exactly `out`, what the step returned to
/// its host (or put on the network).
pub open spec fn sent_gains<M>(sent0: Seq<M>, sent1: Seq<M>, out: Seq<M>) -> bool {
    crossed(sent0, sent1, out)
}

/// IOMatch at a step that is handed messages: its receive record gained exactly `inp`, what the step was given.
pub open spec fn recvd_gains<M>(recvd0: Seq<M>, recvd1: Seq<M>, inp: Seq<M>) -> bool {
    crossed(recvd0, recvd1, inp)
}

/// A step that does no I/O in a direction: the record is as it was.
pub open spec fn io_same<M>(r0: Seq<M>, r1: Seq<M>) -> bool {
    r1 == r0
}

/// IOMatch at a step that hands nothing out: its send record is as it was.
pub open spec fn sent_same<M>(sent0: Seq<M>, sent1: Seq<M>) -> bool {
    io_same(sent0, sent1)
}

/// IOMatch at a step that is handed nothing: its receive record is as it was.
pub open spec fn recvd_same<M>(recvd0: Seq<M>, recvd1: Seq<M>) -> bool {
    io_same(recvd0, recvd1)
}

/// Nothing crossing is the record as it was.
pub proof fn lemma_crossed_none<M>(r0: Seq<M>, r1: Seq<M>)
    ensures crossed(r0, r1, Seq::<M>::empty()) <==> io_same(r0, r1),
{
    assert(r0 + Seq::<M>::empty() =~= r0);
}

/// One message crossing is a push.
pub proof fn lemma_crossed_one<M>(r0: Seq<M>, r1: Seq<M>, m: M)
    ensures crossed(r0, r1, seq![m]) <==> r1 == r0.push(m),
{
    assert(r0 + seq![m] =~= r0.push(m));
}

/// A record that gained messages grew (the run model's `ghost_log_exec::grows`).
pub proof fn lemma_crossed_grows<M>(r0: Seq<M>, r1: Seq<M>, ms: Seq<M>)
    requires crossed(r0, r1, ms),
    ensures r0.is_prefix_of(r1),
{
    assert(r0 =~= r1.subrange(0, r0.len() as int));
}

/// Two crossings in a row are one.
pub proof fn lemma_crossed_then<M>(r0: Seq<M>, r1: Seq<M>, r2: Seq<M>, a: Seq<M>, b: Seq<M>)
    requires crossed(r0, r1, a), crossed(r1, r2, b),
    ensures crossed(r0, r2, a + b),
{
    assert((r0 + a) + b =~= r0 + (a + b));
}

// ---------------------------------------------------------------
// IOMatch at a step, against the log (theory/contract-framework.md §8.6). A step states two things of each
// direction: what its record gained (`sent_gains` / `sent_same`, `recvd_gains` / `recvd_same` above), and how that
// gain stands to what the step wrote into the log. The second has two strengths. *Equal*: the gain, read as the
// log reads messages, is exactly what the log gained in that direction, in order. *Among*: every message handed
// out is recorded in the log (a send may be recorded by an earlier step than the one that hands it out), and every
// receipt the log gained reads a message handed in. A case states one of the two, naming its own reading.
// ---------------------------------------------------------------

/// What a record gained from `r0` to `r1`.
pub open spec fn gain<M>(r0: Seq<M>, r1: Seq<M>) -> Seq<M> {
    r1.skip(r0.len() as int)
}

/// [IOMatch at a step, send half, among] The send record only grew, and every message it gained is recorded in the
/// log after the step (`rec`).
pub open spec fn sent_among<M>(sent0: Seq<M>, sent1: Seq<M>, rec: spec_fn(M) -> bool) -> bool {
    &&& sent0.is_prefix_of(sent1)
    &&& forall|k: int| 0 <= k < gain(sent0, sent1).len() ==> rec(#[trigger] gain(sent0, sent1)[k])
}

/// [IOMatch at a step, receive half, among] The receive record only grew, and every receipt the log gained (the
/// entries of `l1` from `lo` on that `reads` relates to some message) reads a message the record gained.
/// `reads(e, None)`: `e` is a receipt; `reads(e, Some(m))`: `e` is a receipt that reads `m`.
pub open spec fn recvd_among<M, E>(recvd0: Seq<M>, recvd1: Seq<M>, lo: int, l1: Seq<E>, reads: spec_fn(E, Option<M>) -> bool) -> bool {
    &&& recvd0.is_prefix_of(recvd1)
    &&& forall|q: int| lo <= q < l1.len() && reads(#[trigger] l1[q], None) ==>
            exists|t: int| 0 <= t < gain(recvd0, recvd1).len() && reads(l1[q], Some(#[trigger] gain(recvd0, recvd1)[t]))
}

/// [IOMatch at a step, receive half, within] The receive record only grew, and every receipt the log gained reads a
/// message of the record after the step: one handed in by this step or by an earlier one. The mirror of `sent_among`
/// (there a send is recorded by an earlier step than the one that hands it out; here a message is handed in by an
/// earlier step than the one that records its receipt: a request queued at its arrival and served later). It does not
/// say which step handed the message in; `recvd_among` does, and implies this.
pub open spec fn recvd_within<M, E>(recvd0: Seq<M>, recvd1: Seq<M>, lo: int, l1: Seq<E>, reads: spec_fn(E, Option<M>) -> bool) -> bool {
    &&& recvd0.is_prefix_of(recvd1)
    &&& forall|q: int| lo <= q < l1.len() && reads(#[trigger] l1[q], None) ==>
            exists|t: int| 0 <= t < recvd1.len() && reads(l1[q], Some(#[trigger] recvd1[t]))
}

/// A receipt that reads a message the record gained reads a message of the record.
pub proof fn lemma_recvd_within_of_among<M, E>(recvd0: Seq<M>, recvd1: Seq<M>, lo: int, l1: Seq<E>, reads: spec_fn(E, Option<M>) -> bool)
    requires recvd_among(recvd0, recvd1, lo, l1, reads),
    ensures recvd_within(recvd0, recvd1, lo, l1, reads),
{
    let g = gain(recvd0, recvd1);
    assert forall|q: int| lo <= q < l1.len() && reads(#[trigger] l1[q], None) implies
        exists|t: int| 0 <= t < recvd1.len() && reads(l1[q], Some(#[trigger] recvd1[t])) by {
        let t = choose|t: int| 0 <= t < g.len() && reads(l1[q], Some(#[trigger] g[t]));
        assert(recvd1[recvd0.len() + t] == g[t]);
    }
}

/// A step that wrote nothing into the log: the receive half holds, whatever the reading.
pub proof fn lemma_recvd_within_none<M, E>(recvd0: Seq<M>, recvd1: Seq<M>, l1: Seq<E>, reads: spec_fn(E, Option<M>) -> bool)
    requires recvd0.is_prefix_of(recvd1),
    ensures recvd_within(recvd0, recvd1, l1.len() as int, l1, reads),
{
}

/// [IOMatch at a step, send half, equal] The send record only grew, and its gain, read by `view`, is `new`: the
/// messages the log gained as sent, in order.
pub open spec fn sent_equal<M, W>(sent0: Seq<M>, sent1: Seq<M>, view: spec_fn(M) -> W, new: Seq<W>) -> bool {
    &&& sent0.is_prefix_of(sent1)
    &&& gain(sent0, sent1).map_values(view) == new
}

/// [IOMatch at a step, receive half, equal] The receive record only grew, and its gain, read by `view`, is `new`:
/// the messages the log gained as received, in order.
pub open spec fn recvd_equal<M, W>(recvd0: Seq<M>, recvd1: Seq<M>, view: spec_fn(M) -> W, new: Seq<W>) -> bool {
    &&& recvd0.is_prefix_of(recvd1)
    &&& gain(recvd0, recvd1).map_values(view) == new
}

/// A record that gained `ms` gained them: `gain` is `ms`.
pub proof fn lemma_gain_of<M>(r0: Seq<M>, r1: Seq<M>, ms: Seq<M>)
    requires crossed(r0, r1, ms),
    ensures gain(r0, r1) == ms, r0.is_prefix_of(r1),
{
    assert(gain(r0, r1) =~= ms);
    assert(r0 =~= r1.subrange(0, r0.len() as int));
}

/// A record that only grew gained its `gain`.
pub proof fn lemma_gain_crossed<M>(r0: Seq<M>, r1: Seq<M>)
    requires r0.is_prefix_of(r1),
    ensures crossed(r0, r1, gain(r0, r1)),
{
    assert(r1 =~= r0 + gain(r0, r1));
}

/// Gains in a row: the whole gain is the first, then the second.
pub proof fn lemma_gain_then<M>(r0: Seq<M>, r1: Seq<M>, r2: Seq<M>)
    requires r0.is_prefix_of(r1), r1.is_prefix_of(r2),
    ensures r0.is_prefix_of(r2), gain(r0, r2) == gain(r0, r1) + gain(r1, r2),
{
    assert(r0 =~= r2.subrange(0, r0.len() as int));
    assert(gain(r0, r2) =~= gain(r0, r1) + gain(r1, r2));
}

/// A step that handed nothing out: the send half holds, whatever the reading.
pub proof fn lemma_sent_among_same<M>(sent0: Seq<M>, sent1: Seq<M>, rec: spec_fn(M) -> bool)
    requires sent_same(sent0, sent1),
    ensures sent_among(sent0, sent1, rec),
{
    assert(sent0 =~= sent1.subrange(0, sent0.len() as int));
}

/// A step that handed out `out`, each recorded.
pub proof fn lemma_sent_among_of<M>(sent0: Seq<M>, sent1: Seq<M>, out: Seq<M>, rec: spec_fn(M) -> bool)
    requires sent_gains(sent0, sent1, out), forall|k: int| 0 <= k < out.len() ==> rec(#[trigger] out[k]),
    ensures sent_among(sent0, sent1, rec),
{
    lemma_gain_of(sent0, sent1, out);
}

/// Two steps in a row, when what the first recorded stays recorded (`rec0` at the first step's end, `rec1` at the
/// second's).
pub proof fn lemma_sent_among_then<M>(s0: Seq<M>, s1: Seq<M>, s2: Seq<M>, rec0: spec_fn(M) -> bool, rec1: spec_fn(M) -> bool)
    requires sent_among(s0, s1, rec0), sent_among(s1, s2, rec1), forall|m: M| #[trigger] rec0(m) ==> rec1(m),
    ensures sent_among(s0, s2, rec1),
{
    lemma_gain_then(s0, s1, s2);
    let g = gain(s0, s2);
    assert forall|k: int| 0 <= k < g.len() implies rec1(#[trigger] g[k]) by {
        if k < gain(s0, s1).len() { assert(g[k] == gain(s0, s1)[k]); } else { assert(g[k] == gain(s1, s2)[k - gain(s0, s1).len()]); }
    }
}

/// The reading of a record whose entries are the log's messages themselves.
pub open spec fn as_is<M>() -> spec_fn(M) -> M {
    |m: M| m
}

/// A step that handed out `out`, read by `view` as `new`.
pub proof fn lemma_sent_equal_of<M, W>(sent0: Seq<M>, sent1: Seq<M>, out: Seq<M>, view: spec_fn(M) -> W, new: Seq<W>)
    requires sent_gains(sent0, sent1, out), out.map_values(view) == new,
    ensures sent_equal(sent0, sent1, view, new),
{
    lemma_gain_of(sent0, sent1, out);
}

/// A step that was handed `inp`, read by `view` as `new`.
pub proof fn lemma_recvd_equal_of<M, W>(recvd0: Seq<M>, recvd1: Seq<M>, inp: Seq<M>, view: spec_fn(M) -> W, new: Seq<W>)
    requires recvd_gains(recvd0, recvd1, inp), inp.map_values(view) == new,
    ensures recvd_equal(recvd0, recvd1, view, new),
{
    lemma_gain_of(recvd0, recvd1, inp);
}

/// The same when the record holds the log's messages: the gain is what the log gained.
pub proof fn lemma_sent_equal_as_is<M>(sent0: Seq<M>, sent1: Seq<M>, out: Seq<M>)
    requires sent_gains(sent0, sent1, out),
    ensures sent_equal(sent0, sent1, as_is::<M>(), out),
{
    assert(out.map_values(as_is::<M>()) =~= out);
    lemma_sent_equal_of(sent0, sent1, out, as_is::<M>(), out);
}

pub proof fn lemma_recvd_equal_as_is<M>(recvd0: Seq<M>, recvd1: Seq<M>, inp: Seq<M>)
    requires recvd_gains(recvd0, recvd1, inp),
    ensures recvd_equal(recvd0, recvd1, as_is::<M>(), inp),
{
    assert(inp.map_values(as_is::<M>()) =~= inp);
    lemma_recvd_equal_of(recvd0, recvd1, inp, as_is::<M>(), inp);
}

} // verus!
