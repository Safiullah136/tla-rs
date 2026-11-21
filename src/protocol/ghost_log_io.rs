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

} // verus!
