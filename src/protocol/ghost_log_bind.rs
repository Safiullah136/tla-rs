//! [B 2026-10-17] The output binding, for any protocol: what an implementation hands out (a message it
//! queues for its transport, an event it hands its application) is *witnessed* by a record of its log.
//! The framework's obligation 2 (`docs/ghost-log/theory/contract-framework.md` §1.2): every output the
//! code actually emits is one the log says it emitted; the log may say more (a batch's components, an
//! output no receiver ever sees), never less.
//!
//! Three shapes serve the four instances. (1) *A witness*: a record of the log satisfies a predicate the
//! output determines (`witnessed`, `bound` over a queue of outputs with `lemma_bound_grows` /
//! `lemma_bound_extend` / `lemma_bound_pop`): libp2p-kad's queue (`transport::queue_ok_seq`: a message to
//! the handler is a `Send` record, an event to the application is a write of the outputs field),
//! raft-rs's reads (`ghost_log_outputs`, a segment as the witness) and its wire (`ghost_log_wire`, a
//! `Send` per component of a wire message). (2) *The sends projection* (`sends_of`): the transport's
//! record equals the sequence of the log's `Send` messages (Timely's `spec_sent() == sends_of(log)`).
//! (3) A fold of marks (Timely's `told_at`: what each operator input was told), left to the instance.
//!
//! Everything here is monotone under growth of the log by construction: a witness is a position, and
//! positions stay (`extends`); so the binding needs no fact about the replay.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, is_mark, sends_between, log_grows,
    lemma_sends_between_push, lemma_sends_between_push_send};

verus! {

// -------------------------------------------------------------------------------------------
// Witnesses
// -------------------------------------------------------------------------------------------

/// Record `k` of the log witnesses `p`.
pub open spec fn recorded<P: LogProtocol>(log: Seq<Entry<P>>, k: int, p: spec_fn(Entry<P>) -> bool) -> bool {
    0 <= k < log.len() && p(log[k])
}

/// Some record of the log witnesses `p`.
pub open spec fn witnessed<P: LogProtocol>(log: Seq<Entry<P>>, p: spec_fn(Entry<P>) -> bool) -> bool {
    exists|k: int| #[trigger] recorded(log, k, p)
}

/// `l1` extends `l0` record for record: the elementwise form of `log_grows`, what every growth lemma here asks.
pub open spec fn extends<P: LogProtocol>(l0: Seq<Entry<P>>, l1: Seq<Entry<P>>) -> bool {
    &&& l0.len() <= l1.len()
    &&& forall|i: int| 0 <= i < l0.len() ==> l1[i] == #[trigger] l0[i]
}

pub proof fn lemma_extends_of_grows<P: LogProtocol>(l0: Seq<Entry<P>>, l1: Seq<Entry<P>>)
    requires log_grows(l0, l1),
    ensures extends(l0, l1),
{
    assert forall|i: int| 0 <= i < l0.len() implies l1[i] == #[trigger] l0[i] by { assert(l1.take(l0.len() as int)[i] == l0[i]); }
}

pub proof fn lemma_extends_push<P: LogProtocol>(l0: Seq<Entry<P>>, e: Entry<P>)
    ensures extends(l0, l0.push(e)),
{
}

pub proof fn lemma_extends_trans<P: LogProtocol>(a: Seq<Entry<P>>, b: Seq<Entry<P>>, c: Seq<Entry<P>>)
    requires extends(a, b), extends(b, c),
    ensures extends(a, c),
{
}

/// A witness stays as the log grows.
pub proof fn lemma_witnessed_grows<P: LogProtocol>(l0: Seq<Entry<P>>, l1: Seq<Entry<P>>, p: spec_fn(Entry<P>) -> bool)
    requires witnessed(l0, p), extends(l0, l1),
    ensures witnessed(l1, p),
{
    let k = choose|k: int| #[trigger] recorded(l0, k, p);
    assert(recorded(l1, k, p));
}

/// A record just written is a witness.
pub proof fn lemma_witnessed_at<P: LogProtocol>(log: Seq<Entry<P>>, k: int, p: spec_fn(Entry<P>) -> bool)
    requires 0 <= k < log.len(), p(log[k]),
    ensures witnessed(log, p),
{
    assert(recorded(log, k, p));
}

// -------------------------------------------------------------------------------------------
// A queue of outputs, each witnessed or needing nothing
// -------------------------------------------------------------------------------------------

/// Output `o` is bound: the protocol records nothing for it (`need(o)` is `None`), or the log witnesses what it needs.
pub open spec fn out_ok<P: LogProtocol, O>(o: O, log: Seq<Entry<P>>, need: spec_fn(O) -> Option<spec_fn(Entry<P>) -> bool>) -> bool {
    match need(o) {
        None => true,
        Some(p) => witnessed(log, p),
    }
}

/// Every output of the queue is bound.
pub open spec fn bound<P: LogProtocol, O>(outs: Seq<O>, log: Seq<Entry<P>>, need: spec_fn(O) -> Option<spec_fn(Entry<P>) -> bool>) -> bool {
    forall|i: int| 0 <= i < outs.len() ==> out_ok(#[trigger] outs[i], log, need)
}

pub proof fn lemma_out_ok_grows<P: LogProtocol, O>(o: O, l0: Seq<Entry<P>>, l1: Seq<Entry<P>>, need: spec_fn(O) -> Option<spec_fn(Entry<P>) -> bool>)
    requires out_ok(o, l0, need), extends(l0, l1),
    ensures out_ok(o, l1, need),
{
    if let Some(p) = need(o) { lemma_witnessed_grows(l0, l1, p); }
}

/// The queue stays bound as the log grows.
pub proof fn lemma_bound_grows<P: LogProtocol, O>(outs: Seq<O>, l0: Seq<Entry<P>>, l1: Seq<Entry<P>>, need: spec_fn(O) -> Option<spec_fn(Entry<P>) -> bool>)
    requires bound(outs, l0, need), extends(l0, l1),
    ensures bound(outs, l1, need),
{
    assert forall|i: int| 0 <= i < outs.len() implies out_ok(#[trigger] outs[i], l1, need) by { lemma_out_ok_grows(outs[i], l0, l1, need); }
}

/// A queue extended by bound outputs stays bound.
pub proof fn lemma_bound_extend<P: LogProtocol, O>(q0: Seq<O>, q1: Seq<O>, log: Seq<Entry<P>>, need: spec_fn(O) -> Option<spec_fn(Entry<P>) -> bool>)
    requires
        bound(q0, log, need), q0.len() <= q1.len(),
        forall|i: int| 0 <= i < q0.len() ==> q1[i] == #[trigger] q0[i],
        forall|i: int| q0.len() <= i < q1.len() ==> out_ok(#[trigger] q1[i], log, need),
    ensures bound(q1, log, need),
{
    assert forall|i: int| 0 <= i < q1.len() implies out_ok(#[trigger] q1[i], log, need) by {
        if i < q0.len() { assert(q1[i] == q0[i]); }
    }
}

/// The queue after its head is taken stays bound, and the head was bound: what the host takes out was recorded.
pub proof fn lemma_bound_pop<P: LogProtocol, O>(q0: Seq<O>, q1: Seq<O>, log: Seq<Entry<P>>, need: spec_fn(O) -> Option<spec_fn(Entry<P>) -> bool>)
    requires bound(q0, log, need), q0.len() > 0, q1.len() == q0.len() - 1,
        forall|i: int| 0 <= i < q1.len() ==> #[trigger] q1[i] == q0[i + 1],
    ensures bound(q1, log, need), out_ok(q0[0], log, need),
{
    assert forall|i: int| 0 <= i < q1.len() implies out_ok(#[trigger] q1[i], log, need) by { assert(q1[i] == q0[i + 1]); }
}

// -------------------------------------------------------------------------------------------
// The sends projection
// -------------------------------------------------------------------------------------------

/// The messages of the log's `Send` records, in order.
pub open spec fn sends_of<P: LogProtocol>(log: Seq<Entry<P>>) -> Seq<P::Msg> {
    sends_between::<P>(log, 0, log.len() as int)
}

/// One record appended: a `Send` adds its message, anything else adds nothing.
pub broadcast proof fn lemma_sends_of_push<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>)
    ensures #[trigger] sends_of::<P>(log.push(e)) == match e {
        Entry::<P>::Send(d, m) => sends_of::<P>(log).push(m),
        _ => sends_of::<P>(log),
    },
{
    match e {
        Entry::<P>::Send(d, m) => { lemma_sends_between_push_send::<P>(log, d, m, 0); }
        _ => {
            lemma_sends_between_push::<P>(log, e, 0, log.len() as int);
            assert(log.push(e)[log.len() as int] == e);
        }
    }
}

// -------------------------------------------------------------------------------------------
// The receives projection
// -------------------------------------------------------------------------------------------

/// The messages of the log's `Recv` records, in order: what the log says it consumed. One physical message
/// that a port splits into k spec messages (openraft's AppendEntries, raft-rs's) shows as k consecutive
/// receives here, so the split is a stated proposition, not a reading of the proof.
pub open spec fn recvs_of<P: LogProtocol>(log: Seq<Entry<P>>) -> Seq<P::Msg>
    decreases log.len(),
{
    if log.len() == 0 { Seq::<P::Msg>::empty() } else {
        match log.last() {
            Entry::<P>::Recv(_, m) => recvs_of::<P>(log.drop_last()).push(m),
            _ => recvs_of::<P>(log.drop_last()),
        }
    }
}

/// One record appended: a `Recv` adds its message, anything else adds nothing.
pub proof fn lemma_recvs_of_push<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>)
    ensures recvs_of::<P>(log.push(e)) == match e {
        Entry::<P>::Recv(_, m) => recvs_of::<P>(log).push(m),
        _ => recvs_of::<P>(log),
    },
{
    assert(log.push(e).drop_last() =~= log);
}

/// The receives of a concatenation.
pub proof fn lemma_recvs_of_concat<P: LogProtocol>(xs: Seq<Entry<P>>, ys: Seq<Entry<P>>)
    ensures recvs_of::<P>(xs + ys) == recvs_of::<P>(xs) + recvs_of::<P>(ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
        assert(recvs_of::<P>(xs) + recvs_of::<P>(ys) =~= recvs_of::<P>(xs));
    } else {
        let d = ys.drop_last();
        lemma_recvs_of_concat::<P>(xs, d);
        assert(xs + ys =~= (xs + d).push(ys.last()));
        assert(ys =~= d.push(ys.last()));
        lemma_recvs_of_push::<P>(xs + d, ys.last());
        lemma_recvs_of_push::<P>(d, ys.last());
        if ys.last() is Recv {
            assert(recvs_of::<P>(xs) + recvs_of::<P>(ys) =~= (recvs_of::<P>(xs) + recvs_of::<P>(d)).push(ys.last()->Recv_1));
        }
    }
}

/// Marks appended add nothing.
pub proof fn lemma_sends_of_marks<P: LogProtocol>(l0: Seq<Entry<P>>, l1: Seq<Entry<P>>)
    requires extends(l0, l1), forall|k: int| l0.len() <= k < l1.len() ==> is_mark(#[trigger] l1[k]),
    ensures sends_of::<P>(l1) == sends_of::<P>(l0),
    decreases l1.len() - l0.len(),
{
    if l1.len() > l0.len() {
        let l1p = l1.drop_last();
        lemma_sends_of_marks::<P>(l0, l1p);
        let e = l1[l1.len() - 1];
        assert(is_mark(e));
        assert(l1 =~= l1p.push(e));
        lemma_sends_of_push::<P>(l1p, e);
    } else {
        assert(l1 =~= l0);
    }
}

} // verus!
