//! [A14 T1] The send rule, for any protocol: a wire message an implementation
//! queues is a copy of sends the log records. One wire message may stand for
//! several of the specification's messages (raft-rs: an append with k entries is k
//! spec appends, a vote request also carries a commit position), so a *wire view*
//! says how many components a wire message has, what each reads as, which node it
//! goes to, and whether its recorded destination is free (a broadcast's is).
//!
//! `comps_recorded(l, w, m, n)` says components `0..n` of `m` each have a `Send` in
//! `l`; it is recursive on purpose (no quantifier), so it transfers between equal
//! logs by congruence. The lemmas say it survives a prefix extension and the
//! rollback of a dangling opener. `emit_msg`/`emit_log` are the shape of a log after
//! a leader's sends: one (Tick, Send, Close) triple per component, which adds no mark.
//!
//! The bodies come from raft-rs's `coupling.rs` (A7-5 BR1), generalized.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, is_opener};

verus! {

/// How an implementation's wire messages read as the specification's.
pub trait WireView<P: LogProtocol> {
    /// The implementation's message type.
    type Wire;

    /// How many of the specification's messages `m` stands for (0 for one that reads as nothing).
    spec fn count(&self, m: Self::Wire) -> int;
    /// Component `i` of `m` as the specification's message.
    spec fn view_at(&self, m: Self::Wire, i: int) -> P::Msg;
    /// The index of the node `m` goes to.
    spec fn dst(&self, m: Self::Wire) -> int;
    /// Whether any recorded destination serves for `m` (a broadcast: one semantic
    /// send, a copy to every node).
    spec fn free_dst(&self, m: Self::Wire) -> bool;
    /// The label of the action that sends component `i` of `m`.
    spec fn label_at(&self, m: Self::Wire, i: int) -> P::Label;
    /// Whether the specification models `m` at all (an unmodeled kind asks nothing).
    spec fn modeled(&self, m: Self::Wire) -> bool;
    /// The id of the node `m` claims as its sender.
    spec fn from(&self, m: Self::Wire) -> u64;

    /// A wire message stands for a non-negative number of messages.
    proof fn lemma_count_nonneg(&self, m: Self::Wire)
        ensures self.count(m) >= 0;
}

/// Component `i` of `m` has a `Send` in `l`: to `m`'s destination, or anywhere for a broadcast.
pub open spec fn comp_recorded<P: LogProtocol, W: WireView<P>>(l: Seq<Entry<P>>, w: W, m: W::Wire, i: int) -> bool {
    exists|k: int, d: int| 0 <= k < l.len()
        && l[k] == Entry::<P>::Send(d, w.view_at(m, i))
        && (w.free_dst(m) || d == w.dst(m))
}

/// Components `0..n` of `m` are all recorded in `l`.
pub open spec fn comps_recorded<P: LogProtocol, W: WireView<P>>(l: Seq<Entry<P>>, w: W, m: W::Wire, n: int) -> bool
    decreases n,
{
    n <= 0 || (comp_recorded::<P, W>(l, w, m, n - 1) && comps_recorded::<P, W>(l, w, m, n - 1))
}

pub proof fn lemma_comps_recorded_at<P: LogProtocol, W: WireView<P>>(l: Seq<Entry<P>>, w: W, m: W::Wire, n: int, j: int)
    requires comps_recorded::<P, W>(l, w, m, n), 0 <= j < n,
    ensures comp_recorded::<P, W>(l, w, m, j),
    decreases n,
{
    if j < n - 1 { lemma_comps_recorded_at::<P, W>(l, w, m, n - 1, j); }
}

pub proof fn lemma_comps_recorded_of_forall<P: LogProtocol, W: WireView<P>>(l: Seq<Entry<P>>, w: W, m: W::Wire, n: int)
    requires forall|j: int| 0 <= j < n ==> #[trigger] comp_recorded::<P, W>(l, w, m, j),
    ensures comps_recorded::<P, W>(l, w, m, n),
    decreases n,
{
    if n > 0 { lemma_comps_recorded_of_forall::<P, W>(l, w, m, n - 1); }
}

/// A component recorded in a prefix is recorded in the whole.
pub proof fn lemma_comp_recorded_prefix<P: LogProtocol, W: WireView<P>>(l: Seq<Entry<P>>, l2: Seq<Entry<P>>, w: W, m: W::Wire, i: int)
    requires l2.len() >= l.len(), l2.take(l.len() as int) == l, comp_recorded::<P, W>(l, w, m, i),
    ensures comp_recorded::<P, W>(l2, w, m, i),
{
    let (k, d) = choose|k: int, d: int| 0 <= k < l.len()
        && l[k] == Entry::<P>::Send(d, w.view_at(m, i))
        && (w.free_dst(m) || d == w.dst(m));
    assert(l2.take(l.len() as int)[k] == l[k]);
    assert(l2[k] == Entry::<P>::Send(d, w.view_at(m, i)));
}

pub proof fn lemma_comps_recorded_prefix<P: LogProtocol, W: WireView<P>>(l: Seq<Entry<P>>, l2: Seq<Entry<P>>, w: W, m: W::Wire, n: int)
    requires l2.len() >= l.len(), l2.take(l.len() as int) == l, comps_recorded::<P, W>(l, w, m, n),
    ensures comps_recorded::<P, W>(l2, w, m, n),
    decreases n,
{
    if n > 0 {
        lemma_comp_recorded_prefix::<P, W>(l, l2, w, m, n - 1);
        lemma_comps_recorded_prefix::<P, W>(l, l2, w, m, n - 1);
    }
}

/// Dropping a trailing opener loses no Send.
pub proof fn lemma_comps_recorded_drop_opener<P: LogProtocol, W: WireView<P>>(short: Seq<Entry<P>>, long: Seq<Entry<P>>, w: W, m: W::Wire, n: int)
    requires
        long.len() == short.len() + 1, long.take(short.len() as int) == short, is_opener::<P>(long.last()),
        comps_recorded::<P, W>(long, w, m, n),
    ensures comps_recorded::<P, W>(short, w, m, n),
    decreases n,
{
    if n > 0 {
        let j = n - 1;
        let (k, d) = choose|k: int, d: int| 0 <= k < long.len()
            && long[k] == Entry::<P>::Send(d, w.view_at(m, j))
            && (w.free_dst(m) || d == w.dst(m));
        assert(k < short.len());
        assert(short[k] == long[k]);
        assert(comp_recorded::<P, W>(short, w, m, j));
        lemma_comps_recorded_drop_opener::<P, W>(short, long, w, m, n - 1);
    }
}

/// The log after emitting components `0..i` of one send: one (Tick, Send, Close)
/// triple per component, in order.
pub open spec fn emit_msg<P: LogProtocol, W: WireView<P>>(w: W, log: Seq<Entry<P>>, m: W::Wire, i: int) -> Seq<Entry<P>>
    decreases i,
{
    if i <= 0 {
        log
    } else {
        emit_msg::<P, W>(w, log, m, i - 1)
            .push(Entry::<P>::Tick)
            .push(Entry::<P>::Send(w.dst(m), w.view_at(m, i - 1)))
            .push(Entry::<P>::Close(w.label_at(m, i - 1)))
    }
}

/// The log after emitting `msgs[lo..hi]`: every component of every message, in order.
pub open spec fn emit_log<P: LogProtocol, W: WireView<P>>(w: W, log: Seq<Entry<P>>, msgs: Seq<W::Wire>, lo: int, hi: int) -> Seq<Entry<P>>
    decreases hi - lo,
{
    if lo >= hi {
        log
    } else {
        emit_msg::<P, W>(w, emit_log::<P, W>(w, log, msgs, lo, hi - 1), msgs[hi - 1], w.count(msgs[hi - 1]))
    }
}

/// An emission extends the log and adds no mark and [A19] no receipt (its entries are ticks, sends and closes).
pub proof fn lemma_emit_msg_no_marks<P: LogProtocol, W: WireView<P>>(w: W, log: Seq<Entry<P>>, m: W::Wire, i: int)
    requires i >= 0,
    ensures ({
        let e = emit_msg::<P, W>(w, log, m, i);
        e.len() >= log.len() && e.take(log.len() as int) == log
            && forall|t: int| log.len() <= t < e.len() ==> !(crate::protocol::ghost_log_core::is_mark(#[trigger] e[t])) && !(e[t] is Recv) // [A19] nor a receipt
    }),
    decreases i,
{
    if i > 0 {
        lemma_emit_msg_no_marks::<P, W>(w, log, m, i - 1);
        let g = emit_msg::<P, W>(w, log, m, i - 1);
        let e = emit_msg::<P, W>(w, log, m, i);
        assert(e.take(log.len() as int) =~= g.take(log.len() as int));
        assert forall|t: int| log.len() <= t < e.len() implies !(crate::protocol::ghost_log_core::is_mark(#[trigger] e[t])) && !(e[t] is Recv) by {
            if t < g.len() { assert(e[t] == g[t]); }
        }
    } else {
        assert(log.take(log.len() as int) =~= log);
    }
}

pub proof fn lemma_emit_log_no_marks<P: LogProtocol, W: WireView<P>>(w: W, log: Seq<Entry<P>>, msgs: Seq<W::Wire>, lo: int, hi: int)
    requires 0 <= lo <= hi <= msgs.len(),
    ensures ({
        let e = emit_log::<P, W>(w, log, msgs, lo, hi);
        e.len() >= log.len() && e.take(log.len() as int) == log
            && forall|t: int| log.len() <= t < e.len() ==> !(crate::protocol::ghost_log_core::is_mark(#[trigger] e[t])) && !(e[t] is Recv) // [A19] nor a receipt
    }),
    decreases hi - lo,
{
    if lo < hi {
        lemma_emit_log_no_marks::<P, W>(w, log, msgs, lo, hi - 1);
        let g = emit_log::<P, W>(w, log, msgs, lo, hi - 1);
        w.lemma_count_nonneg(msgs[hi - 1]);
        lemma_emit_msg_no_marks::<P, W>(w, g, msgs[hi - 1], w.count(msgs[hi - 1]));
        let e = emit_log::<P, W>(w, log, msgs, lo, hi);
        assert forall|t: int| 0 <= t < g.len() implies e[t] == g[t] by { assert(e.take(g.len() as int)[t] == g[t]); }
        assert(e.take(log.len() as int) =~= log);
        assert forall|t: int| log.len() <= t < e.len() implies !(crate::protocol::ghost_log_core::is_mark(#[trigger] e[t])) && !(e[t] is Recv) by {}
    } else {
        assert(log.take(log.len() as int) =~= log);
    }
}

/// [B45, T1] Every send an emission records goes to the destination of one of the emitted messages.
pub proof fn lemma_emit_msg_dsts<P: LogProtocol, W: WireView<P>>(w: W, log: Seq<Entry<P>>, m: W::Wire, i: int)
    requires i >= 0,
    ensures ({
        let e = emit_msg::<P, W>(w, log, m, i);
        forall|t: int| log.len() <= t < e.len() && (#[trigger] e[t]) is Send ==> e[t]->Send_0 == w.dst(m)
    }),
    decreases i,
{
    if i > 0 {
        lemma_emit_msg_dsts::<P, W>(w, log, m, i - 1);
        lemma_emit_msg_no_marks::<P, W>(w, log, m, i - 1);
        let g = emit_msg::<P, W>(w, log, m, i - 1);
        let e = emit_msg::<P, W>(w, log, m, i);
        assert forall|t: int| log.len() <= t < e.len() && (#[trigger] e[t]) is Send implies e[t]->Send_0 == w.dst(m) by {
            if t < g.len() { assert(e[t] == g[t]); }
        }
    }
}

pub proof fn lemma_emit_log_dsts<P: LogProtocol, W: WireView<P>>(w: W, log: Seq<Entry<P>>, msgs: Seq<W::Wire>, lo: int, hi: int)
    requires 0 <= lo <= hi <= msgs.len(),
    ensures ({
        let e = emit_log::<P, W>(w, log, msgs, lo, hi);
        forall|t: int| log.len() <= t < e.len() && (#[trigger] e[t]) is Send ==>
            exists|j: int| lo <= j < hi && e[t]->Send_0 == w.dst(#[trigger] msgs[j])
    }),
    decreases hi - lo,
{
    if lo < hi {
        lemma_emit_log_dsts::<P, W>(w, log, msgs, lo, hi - 1);
        lemma_emit_log_no_marks::<P, W>(w, log, msgs, lo, hi - 1);
        let g = emit_log::<P, W>(w, log, msgs, lo, hi - 1);
        w.lemma_count_nonneg(msgs[hi - 1]);
        lemma_emit_msg_no_marks::<P, W>(w, g, msgs[hi - 1], w.count(msgs[hi - 1]));
        lemma_emit_msg_dsts::<P, W>(w, g, msgs[hi - 1], w.count(msgs[hi - 1]));
        let e = emit_log::<P, W>(w, log, msgs, lo, hi);
        assert forall|t: int| 0 <= t < g.len() implies e[t] == g[t] by { assert(e.take(g.len() as int)[t] == g[t]); }
        assert forall|t: int| log.len() <= t < e.len() && (#[trigger] e[t]) is Send implies
            exists|j: int| lo <= j < hi && e[t]->Send_0 == w.dst(#[trigger] msgs[j]) by {
            if t < g.len() {
                assert(e[t] == g[t]);
                let j = choose|j: int| lo <= j < hi - 1 && g[t]->Send_0 == w.dst(#[trigger] msgs[j]);
            } else {
                assert(e[t]->Send_0 == w.dst(msgs[hi - 1]));
            }
        }
    }
}

// ---------------------------------------------------------------
// The send rule on a node's queue
// ---------------------------------------------------------------

/// What the send rule asks of one queued message: a modeled message is this node's
/// (`me`) and every component of it is recorded.
pub open spec fn wire_msg_ok<P: LogProtocol, W: WireView<P>>(l: Seq<Entry<P>>, w: W, m: W::Wire, me: u64) -> bool {
    w.modeled(m) ==> (w.from(m) == me && comps_recorded::<P, W>(l, w, m, w.count(m)))
}

/// Every queued message is a copy of recorded sends.
pub open spec fn wire_ok<P: LogProtocol, W: WireView<P>>(l: Seq<Entry<P>>, w: W, msgs: Seq<W::Wire>, me: u64) -> bool {
    forall|i: int| 0 <= i < msgs.len() ==> wire_msg_ok::<P, W>(l, w, #[trigger] msgs[i], me)
}

/// The log grew by a prefix extension: every record stays.
pub proof fn lemma_wire_ok_grow<P: LogProtocol, W: WireView<P>>(l: Seq<Entry<P>>, l2: Seq<Entry<P>>, w: W, msgs: Seq<W::Wire>, me: u64)
    requires wire_ok::<P, W>(l, w, msgs, me), l2.len() >= l.len(), l2.take(l.len() as int) == l,
    ensures wire_ok::<P, W>(l2, w, msgs, me),
{
    assert forall|i: int| 0 <= i < msgs.len() implies wire_msg_ok::<P, W>(l2, w, #[trigger] msgs[i], me) by {
        if w.modeled(msgs[i]) {
            lemma_comps_recorded_prefix::<P, W>(l, l2, w, msgs[i], w.count(msgs[i]));
        }
    }
}

/// The log lost a trailing opener (or did not move): every record stays.
pub proof fn lemma_wire_ok_drop_opener<P: LogProtocol, W: WireView<P>>(short: Seq<Entry<P>>, long: Seq<Entry<P>>, w: W, msgs: Seq<W::Wire>, me: u64)
    requires
        wire_ok::<P, W>(long, w, msgs, me),
        short.len() <= long.len(), long.take(short.len() as int) == short,
        is_opener::<P>(long.last()) || short == long,
        long.len() == short.len() + 1 || short == long,
    ensures wire_ok::<P, W>(short, w, msgs, me),
{
    assert forall|i: int| 0 <= i < msgs.len() implies wire_msg_ok::<P, W>(short, w, #[trigger] msgs[i], me) by {
        if w.modeled(msgs[i]) && short != long {
            lemma_comps_recorded_drop_opener::<P, W>(short, long, w, msgs[i], w.count(msgs[i]));
        }
    }
}

/// One message queued whose components the (grown) log records: the rule holds.
pub proof fn lemma_wire_ok_queue<P: LogProtocol, W: WireView<P>>(l: Seq<Entry<P>>, l2: Seq<Entry<P>>, w: W, msgs: Seq<W::Wire>, x: W::Wire, me: u64)
    requires
        wire_ok::<P, W>(l, w, msgs, me), l2.len() >= l.len(), l2.take(l.len() as int) == l,
        w.modeled(x) ==> (w.from(x) == me && comps_recorded::<P, W>(l2, w, x, w.count(x))),
    ensures wire_ok::<P, W>(l2, w, msgs.push(x), me),
{
    lemma_wire_ok_grow::<P, W>(l, l2, w, msgs, me);
    assert forall|i: int| 0 <= i < msgs.push(x).len() implies wire_msg_ok::<P, W>(l2, w, #[trigger] msgs.push(x)[i], me) by {
        if i < msgs.len() { assert(msgs.push(x)[i] == msgs[i]); } else { assert(msgs.push(x)[i] == x); }
    }
}

/// One one-component message queued right after its `Send` was recorded at the log's end.
pub proof fn lemma_wire_ok_send<P: LogProtocol, W: WireView<P>>(l: Seq<Entry<P>>, w: W, msgs: Seq<W::Wire>, x: W::Wire, d: int, me: u64)
    requires
        wire_ok::<P, W>(l, w, msgs, me),
        w.count(x) == 1, w.from(x) == me, w.free_dst(x) || d == w.dst(x),
    ensures wire_ok::<P, W>(l.push(Entry::<P>::Send(d, w.view_at(x, 0))), w, msgs.push(x), me),
{
    let l2 = l.push(Entry::<P>::Send(d, w.view_at(x, 0)));
    assert(l2.take(l.len() as int) =~= l);
    assert(l2[l.len() as int] == Entry::<P>::Send(d, w.view_at(x, 0)));
    assert(comp_recorded::<P, W>(l2, w, x, 0));
    assert forall|j: int| 0 <= j < 1 implies #[trigger] comp_recorded::<P, W>(l2, w, x, j) by {}
    lemma_comps_recorded_of_forall::<P, W>(l2, w, x, 1);
    lemma_wire_ok_queue::<P, W>(l, l2, w, msgs, x, me);
}

} // verus!
