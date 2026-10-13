//! [A14 T1] The protocol-independent ghost-log core: a prototype.
//!
//! A protocol instantiates `LogProtocol` with its state, field, value, label
//! and message types, its initial state, the effect of one field write and
//! the predicate "this closed segment is this action". Everything here is
//! stated once over those: entries, replay, segment boundaries, the
//! refinement predicate (`log_inv`, with `refines` opaque), and the lemmas an
//! implementation needs to push entries, close segments and take prefixes.
//!
//! Mark entries (`Ready`, `Persisted`) are the host boundary's: they change no
//! state, open and close nothing, and name positions of the log (A14 H2:
//! certificates as positions).
//!
//! The bodies are the Raft library's (`Raft/ghost_log.rs`), generalized; the
//! Raft module is to become an instance (the bridge, T1 step 2).

use vstd::prelude::*;

verus! {

/// What a protocol supplies.
pub trait LogProtocol: Sized {
    type State;
    type Field;
    type Value;
    type Label;
    type Msg;
    type Consts;

    /// The unique initial state.
    spec fn init() -> Self::State;
    /// The effect of one field write on the state.
    spec fn apply(s: Self::State, f: Self::Field, v: Self::Value) -> Self::State;
    /// The labelled action holds between `s` and `s_` with the sends `sent`.
    spec fn action_holds(label: Self::Label, s: Self::State, s_: Self::State, c: Self::Consts, sent: Seq<Self::Msg>) -> bool;
}

/// A host-boundary mark: a Ready handed out, a Ready reported persisted.
pub enum Mark {
    Ready(u64),
    Persisted(u64),
}

/// One record of a node's history.
pub enum Entry<P: LogProtocol> {
    /// A message was received from the node with this index; opens a group.
    Recv(int, P::Msg),
    /// A spontaneous trigger; opens a group with no payload.
    Tick,
    /// One write to protocol state: the field's complete new value.
    Set(P::Field, P::Value),
    /// A message was sent to the node with this index.
    Send(int, P::Msg),
    /// Closes the current segment, claiming it is this one action.
    Close(P::Label),
    /// A host-boundary mark: no state, no segment.
    Mark(Mark),
}

// ---------------------------------------------------------------
// Replay
// ---------------------------------------------------------------

/// Fold the log into the state. Only `Set` entries change it.
pub open spec fn replay<P: LogProtocol>(log: Seq<Entry<P>>) -> P::State
    decreases log.len(),
{
    if log.len() == 0 {
        P::init()
    } else {
        let s = replay::<P>(log.drop_last());
        match log.last() {
            Entry::Set(f, v) => P::apply(s, f, v),
            _ => s,
        }
    }
}

pub proof fn lemma_replay_push_set<P: LogProtocol>(log: Seq<Entry<P>>, f: P::Field, v: P::Value)
    ensures replay::<P>(log.push(Entry::Set(f, v))) == P::apply(replay::<P>(log), f, v),
{
    let pushed = log.push(Entry::Set(f, v));
    assert(pushed.drop_last() =~= log);
}

pub proof fn lemma_replay_push_passive<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>)
    requires !(e is Set),
    ensures replay::<P>(log.push(e)) == replay::<P>(log),
{
    let pushed = log.push(e);
    assert(pushed.drop_last() =~= log);
}

// ---------------------------------------------------------------
// Segments
// ---------------------------------------------------------------

pub open spec fn is_close<P: LogProtocol>(e: Entry<P>) -> bool {
    e is Close
}

pub open spec fn close_label<P: LogProtocol>(e: Entry<P>) -> P::Label
    recommends is_close(e),
{
    e->Close_0
}

/// Position `k` is a segment boundary: the start, or right after a Close.
pub open spec fn is_boundary<P: LogProtocol>(log: Seq<Entry<P>>, k: int) -> bool {
    k == 0 || (0 < k <= log.len() && is_close(log[k - 1]))
}

/// `[i, j)` is one closed segment: `i` a boundary, `j - 1` a Close, nothing
/// closed in between.
pub open spec fn adjacent_boundaries<P: LogProtocol>(log: Seq<Entry<P>>, i: int, j: int) -> bool {
    &&& is_boundary(log, i)
    &&& i < j <= log.len()
    &&& is_close(log[j - 1])
    &&& forall|k: int| i <= k < j - 1 ==> !is_close(#[trigger] log[k])
}

/// The position right after the last Close (0 if none): where the open
/// segment starts.
pub open spec fn last_boundary<P: LogProtocol>(log: Seq<Entry<P>>) -> int
    decreases log.len(),
{
    if log.len() == 0 {
        0int
    } else if is_close(log.last()) {
        log.len() as int
    } else {
        last_boundary::<P>(log.drop_last())
    }
}

/// The messages sent in positions `[lo, hi)`, in order.
pub open spec fn sends_between<P: LogProtocol>(log: Seq<Entry<P>>, lo: int, hi: int) -> Seq<P::Msg>
    decreases hi - lo,
{
    if lo >= hi {
        Seq::<P::Msg>::empty()
    } else {
        let rest = sends_between::<P>(log, lo, hi - 1);
        match log[hi - 1] {
            Entry::Send(_, m) => rest.push(m),
            _ => rest,
        }
    }
}

/// The closed segment `[i, j)` is one action of the protocol.
pub open spec fn segment_refines<P: LogProtocol>(log: Seq<Entry<P>>, i: int, j: int, c: P::Consts) -> bool {
    P::action_holds(close_label(log[j - 1]), replay::<P>(log.take(i)), replay::<P>(log.take(j)), c, sends_between::<P>(log, i, j))
}

/// Every closed segment is one action. Opaque: what it means is the business
/// of the lemmas below, never of an implementation's proof.
#[verifier::opaque]
pub open spec fn refines<P: LogProtocol>(log: Seq<Entry<P>>, c: P::Consts) -> bool {
    forall|i: int, j: int| #![auto] adjacent_boundaries(log, i, j) ==> segment_refines(log, i, j, c)
}

/// The log-side invariant: the closed prefix refines; the open segment is free.
pub open spec fn log_inv<P: LogProtocol>(log: Seq<Entry<P>>, c: P::Consts) -> bool {
    refines::<P>(log.take(last_boundary(log)), c)
}

/// No segment is open.
pub open spec fn fully_closed<P: LogProtocol>(log: Seq<Entry<P>>) -> bool {
    last_boundary(log) == log.len()
}

// ---------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------

pub proof fn lemma_empty_log_refines<P: LogProtocol>(c: P::Consts)
    ensures refines::<P>(Seq::<Entry<P>>::empty(), c), log_inv::<P>(Seq::<Entry<P>>::empty(), c),
{
    reveal(refines);
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries::<P>(Seq::<Entry<P>>::empty(), i, j) implies segment_refines::<P>(Seq::<Entry<P>>::empty(), i, j, c)
    by { assert(j <= 0); }
    assert(Seq::<Entry<P>>::empty().take(0) =~= Seq::<Entry<P>>::empty());
}

/// Pushing an entry does not disturb any prefix of the old log.
pub proof fn lemma_take_push<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>, j: int)
    requires 0 <= j <= log.len(),
    ensures log.push(e).take(j) == log.take(j),
{
    assert(log.push(e).take(j) =~= log.take(j));
}

pub proof fn lemma_last_boundary_is_boundary<P: LogProtocol>(log: Seq<Entry<P>>)
    ensures is_boundary(log, last_boundary(log)), 0 <= last_boundary(log) <= log.len(),
    decreases log.len(),
{
    if log.len() > 0 && !is_close(log.last()) {
        lemma_last_boundary_is_boundary::<P>(log.drop_last());
        let b = last_boundary(log);
        if b > 0 { assert(log.drop_last()[b - 1] == log[b - 1]); }
    }
}

pub proof fn lemma_no_close_after_last_boundary<P: LogProtocol>(log: Seq<Entry<P>>)
    ensures forall|k: int| last_boundary(log) <= k < log.len() ==> !is_close(#[trigger] log[k]),
    decreases log.len(),
{
    if log.len() > 0 && !is_close(log.last()) {
        lemma_no_close_after_last_boundary::<P>(log.drop_last());
        lemma_last_boundary_is_boundary::<P>(log.drop_last());
        assert forall|k: int| last_boundary(log) <= k < log.len() implies !is_close(#[trigger] log[k]) by {
            if k < log.len() - 1 { assert(log.drop_last()[k] == log[k]); } else { assert(log[k] == log.last()); }
        }
    }
}

/// The sends of a range are the same in a prefix that contains it.
pub proof fn lemma_sends_between_take_prefix<P: LogProtocol>(log: Seq<Entry<P>>, b: int, lo: int, hi: int)
    requires 0 <= lo, hi <= b <= log.len(),
    ensures sends_between::<P>(log.take(b), lo, hi) == sends_between::<P>(log, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        lemma_sends_between_take_prefix::<P>(log, b, lo, hi - 1);
        assert(log.take(b)[hi - 1] == log[hi - 1]);
    }
}

/// The sends of a range below the end are unchanged by a push.
pub proof fn lemma_sends_between_push<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>, lo: int, hi: int)
    requires hi <= log.len(),
    ensures sends_between::<P>(log.push(e), lo, hi) == sends_between::<P>(log, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        lemma_sends_between_push::<P>(log, e, lo, hi - 1);
        assert(log.push(e)[hi - 1] == log[hi - 1]);
    }
}

pub proof fn lemma_last_boundary_push_non_close<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>)
    requires !is_close(e),
    ensures last_boundary(log.push(e)) == last_boundary(log),
{
    assert(log.push(e).drop_last() =~= log);
}

/// A pushed Send extends the sends of a range ending at the old end.
pub proof fn lemma_sends_between_push_send<P: LogProtocol>(log: Seq<Entry<P>>, d: int, m: P::Msg, lo: int)
    requires 0 <= lo <= log.len(),
    ensures sends_between::<P>(log.push(Entry::Send(d, m)), lo, log.len() as int + 1) == sends_between::<P>(log, lo, log.len() as int).push(m),
{
    let e = Entry::<P>::Send(d, m);
    assert(log.push(e)[log.len() as int] == e);
    lemma_sends_between_push::<P>(log, e, lo, log.len() as int);
}

/// A pushed non-Send leaves them alone.
pub proof fn lemma_sends_between_push_non_send<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>, lo: int)
    requires 0 <= lo <= log.len(), !(e is Send),
    ensures sends_between::<P>(log.push(e), lo, log.len() as int + 1) == sends_between::<P>(log, lo, log.len() as int),
{
    assert(log.push(e)[log.len() as int] == e);
    lemma_sends_between_push::<P>(log, e, lo, log.len() as int);
}

/// A non-Close push keeps the invariant and the open segment's start.
pub proof fn lemma_log_inv_push_non_close<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>, c: P::Consts)
    requires log_inv::<P>(log, c), !is_close(e),
    ensures log_inv::<P>(log.push(e), c), last_boundary(log.push(e)) == last_boundary(log),
{
    let pushed = log.push(e);
    assert(pushed.last() == e);
    assert(pushed.drop_last() =~= log);
    assert(last_boundary(pushed) == last_boundary(log));
    lemma_last_boundary_is_boundary::<P>(log);
    lemma_take_push::<P>(log, e, last_boundary(log));
}

/// Closing a segment: the caller owes `action_holds` for the new segment
/// only; nothing about older segments is re-proved.
pub proof fn lemma_log_inv_push_close<P: LogProtocol>(log: Seq<Entry<P>>, label: P::Label, c: P::Consts)
    requires
        log_inv::<P>(log, c),
        P::action_holds(label, replay::<P>(log.take(last_boundary(log))), replay::<P>(log), c,
            sends_between::<P>(log, last_boundary(log), log.len() as int)),
    ensures
        log_inv::<P>(log.push(Entry::Close(label)), c),
        last_boundary(log.push(Entry::Close(label))) == log.len() + 1,
{
    reveal(refines);
    let b = last_boundary(log);
    let e = Entry::<P>::Close(label);
    let pushed = log.push(e);
    let n = log.len() as int;
    assert(pushed.last() == e);
    assert(last_boundary(pushed) == n + 1);
    assert(pushed.take(n + 1) =~= pushed);
    lemma_no_close_after_last_boundary::<P>(log);
    lemma_last_boundary_is_boundary::<P>(log);
    assert(pushed.drop_last() =~= log);
    assert(replay::<P>(pushed) == replay::<P>(log));
    lemma_take_push::<P>(log, e, b);
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries(pushed, i, j) implies segment_refines(pushed, i, j, c)
    by {
        if j == n + 1 {
            if i < b {
                assert(b > 0);
                assert(is_close(log[b - 1]));
                assert(pushed[b - 1] == log[b - 1]);
                assert(i <= b - 1 < j - 1);
                assert(false);
            }
            if i > b {
                assert(is_close(pushed[i - 1]));
                assert(pushed[i - 1] == log[i - 1]);
                assert(b <= i - 1 < n);
                assert(false);
            }
            assert(i == b);
            assert(pushed.take(b) == log.take(b));
            assert(pushed.take(j) =~= pushed);
            assert(replay::<P>(pushed.take(j)) == replay::<P>(log));
            lemma_sends_between_push::<P>(log, e, b, n);
            assert(sends_between::<P>(pushed, b, n + 1) == sends_between::<P>(pushed, b, n));
            assert(close_label(pushed[j - 1]) == label);
        } else {
            assert(j - 1 < n);
            assert(pushed[j - 1] == log[j - 1]);
            assert(is_close(log[j - 1]));
            assert(j <= b);
            assert(adjacent_boundaries(log.take(b), i, j)) by {
                if i > 0 {
                    assert(pushed[i - 1] == log[i - 1]);
                    assert(log.take(b)[i - 1] == log[i - 1]);
                }
                assert(log.take(b)[j - 1] == log[j - 1]);
                assert forall|k: int| i <= k < j - 1 implies !is_close(#[trigger] log.take(b)[k]) by {
                    assert(log.take(b)[k] == log[k]);
                    assert(pushed[k] == log[k]);
                }
            }
            assert(segment_refines(log.take(b), i, j, c));
            assert(log.take(b).take(i) =~= pushed.take(i));
            assert(log.take(b).take(j) =~= pushed.take(j));
            lemma_sends_between_take_prefix::<P>(log, b, i, j);
            lemma_sends_between_push::<P>(log, e, i, j);
            assert(close_label(log.take(b)[j - 1]) == close_label(pushed[j - 1]));
        }
    }
}

/// Refinement restricts to any prefix: segments are local objects.
pub proof fn lemma_refines_restrict<P: LogProtocol>(log: Seq<Entry<P>>, b: int, c: P::Consts)
    requires refines::<P>(log, c), 0 <= b <= log.len(),
    ensures refines::<P>(log.take(b), c),
{
    reveal(refines);
    let lp = log.take(b);
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries(lp, i, j) implies segment_refines(lp, i, j, c)
    by {
        assert(adjacent_boundaries(log, i, j)) by {
            if i > 0 { assert(lp[i - 1] == log[i - 1]); }
            assert(lp[j - 1] == log[j - 1]);
            assert forall|k: int| i <= k < j - 1 implies !is_close(#[trigger] log[k]) by { assert(lp[k] == log[k]); }
        }
        assert(segment_refines(log, i, j, c));
        assert(lp.take(i) =~= log.take(i));
        assert(lp.take(j) =~= log.take(j));
        lemma_sends_between_take_prefix::<P>(log, b, i, j);
        assert(close_label(lp[j - 1]) == close_label(log[j - 1]));
    }
}

// ---------------------------------------------------------------
// A toy instance, to see the generic encoding verify
// ---------------------------------------------------------------

pub struct Counter;

impl LogProtocol for Counter {
    type State = int;
    type Field = ();
    type Value = int;
    type Label = int;
    type Msg = int;
    type Consts = ();

    open spec fn init() -> int { 0 }
    open spec fn apply(s: int, f: (), v: int) -> int { v }
    /// The action `Inc(d)`: the state grows by `d`, and `d` is sent.
    open spec fn action_holds(label: int, s: int, s_: int, c: (), sent: Seq<int>) -> bool {
        s_ == s + label && sent == seq![label]
    }
}

pub proof fn example_counter()
    ensures ({
        let l = Seq::<Entry<Counter>>::empty()
            .push(Entry::Tick).push(Entry::Set((), 3)).push(Entry::Send(1, 3)).push(Entry::Close(3))
            .push(Entry::Mark(Mark::Ready(1)))
            .push(Entry::Tick).push(Entry::Set((), 5)).push(Entry::Send(1, 2)).push(Entry::Close(2));
        log_inv::<Counter>(l, ()) && fully_closed(l) && replay::<Counter>(l) == 5
    }),
{
    let l0 = Seq::<Entry<Counter>>::empty();
    lemma_empty_log_refines::<Counter>(());
    let l1 = l0.push(Entry::Tick);
    lemma_log_inv_push_non_close::<Counter>(l0, Entry::Tick, ());
    let l2 = l1.push(Entry::Set((), 3));
    lemma_log_inv_push_non_close::<Counter>(l1, Entry::Set((), 3), ());
    let l3 = l2.push(Entry::Send(1, 3));
    lemma_log_inv_push_non_close::<Counter>(l2, Entry::Send(1, 3), ());
    assert(replay::<Counter>(l3) == 3) by {
        lemma_replay_push_passive::<Counter>(l0, Entry::Tick);
        lemma_replay_push_set::<Counter>(l1, (), 3);
        lemma_replay_push_passive::<Counter>(l2, Entry::Send(1, 3));
    }
    assert(sends_between::<Counter>(l3, 0, 3) =~= seq![3int]) by {
        lemma_sends_between_push_non_send::<Counter>(l0, Entry::Tick, 0);
        lemma_sends_between_push_non_send::<Counter>(l1, Entry::Set((), 3), 0);
        lemma_sends_between_push_send::<Counter>(l2, 1, 3, 0);
    }
    assert(l3.take(0) =~= l0);
    lemma_log_inv_push_close::<Counter>(l3, 3, ());
    let l4 = l3.push(Entry::Close(3));
    lemma_replay_push_passive::<Counter>(l3, Entry::Close(3));
    let l5 = l4.push(Entry::Mark(Mark::Ready(1)));
    lemma_log_inv_push_non_close::<Counter>(l4, Entry::Mark(Mark::Ready(1)), ());
    lemma_replay_push_passive::<Counter>(l4, Entry::Mark(Mark::Ready(1)));
    let l6 = l5.push(Entry::Tick);
    lemma_log_inv_push_non_close::<Counter>(l5, Entry::Tick, ());
    lemma_replay_push_passive::<Counter>(l5, Entry::Tick);
    let l7 = l6.push(Entry::Set((), 5));
    lemma_log_inv_push_non_close::<Counter>(l6, Entry::Set((), 5), ());
    lemma_replay_push_set::<Counter>(l6, (), 5);
    let l8 = l7.push(Entry::Send(1, 2));
    lemma_log_inv_push_non_close::<Counter>(l7, Entry::Send(1, 2), ());
    lemma_replay_push_passive::<Counter>(l7, Entry::Send(1, 2));
    assert(last_boundary(l8) == 4);
    assert(l8.take(4) =~= l4) by {
        lemma_take_push::<Counter>(l4, Entry::Mark(Mark::Ready(1)), 4);
        lemma_take_push::<Counter>(l5, Entry::Tick, 4);
        lemma_take_push::<Counter>(l6, Entry::Set((), 5), 4);
        lemma_take_push::<Counter>(l7, Entry::Send(1, 2), 4);
        assert(l4.take(4) =~= l4);
    }
    assert(sends_between::<Counter>(l8, 4, 8) =~= seq![2int]) by {
        lemma_sends_between_push_non_send::<Counter>(l4, Entry::Mark(Mark::Ready(1)), 4);
        lemma_sends_between_push_non_send::<Counter>(l5, Entry::Tick, 4);
        lemma_sends_between_push_non_send::<Counter>(l6, Entry::Set((), 5), 4);
        lemma_sends_between_push_send::<Counter>(l7, 1, 2, 4);
    }
    lemma_log_inv_push_close::<Counter>(l8, 2, ());
    let l9 = l8.push(Entry::Close(2));
    lemma_replay_push_passive::<Counter>(l8, Entry::Close(2));
}

} // verus!
