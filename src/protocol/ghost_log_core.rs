//! [A14 T1] The protocol-independent ghost-log core.
//!
//! A protocol instantiates `LogProtocol` with its state, field, value, label
//! and message types, its initial state, the effect of one field write and
//! the predicate "this closed segment is this action". Everything here is
//! stated once over those: entries, replay, segment boundaries, the
//! refinement predicate (`log_inv`, with `refines` opaque), and the lemmas an
//! implementation needs to push entries, close segments and take prefixes.
//!
//! Mark entries are the host boundary's (a Ready handed out with its hard
//! state, a Ready reported persisted): they change no state and belong to no
//! action; what they carry is the protocol's `Mark` type. A mark recorded at
//! a boundary extends the closed prefix (A14 H2: a certificate is the prefix
//! before a `Ready` mark), so `is_boundary` and `last_boundary` see through
//! marks, and the segment that follows marks may be taken to start at any of
//! them: its state and sends are the same from each.
//!
//! The bodies come from the Raft library (`Raft/ghost_log.rs`), generalized;
//! the Raft module is an instance (the bridge, T1 step 2).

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
    /// What a host-boundary mark records.
    type Mark;

    /// The unique initial state.
    spec fn init() -> Self::State;
    /// The effect of one field write on the state.
    spec fn apply(s: Self::State, f: Self::Field, v: Self::Value) -> Self::State;
    /// The labelled action holds between `s` and `s_` with the sends `sent`.
    spec fn action_holds(label: Self::Label, s: Self::State, s_: Self::State, c: Self::Consts, sent: Seq<Self::Msg>) -> bool;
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
    /// A host-boundary mark: no state, no action.
    Mark(P::Mark),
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

pub open spec fn is_mark<P: LogProtocol>(e: Entry<P>) -> bool {
    e is Mark
}

pub open spec fn close_label<P: LogProtocol>(e: Entry<P>) -> P::Label
    recommends is_close(e),
{
    e->Close_0
}

/// Position `k` is a segment boundary: the start, right after a Close, or
/// right after a mark that sits at a boundary.
pub open spec fn is_boundary<P: LogProtocol>(log: Seq<Entry<P>>, k: int) -> bool
    decreases k,
{
    ||| k == 0
    ||| (0 < k <= log.len() && (is_close(log[k - 1]) || (is_mark(log[k - 1]) && is_boundary(log, k - 1))))
}

/// `[i, j)` is one closed segment: `i` a boundary, `j - 1` a Close, nothing
/// closed in between. The marks at a boundary give a segment several starts;
/// `lemma_log_inv_push_close` shows they agree.
pub open spec fn adjacent_boundaries<P: LogProtocol>(log: Seq<Entry<P>>, i: int, j: int) -> bool {
    &&& is_boundary(log, i)
    &&& i < j <= log.len()
    &&& is_close(log[j - 1])
    &&& forall|k: int| i <= k < j - 1 ==> !is_close(#[trigger] log[k])
}

/// The end of the closed prefix: the position after the last Close and the
/// marks that follow it (0 if none). The open segment starts there.
pub open spec fn last_boundary<P: LogProtocol>(log: Seq<Entry<P>>) -> int
    decreases log.len(),
{
    if log.len() == 0 {
        0int
    } else if is_close(log.last()) {
        log.len() as int
    } else if is_mark(log.last()) && last_boundary::<P>(log.drop_last()) == log.len() - 1 {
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
// Boundaries under push and take
// ---------------------------------------------------------------

/// Pushing an entry does not disturb any prefix of the old log.
pub proof fn lemma_take_push<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>, j: int)
    requires 0 <= j <= log.len(),
    ensures log.push(e).take(j) == log.take(j),
{
    assert(log.push(e).take(j) =~= log.take(j));
}

/// A boundary below the end is a boundary of the pushed log and back.
pub proof fn lemma_is_boundary_push<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>, k: int)
    requires 0 <= k <= log.len(),
    ensures is_boundary(log.push(e), k) == is_boundary(log, k),
    decreases k,
{
    if k > 0 {
        assert(log.push(e)[k - 1] == log[k - 1]);
        lemma_is_boundary_push::<P>(log, e, k - 1);
    }
}

/// A boundary of a prefix is a boundary of the log and back.
pub proof fn lemma_is_boundary_take<P: LogProtocol>(log: Seq<Entry<P>>, b: int, k: int)
    requires 0 <= k <= b <= log.len(),
    ensures is_boundary(log.take(b), k) == is_boundary(log, k),
    decreases k,
{
    if k > 0 {
        assert(log.take(b)[k - 1] == log[k - 1]);
        lemma_is_boundary_take::<P>(log, b, k - 1);
    }
}

pub proof fn lemma_last_boundary_is_boundary<P: LogProtocol>(log: Seq<Entry<P>>)
    ensures is_boundary(log, last_boundary(log)), 0 <= last_boundary(log) <= log.len(),
    decreases log.len(),
{
    if log.len() > 0 {
        let dl = log.drop_last();
        lemma_last_boundary_is_boundary::<P>(dl);
        let b = last_boundary(log);
        assert(log =~= dl.push(log.last()));
        if is_close(log.last()) {
        } else if is_mark(log.last()) && last_boundary(dl) == log.len() - 1 {
            lemma_is_boundary_push::<P>(dl, log.last(), log.len() - 1);
        } else {
            lemma_is_boundary_push::<P>(dl, log.last(), b);
        }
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

/// A push that is not a Close moves the end of the closed prefix only when
/// it is a mark on a fully closed log.
pub proof fn lemma_last_boundary_push<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>)
    requires !is_close(e),
    ensures last_boundary(log.push(e)) == (if is_mark(e) && fully_closed(log) { log.len() as int + 1 } else { last_boundary(log) }),
{
    assert(log.push(e).drop_last() =~= log);
}

/// The common case: a push that is neither a Close nor a mark.
pub proof fn lemma_last_boundary_push_non_close<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>)
    requires !is_close(e), !is_mark(e),
    ensures last_boundary(log.push(e)) == last_boundary(log),
{
    lemma_last_boundary_push::<P>(log, e);
}

/// From a boundary with no Close after it, the closed prefix ends at or
/// after it, and everything up to that end is a mark.
pub proof fn lemma_marks_to_last_boundary<P: LogProtocol>(log: Seq<Entry<P>>, i: int)
    requires is_boundary(log, i), forall|k: int| i <= k < log.len() ==> !is_close(#[trigger] log[k]),
    ensures i <= last_boundary(log), forall|k: int| i <= k < last_boundary(log) ==> is_mark(#[trigger] log[k]),
    decreases log.len(),
{
    let n = log.len() as int;
    if n > 0 {
        let dl = log.drop_last();
        assert(log =~= dl.push(log.last()));
        if i == n {
            // the last entry is a Close, or a mark at a boundary (the prefix was fully closed)
            if !is_close(log[n - 1]) {
                assert(is_mark(log[n - 1]) && is_boundary(log, n - 1));
                lemma_is_boundary_push::<P>(dl, log.last(), n - 1);
                lemma_marks_to_last_boundary::<P>(dl, n - 1);
                lemma_last_boundary_is_boundary::<P>(dl);
                assert(last_boundary(dl) == n - 1);
            }
            assert(last_boundary(log) == n);
        } else {
            lemma_is_boundary_push::<P>(dl, log.last(), i);
            assert forall|k: int| i <= k < dl.len() implies !is_close(#[trigger] dl[k]) by { assert(dl[k] == log[k]); }
            lemma_marks_to_last_boundary::<P>(dl, i);
            lemma_last_boundary_is_boundary::<P>(dl);
            if is_mark(log.last()) && last_boundary(dl) == n - 1 {
                assert(last_boundary(log) == n);
                assert forall|k: int| i <= k < n implies is_mark(#[trigger] log[k]) by {
                    if k < n - 1 { assert(log[k] == dl[k]); } else { assert(log[k] == log.last()); }
                }
            } else {
                assert(last_boundary(log) == last_boundary(dl));
                assert forall|k: int| i <= k < last_boundary(log) implies is_mark(#[trigger] log[k]) by { assert(log[k] == dl[k]); }
            }
        }
    }
}

/// A Close at `k` puts the end of the closed prefix past it.
pub proof fn lemma_last_boundary_ge_close<P: LogProtocol>(log: Seq<Entry<P>>, k: int)
    requires 0 <= k < log.len(), is_close(log[k]),
    ensures last_boundary(log) >= k + 1,
    decreases log.len(),
{
    if k < log.len() - 1 && !is_close(log.last()) {
        lemma_last_boundary_ge_close::<P>(log.drop_last(), k);
        assert(log.drop_last()[k] == log[k]);
    }
}

/// Every boundary is at or before the end of the closed prefix.
pub proof fn lemma_boundary_le_last_boundary<P: LogProtocol>(log: Seq<Entry<P>>, k: int)
    requires is_boundary(log, k),
    ensures k <= last_boundary(log),
{
    if exists|t: int| k <= t < log.len() && is_close(#[trigger] log[t]) {
        let t = choose|t: int| k <= t < log.len() && is_close(#[trigger] log[t]);
        lemma_last_boundary_ge_close::<P>(log, t);
    } else {
        lemma_marks_to_last_boundary::<P>(log, k);
    }
}

/// The closed prefix is fully closed.
pub proof fn lemma_last_boundary_take_closed<P: LogProtocol>(log: Seq<Entry<P>>)
    ensures last_boundary(log.take(last_boundary(log))) == last_boundary(log),
{
    let b = last_boundary(log);
    lemma_last_boundary_is_boundary::<P>(log);
    lemma_is_boundary_take::<P>(log, b, b);
    lemma_boundary_le_last_boundary::<P>(log.take(b), b);
    lemma_last_boundary_is_boundary::<P>(log.take(b));
}

/// Marks are passive: the replay of a prefix is unchanged by trailing marks.
pub proof fn lemma_replay_over_marks<P: LogProtocol>(log: Seq<Entry<P>>, i: int, b: int)
    requires 0 <= i <= b <= log.len(), forall|k: int| i <= k < b ==> is_mark(#[trigger] log[k]),
    ensures replay::<P>(log.take(i)) == replay::<P>(log.take(b)),
    decreases b - i,
{
    if i < b {
        lemma_replay_over_marks::<P>(log, i, b - 1);
        assert(log.take(b) =~= log.take(b - 1).push(log[b - 1]));
        lemma_replay_push_passive::<P>(log.take(b - 1), log[b - 1]);
    }
}

pub proof fn lemma_sends_between_marks_empty<P: LogProtocol>(log: Seq<Entry<P>>, i: int, b: int)
    requires 0 <= i <= b <= log.len(), forall|k: int| i <= k < b ==> is_mark(#[trigger] log[k]),
    ensures sends_between::<P>(log, i, b) == Seq::<P::Msg>::empty(),
    decreases b - i,
{
    if i < b {
        lemma_sends_between_marks_empty::<P>(log, i, b - 1);
    }
}

/// And so are the sends.
pub proof fn lemma_sends_over_marks<P: LogProtocol>(log: Seq<Entry<P>>, i: int, b: int, hi: int)
    requires 0 <= i <= b <= hi <= log.len(), forall|k: int| i <= k < b ==> is_mark(#[trigger] log[k]),
    ensures sends_between::<P>(log, i, hi) == sends_between::<P>(log, b, hi),
    decreases hi - b,
{
    if b < hi {
        lemma_sends_over_marks::<P>(log, i, b, hi - 1);
    } else {
        lemma_sends_between_marks_empty::<P>(log, i, b);
    }
}

// ---------------------------------------------------------------
// Sends under push and take
// ---------------------------------------------------------------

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

// ---------------------------------------------------------------
// Refinement lemmas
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

/// A segment of a prefix is a segment of the log, with the same pieces.
proof fn lemma_segment_of_take<P: LogProtocol>(log: Seq<Entry<P>>, b: int, i: int, j: int, c: P::Consts)
    requires 0 <= b <= log.len(), adjacent_boundaries(log.take(b), i, j), refines::<P>(log, c),
    ensures segment_refines(log.take(b), i, j, c),
{
    reveal(refines);
    let lp = log.take(b);
    assert(adjacent_boundaries(log, i, j)) by {
        lemma_is_boundary_take::<P>(log, b, i);
        assert(lp[j - 1] == log[j - 1]);
        assert forall|k: int| i <= k < j - 1 implies !is_close(#[trigger] log[k]) by { assert(lp[k] == log[k]); }
    }
    assert(segment_refines(log, i, j, c));
    assert(lp.take(i) =~= log.take(i));
    assert(lp.take(j) =~= log.take(j));
    lemma_sends_between_take_prefix::<P>(log, b, i, j);
    assert(close_label(lp[j - 1]) == close_label(log[j - 1]));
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
    by { lemma_segment_of_take::<P>(log, b, i, j, c); }
}

/// A non-Close push keeps the invariant. A mark on a fully closed log extends
/// the closed prefix by itself; any other push leaves its end alone.
pub proof fn lemma_log_inv_push_non_close<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>, c: P::Consts)
    requires log_inv::<P>(log, c), !is_close(e),
    ensures
        log_inv::<P>(log.push(e), c),
        last_boundary(log.push(e)) == (if is_mark(e) && fully_closed(log) { log.len() as int + 1 } else { last_boundary(log) }),
{
    let pushed = log.push(e);
    let n = log.len() as int;
    lemma_last_boundary_push::<P>(log, e);
    lemma_last_boundary_is_boundary::<P>(log);
    if is_mark(e) && fully_closed(log) {
        // the closed prefix is the whole pushed log; its segments are the old log's
        reveal(refines);
        assert(pushed.take(n + 1) =~= pushed);
        assert(log.take(n) =~= log);
        assert forall|i: int, j: int| #![auto]
            adjacent_boundaries(pushed, i, j) implies segment_refines(pushed, i, j, c)
        by {
            assert(j <= n);
            assert(pushed.take(j) =~= log.take(j));
            lemma_is_boundary_push::<P>(log, e, i);
            assert(adjacent_boundaries(log, i, j)) by {
                assert forall|k: int| i <= k < j - 1 implies !is_close(#[trigger] log[k]) by { assert(pushed[k] == log[k]); }
            }
            assert(segment_refines(log, i, j, c));
            assert(pushed.take(i) =~= log.take(i));
            lemma_sends_between_push::<P>(log, e, i, j);
        }
    } else {
        lemma_take_push::<P>(log, e, last_boundary(log));
    }
}

/// Closing a segment: the caller owes `action_holds` for the new segment
/// from the end of the closed prefix; nothing about older segments is
/// re-proved, and the segment's other starts (marks) agree.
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
            // the new segment, from a boundary with no Close after it: at or
            // before `b`, with only marks in between
            lemma_is_boundary_push::<P>(log, e, i);
            assert forall|k: int| i <= k < log.len() implies !is_close(#[trigger] log[k]) by { assert(pushed[k] == log[k]); }
            lemma_marks_to_last_boundary::<P>(log, i);
            lemma_replay_over_marks::<P>(log, i, b);
            lemma_sends_over_marks::<P>(log, i, b, n);
            assert(pushed.take(i) =~= log.take(i));
            assert(pushed.take(b) =~= log.take(b));
            assert(pushed.take(j) =~= pushed);
            assert(replay::<P>(pushed.take(j)) == replay::<P>(log));
            lemma_sends_between_push::<P>(log, e, i, n);
            assert(sends_between::<P>(pushed, i, n + 1) == sends_between::<P>(pushed, i, n));
            assert(close_label(pushed[j - 1]) == label);
        } else {
            // an old segment, inside the old closed prefix
            assert(j - 1 < n);
            assert(pushed[j - 1] == log[j - 1]);
            assert(is_close(log[j - 1]));
            assert(j <= b);
            lemma_is_boundary_push::<P>(log, e, i);
            assert(adjacent_boundaries(log.take(b), i, j)) by {
                lemma_is_boundary_take::<P>(log, b, i);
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
    type Mark = u64;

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
            .push(Entry::Mark(1u64))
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
    // the mark on the closed log: a certificate position, and the closed prefix grows over it
    let l5 = l4.push(Entry::Mark(1u64));
    lemma_log_inv_push_non_close::<Counter>(l4, Entry::Mark(1u64), ());
    assert(last_boundary(l5) == 5);
    lemma_replay_push_passive::<Counter>(l4, Entry::Mark(1u64));
    let l6 = l5.push(Entry::Tick);
    lemma_log_inv_push_non_close::<Counter>(l5, Entry::Tick, ());
    lemma_replay_push_passive::<Counter>(l5, Entry::Tick);
    let l7 = l6.push(Entry::Set((), 5));
    lemma_log_inv_push_non_close::<Counter>(l6, Entry::Set((), 5), ());
    lemma_replay_push_set::<Counter>(l6, (), 5);
    let l8 = l7.push(Entry::Send(1, 2));
    lemma_log_inv_push_non_close::<Counter>(l7, Entry::Send(1, 2), ());
    lemma_replay_push_passive::<Counter>(l7, Entry::Send(1, 2));
    assert(last_boundary(l8) == 5);
    assert(l8.take(5) =~= l5) by {
        lemma_take_push::<Counter>(l5, Entry::Tick, 5);
        lemma_take_push::<Counter>(l6, Entry::Set((), 5), 5);
        lemma_take_push::<Counter>(l7, Entry::Send(1, 2), 5);
        assert(l5.take(5) =~= l5);
    }
    assert(sends_between::<Counter>(l8, 5, 8) =~= seq![2int]) by {
        lemma_sends_between_push_non_send::<Counter>(l5, Entry::Tick, 5);
        lemma_sends_between_push_non_send::<Counter>(l6, Entry::Set((), 5), 5);
        lemma_sends_between_push_send::<Counter>(l7, 1, 2, 5);
    }
    lemma_log_inv_push_close::<Counter>(l8, 2, ());
    let l9 = l8.push(Entry::Close(2));
    lemma_replay_push_passive::<Counter>(l8, Entry::Close(2));
}

} // verus!
