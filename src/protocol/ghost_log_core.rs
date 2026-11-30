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
//! action; what they carry is the protocol's `Mark` type. [A26-6] A mark has a
//! direction: `Expose` (the node hands the outside its state as of this
//! position) or `Confirm` (the outside reports that something is done). The
//! protocol declares each mark's direction once (`mark_expose`), `mark_entry`
//! builds the entry, and `is_mark` / `mark_of` read a mark of either kind. A mark recorded at
//! a boundary extends the closed prefix (A14 H2: a certificate is the prefix
//! before a `Ready` mark), so `is_boundary` and `last_boundary` see through
//! marks, and the segment that follows marks may be taken to start at any of
//! them: its state and sends are the same from each.
//!
//! The bodies come from the Raft library (`Raft/ghost_log.rs`), generalized;
//! the Raft module is an instance (the bridge, T1 step 2).
//!
//! [A15] This is the library of `docs/ghost-log/theory/contract-framework.md`,
//! under these names: the framework's `Couple` is the implementation's own
//! coupling predicate (not here); `Valid` is `valid`, from the protocol's
//! `enabled`; a `Segment` with label `Act(a)` is a closed segment whose
//! `action_holds` the protocol proves (`segment_refines`); `Close` is
//! `lemma_log_inv_push_close`, one action per Close record; `LogInv` is
//! `log_inv`; `I(H)` is what a protocol states about the log's shape beyond
//! this (Raft: `wf`, `routed`, the certificates, the read outputs); the
//! framework's `Tau` segments are marks here, which belong to no segment; and
//! `Exchange`/`Reorder` is the swap module at the end of this file, stated
//! over `valid` and `replay` for proofs that reorder a tail before closing it.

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
    /// [A26-6] The direction of a mark: `true` for an `Expose` (the node hands the outside its state as of this
    /// position of the log), `false` for a `Confirm` (the outside reports that something is done). Declared once
    /// per protocol; `mark_entry` builds the entry from it.
    spec fn mark_expose(m: Self::Mark) -> bool;

    /// The unique initial state.
    spec fn init() -> Self::State;
    /// The effect of one field write on the state.
    spec fn apply(s: Self::State, f: Self::Field, v: Self::Value) -> Self::State;
    /// [A15] Whether an entry may be recorded at this state: the local condition
    /// of one effect (the framework's `enabled`). A protocol whose local
    /// conditions are about the log's shape rather than the state, as Raft's
    /// are, answers `true` and states them separately.
    spec fn enabled(s: Self::State, e: Entry<Self>) -> bool;
    /// The labelled action holds between `s` and `s_` with the sends `sent`.
    spec fn action_holds(label: Self::Label, s: Self::State, s_: Self::State, c: Self::Consts, sent: Seq<Self::Msg>) -> bool;

    /// The specification's initial predicate and next-state relation: what a
    /// behavior is made of.
    spec fn init_ok(s: Self::State, c: Self::Consts) -> bool;
    spec fn next(s: Self::State, s_: Self::State, c: Self::Consts) -> bool;

    /// The two obligations that make the entry theorem hold: the initial
    /// state satisfies the initial predicate, and every labelled action is
    /// one step of the next-state relation.
    proof fn lemma_init_ok(c: Self::Consts)
        ensures Self::init_ok(Self::init(), c);
    proof fn lemma_action_next(label: Self::Label, s: Self::State, s_: Self::State, c: Self::Consts, sent: Seq<Self::Msg>)
        requires Self::action_holds(label, s, s_, c, sent),
        ensures Self::next(s, s_, c);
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
    /// [A26-6] A host-boundary mark, outwards: the node hands the host, the storage or the application its state
    /// as of this position. No state, no action; what really crossed is on an I/O record.
    Expose(P::Mark),
    /// [A26-6] A host-boundary mark, inwards: the outside reports that something is done. No state, no action.
    Confirm(P::Mark),
}

// ---------------------------------------------------------------
// Replay
// ---------------------------------------------------------------

/// Fold the log into the state from the protocol's initial state. Only `Set`
/// entries change it. (`replay_from` folds from any state: the theory below is
/// stated over it, and the convenience forms here fix `P::init()`.)
pub open spec fn replay<P: LogProtocol>(log: Seq<Entry<P>>) -> P::State {
    replay_from::<P>(P::init(), log)
}

pub proof fn lemma_replay_from_push_set<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>, f: P::Field, v: P::Value)
    ensures replay_from::<P>(s0, log.push(Entry::Set(f, v))) == P::apply(replay_from::<P>(s0, log), f, v),
{
    let pushed = log.push(Entry::Set(f, v));
    assert(pushed.drop_last() =~= log);
}

pub proof fn lemma_replay_from_push_passive<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>, e: Entry<P>)
    requires !(e is Set),
    ensures replay_from::<P>(s0, log.push(e)) == replay_from::<P>(s0, log),
{
    let pushed = log.push(e);
    assert(pushed.drop_last() =~= log);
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
    e is Expose || e is Confirm
}

/// [A26-6] What a mark records, of either direction.
pub open spec fn mark_of<P: LogProtocol>(e: Entry<P>) -> P::Mark
    recommends is_mark(e),
{
    if e is Expose { e->Expose_0 } else { e->Confirm_0 }
}

/// [A26-6] The entry of a mark, in the direction its protocol declares (`LogProtocol::mark_expose`).
pub open spec fn mark_entry<P: LogProtocol>(m: P::Mark) -> Entry<P> {
    if P::mark_expose(m) { Entry::Expose(m) } else { Entry::Confirm(m) }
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
pub open spec fn segment_refines_from<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>, i: int, j: int, c: P::Consts) -> bool {
    P::action_holds(close_label(log[j - 1]), replay_from::<P>(s0, log.take(i)), replay_from::<P>(s0, log.take(j)), c, sends_between::<P>(log, i, j))
}

/// The closed segment `[i, j)` is one action, from `P::init()`.
pub open spec fn segment_refines<P: LogProtocol>(log: Seq<Entry<P>>, i: int, j: int, c: P::Consts) -> bool {
    segment_refines_from::<P>(P::init(), log, i, j, c)
}

/// Every closed segment is one action. Opaque: what it means is the business
/// of the lemmas below, never of an implementation's proof.
#[verifier::opaque]
pub open spec fn refines_from<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>, c: P::Consts) -> bool {
    forall|i: int, j: int| #![auto] adjacent_boundaries(log, i, j) ==> segment_refines_from::<P>(s0, log, i, j, c)
}

/// Every closed segment is one action, from `P::init()`.
pub open spec fn refines<P: LogProtocol>(log: Seq<Entry<P>>, c: P::Consts) -> bool {
    refines_from::<P>(P::init(), log, c)
}

/// The log-side invariant: the closed prefix refines; the open segment is free.
pub open spec fn log_inv_from<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>, c: P::Consts) -> bool {
    refines_from::<P>(s0, log.take(last_boundary(log)), c)
}

/// The log-side invariant from `P::init()`.
pub open spec fn log_inv<P: LogProtocol>(log: Seq<Entry<P>>, c: P::Consts) -> bool {
    log_inv_from::<P>(P::init(), log, c)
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
pub proof fn lemma_replay_over_marks_from<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>, i: int, b: int)
    requires 0 <= i <= b <= log.len(), forall|k: int| i <= k < b ==> is_mark(#[trigger] log[k]),
    ensures replay_from::<P>(s0, log.take(i)) == replay_from::<P>(s0, log.take(b)),
    decreases b - i,
{
    if i < b {
        lemma_replay_over_marks_from::<P>(s0, log, i, b - 1);
        assert(log.take(b) =~= log.take(b - 1).push(log[b - 1]));
        lemma_replay_from_push_passive::<P>(s0, log.take(b - 1), log[b - 1]);
    }
}

pub proof fn lemma_replay_over_marks<P: LogProtocol>(log: Seq<Entry<P>>, i: int, b: int)
    requires 0 <= i <= b <= log.len(), forall|k: int| i <= k < b ==> is_mark(#[trigger] log[k]),
    ensures replay::<P>(log.take(i)) == replay::<P>(log.take(b)),
{ lemma_replay_over_marks_from::<P>(P::init(), log, i, b); }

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

pub proof fn lemma_empty_log_refines_from<P: LogProtocol>(s0: P::State, c: P::Consts)
    ensures refines_from::<P>(s0, Seq::<Entry<P>>::empty(), c), log_inv_from::<P>(s0, Seq::<Entry<P>>::empty(), c),
{
    reveal(refines_from);
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries::<P>(Seq::<Entry<P>>::empty(), i, j) implies segment_refines_from::<P>(s0, Seq::<Entry<P>>::empty(), i, j, c)
    by { assert(j <= 0); }
    assert(Seq::<Entry<P>>::empty().take(0) =~= Seq::<Entry<P>>::empty());
}

pub proof fn lemma_empty_log_refines<P: LogProtocol>(c: P::Consts)
    ensures refines::<P>(Seq::<Entry<P>>::empty(), c), log_inv::<P>(Seq::<Entry<P>>::empty(), c),
{ lemma_empty_log_refines_from::<P>(P::init(), c); }

/// A segment of a prefix is a segment of the log, with the same pieces.
proof fn lemma_segment_of_take_from<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>, b: int, i: int, j: int, c: P::Consts)
    requires 0 <= b <= log.len(), adjacent_boundaries(log.take(b), i, j), refines_from::<P>(s0, log, c),
    ensures segment_refines_from::<P>(s0, log.take(b), i, j, c),
{
    reveal(refines_from);
    let lp = log.take(b);
    assert(adjacent_boundaries(log, i, j)) by {
        lemma_is_boundary_take::<P>(log, b, i);
        assert(lp[j - 1] == log[j - 1]);
        assert forall|k: int| i <= k < j - 1 implies !is_close(#[trigger] log[k]) by { assert(lp[k] == log[k]); }
    }
    assert(segment_refines_from::<P>(s0, log, i, j, c));
    assert(lp.take(i) =~= log.take(i));
    assert(lp.take(j) =~= log.take(j));
    lemma_sends_between_take_prefix::<P>(log, b, i, j);
    assert(close_label(lp[j - 1]) == close_label(log[j - 1]));
}

/// Refinement restricts to any prefix: segments are local objects.
pub proof fn lemma_refines_restrict_from<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>, b: int, c: P::Consts)
    requires refines_from::<P>(s0, log, c), 0 <= b <= log.len(),
    ensures refines_from::<P>(s0, log.take(b), c),
{
    reveal(refines_from);
    let lp = log.take(b);
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries(lp, i, j) implies segment_refines_from::<P>(s0, lp, i, j, c)
    by { lemma_segment_of_take_from::<P>(s0, log, b, i, j, c); }
}

pub proof fn lemma_refines_restrict<P: LogProtocol>(log: Seq<Entry<P>>, b: int, c: P::Consts)
    requires refines::<P>(log, c), 0 <= b <= log.len(),
    ensures refines::<P>(log.take(b), c),
{ lemma_refines_restrict_from::<P>(P::init(), log, b, c); }

/// A non-Close push keeps the invariant. A mark on a fully closed log extends
/// the closed prefix by itself; any other push leaves its end alone.
pub proof fn lemma_log_inv_push_non_close_from<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>, e: Entry<P>, c: P::Consts)
    requires log_inv_from::<P>(s0, log, c), !is_close(e),
    ensures
        log_inv_from::<P>(s0, log.push(e), c),
        last_boundary(log.push(e)) == (if is_mark(e) && fully_closed(log) { log.len() as int + 1 } else { last_boundary(log) }),
{
    let pushed = log.push(e);
    let n = log.len() as int;
    lemma_last_boundary_push::<P>(log, e);
    lemma_last_boundary_is_boundary::<P>(log);
    if is_mark(e) && fully_closed(log) {
        // the closed prefix is the whole pushed log; its segments are the old log's
        reveal(refines_from);
        assert(pushed.take(n + 1) =~= pushed);
        assert(log.take(n) =~= log);
        assert forall|i: int, j: int| #![auto]
            adjacent_boundaries(pushed, i, j) implies segment_refines_from::<P>(s0, pushed, i, j, c)
        by {
            assert(j <= n);
            assert(pushed.take(j) =~= log.take(j));
            lemma_is_boundary_push::<P>(log, e, i);
            assert(adjacent_boundaries(log, i, j)) by {
                assert forall|k: int| i <= k < j - 1 implies !is_close(#[trigger] log[k]) by { assert(pushed[k] == log[k]); }
            }
            assert(segment_refines_from::<P>(s0, log, i, j, c));
            assert(pushed.take(i) =~= log.take(i));
            lemma_sends_between_push::<P>(log, e, i, j);
        }
    } else {
        lemma_take_push::<P>(log, e, last_boundary(log));
    }
}

pub proof fn lemma_log_inv_push_non_close<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>, c: P::Consts)
    requires log_inv::<P>(log, c), !is_close(e),
    ensures
        log_inv::<P>(log.push(e), c),
        last_boundary(log.push(e)) == (if is_mark(e) && fully_closed(log) { log.len() as int + 1 } else { last_boundary(log) }),
{ lemma_log_inv_push_non_close_from::<P>(P::init(), log, e, c); }

/// Closing a segment: the caller owes `action_holds` for the new segment
/// from the end of the closed prefix; nothing about older segments is
/// re-proved, and the segment's other starts (marks) agree.
pub proof fn lemma_log_inv_push_close_from<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>, label: P::Label, c: P::Consts)
    requires
        log_inv_from::<P>(s0, log, c),
        P::action_holds(label, replay_from::<P>(s0, log.take(last_boundary(log))), replay_from::<P>(s0, log), c,
            sends_between::<P>(log, last_boundary(log), log.len() as int)),
    ensures
        log_inv_from::<P>(s0, log.push(Entry::Close(label)), c),
        last_boundary(log.push(Entry::Close(label))) == log.len() + 1,
{
    reveal(refines_from);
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
    assert(replay_from::<P>(s0, pushed) == replay_from::<P>(s0, log));
    lemma_take_push::<P>(log, e, b);
    assert forall|i: int, j: int| #![auto]
        adjacent_boundaries(pushed, i, j) implies segment_refines_from::<P>(s0, pushed, i, j, c)
    by {
        if j == n + 1 {
            // the new segment, from a boundary with no Close after it: at or
            // before `b`, with only marks in between
            lemma_is_boundary_push::<P>(log, e, i);
            assert forall|k: int| i <= k < log.len() implies !is_close(#[trigger] log[k]) by { assert(pushed[k] == log[k]); }
            lemma_marks_to_last_boundary::<P>(log, i);
            lemma_replay_over_marks_from::<P>(s0, log, i, b);
            lemma_sends_over_marks::<P>(log, i, b, n);
            assert(pushed.take(i) =~= log.take(i));
            assert(pushed.take(b) =~= log.take(b));
            assert(pushed.take(j) =~= pushed);
            assert(replay_from::<P>(s0, pushed.take(j)) == replay_from::<P>(s0, log));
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
            assert(segment_refines_from::<P>(s0, log.take(b), i, j, c));
            assert(log.take(b).take(i) =~= pushed.take(i));
            assert(log.take(b).take(j) =~= pushed.take(j));
            lemma_sends_between_take_prefix::<P>(log, b, i, j);
            lemma_sends_between_push::<P>(log, e, i, j);
            assert(close_label(log.take(b)[j - 1]) == close_label(pushed[j - 1]));
        }
    }
}

pub proof fn lemma_log_inv_push_close<P: LogProtocol>(log: Seq<Entry<P>>, label: P::Label, c: P::Consts)
    requires
        log_inv::<P>(log, c),
        P::action_holds(label, replay::<P>(log.take(last_boundary(log))), replay::<P>(log), c,
            sends_between::<P>(log, last_boundary(log), log.len() as int)),
    ensures
        log_inv::<P>(log.push(Entry::Close(label)), c),
        last_boundary(log.push(Entry::Close(label))) == log.len() + 1,
{ lemma_log_inv_push_close_from::<P>(P::init(), log, label, c); }

// ---------------------------------------------------------------
// Triggers, boundaries, traces: the entry theorem
// ---------------------------------------------------------------

/// The opener of the group that position `upto` belongs to: the nearest
/// opener before it, walking back over everything else.
pub open spec fn group_trigger<P: LogProtocol>(log: Seq<Entry<P>>, upto: int) -> Option<Entry<P>>
    recommends upto <= log.len(),
    decreases upto,
{
    if upto <= 0 {
        Option::<Entry<P>>::None
    } else if is_opener(log[upto - 1]) {
        Option::Some(log[upto - 1])
    } else {
        group_trigger::<P>(log, upto - 1)
    }
}

pub proof fn lemma_group_trigger_push<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>, j: int)
    requires 0 <= j <= log.len(),
    ensures group_trigger(log.push(e), j) == group_trigger(log, j),
    decreases j,
{
    if j > 0 {
        assert(log.push(e)[j - 1] == log[j - 1]);
        if !is_opener(log[j - 1]) {
            lemma_group_trigger_push::<P>(log, e, j - 1);
        }
    }
}

/// The segment boundaries of a log, in order: position 0, plus the position
/// after each Close. Marks after the last Close are not counted: the closed
/// prefix may run past the last entry, over marks only (`lemma_boundaries_basic`).
pub open spec fn boundaries<P: LogProtocol>(log: Seq<Entry<P>>) -> Seq<int>
    decreases log.len(),
{
    if log.len() == 0 {
        seq![0int]
    } else if is_close(log.last()) {
        boundaries::<P>(log.drop_last()).push(log.len() as int)
    } else {
        boundaries::<P>(log.drop_last())
    }
}

/// The states at the boundaries: the behavior the log induces.
pub open spec fn trace_of_from<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>) -> Seq<P::State> {
    Seq::new(boundaries(log).len(), |i: int| replay_from::<P>(s0, log.take(boundaries(log)[i])))
}

/// The states at the boundaries, from `P::init()`.
pub open spec fn trace_of<P: LogProtocol>(log: Seq<Entry<P>>) -> Seq<P::State> {
    trace_of_from::<P>(P::init(), log)
}

/// A behavior of the specification.
pub open spec fn is_behavior<P: LogProtocol>(tr: Seq<P::State>, c: P::Consts) -> bool {
    &&& tr.len() > 0
    &&& P::init_ok(tr[0], c)
    &&& forall|i: int| 0 <= i < tr.len() - 1 ==> P::next(#[trigger] tr[i], tr[i + 1], c)
}

/// Structural facts about the boundary sequence.
pub proof fn lemma_boundaries_basic<P: LogProtocol>(log: Seq<Entry<P>>)
    ensures
        boundaries(log).len() >= 1,
        boundaries(log)[0] == 0,
        boundaries(log).last() <= last_boundary(log),
        forall|k: int| boundaries(log).last() <= k < last_boundary(log) ==> is_mark(#[trigger] log[k]),
        forall|k: int| boundaries(log).last() <= k < log.len() ==> !is_close(#[trigger] log[k]),
        forall|k: int| 0 <= k < boundaries(log).len() ==> 0 <= #[trigger] boundaries(log)[k] <= log.len(),
    decreases log.len(),
{
    if log.len() > 0 {
        let dl = log.drop_last();
        lemma_boundaries_basic::<P>(dl);
        assert(log =~= dl.push(log.last()));
        lemma_last_boundary_is_boundary::<P>(dl);
        if !is_close(log.last()) {
            assert(boundaries(log) == boundaries(dl));
            let bl = boundaries(dl).last();
            assert forall|k: int| bl <= k < last_boundary(log) implies is_mark(#[trigger] log[k]) by {
                if k < dl.len() { assert(log[k] == dl[k]); } else { assert(log[k] == log.last()); }
            }
            assert forall|k: int| bl <= k < log.len() implies !is_close(#[trigger] log[k]) by {
                if k < dl.len() { assert(log[k] == dl[k]); } else { assert(log[k] == log.last()); }
            }
        }
    }
}

/// Every boundary position but 0 is right after a Close.
pub proof fn lemma_boundaries_closes<P: LogProtocol>(log: Seq<Entry<P>>)
    ensures forall|k: int| 0 <= k < boundaries(log).len() ==>
        (#[trigger] boundaries(log)[k] == 0 || (0 < boundaries(log)[k] <= log.len() && is_close(log[boundaries(log)[k] - 1]))),
    decreases log.len(),
{
    if log.len() > 0 {
        let dl = log.drop_last();
        lemma_boundaries_closes::<P>(dl);
        lemma_boundaries_basic::<P>(dl);
        assert forall|k: int| 0 <= k < boundaries(log).len() implies
            (#[trigger] boundaries(log)[k] == 0 || (0 < boundaries(log)[k] <= log.len() && is_close(log[boundaries(log)[k] - 1]))) by {
            if k < boundaries(dl).len() {
                assert(boundaries(log)[k] == boundaries(dl)[k]);
                let b = boundaries(dl)[k];
                if b > 0 { assert(dl[b - 1] == log[b - 1]); }
            }
        }
    }
}

/// Appending non-Close entries adds no boundary.
pub proof fn lemma_boundaries_no_close_ext<P: LogProtocol>(l1: Seq<Entry<P>>, l2: Seq<Entry<P>>)
    requires
        l1.len() <= l2.len(),
        l2.take(l1.len() as int) == l1,
        forall|k: int| l1.len() <= k < l2.len() ==> !is_close(#[trigger] l2[k]),
    ensures boundaries(l2) == boundaries(l1),
    decreases l2.len() - l1.len(),
{
    if l1.len() == l2.len() {
        assert(l2.take(l1.len() as int) =~= l2);
    } else {
        let dl = l2.drop_last();
        assert(!is_close(l2.last()));
        assert(dl.take(l1.len() as int) =~= l2.take(l1.len() as int));
        assert forall|k: int| l1.len() <= k < dl.len() implies !is_close(#[trigger] dl[k]) by { assert(dl[k] == l2[k]); }
        lemma_boundaries_no_close_ext::<P>(l1, dl);
    }
}

/// THE ENTRY THEOREM, stated once about logs, from any admissible initial state `s0`: every fully closed log whose
/// segments each refine an action induces, through its replay at the
/// boundaries, a behavior of the specification. An implementation delivers
/// the premises for every reachable log; the protocol delivers the two
/// obligations of `LogProtocol`.
pub proof fn theorem_log_refines_from<P: LogProtocol>(s0: P::State, log: Seq<Entry<P>>, c: P::Consts)
    requires log_inv_from::<P>(s0, log, c), fully_closed(log), P::init_ok(s0, c),
    ensures is_behavior::<P>(trace_of_from::<P>(s0, log), c),
    decreases log.len(),
{
    reveal(refines_from);
    lemma_boundaries_basic::<P>(log);
    if log.len() == 0 {
        assert(boundaries(log) =~= seq![0int]);
        assert(log.take(0) =~= log);
        assert(trace_of_from::<P>(s0, log)[0] == s0);
    } else if !is_close(log.last()) {
        // a mark on a closed prefix: the behavior is the prefix's
        let dl = log.drop_last();
        assert(log =~= dl.push(log.last()));
        lemma_last_boundary_push::<P>(dl, log.last());
        lemma_last_boundary_is_boundary::<P>(dl);
        assert(fully_closed(dl));
        assert(log.take(last_boundary(log)) =~= log);
        lemma_refines_restrict_from::<P>(s0, log, log.len() - 1, c);
        assert(log.take(log.len() - 1) =~= dl);
        assert(dl.take(last_boundary(dl)) =~= dl);
        theorem_log_refines_from::<P>(s0, dl, c);
        assert(boundaries(log) == boundaries(dl));
        lemma_boundaries_basic::<P>(dl);
        assert(trace_of_from::<P>(s0, log) =~= trace_of_from::<P>(s0, dl)) by {
            assert forall|x: int| 0 <= x < boundaries(dl).len() implies trace_of_from::<P>(s0, log)[x] == trace_of_from::<P>(s0, dl)[x] by {
                let bx = boundaries(dl)[x];
                assert(log.take(bx) =~= dl.take(bx));
            }
        }
    } else {
        let dl = log.drop_last();
        let pb = last_boundary(dl);
        lemma_last_boundary_is_boundary::<P>(dl);
        let lp = log.take(pb);
        let n = log.len() as int;
        // the closed prefix before the final segment is itself fully closed and refining
        assert(dl.take(pb) =~= lp);
        lemma_last_boundary_take_closed::<P>(dl);
        assert(fully_closed(lp));
        assert(log.take(last_boundary(log)) =~= log);
        assert(refines_from::<P>(s0, log, c));
        lemma_refines_restrict_from::<P>(s0, log, pb, c);
        assert(lp.take(last_boundary(lp)) =~= lp);
        assert(log_inv_from::<P>(s0, lp, c));
        theorem_log_refines_from::<P>(s0, lp, c);
        // boundaries(log) == boundaries(lp) + [n]
        lemma_no_close_after_last_boundary::<P>(dl);
        assert forall|k: int| lp.len() <= k < dl.len() implies !is_close(#[trigger] dl[k]) by {}
        lemma_boundaries_no_close_ext::<P>(lp, dl);
        assert(boundaries(log) == boundaries(lp).push(n));
        // the traces agree on the prefix, and the new last state is replay(log)
        lemma_boundaries_basic::<P>(lp);
        let tp = trace_of_from::<P>(s0, lp);
        let t = trace_of_from::<P>(s0, log);
        assert(t.len() == tp.len() + 1);
        assert forall|x: int| 0 <= x < tp.len() implies t[x] == tp[x] by {
            let bx = boundaries(lp)[x];
            assert(boundaries(log)[x] == bx);
            assert(0 <= bx <= lp.len());
            assert(log.take(bx) =~= lp.take(bx));
        }
        lemma_replay_over_marks_from::<P>(s0, lp, boundaries(lp).last(), pb);
        assert(lp.take(pb) =~= lp);
        assert(tp[tp.len() - 1] == replay_from::<P>(s0, lp));
        assert(boundaries(log)[t.len() - 1] == n);
        assert(log.take(n) =~= log);
        assert(t[t.len() - 1] == replay_from::<P>(s0, log));
        // the final segment is one step
        assert(adjacent_boundaries(log, pb, n)) by {
            assert(log =~= dl.push(log.last()));
            lemma_is_boundary_push::<P>(dl, log.last(), pb);
            assert forall|k: int| pb <= k < n - 1 implies !is_close(#[trigger] log[k]) by { assert(dl[k] == log[k]); }
        }
        assert(segment_refines_from::<P>(s0, log, pb, n, c));
        assert(replay_from::<P>(s0, log.take(pb)) == replay_from::<P>(s0, lp));
        assert(replay_from::<P>(s0, log.take(n)) == replay_from::<P>(s0, log));
        P::lemma_action_next(close_label(log[n - 1]), replay_from::<P>(s0, lp), replay_from::<P>(s0, log), c, sends_between::<P>(log, pb, n));
        assert(P::next(replay_from::<P>(s0, lp), replay_from::<P>(s0, log), c));
        // assemble the behavior
        assert(t[0] == tp[0]);
        assert(P::init_ok(t[0], c));
        assert forall|i: int| 0 <= i < t.len() - 1 implies P::next(#[trigger] t[i], t[i + 1], c) by {
            if i < tp.len() - 1 {
                assert(t[i] == tp[i]);
                assert(t[i + 1] == tp[i + 1]);
                assert(P::next(tp[i], tp[i + 1], c));
            } else {
                assert(i == tp.len() - 1);
                assert(t[i] == tp[tp.len() - 1]);
                assert(t[i + 1] == replay_from::<P>(s0, log));
            }
        }
    }
}

/// The entry theorem from the protocol's initial state: `P::lemma_init_ok` supplies the first obligation.
pub proof fn theorem_log_refines<P: LogProtocol>(log: Seq<Entry<P>>, c: P::Consts)
    requires log_inv::<P>(log, c), fully_closed(log),
    ensures is_behavior::<P>(trace_of(log), c),
{
    P::lemma_init_ok(c);
    theorem_log_refines_from::<P>(P::init(), log, c);
}

// ---------------------------------------------------------------
// Growth of a log: what the persistence certificates rely on
// ---------------------------------------------------------------

/// The log only grows: `post` extends `pre`.
pub open spec fn log_grows<P: LogProtocol>(pre: Seq<Entry<P>>, post: Seq<Entry<P>>) -> bool {
    &&& post.len() >= pre.len()
    &&& post.take(pre.len() as int) == pre
}

pub proof fn lemma_log_grows_trans<P: LogProtocol>(a: Seq<Entry<P>>, b: Seq<Entry<P>>, c: Seq<Entry<P>>)
    requires log_grows(a, b), log_grows(b, c),
    ensures log_grows(a, c),
{
    assert(c.take(a.len() as int) =~= a) by {
        assert forall|i: int| 0 <= i < a.len() implies #[trigger] c.take(a.len() as int)[i] == a[i] by {
            assert(c.take(b.len() as int)[i] == b[i]);
            assert(b.take(a.len() as int)[i] == a[i]);
        }
    }
}

pub proof fn lemma_log_grows_push<P: LogProtocol>(a: Seq<Entry<P>>, e: Entry<P>)
    ensures log_grows(a, a.push(e)),
{
    assert(a.push(e).take(a.len() as int) =~= a);
}

pub proof fn lemma_log_grows_keeps<P: LogProtocol>(a: Seq<Entry<P>>, b: Seq<Entry<P>>, k: int)
    requires log_grows(a, b), 0 <= k < a.len(),
    ensures b[k] == a[k],
{
    assert(b.take(a.len() as int)[k] == a[k]);
}

pub proof fn lemma_log_grows_refl<P: LogProtocol>(a: Seq<Entry<P>>)
    ensures log_grows(a, a),
{
    assert(a.take(a.len() as int) =~= a);
}

/// A push keeps every prefix (the automatic form).
pub broadcast proof fn lemma_log_grows_push_auto<P: LogProtocol>(a: Seq<Entry<P>>, l: Seq<Entry<P>>, e: Entry<P>)
    requires log_grows(a, l),
    ensures #[trigger] log_grows(a, l.push(e)),
{
    lemma_log_grows_push::<P>(l, e);
    lemma_log_grows_trans::<P>(a, l, l.push(e));
}

// ---------------------------------------------------------------
// Openers and dangling openers
// ---------------------------------------------------------------

/// A group opener: a receipt or a spontaneous trigger.
pub open spec fn is_opener<P: LogProtocol>(e: Entry<P>) -> bool {
    e is Recv || e is Tick
}

/// A log ending in a dangling opener on top of `l0`: the shape a handler
/// leaves when it opened a group for a message and then did nothing.
pub open spec fn dangling_opener<P: LogProtocol>(log: Seq<Entry<P>>, l0: Seq<Entry<P>>) -> bool {
    &&& log.len() == l0.len() + 1
    &&& log == l0.push(log.last())
    &&& is_opener(log.last())
}

/// A fully closed prefix ends at or below the end of the closed prefix: what
/// an open group's rollback and a rewrite leave untouched.
pub proof fn lemma_closed_prefix_le_last_boundary<P: LogProtocol>(f: Seq<Entry<P>>, l: Seq<Entry<P>>)
    requires fully_closed(f), log_grows(f, l),
    ensures f.len() <= last_boundary(l),
{
    lemma_last_boundary_is_boundary::<P>(f);
    lemma_is_boundary_take::<P>(l, f.len() as int, f.len() as int);
    lemma_boundary_le_last_boundary::<P>(l, f.len() as int);
}

/// Rolling a dangling opener back keeps a fully closed prefix.
pub proof fn lemma_log_grows_drop_opener<P: LogProtocol>(f: Seq<Entry<P>>, l0: Seq<Entry<P>>, l: Seq<Entry<P>>)
    requires fully_closed(f), log_grows(f, l), dangling_opener(l, l0),
    ensures log_grows(f, l0),
{
    let op = l.last();
    assert(l == l0.push(op));
    lemma_last_boundary_push_non_close::<P>(l0, op);
    lemma_closed_prefix_le_last_boundary::<P>(f, l);
    lemma_last_boundary_is_boundary::<P>(l0);
    lemma_take_push::<P>(l0, op, f.len() as int);
    assert(l0.take(f.len() as int) == l.take(f.len() as int));
}

// ---------------------------------------------------------------
// [A15] Validity: every entry was enabled at its state
// ---------------------------------------------------------------

/// The framework's `Valid`: each entry is enabled at the replay of what precedes it.
pub open spec fn valid<P: LogProtocol>(log: Seq<Entry<P>>) -> bool
    decreases log.len(),
{
    log.len() == 0 || (valid::<P>(log.drop_last()) && P::enabled(replay::<P>(log.drop_last()), log.last()))
}

pub proof fn lemma_valid_push<P: LogProtocol>(log: Seq<Entry<P>>, e: Entry<P>)
    requires valid::<P>(log), P::enabled(replay::<P>(log), e),
    ensures valid::<P>(log.push(e)),
{
    assert(log.push(e).drop_last() =~= log);
}

pub proof fn lemma_valid_take<P: LogProtocol>(log: Seq<Entry<P>>, n: int)
    requires valid::<P>(log), 0 <= n <= log.len(),
    ensures valid::<P>(log.take(n)),
    decreases log.len() - n,
{
    if n < log.len() {
        lemma_valid_take::<P>(log, n + 1);
        assert(log.take(n + 1).drop_last() =~= log.take(n));
    } else {
        assert(log.take(n) =~= log);
    }
}

/// Replay and validity over a concatenation.
pub proof fn lemma_replay_concat<P: LogProtocol>(xs: Seq<Entry<P>>, ys: Seq<Entry<P>>)
    ensures
        replay::<P>(xs + ys) == replay_from::<P>(replay::<P>(xs), ys),
        valid::<P>(xs + ys) == (valid::<P>(xs) && valid_from::<P>(replay::<P>(xs), ys)),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
    } else {
        lemma_replay_concat::<P>(xs, ys.drop_last());
        assert((xs + ys).drop_last() =~= xs + ys.drop_last());
    }
}

/// Replay from a given state (the framework's `Replay(x, H)`).
pub open spec fn replay_from<P: LogProtocol>(s: P::State, log: Seq<Entry<P>>) -> P::State
    decreases log.len(),
{
    if log.len() == 0 {
        s
    } else {
        let t = replay_from::<P>(s, log.drop_last());
        match log.last() {
            Entry::Set(f, v) => P::apply(t, f, v),
            _ => t,
        }
    }
}

pub open spec fn valid_from<P: LogProtocol>(s: P::State, log: Seq<Entry<P>>) -> bool
    decreases log.len(),
{
    log.len() == 0 || (valid_from::<P>(s, log.drop_last()) && P::enabled(replay_from::<P>(s, log.drop_last()), log.last()))
}

pub proof fn lemma_replay_from_init<P: LogProtocol>(log: Seq<Entry<P>>)
    ensures replay_from::<P>(P::init(), log) == replay::<P>(log), valid_from::<P>(P::init(), log) == valid::<P>(log),
    decreases log.len(),
{
    if log.len() > 0 { lemma_replay_from_init::<P>(log.drop_last()); }
}

// ---------------------------------------------------------------
// [A15] The swap module: reordering a tail before closing it (the
// framework's Exchange / Reorder). Stated over `valid_from` and `replay_from`
// at the state the tail starts from; nothing here is used by Raft.
// ---------------------------------------------------------------

/// One entry's effect on a state.
pub open spec fn step<P: LogProtocol>(s: P::State, e: Entry<P>) -> P::State {
    match e {
        Entry::Set(f, v) => P::apply(s, f, v),
        _ => s,
    }
}

pub open spec fn swap<P: LogProtocol>(log: Seq<Entry<P>>, k: int) -> Seq<Entry<P>> {
    log.take(k) + seq![log[k + 1], log[k]] + log.skip(k + 2)
}

/// A local diamond at `k`: the pair in the other order is enabled, and both
/// orders end in the same state. The forward order's enabledness comes from
/// the log's validity.
pub open spec fn swappable<P: LogProtocol>(s: P::State, log: Seq<Entry<P>>, k: int) -> bool {
    &&& 0 <= k && k + 1 < log.len()
    &&& {
        let p = replay_from::<P>(s, log.take(k));
        let a = log[k];
        let b = log[k + 1];
        &&& P::enabled(p, b)
        &&& P::enabled(step::<P>(p, b), a)
        &&& step::<P>(step::<P>(p, a), b) == step::<P>(step::<P>(p, b), a)
    }
}

pub proof fn lemma_from_concat<P: LogProtocol>(s: P::State, xs: Seq<Entry<P>>, ys: Seq<Entry<P>>)
    ensures
        replay_from::<P>(s, xs + ys) == replay_from::<P>(replay_from::<P>(s, xs), ys),
        valid_from::<P>(s, xs + ys) == (valid_from::<P>(s, xs) && valid_from::<P>(replay_from::<P>(s, xs), ys)),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
    } else {
        lemma_from_concat::<P>(s, xs, ys.drop_last());
        assert((xs + ys).drop_last() =~= xs + ys.drop_last());
    }
}

pub proof fn lemma_swap_preserves<P: LogProtocol>(s: P::State, log: Seq<Entry<P>>, k: int)
    requires valid_from::<P>(s, log), swappable::<P>(s, log, k),
    ensures valid_from::<P>(s, swap(log, k)), replay_from::<P>(s, swap(log, k)) == replay_from::<P>(s, log),
{
    let prefix = log.take(k);
    let suffix = log.skip(k + 2);
    let forward = seq![log[k], log[k + 1]];
    let backward = seq![log[k + 1], log[k]];
    assert(log =~= prefix + forward + suffix);
    lemma_from_concat::<P>(s, prefix + forward, suffix);
    lemma_from_concat::<P>(s, prefix, forward);
    reveal_with_fuel(replay_from, 3);
    reveal_with_fuel(valid_from, 3);
    assert(valid_from::<P>(replay_from::<P>(s, prefix), backward));
    assert(replay_from::<P>(replay_from::<P>(s, prefix), backward) == replay_from::<P>(replay_from::<P>(s, prefix), forward));
    lemma_from_concat::<P>(s, prefix, backward);
    lemma_from_concat::<P>(s, prefix + backward, suffix);
}

/// A plan: the positions swapped, in order.
pub open spec fn reorder<P: LogProtocol>(log: Seq<Entry<P>>, plan: Seq<int>) -> Seq<Entry<P>>
    decreases plan.len(),
{
    if plan.len() == 0 { log } else { swap::<P>(reorder::<P>(log, plan.drop_last()), plan.last()) }
}

pub open spec fn plan_valid<P: LogProtocol>(s: P::State, log: Seq<Entry<P>>, plan: Seq<int>) -> bool
    decreases plan.len(),
{
    plan.len() == 0 || (plan_valid::<P>(s, log, plan.drop_last()) && swappable::<P>(s, reorder::<P>(log, plan.drop_last()), plan.last()))
}

/// The framework's `Reorder`: a valid plan keeps validity and the end state.
pub proof fn lemma_reorder_correct<P: LogProtocol>(s: P::State, log: Seq<Entry<P>>, plan: Seq<int>)
    requires valid_from::<P>(s, log), plan_valid::<P>(s, log, plan),
    ensures valid_from::<P>(s, reorder::<P>(log, plan)), replay_from::<P>(s, reorder::<P>(log, plan)) == replay_from::<P>(s, log),
    decreases plan.len(),
{
    if plan.len() > 0 {
        lemma_reorder_correct::<P>(s, log, plan.drop_last());
        lemma_swap_preserves::<P>(s, reorder::<P>(log, plan.drop_last()), plan.last());
    }
}

pub proof fn lemma_extend_plan<P: LogProtocol>(s: P::State, log: Seq<Entry<P>>, plan: Seq<int>, k: int)
    requires plan_valid::<P>(s, log, plan), swappable::<P>(s, reorder::<P>(log, plan), k),
    ensures plan_valid::<P>(s, log, plan.push(k)), reorder::<P>(log, plan.push(k)) == swap::<P>(reorder::<P>(log, plan), k),
{
    assert(plan.push(k).drop_last() =~= plan);
}

/// A typed wrapper selects a proven rule without matching the entry enum
/// (the framework's `TypedEvent`).
pub trait TypedEntry<P: LogProtocol>: Sized {
    spec fn encode(self) -> Entry<P>;
}

/// The framework's `ExchangeWith`: when two typed entries may be swapped, and the proof.
pub trait ExchangeWith<P: LogProtocol, T: TypedEntry<P>>: TypedEntry<P> {
    spec fn can_swap(s: P::State, e1: Self, e2: T) -> bool;
    proof fn prove_exchange(s: P::State, e1: Self, e2: T)
        requires
            valid_from::<P>(s, seq![e1.encode(), e2.encode()]),
            Self::can_swap(s, e1, e2),
        ensures
            valid_from::<P>(s, seq![e2.encode(), e1.encode()]),
            replay_from::<P>(s, seq![e1.encode(), e2.encode()]) == replay_from::<P>(s, seq![e2.encode(), e1.encode()]);
}

/// The framework's `Exchange`, over a prefix.
pub proof fn lemma_exchange<P: LogProtocol, E1: ExchangeWith<P, E2>, E2: TypedEntry<P>>(s0: P::State, prefix: Seq<Entry<P>>, e1: E1, e2: E2)
    requires
        valid_from::<P>(s0, prefix + seq![e1.encode(), e2.encode()]),
        E1::can_swap(replay_from::<P>(s0, prefix), e1, e2),
    ensures
        valid_from::<P>(s0, prefix + seq![e2.encode(), e1.encode()]),
        replay_from::<P>(s0, prefix + seq![e1.encode(), e2.encode()]) == replay_from::<P>(s0, prefix + seq![e2.encode(), e1.encode()]),
{
    lemma_from_concat::<P>(s0, prefix, seq![e1.encode(), e2.encode()]);
    E1::prove_exchange(replay_from::<P>(s0, prefix), e1, e2);
    lemma_from_concat::<P>(s0, prefix, seq![e2.encode(), e1.encode()]);
}

/// One step of a plan from a typed exchange instance.
pub proof fn lemma_typed_swap<P: LogProtocol, E1: ExchangeWith<P, E2>, E2: TypedEntry<P>>(s0: P::State, log: Seq<Entry<P>>, k: int, e1: E1, e2: E2)
    requires
        valid_from::<P>(s0, log),
        0 <= k && k + 1 < log.len(),
        log[k] == e1.encode(), log[k + 1] == e2.encode(),
        E1::can_swap(replay_from::<P>(s0, log.take(k)), e1, e2),
    ensures
        swappable::<P>(s0, log, k),
        valid_from::<P>(s0, swap(log, k)),
        replay_from::<P>(s0, swap(log, k)) == replay_from::<P>(s0, log),
{
    let prefix = log.take(k);
    assert(log =~= log.take(k + 2) + log.skip(k + 2));
    lemma_from_concat::<P>(s0, log.take(k + 2), log.skip(k + 2));
    assert(log.take(k + 2) =~= prefix + seq![e1.encode(), e2.encode()]);
    lemma_exchange::<P, E1, E2>(s0, prefix, e1, e2);
    lemma_from_concat::<P>(s0, prefix, seq![e1.encode(), e2.encode()]);
    lemma_from_concat::<P>(s0, prefix, seq![e2.encode(), e1.encode()]);
    reveal_with_fuel(valid_from, 3);
    reveal_with_fuel(replay_from, 3);
    lemma_swap_preserves::<P>(s0, log, k);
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
    open spec fn mark_expose(m: u64) -> bool { true }

    open spec fn init() -> int { 0 }
    open spec fn apply(s: int, f: (), v: int) -> int { v }
    /// A write may only grow the counter; a send carries the growth.
    open spec fn enabled(s: int, e: Entry<Counter>) -> bool {
        match e {
            Entry::Set(_, v) => v > s,
            _ => true,
        }
    }
    /// The action `Inc(d)`: the state grows by `d > 0`, and `d` is sent.
    open spec fn action_holds(label: int, s: int, s_: int, c: (), sent: Seq<int>) -> bool {
        label > 0 && s_ == s + label && sent == seq![label]
    }
    open spec fn init_ok(s: int, c: ()) -> bool { s == 0 }
    open spec fn next(s: int, s_: int, c: ()) -> bool { s_ > s }
    proof fn lemma_init_ok(c: ()) {}
    proof fn lemma_action_next(label: int, s: int, s_: int, c: (), sent: Seq<int>) {}
}

pub proof fn example_counter()
    ensures ({
        let l = Seq::<Entry<Counter>>::empty()
            .push(Entry::Tick).push(Entry::Set((), 3)).push(Entry::Send(1, 3)).push(Entry::Close(3))
            .push(crate::protocol::ghost_log_core::mark_entry(1u64))
            .push(Entry::Tick).push(Entry::Set((), 5)).push(Entry::Send(1, 2)).push(Entry::Close(2));
        log_inv::<Counter>(l, ()) && fully_closed(l) && replay::<Counter>(l) == 5 && is_behavior::<Counter>(trace_of(l), ())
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
    let l5 = l4.push(crate::protocol::ghost_log_core::mark_entry(1u64));
    lemma_log_inv_push_non_close::<Counter>(l4, crate::protocol::ghost_log_core::mark_entry(1u64), ());
    assert(last_boundary(l5) == 5);
    lemma_replay_push_passive::<Counter>(l4, crate::protocol::ghost_log_core::mark_entry(1u64));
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
    theorem_log_refines::<Counter>(l9, ());
}

} // verus!
