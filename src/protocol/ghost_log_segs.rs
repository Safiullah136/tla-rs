//! [A14 T1] The segment-list encoding of a ghost log, for any protocol. A log is a
//! sequence of segments, each a sequence of writes and the action it claims;
//! `replay` folds the writes from a run's initial state, and `log_wf` says every
//! segment is one step of the protocol. It is the shape an implementation whose
//! writes need not be atomic records (libp2p-kad's lookups: a segment closes only
//! after its replay is shown to be one action) keeps its log in; the entry-stream
//! encoding of `ghost_log_core` is the same theory with the segments delimited by
//! records (`flatten`, and `lemma_flatten_replay`).
//!
//! The bodies come from the first cut's lookup log (`ports/libp2p_kad/ghost_log.rs`, K2; on branch `libp2p-kad-fixes`, removed from `main` 2026-10-15), generalized; that
//! module is now an instance of this one.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay_from};

verus! {

/// What a protocol in the segment-list encoding supplies.
pub trait SegProtocol: Sized {
    type State;
    /// One write: a field with its new value.
    type Write;
    type Action;

    /// The effect of one write.
    spec fn apply(s: Self::State, w: Self::Write) -> Self::State;
    /// The protocol's step relation.
    spec fn step(pre: Self::State, post: Self::State, action: Self::Action) -> bool;
    /// The states the protocol admits (an invariant every step keeps).
    spec fn wf(s: Self::State) -> bool;
    /// [A15] Whether a write may be made at this state: the local condition of one
    /// effect (the framework's `enabled`). A protocol whose local conditions are
    /// about the segment as a whole (the step relation) answers `true`.
    spec fn enabled(s: Self::State, w: Self::Write) -> bool;

    proof fn lemma_step_preserves_wf(pre: Self::State, post: Self::State, action: Self::Action)
        requires Self::wf(pre), Self::step(pre, post, action),
        ensures Self::wf(post);
}

/// One segment: the writes it made, and the action it claims to be.
pub struct Segment<Q: SegProtocol> {
    pub writes: Seq<Q::Write>,
    pub action: Q::Action,
}

pub open spec fn apply_writes<Q: SegProtocol>(s: Q::State, writes: Seq<Q::Write>) -> Q::State
    decreases writes.len(),
{
    if writes.len() == 0 { s }
    else { Q::apply(apply_writes::<Q>(s, writes.drop_last()), writes.last()) }
}

/// The state the log reaches from `initial`.
pub open spec fn replay<Q: SegProtocol>(initial: Q::State, log: Seq<Segment<Q>>) -> Q::State
    decreases log.len(),
{
    if log.len() == 0 { initial }
    else { apply_writes::<Q>(replay::<Q>(initial, log.drop_last()), log.last().writes) }
}

/// The initial state is admissible and every segment is one step.
pub open spec fn log_wf<Q: SegProtocol>(initial: Q::State, log: Seq<Segment<Q>>) -> bool
    decreases log.len(),
{
    if log.len() == 0 { Q::wf(initial) }
    else {
        let pre = replay::<Q>(initial, log.drop_last());
        log_wf::<Q>(initial, log.drop_last())
            && Q::step(pre, apply_writes::<Q>(pre, log.last().writes), log.last().action)
    }
}

pub proof fn lemma_push_write<Q: SegProtocol>(s: Q::State, writes: Seq<Q::Write>, write: Q::Write)
    ensures apply_writes::<Q>(s, writes.push(write)) == Q::apply(apply_writes::<Q>(s, writes), write),
{
    assert(writes.push(write).drop_last() =~= writes);
}

pub proof fn lemma_single_write<Q: SegProtocol>(s: Q::State, write: Q::Write)
    ensures apply_writes::<Q>(s, seq![write]) == Q::apply(s, write),
{
    assert(seq![write] =~= Seq::<Q::Write>::empty().push(write));
    lemma_push_write::<Q>(s, Seq::empty(), write);
}

/// Closing a segment: the caller owes that its writes make one step.
pub proof fn close<Q: SegProtocol>(initial: Q::State, log: Seq<Segment<Q>>, writes: Seq<Q::Write>, action: Q::Action)
    requires
        log_wf::<Q>(initial, log),
        Q::step(replay::<Q>(initial, log), apply_writes::<Q>(replay::<Q>(initial, log), writes), action),
    ensures
        log_wf::<Q>(initial, log.push(Segment { writes, action })),
        replay::<Q>(initial, log.push(Segment { writes, action })) == apply_writes::<Q>(replay::<Q>(initial, log), writes),
{
    assert(log.push(Segment::<Q> { writes, action }).drop_last() =~= log);
}

// ---------------------------------------------------------------
// [A15] Valid: every write enabled at the state it is made in
// ---------------------------------------------------------------

/// Each write of the sequence is enabled at the state the writes before it reach.
pub open spec fn writes_enabled<Q: SegProtocol>(s: Q::State, writes: Seq<Q::Write>) -> bool
    decreases writes.len(),
{
    writes.len() == 0
        || (writes_enabled::<Q>(s, writes.drop_last()) && Q::enabled(apply_writes::<Q>(s, writes.drop_last()), writes.last()))
}

/// The framework's `Valid`: every write of every segment was enabled when made.
pub open spec fn valid<Q: SegProtocol>(initial: Q::State, log: Seq<Segment<Q>>) -> bool
    decreases log.len(),
{
    log.len() == 0
        || (valid::<Q>(initial, log.drop_last()) && writes_enabled::<Q>(replay::<Q>(initial, log.drop_last()), log.last().writes))
}

pub proof fn lemma_writes_enabled_push<Q: SegProtocol>(s: Q::State, writes: Seq<Q::Write>, write: Q::Write)
    requires writes_enabled::<Q>(s, writes), Q::enabled(apply_writes::<Q>(s, writes), write),
    ensures writes_enabled::<Q>(s, writes.push(write)),
{
    assert(writes.push(write).drop_last() =~= writes);
}

/// Closing a segment keeps `Valid` when its writes were enabled: the `Valid` half of a close,
/// beside `close` (the `Segment` half).
pub proof fn lemma_valid_push<Q: SegProtocol>(initial: Q::State, log: Seq<Segment<Q>>, writes: Seq<Q::Write>, action: Q::Action)
    requires valid::<Q>(initial, log), writes_enabled::<Q>(replay::<Q>(initial, log), writes),
    ensures valid::<Q>(initial, log.push(Segment { writes, action })),
{
    assert(log.push(Segment::<Q> { writes, action }).drop_last() =~= log);
}

/// A protocol with no local conditions (`enabled` always true) has every log valid.
pub proof fn lemma_valid_of_true<Q: SegProtocol>(initial: Q::State, log: Seq<Segment<Q>>)
    requires forall|s: Q::State, w: Q::Write| #[trigger] Q::enabled(s, w),
    ensures valid::<Q>(initial, log),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_valid_of_true::<Q>(initial, log.drop_last());
        lemma_writes_enabled_of_true::<Q>(replay::<Q>(initial, log.drop_last()), log.last().writes);
    }
}

proof fn lemma_writes_enabled_of_true<Q: SegProtocol>(s: Q::State, writes: Seq<Q::Write>)
    requires forall|s2: Q::State, w: Q::Write| #[trigger] Q::enabled(s2, w),
    ensures writes_enabled::<Q>(s, writes),
    decreases writes.len(),
{
    if writes.len() > 0 {
        lemma_writes_enabled_of_true::<Q>(s, writes.drop_last());
    }
}

/// The behavior a log describes: the state after every prefix.
pub open spec fn behavior<Q: SegProtocol>(initial: Q::State, log: Seq<Segment<Q>>) -> Seq<Q::State> {
    Seq::new(log.len() + 1, |i: int| replay::<Q>(initial, log.take(i)))
}

pub open spec fn is_behavior<Q: SegProtocol>(initial: Q::State, log: Seq<Segment<Q>>) -> bool {
    let states = behavior::<Q>(initial, log);
    &&& states[0] == initial
    &&& forall|i: int| 0 <= i < log.len() ==> Q::step(#[trigger] states[i], states[i + 1], log[i].action)
    &&& forall|i: int| 0 <= i <= log.len() ==> Q::wf(#[trigger] states[i])
}

pub proof fn lemma_replay_wf<Q: SegProtocol>(initial: Q::State, log: Seq<Segment<Q>>)
    requires log_wf::<Q>(initial, log),
    ensures Q::wf(replay::<Q>(initial, log)),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_replay_wf::<Q>(initial, log.drop_last());
        Q::lemma_step_preserves_wf(replay::<Q>(initial, log.drop_last()), replay::<Q>(initial, log), log.last().action);
    }
}

pub proof fn lemma_prefix_wf<Q: SegProtocol>(initial: Q::State, log: Seq<Segment<Q>>, end: int)
    requires log_wf::<Q>(initial, log), 0 <= end <= log.len(),
    ensures log_wf::<Q>(initial, log.take(end)),
    decreases log.len(),
{
    if end == log.len() { assert(log.take(end) =~= log); }
    else {
        assert(log.drop_last().take(end) =~= log.take(end));
        lemma_prefix_wf::<Q>(initial, log.drop_last(), end);
    }
}

/// Segment `at` is one step from the state before it to the state after it.
pub proof fn lemma_segment_at<Q: SegProtocol>(initial: Q::State, log: Seq<Segment<Q>>, at: int)
    requires log_wf::<Q>(initial, log), 0 <= at < log.len(),
    ensures
        Q::wf(replay::<Q>(initial, log.take(at))),
        Q::step(replay::<Q>(initial, log.take(at)), replay::<Q>(initial, log.take(at + 1)), log[at].action),
        replay::<Q>(initial, log.take(at + 1)) == apply_writes::<Q>(replay::<Q>(initial, log.take(at)), log[at].writes),
{
    lemma_prefix_wf::<Q>(initial, log, at + 1);
    assert(log.take(at + 1).drop_last() =~= log.take(at));
    assert(log.take(at + 1).last() == log[at]);
    lemma_replay_wf::<Q>(initial, log.take(at));
}

/// A well-formed log describes a behavior: every closed segment, not merely the final state.
pub proof fn theorem_log_refines<Q: SegProtocol>(initial: Q::State, log: Seq<Segment<Q>>)
    requires log_wf::<Q>(initial, log),
    ensures is_behavior::<Q>(initial, log), Q::wf(replay::<Q>(initial, log)),
{
    lemma_replay_wf::<Q>(initial, log);
    assert(log.take(0) =~= Seq::<Segment<Q>>::empty());
    assert forall|i: int| 0 <= i < log.len() implies
        Q::step(#[trigger] behavior::<Q>(initial, log)[i], behavior::<Q>(initial, log)[i + 1], log[i].action) by {
        lemma_segment_at::<Q>(initial, log, i);
    }
    assert forall|i: int| 0 <= i <= log.len() implies Q::wf(#[trigger] behavior::<Q>(initial, log)[i]) by {
        lemma_prefix_wf::<Q>(initial, log, i);
        lemma_replay_wf::<Q>(initial, log.take(i));
    }
}

// ---------------------------------------------------------------
// The same theory as the entry stream: a segment list flattens to records
// ---------------------------------------------------------------

/// A segment as records of the entry stream: a tick, one `Set` per write, the close.
pub open spec fn flatten_segment<Q: SegProtocol, P: LogProtocol<State = Q::State, Field = Q::Write, Value = (), Label = Q::Action>>(seg: Segment<Q>) -> Seq<Entry<P>> {
    seq![Entry::<P>::Tick] + seg.writes.map_values(|w: Q::Write| Entry::<P>::Set(w, ())) + seq![Entry::<P>::Close(seg.action)]
}

/// The whole log as records.
pub open spec fn flatten<Q: SegProtocol, P: LogProtocol<State = Q::State, Field = Q::Write, Value = (), Label = Q::Action>>(log: Seq<Segment<Q>>) -> Seq<Entry<P>>
    decreases log.len(),
{
    if log.len() == 0 { Seq::<Entry<P>>::empty() }
    else { flatten::<Q, P>(log.drop_last()) + flatten_segment::<Q, P>(log.last()) }
}

/// Replaying the records from `initial` is replaying the segments, when the record
/// protocol's `apply` ignores the unit value and is the segment protocol's.
pub proof fn lemma_flatten_replay<Q: SegProtocol, P: LogProtocol<State = Q::State, Field = Q::Write, Value = (), Label = Q::Action>>(initial: Q::State, log: Seq<Segment<Q>>)
    requires forall|s: Q::State, w: Q::Write| #[trigger] P::apply(s, w, ()) == Q::apply(s, w),
    ensures replay_from::<P>(initial, flatten::<Q, P>(log)) == replay::<Q>(initial, log),
    decreases log.len(),
{
    if log.len() > 0 {
        lemma_flatten_replay::<Q, P>(initial, log.drop_last());
        let pre = replay::<Q>(initial, log.drop_last());
        let fl = flatten::<Q, P>(log.drop_last());
        let seg = log.last();
        crate::protocol::ghost_log_core::lemma_from_concat::<P>(initial, fl, flatten_segment::<Q, P>(seg));
        lemma_flatten_segment_replay::<Q, P>(pre, seg);
    }
}

proof fn lemma_flatten_segment_replay<Q: SegProtocol, P: LogProtocol<State = Q::State, Field = Q::Write, Value = (), Label = Q::Action>>(pre: Q::State, seg: Segment<Q>)
    requires forall|s: Q::State, w: Q::Write| #[trigger] P::apply(s, w, ()) == Q::apply(s, w),
    ensures replay_from::<P>(pre, flatten_segment::<Q, P>(seg)) == apply_writes::<Q>(pre, seg.writes),
{
    let sets = seg.writes.map_values(|w: Q::Write| Entry::<P>::Set(w, ()));
    let body = seq![Entry::<P>::Tick] + sets;
    assert(flatten_segment::<Q, P>(seg) =~= body.push(Entry::<P>::Close(seg.action)));
    crate::protocol::ghost_log_core::lemma_from_concat::<P>(pre, seq![Entry::<P>::Tick], sets);
    assert(replay_from::<P>(pre, seq![Entry::<P>::Tick]) == pre) by {
        let one = seq![Entry::<P>::Tick];
        assert(one.len() == 1 && one.last() == Entry::<P>::Tick);
        assert(one.drop_last() =~= Seq::<Entry<P>>::empty());
        assert(replay_from::<P>(pre, one.drop_last()) == pre);
    }
    lemma_replay_sets::<Q, P>(pre, seg.writes);
    assert(body.push(Entry::<P>::Close(seg.action)).drop_last() =~= body);
}

proof fn lemma_replay_sets<Q: SegProtocol, P: LogProtocol<State = Q::State, Field = Q::Write, Value = (), Label = Q::Action>>(pre: Q::State, writes: Seq<Q::Write>)
    requires forall|s: Q::State, w: Q::Write| #[trigger] P::apply(s, w, ()) == Q::apply(s, w),
    ensures replay_from::<P>(pre, writes.map_values(|w: Q::Write| Entry::<P>::Set(w, ()))) == apply_writes::<Q>(pre, writes),
    decreases writes.len(),
{
    let sets = writes.map_values(|w: Q::Write| Entry::<P>::Set(w, ()));
    if writes.len() > 0 {
        lemma_replay_sets::<Q, P>(pre, writes.drop_last());
        assert(sets.drop_last() =~= writes.drop_last().map_values(|w: Q::Write| Entry::<P>::Set(w, ())));
        assert(sets.last() == Entry::<P>::Set(writes.last(), ()));
    } else {
        assert(sets =~= Seq::<Entry<P>>::empty());
    }
}

} // verus!
