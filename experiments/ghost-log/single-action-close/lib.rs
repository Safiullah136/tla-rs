//! Ticket-managed, single-action Close over an interleaved raw effect history.
//! This EXTENDS the paper's raw last_boundary scheme; it is not that scheme.
use vstd::prelude::*;
pub mod scenario;
pub mod soundness;
pub mod negative;
pub mod tickets;
pub mod implementation;
pub mod routing;
pub mod ticket_examples;
pub use implementation::Server;

verus! {

broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Msg { Ack(usize), Reply(bool) }

pub enum Event { Set(Seq<u64>), Send(Msg) }
pub enum Action { Append(u64), Query(usize) }
pub enum Record { Effect(Event), Close { action: Action, selected: Seq<int> } }

pub struct State { pub entries: Seq<u64>, pub sent: ISet<Msg> }

pub open spec fn init() -> State {
    State { entries: Seq::empty(), sent: ISet::empty() }
}

pub open spec fn action_enabled(s: State, a: Action) -> bool {
    match a { Action::Append(_) => s.entries.len() < usize::MAX, _ => true }
}

pub open spec fn action_messages(s: State, a: Action) -> ISet<Msg> {
    match a {
        Action::Append(_) => ISet::empty().insert(Msg::Ack((s.entries.len() + 1) as usize)),
        Action::Query(r) => ISet::empty().insert(Msg::Reply(r >= s.entries.len())),
    }
}

pub open spec fn action(s: State, a: Action) -> State {
    State {
        entries: match a { Action::Append(v) => s.entries.push(v), _ => s.entries },
        sent: s.sent.union(action_messages(s, a)),
    }
}

pub open spec fn effect_enabled(s: State, e: Event) -> bool {
    match e {
        Event::Set(xs) => xs.len() == s.entries.len() + 1
            && xs.drop_last() == s.entries,
        Event::Send(Msg::Ack(k)) => 0 < k <= s.entries.len(),
        Event::Send(Msg::Reply(_)) => true,
    }
}

pub open spec fn effect(s: State, e: Event) -> State {
    match e {
        Event::Set(xs) => State { entries: xs, ..s },
        Event::Send(m) => State { sent: s.sent.insert(m), ..s },
    }
}

pub open spec fn run(s: State, es: Seq<Event>) -> State
    decreases es.len(),
{
    if es.len() == 0 { s } else { effect(run(s, es.drop_last()), es.last()) }
}

pub open spec fn enabled(s: State, es: Seq<Event>) -> bool
    decreases es.len(),
{
    es.len() == 0 || (enabled(s, es.drop_last())
        && effect_enabled(run(s, es.drop_last()), es.last()))
}

pub open spec fn messages(es: Seq<Event>) -> ISet<Msg>
    decreases es.len(),
{
    if es.len() == 0 { ISet::empty() } else {
        match es.last() {
            Event::Send(m) => messages(es.drop_last()).insert(m),
            _ => messages(es.drop_last()),
        }
    }
}

/// State-only replay, as in the paper. Sends and Closes do not update entries.
pub open spec fn replay(h: Seq<Record>) -> Seq<u64>
    decreases h.len(),
{
    if h.len() == 0 { Seq::empty() } else {
        match h.last() {
            Record::Effect(Event::Set(xs)) => xs,
            _ => replay(h.drop_last()),
        }
    }
}

/// The raw communication query preserves order and multiplicity.
pub open spec fn sends(h: Seq<Record>) -> Seq<Msg>
    decreases h.len(),
{
    if h.len() == 0 { Seq::empty() } else {
        match h.last() {
            Record::Effect(Event::Send(m)) => sends(h.drop_last()).push(m),
            _ => sends(h.drop_last()),
        }
    }
}

pub open spec fn msg_set(ms: Seq<Msg>) -> ISet<Msg> {
    ISet::new(|m: Msg| ms.contains(m))
}

pub open spec fn raw_state(h: Seq<Record>) -> State {
    State { entries: replay(h), sent: msg_set(sends(h)) }
}

/// Remove only the indices consumed by this Close; keep all other indices.
pub open spec fn remove(xs: Seq<int>, selected: Seq<int>) -> Seq<int>
    decreases xs.len(),
{
    if xs.len() == 0 { Seq::empty() } else {
        let rest = remove(xs.drop_last(), selected);
        if selected.contains(xs.last()) { rest } else { rest.push(xs.last()) }
    }
}

pub open spec fn pending(h: Seq<Record>) -> Seq<int>
    decreases h.len(),
{
    if h.len() == 0 { Seq::empty() } else {
        match h.last() {
            Record::Effect(_) => pending(h.drop_last()).push(h.len() as int - 1),
            Record::Close { selected, .. } => remove(pending(h.drop_last()), selected),
        }
    }
}

pub open spec fn at(h: Seq<Record>, i: int) -> Event {
    match h[i] { Record::Effect(e) => e, _ => Event::Set(Seq::empty()) }
}

pub open spec fn select(h: Seq<Record>, ids: Seq<int>) -> Seq<Event>
    decreases ids.len(),
{
    if ids.len() == 0 { Seq::empty() } else {
        select(h, ids.drop_last()).push(at(h, ids.last()))
    }
}

/// The state reached by the actions already certified, excluding pending effects.
pub open spec fn certified(h: Seq<Record>) -> State
    decreases h.len(),
{
    if h.len() == 0 { init() } else {
        match h.last() {
            Record::Close { action: a, .. } => action(certified(h.drop_last()), a),
            _ => certified(h.drop_last()),
        }
    }
}

pub open spec fn valid_selection(h: Seq<Record>, ids: Seq<int>) -> bool {
    &&& ids.len() > 0
    &&& ids.no_duplicates()
    &&& forall|i: int| 0 <= i < ids.len() ==> pending(h).contains(#[trigger] ids[i])
}

/// One action, plus a checked reordering of the outstanding effects.
/// This does not assume that the whole pending interval is one action.
pub open spec fn close_ok(h: Seq<Record>, a: Action, ids: Seq<int>) -> bool {
    let s = certified(h);
    let group = select(h, ids);
    let before = select(h, pending(h));
    let rest = select(h, remove(pending(h), ids));
    &&& valid_selection(h, ids)
    &&& enabled(s, before)
    &&& enabled(s, group + rest)
    &&& run(s, before) == run(s, group + rest)
    &&& action_enabled(s, a)
    &&& run(s, group) == action(s, a)
    &&& messages(group) == action_messages(s, a)
}

pub open spec fn log_refines(h: Seq<Record>) -> bool
    decreases h.len(),
{
    h.len() == 0 || (log_refines(h.drop_last()) && match h.last() {
        Record::Close { action: a, selected } => close_ok(h.drop_last(), a, selected),
        _ => true,
    })
}

pub open spec fn couple(entries: Seq<u64>, h: Seq<Record>) -> bool { entries == replay(h) }
pub open spec fn io_match(io: Seq<Msg>, h: Seq<Record>) -> bool { io == sends(h) }

pub proof fn append_effect(h: Seq<Record>, e: Event)
    ensures
        log_refines(h.push(Record::Effect(e))) == log_refines(h),
        replay(h.push(Record::Effect(e))) == match e {
            Event::Set(xs) => xs, _ => replay(h),
        },
        sends(h.push(Record::Effect(e))) == match e {
            Event::Send(m) => sends(h).push(m), _ => sends(h),
        },
        pending(h.push(Record::Effect(e))) == pending(h).push(h.len() as int),
        certified(h.push(Record::Effect(e))) == certified(h),
{
    assert(h.push(Record::Effect(e)).drop_last() =~= h);
}

pub proof fn close_proof(h: Seq<Record>, a: Action, ids: Seq<int>)
    requires log_refines(h), close_ok(h, a, ids),
    ensures log_refines(h.push(Record::Close { action: a, selected: ids })),
        replay(h.push(Record::Close { action: a, selected: ids })) == replay(h),
        sends(h.push(Record::Close { action: a, selected: ids })) == sends(h),
{
    assert(h.push(Record::Close { action: a, selected: ids }).drop_last() =~= h);
}

} // verus!
