//! One protocol state type is used for both effect replay and atomic actions.
use vstd::prelude::*;
use crate::framework::Model;

verus! {

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Msg {
    Ack(usize),
    Reply { limit: usize, ok: bool },
}

pub struct State {
    pub entries: Seq<u64>,
    pub sent: ISet<Msg>,
    pub received: Seq<Msg>,
}

pub enum Action { Append(u64), Query(usize), Deliver(Msg) }

pub enum Event {
    Persist(u64),
    SendAck(usize),
    SendReply { limit: usize, ok: bool },
    Receive(Msg),
    Compact, Install, Stage(u64), Crash, Load, Restore,
    // A proof boundary: it records certification, not an executable effect.
    Close,
}

pub open spec fn init() -> State {
    State { entries: Seq::empty(), sent: ISet::empty(), received: Seq::empty() }
}

pub open spec fn enabled(s: State, e: Event) -> bool {
    match e {
        Event::Persist(_) => s.entries.len() < usize::MAX,
        Event::SendAck(i) => 0 < i <= s.entries.len() && !s.sent.contains(Msg::Ack(i)),
        Event::SendReply { limit, ok } => ok == (limit >= s.entries.len()),
        Event::Receive(m) => s.sent.contains(m),
        _ => true,
    }
}

pub open spec fn effect(s: State, e: Event) -> State {
    match e {
        Event::Persist(v) => State { entries: s.entries.push(v), ..s },
        Event::SendAck(i) => State { sent: s.sent.insert(Msg::Ack(i)), ..s },
        Event::SendReply { limit, ok } => State { sent: s.sent.insert(Msg::Reply { limit, ok }), ..s },
        Event::Receive(m) => State { received: s.received.push(m), ..s },
        _ => s,
    }
}

pub open spec fn action_enabled(s: State, a: Action) -> bool {
    match a {
        Action::Append(_) => s.entries.len() < usize::MAX
            && !s.sent.contains(Msg::Ack((s.entries.len() + 1) as usize)),
        Action::Query(_) => true,
        Action::Deliver(m) => s.sent.contains(m),
    }
}

pub open spec fn action(s: State, a: Action) -> State {
    match a {
        Action::Append(v) => State {
            entries: s.entries.push(v),
            sent: s.sent.insert(Msg::Ack((s.entries.len() + 1) as usize)),
            ..s
        },
        Action::Query(limit) => State {
            sent: s.sent.insert(Msg::Reply { limit, ok: limit >= s.entries.len() }), ..s
        },
        Action::Deliver(m) => State { received: s.received.push(m), ..s },
    }
}

pub struct Service;
impl Model for Service {
    type S = State;
    type E = Event;
    type A = Action;
    type O = Seq<Msg>;
    open spec fn enabled(s: State, e: Event) -> bool { enabled(s,e) }
    open spec fn effect(s: State, e: Event) -> State { effect(s,e) }
    open spec fn action_enabled(s: State, a: Action) -> bool { action_enabled(s,a) }
    open spec fn action(s: State, a: Action) -> State { action(s,a) }
    open spec fn observe(s: State) -> Seq<Msg> { s.received }
    open spec fn close_event() -> Event { Event::Close }
    proof fn close_laws(s: State) { }
}

} // verus!
