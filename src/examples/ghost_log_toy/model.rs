//! The append service as a `LogProtocol`: one state type for replay and for
//! the specification's actions.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, LogProtocol};

verus! {

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Msg {
    Ack(usize),
    Reply { limit: usize, ok: bool },
}

/// The protocol state: the committed entries, the messages the specification
/// has emitted (its network), and what the client received, in order.
pub struct State {
    pub entries: Seq<u64>,
    pub sent: Set<Msg>,
    pub received: Seq<Msg>,
}

pub enum Field { Entries, Sent, Received }

pub enum Value { VEntries(Seq<u64>), VSent(Set<Msg>), VReceived(Seq<Msg>) }

/// The specification's actions. `Append` commits an entry and emits its
/// acknowledgement into the network; `Query` emits a reply; `Deliver` is the
/// client receiving a message the network holds.
pub enum Label { Append(u64), Query(usize), Deliver(Msg) }

/// What the host does beside the protocol: transmits a message the
/// specification has emitted, compacts, installs, stages private work,
/// crashes, loads, restores. None of them is an action; all are marks.
pub enum ToyMark { Transmit(Msg), Compact, Install, Stage(u64), Crash, Load, Restore }

pub struct ToyP;

pub open spec fn init() -> State {
    State { entries: Seq::empty(), sent: Set::empty(), received: Seq::empty() }
}

pub open spec fn apply(s: State, f: Field, v: Value) -> State {
    match (f, v) {
        (Field::Entries, Value::VEntries(x)) => State { entries: x, ..s },
        (Field::Sent, Value::VSent(x)) => State { sent: x, ..s },
        (Field::Received, Value::VReceived(x)) => State { received: x, ..s },
        _ => s,
    }
}

/// The local condition of one record: a receipt needs an emitted message.
pub open spec fn enabled(s: State, e: Entry<ToyP>) -> bool {
    match e {
        Entry::Recv(_, m) => s.sent.contains(m),
        _ => true,
    }
}

pub open spec fn action_holds(label: Label, s: State, s_: State, sent: Seq<Msg>) -> bool {
    &&& sent == Seq::<Msg>::empty() // physical transmissions are marks, not the actions' sends
    &&& match label {
        Label::Append(v) => {
            &&& s.entries.len() < usize::MAX
            &&& !s.sent.contains(Msg::Ack((s.entries.len() + 1) as usize))
            &&& s_ == State { entries: s.entries.push(v), sent: s.sent.insert(Msg::Ack((s.entries.len() + 1) as usize)), ..s }
        },
        Label::Query(limit) => s_ == State { sent: s.sent.insert(Msg::Reply { limit, ok: limit >= s.entries.len() }), ..s },
        Label::Deliver(m) => s.sent.contains(m) && s_ == State { received: s.received.push(m), ..s },
    }
}

impl LogProtocol for ToyP {
    type State = State;
    type Field = Field;
    type Value = Value;
    type Label = Label;
    type Msg = Msg;
    type Consts = ();
    type Mark = ToyMark;
    /// [A26-6] A transmission is handed out; the rest are the host's and the storage's events.
    open spec fn mark_expose(m: ToyMark) -> bool { m is Transmit }

    open spec fn init() -> State { init() }
    open spec fn apply(s: State, f: Field, v: Value) -> State { apply(s, f, v) }
    open spec fn enabled(s: State, e: Entry<ToyP>) -> bool { enabled(s, e) }
    open spec fn action_holds(label: Label, s: State, s_: State, c: (), sent: Seq<Msg>) -> bool { action_holds(label, s, s_, sent) }
    open spec fn init_ok(s: State, c: ()) -> bool { s == init() }
    open spec fn next(s: State, s_: State, c: ()) -> bool {
        exists|label: Label| #[trigger] action_holds(label, s, s_, Seq::<Msg>::empty())
    }
    proof fn lemma_init_ok(c: ()) {}
    proof fn lemma_action_next(label: Label, s: State, s_: State, c: (), sent: Seq<Msg>) {
        assert(action_holds(label, s, s_, Seq::<Msg>::empty()));
    }
}

} // verus!
