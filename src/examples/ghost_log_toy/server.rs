//! The executable service on the core. Disk and network are explicit in-memory
//! models: a crash erases RAM, the loading state and private work, and keeps
//! these components. Every operation keeps one coupling relation (`couple`) and
//! the log's invariants (`valid`, `log_inv`); every action closes its own
//! segment at once, so the log is always fully closed at an operation boundary.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{
    Entry, replay, valid, log_inv, fully_closed, last_boundary, boundaries, trace_of, is_behavior,
    lemma_replay_push_set, lemma_replay_push_passive, lemma_take_push, lemma_last_boundary_push,
    lemma_replay_over_marks, lemma_sends_between_push_non_send, lemma_empty_log_refines,
    lemma_log_inv_push_non_close, lemma_log_inv_push_close, lemma_boundaries_basic,
    lemma_last_boundary_is_boundary, theorem_log_refines, lemma_valid_push,
};
use super::model::{ToyP, State, Field, Value, Label, Msg, ToyMark, init};
use super::image::{Image, total};

verus! {

broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

type E = Entry<ToyP>;

#[derive(PartialEq, Eq, Clone, Copy)]
pub enum Mode { Ready, Down, Loading }

pub struct Server {
    pub ram: Image,
    pub disk: Image,
    pub loaded: Image,
    pub mode: Mode,
    pub private: Option<u64>,
    pub sent: Vec<Msg>,
    pub received: Vec<Msg>,
    pub log: Ghost<Seq<E>>,
}

pub open spec fn messages(xs: Seq<Msg>) -> Set<Msg> {
    xs.to_set()
}

pub proof fn lemma_messages_push(xs: Seq<Msg>, m: Msg)
    ensures messages(xs.push(m)) == messages(xs).insert(m),
{
    assert(messages(xs.push(m)) =~= messages(xs).insert(m));
}

impl Server {
    pub open spec fn logical(&self) -> State { replay::<ToyP>(self.log@) }

    /// One relation serves every operation and all three recovery modes. The
    /// messages physically transmitted are among those the specification has
    /// emitted; the rest are in flight in the specification's network.
    pub open spec fn couple(&self, h: Seq<E>) -> bool {
        let x = replay::<ToyP>(h);
        &&& self.disk.rep(x.entries)
        &&& match self.mode {
            Mode::Ready => self.ram.rep(x.entries),
            Mode::Down => self.private.is_none(),
            Mode::Loading => self.loaded.rep(x.entries) && self.loaded.same(&self.disk) && self.private.is_none(),
        }
        &&& messages(self.sent@).subset_of(x.sent)
        &&& self.received@ == x.received
    }

    pub open spec fn inv(&self) -> bool {
        &&& self.couple(self.log@)
        &&& valid::<ToyP>(self.log@)
        &&& log_inv::<ToyP>(self.log@, ())
    }

    pub open spec fn closed(&self) -> bool {
        fully_closed::<ToyP>(self.log@)
    }

    // ---------------------------------------------------------------
    // Recording: the three shapes of record a toy operation makes
    // ---------------------------------------------------------------

    /// A state write inside the open segment.
    pub fn record_set(&mut self, Ghost(f): Ghost<Field>, Ghost(v): Ghost<Value>)
        requires valid::<ToyP>(old(self).log@), log_inv::<ToyP>(old(self).log@, ()),
        ensures
            *self == (Server { log: self.log, ..*old(self) }),
            self.log@ == old(self).log@.push(Entry::Set(f, v)),
            valid::<ToyP>(self.log@), log_inv::<ToyP>(self.log@, ()),
            last_boundary::<ToyP>(self.log@) == last_boundary::<ToyP>(old(self).log@),
            replay::<ToyP>(self.log@) == super::model::apply(replay::<ToyP>(old(self).log@), f, v),
    {
        let ghost l = self.log@;
        let ghost e: E = Entry::Set(f, v);
        self.log = Ghost(l.push(e));
        proof {
            lemma_valid_push::<ToyP>(l, e);
            lemma_log_inv_push_non_close::<ToyP>(l, e, ());
            lemma_replay_push_set::<ToyP>(l, f, v);
        }
    }

    /// A receipt opening the segment: the message must have been emitted.
    pub fn record_recv(&mut self, Ghost(m): Ghost<Msg>)
        requires valid::<ToyP>(old(self).log@), log_inv::<ToyP>(old(self).log@, ()),
            replay::<ToyP>(old(self).log@).sent.contains(m),
        ensures
            *self == (Server { log: self.log, ..*old(self) }),
            self.log@ == old(self).log@.push(Entry::Recv(0int, m)),
            valid::<ToyP>(self.log@), log_inv::<ToyP>(self.log@, ()),
            last_boundary::<ToyP>(self.log@) == last_boundary::<ToyP>(old(self).log@),
            replay::<ToyP>(self.log@) == replay::<ToyP>(old(self).log@),
    {
        let ghost l = self.log@;
        let ghost e: E = Entry::Recv(0int, m);
        self.log = Ghost(l.push(e));
        proof {
            lemma_valid_push::<ToyP>(l, e);
            lemma_log_inv_push_non_close::<ToyP>(l, e, ());
            lemma_replay_push_passive::<ToyP>(l, e);
        }
    }

    /// A host-boundary mark on a closed log: the closed prefix grows over it.
    pub fn record_mark(&mut self, Ghost(m): Ghost<ToyMark>)
        requires valid::<ToyP>(old(self).log@), log_inv::<ToyP>(old(self).log@, ()), fully_closed::<ToyP>(old(self).log@),
        ensures
            *self == (Server { log: self.log, ..*old(self) }),
            self.log@ == old(self).log@.push(crate::protocol::ghost_log_core::mark_entry(m)),
            valid::<ToyP>(self.log@), log_inv::<ToyP>(self.log@, ()), fully_closed::<ToyP>(self.log@),
            replay::<ToyP>(self.log@) == replay::<ToyP>(old(self).log@),
    {
        let ghost l = self.log@;
        let ghost e: E = crate::protocol::ghost_log_core::mark_entry(m);
        self.log = Ghost(l.push(e));
        proof {
            lemma_valid_push::<ToyP>(l, e);
            lemma_log_inv_push_non_close::<ToyP>(l, e, ());
            lemma_replay_push_passive::<ToyP>(l, e);
        }
    }

    /// Closing the open segment as one action: the caller owes `action_holds`
    /// between the closed prefix's state and the log's state, with no sends.
    pub fn record_close(&mut self, Ghost(label): Ghost<Label>)
        requires valid::<ToyP>(old(self).log@), log_inv::<ToyP>(old(self).log@, ()),
            crate::protocol::ghost_log_core::sends_between::<ToyP>(old(self).log@, last_boundary::<ToyP>(old(self).log@), old(self).log@.len() as int) == Seq::<Msg>::empty(),
            super::model::action_holds(label, replay::<ToyP>(old(self).log@.take(last_boundary::<ToyP>(old(self).log@))), replay::<ToyP>(old(self).log@), Seq::<Msg>::empty()),
        ensures
            *self == (Server { log: self.log, ..*old(self) }),
            self.log@ == old(self).log@.push(Entry::Close(label)),
            valid::<ToyP>(self.log@), log_inv::<ToyP>(self.log@, ()), fully_closed::<ToyP>(self.log@),
            replay::<ToyP>(self.log@) == replay::<ToyP>(old(self).log@),
    {
        let ghost l = self.log@;
        let ghost e: E = Entry::Close(label);
        self.log = Ghost(l.push(e));
        proof {
            lemma_valid_push::<ToyP>(l, e);
            lemma_log_inv_push_close::<ToyP>(l, label, ());
            lemma_replay_push_passive::<ToyP>(l, e);
        }
    }

    /// Two writes after a closed log send nothing: the open segment's sends are empty.
    proof fn lemma_two_sets_no_sends(l0: Seq<E>, e1: E, e2: E)
        requires fully_closed::<ToyP>(l0), !(e1 is Send), !(e2 is Send), !(e1 is Close), !(e2 is Close), !(crate::protocol::ghost_log_core::is_mark(e1)), !(crate::protocol::ghost_log_core::is_mark(e2)),
        ensures ({
            let l2 = l0.push(e1).push(e2);
            &&& last_boundary::<ToyP>(l2) == l0.len()
            &&& l2.take(l0.len() as int) == l0
            &&& crate::protocol::ghost_log_core::sends_between::<ToyP>(l2, l0.len() as int, l2.len() as int) == Seq::<Msg>::empty()
        }),
    {
        let l1 = l0.push(e1);
        let l2 = l1.push(e2);
        lemma_last_boundary_push::<ToyP>(l0, e1);
        lemma_last_boundary_push::<ToyP>(l1, e2);
        lemma_take_push::<ToyP>(l0, e1, l0.len() as int);
        lemma_take_push::<ToyP>(l1, e2, l0.len() as int);
        assert(l0.take(l0.len() as int) =~= l0);
        lemma_sends_between_push_non_send::<ToyP>(l0, e1, l0.len() as int);
        lemma_sends_between_push_non_send::<ToyP>(l1, e2, l0.len() as int);
    }

    // ---------------------------------------------------------------
    // The operations
    // ---------------------------------------------------------------

    pub fn new() -> (s: Self)
        ensures s.inv(), s.closed(), s.mode == Mode::Ready,
            s.log@ == Seq::<E>::empty(), s.logical() == init(),
            s.sent@.len() == 0, s.received@.len() == 0,
    {
        let s = Self {
            ram: Image::empty(), disk: Image::empty(), loaded: Image::empty(),
            mode: Mode::Ready, private: None, sent: Vec::new(), received: Vec::new(),
            log: Ghost(Seq::empty()),
        };
        proof {
            assert(messages(s.sent@) =~= Set::<Msg>::empty());
            lemma_empty_log_refines::<ToyP>(());
        }
        s
    }

    /// Persist one value: the action `Append`, closed at once. Its
    /// acknowledgement enters the specification's network here; the host
    /// transmits it later (`ack`).
    pub fn persist(&mut self, value: u64)
        requires old(self).inv(), old(self).closed(), old(self).mode == Mode::Ready,
            old(self).logical().entries.len() < usize::MAX,
            !old(self).logical().sent.contains(Msg::Ack((old(self).logical().entries.len() + 1) as usize)),
        ensures self.inv(), self.closed(), self.mode == Mode::Ready,
            self.logical() == (State {
                entries: old(self).logical().entries.push(value),
                sent: old(self).logical().sent.insert(Msg::Ack((old(self).logical().entries.len() + 1) as usize)),
                ..old(self).logical()
            }),
            self.sent@ == old(self).sent@, self.received@ == old(self).received@,
            self.log@.len() == old(self).log@.len() + 3,
    {
        let ghost l0 = self.log@;
        let ghost x0 = self.logical();
        let ghost ack = Msg::Ack((x0.entries.len() + 1) as usize);
        self.disk.push(value, Ghost(x0.entries));
        self.ram.push(value, Ghost(x0.entries));
        let ghost e1: E = Entry::Set(Field::Entries, Value::VEntries(x0.entries.push(value)));
        let ghost e2: E = Entry::Set(Field::Sent, Value::VSent(x0.sent.insert(ack)));
        self.record_set(Ghost(Field::Entries), Ghost(Value::VEntries(x0.entries.push(value))));
        self.record_set(Ghost(Field::Sent), Ghost(Value::VSent(x0.sent.insert(ack))));
        proof {
            Self::lemma_two_sets_no_sends(l0, e1, e2);
            assert(replay::<ToyP>(self.log@.take(l0.len() as int)) == x0);
        }
        self.record_close(Ghost(Label::Append(value)));
        proof {
            assert(messages(self.sent@).subset_of(self.logical().sent)) by {
                assert forall|m: Msg| #[trigger] messages(self.sent@).contains(m) implies self.logical().sent.contains(m) by {
                    assert(x0.sent.contains(m));
                }
            }
        }
    }

    /// Answer a query: the action `Query`, closed at once; then transmit the reply.
    pub fn reply(&mut self, limit: usize) -> (ok: bool)
        requires old(self).inv(), old(self).closed(), old(self).mode == Mode::Ready,
        ensures self.inv(), self.closed(), self.mode == Mode::Ready,
            ok == (limit >= old(self).logical().entries.len()),
            self.logical() == (State { sent: old(self).logical().sent.insert(Msg::Reply { limit, ok }), ..old(self).logical() }),
            self.sent@ == old(self).sent@.push(Msg::Reply { limit, ok }), self.received@ == old(self).received@,
    {
        let ghost l0 = self.log@;
        let ghost x0 = self.logical();
        let length = self.ram.base + self.ram.tail.len();
        let ok = limit >= length;
        let m = Msg::Reply { limit, ok };
        proof { assert(length == x0.entries.len()); }
        let ghost e1: E = Entry::Set(Field::Sent, Value::VSent(x0.sent.insert(m)));
        self.record_set(Ghost(Field::Sent), Ghost(Value::VSent(x0.sent.insert(m))));
        proof {
            let l1 = self.log@;
            lemma_last_boundary_push::<ToyP>(l0, e1);
            lemma_take_push::<ToyP>(l0, e1, l0.len() as int);
            assert(l0.take(l0.len() as int) =~= l0);
            lemma_sends_between_push_non_send::<ToyP>(l0, e1, l0.len() as int);
            assert(replay::<ToyP>(l1.take(l0.len() as int)) == x0);
        }
        self.record_close(Ghost(Label::Query(limit)));
        let ghost old_sent = self.sent@;
        self.sent.push(m);
        self.record_mark(Ghost(ToyMark::Transmit(m)));
        proof {
            lemma_messages_push(old_sent, m);
            assert(messages(self.sent@).subset_of(self.logical().sent)) by {
                assert forall|y: Msg| #[trigger] messages(self.sent@).contains(y) implies self.logical().sent.contains(y) by {
                    if y != m { assert(x0.sent.contains(y)); }
                }
            }
        }
        ok
    }

    /// Transmit an acknowledgement the specification has emitted: a mark, no action.
    pub fn ack(&mut self, index: usize)
        requires old(self).inv(), old(self).closed(), old(self).mode == Mode::Ready,
            old(self).logical().sent.contains(Msg::Ack(index)),
        ensures self.inv(), self.closed(), self.mode == Mode::Ready,
            self.logical() == old(self).logical(),
            self.sent@ == old(self).sent@.push(Msg::Ack(index)), self.received@ == old(self).received@,
    {
        let ghost old_sent = self.sent@;
        let m = Msg::Ack(index);
        self.sent.push(m);
        self.record_mark(Ghost(ToyMark::Transmit(m)));
        proof {
            lemma_messages_push(old_sent, m);
            assert(messages(self.sent@).subset_of(self.logical().sent)) by {
                assert forall|y: Msg| #[trigger] messages(self.sent@).contains(y) implies self.logical().sent.contains(y) by {
                    if y != m { assert(old(self).logical().sent.contains(y)); }
                }
            }
        }
    }

    /// Two writes, then a query, then their acknowledgements: no action-aligned call
    /// boundary in the code, yet each record closes its own segment.
    pub fn batch_two(&mut self, first: u64, second: u64, limit: usize)
        requires old(self).inv(), old(self).closed(), old(self).mode == Mode::Ready,
            old(self).logical().entries.len() + 2 <= usize::MAX,
            !old(self).logical().sent.contains(Msg::Ack((old(self).logical().entries.len() + 1) as usize)),
            !old(self).logical().sent.contains(Msg::Ack((old(self).logical().entries.len() + 2) as usize)),
        ensures self.inv(), self.closed(), self.mode == Mode::Ready,
            self.logical().entries == old(self).logical().entries.push(first).push(second),
            self.sent@ == old(self).sent@ + seq![
                Msg::Reply { limit, ok: limit >= old(self).logical().entries.len() + 2 },
                Msg::Ack((old(self).logical().entries.len() + 1) as usize),
                Msg::Ack((old(self).logical().entries.len() + 2) as usize)],
            self.received@ == old(self).received@,
    {
        let ghost x0 = self.logical();
        let base = self.ram.base + self.ram.tail.len();
        proof { assert(base == x0.entries.len()); }
        self.persist(first);
        self.persist(second);
        let ok = self.reply(limit);
        self.ack(base + 1);
        self.ack(base + 2);
        proof {
            assert(self.sent@ =~= old(self).sent@ + seq![Msg::Reply { limit, ok }, Msg::Ack((base + 1) as usize), Msg::Ack((base + 2) as usize)]);
        }
    }

    /// Compact the whole tail into the summary: a mark, the data unchanged.
    pub fn compact(&mut self)
        requires old(self).inv(), old(self).closed(), old(self).mode == Mode::Ready,
            total(old(self).logical().entries) <= u64::MAX,
        ensures self.inv(), self.closed(), self.mode == Mode::Ready,
            self.logical() == old(self).logical(),
            self.sent@ == old(self).sent@, self.received@ == old(self).received@,
            self.ram.base == old(self).logical().entries.len(),
            self.ram.sum == total(old(self).logical().entries),
            self.ram.tail@.len() == 0,
    {
        self.ram.compact(Ghost(self.logical().entries));
        self.record_mark(Ghost(ToyMark::Compact));
    }

    /// Atomic replacement of the single modeled persistent image.
    pub fn install(&mut self)
        requires old(self).inv(), old(self).closed(), old(self).mode == Mode::Ready,
        ensures self.inv(), self.closed(), self.mode == Mode::Ready,
            self.logical() == old(self).logical(),
            self.sent@ == old(self).sent@, self.received@ == old(self).received@, self.disk.same(&old(self).ram),
    {
        self.disk = self.ram.copy();
        self.record_mark(Ghost(ToyMark::Install));
    }

    /// Private work is never part of the committed data or the sent messages.
    pub fn stage(&mut self, value: u64)
        requires old(self).inv(), old(self).closed(), old(self).mode == Mode::Ready,
        ensures self.inv(), self.closed(), self.mode == Mode::Ready,
            self.logical() == old(self).logical(),
            self.sent@ == old(self).sent@, self.received@ == old(self).received@, self.private == Some(value),
    {
        self.private = Some(value);
        self.record_mark(Ghost(ToyMark::Stage(value)));
    }

    /// A crash may also interrupt a load. The network is outside the failed RAM.
    pub fn crash(&mut self)
        requires old(self).inv(), old(self).closed(),
        ensures self.inv(), self.closed(), self.mode == Mode::Down,
            self.logical() == old(self).logical(),
            self.sent@ == old(self).sent@, self.received@ == old(self).received@, self.private.is_none(),
    {
        self.ram = Image::empty();
        self.loaded = Image::empty();
        self.private = None;
        self.mode = Mode::Down;
        self.record_mark(Ghost(ToyMark::Crash));
    }

    pub fn load(&mut self)
        requires old(self).inv(), old(self).closed(), old(self).mode == Mode::Down,
        ensures self.inv(), self.closed(), self.mode == Mode::Loading,
            self.logical() == old(self).logical(),
            self.sent@ == old(self).sent@, self.received@ == old(self).received@,
    {
        self.loaded = self.disk.copy();
        self.mode = Mode::Loading;
        self.record_mark(Ghost(ToyMark::Load));
    }

    pub fn restore(&mut self)
        requires old(self).inv(), old(self).closed(), old(self).mode == Mode::Loading,
        ensures self.inv(), self.closed(), self.mode == Mode::Ready,
            self.logical() == old(self).logical(),
            self.sent@ == old(self).sent@, self.received@ == old(self).received@, self.private.is_none(),
    {
        self.ram = self.loaded.copy();
        self.mode = Mode::Ready;
        self.record_mark(Ghost(ToyMark::Restore));
    }

    /// The client receives a transmitted message: the action `Deliver`, closed at once.
    pub fn deliver(&mut self, slot: usize) -> (m: Msg)
        requires old(self).inv(), old(self).closed(), slot < old(self).sent@.len(),
        ensures self.inv(), self.closed(), self.mode == old(self).mode,
            self.received@ == old(self).received@.push(m),
            self.sent@ == old(self).sent@,
            self.logical() == (State { received: old(self).logical().received.push(m), ..old(self).logical() }),
            m == old(self).sent@[slot as int],
    {
        let ghost l0 = self.log@;
        let ghost x0 = self.logical();
        let m = self.sent[slot];
        proof {
            assert(self.sent@.contains(m));
            assert(messages(self.sent@).contains(m));
            assert(x0.sent.contains(m));
        }
        self.received.push(m);
        let ghost e1: E = Entry::Recv(0int, m);
        let ghost e2: E = Entry::Set(Field::Received, Value::VReceived(x0.received.push(m)));
        self.record_recv(Ghost(m));
        self.record_set(Ghost(Field::Received), Ghost(Value::VReceived(x0.received.push(m))));
        proof {
            Self::lemma_two_sets_no_sends(l0, e1, e2);
            assert(replay::<ToyP>(self.log@.take(l0.len() as int)) == x0);
        }
        self.record_close(Ghost(Label::Deliver(m)));
        m
    }

    /// The entry theorem at this node: the closed log is a behavior of the
    /// specification whose last state is the node's logical state.
    pub proof fn certificate(&self)
        requires self.inv(), self.closed(),
        ensures
            is_behavior::<ToyP>(trace_of::<ToyP>(self.log@), ()),
            trace_of::<ToyP>(self.log@).last() == self.logical(),
    {
        let l = self.log@;
        theorem_log_refines::<ToyP>(l, ());
        lemma_boundaries_basic::<ToyP>(l);
        lemma_last_boundary_is_boundary::<ToyP>(l);
        let bl = boundaries::<ToyP>(l).last();
        lemma_replay_over_marks::<ToyP>(l, bl, l.len() as int);
        assert(l.take(l.len() as int) =~= l);
    }
}

} // verus!
