//! Proved rejection cases for the single-action closing contract.
use vstd::prelude::*;
use crate::*;
use crate::scenario::*;
use crate::tickets::{Book, Ticket};

verus! {

broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

/// A state update does not supply the Append action's acknowledgement.
pub proof fn cannot_close_without_ack(x: u64, y: u64)
    ensures !close_ok(raw_first(x, y).take(2), Action::Append(x), seq![0int]),
{
    reveal_with_fuel(certified, 3);
    reveal_with_fuel(select, 2);
    reveal_with_fuel(messages, 2);
    let h = raw_first(x, y).take(2);
    assert(h =~= seq![Record::Effect(Event::Set(seq![x])),
        Record::Effect(Event::Set(seq![x, y]))]);
    assert(certified(h) == init());
    let group = select(h, seq![0int]);
    assert(group =~= seq![Event::Set(seq![x])]);
    assert(!messages(group).contains(Msg::Ack(1)));
    assert(action_messages(certified(h), Action::Append(x)).contains(Msg::Ack(1)));
}

/// An earlier Close has already consumed both of these record occurrences.
pub proof fn cannot_consume_closed_records_again(x: u64, y: u64)
    ensures !valid_selection(after_first(x, y), seq![0int, 2int]),
{
    certify_first(x, y);
    assert(!pending(after_first(x, y)).contains(0int));
    assert(seq![0int, 2int][0] == 0int);
}

/// A future position cannot stand in for a message that has not occurred.
pub proof fn cannot_select_a_future_record(x: u64, y: u64)
    ensures !valid_selection(raw_first(x, y), seq![0int, 99int]),
{
    reveal_with_fuel(pending, 4);
    assert(pending(raw_first(x, y)) =~= seq![0int, 1int, 2int]);
    assert(!pending(raw_first(x, y)).contains(99int));
    assert(seq![0int, 99int][1] == 99int);
}

/// The second full snapshot cannot implement one Append from the initial state.
/// This remains false even when x == y: the sequence lengths differ.
pub proof fn cannot_close_the_dependent_append_first(x: u64, y: u64)
    ensures !close_ok(
        seq![Record::Effect(Event::Set(seq![x])),
            Record::Effect(Event::Set(seq![x, y])),
            Record::Effect(Event::Send(Msg::Ack(2)))],
        Action::Append(y), seq![1int, 2int]),
{
    reveal_with_fuel(certified, 4);
    reveal_with_fuel(select, 3);
    reveal_with_fuel(run, 3);
    let h = seq![Record::Effect(Event::Set(seq![x])),
        Record::Effect(Event::Set(seq![x, y])),
        Record::Effect(Event::Send(Msg::Ack(2)))];
    let group = select(h, seq![1int, 2int]);
    assert(certified(h) == init());
    assert(group =~= seq![Event::Set(seq![x, y]), Event::Send(Msg::Ack(2))]);
    assert(run(certified(h), group).entries.len() == 2);
    assert(action(certified(h), Action::Append(y)).entries.len() == 1);
}

/// Both ledger operations require an open ticket. Retirement makes that
/// precondition false, even if the caller retains a copy of the ticket number.
pub proof fn retired_ticket_is_not_open(b: Book, t: Ticket)
    ensures !b.retire(t).open(t),
{
}

/// Bypassing `lemma_record` after retirement also breaks the ledger invariant:
/// the newly appended occurrence is pending, but its purported owner is closed.
pub proof fn cannot_record_after_retiring(
    h: Seq<Record>, b: Book, t: Ticket, a: Action, e: Event,
)
    requires b.wf(h), b.open(t), close_ok(h, a, b.ids(t)),
    ensures !b.retire(t).record(t, h.len() as int + 1).wf(
        h.push(Record::Close { action: a, selected: b.ids(t) })
            .push(Record::Effect(e))),
{
    tickets::lemma_retire(h, b, t, a);
    let closed_h = h.push(Record::Close { action: a, selected: b.ids(t) });
    let next_h = closed_h.push(Record::Effect(e));
    let next_b = b.retire(t).record(t, closed_h.len() as int);
    reveal_with_fuel(pending, 2);
    assert(next_h.drop_last() =~= closed_h);
    assert(pending(next_h) == pending(closed_h).push(closed_h.len() as int));
    assert(pending(next_h).contains(closed_h.len() as int));
    assert(next_b.ids(t).contains(closed_h.len() as int));
    assert(!next_b.open(t));
}

/// An effect appended without registering its new index has no ledger owner.
pub proof fn cannot_append_an_unregistered_effect(h: Seq<Record>, b: Book, e: Event)
    requires b.wf(h),
    ensures !b.wf(h.push(Record::Effect(e))),
{
    let next_h = h.push(Record::Effect(e));
    let i = h.len() as int;
    assert(next_h[i] is Effect);
    if b.wf(next_h) {
        assert(exists|t: Ticket| t < b.next && b.ids(t).contains(i));
        let t = choose|t: Ticket| t < b.next && b.ids(t).contains(i);
        assert(i < h.len());
    }
}

pub open spec fn misrouted_ack_book() -> Book {
    tickets::empty().begin().record(0, 0)
        .begin().record(1, 1).record(1, 2)
}

/// Occurrence bookkeeping alone permits this assignment. The service's routing
/// invariant rejects it: Ack(1) cannot complete the ticket for the second append.
pub proof fn cannot_route_the_first_ack_to_the_second_append(x: u64, y: u64)
    ensures
        misrouted_ack_book().wf(raw_first(x, y)),
        !routing::append_job(seq![x, y], raw_first(x, y), misrouted_ack_book(), 2, 1),
{
    let h0 = Seq::<Record>::empty();
    let b0 = tickets::empty();
    tickets::lemma_empty();
    tickets::lemma_begin(h0, b0);
    let b1 = b0.begin();
    let e1 = Event::Set(seq![x]);
    tickets::lemma_record(h0, b1, 0, e1);
    let h1 = h0.push(Record::Effect(e1));
    let b2 = b1.record(0, 0);
    tickets::lemma_begin(h1, b2);
    let b3 = b2.begin();
    let e2 = Event::Set(seq![x, y]);
    tickets::lemma_record(h1, b3, 1, e2);
    let h2 = h1.push(Record::Effect(e2));
    let b4 = b3.record(1, 1);
    tickets::lemma_record(h2, b4, 1, Event::Send(Msg::Ack(1)));
    assert(h2.push(Record::Effect(Event::Send(Msg::Ack(1)))) =~= raw_first(x, y));
    assert(misrouted_ack_book().ids(1) =~= seq![1int, 2int]);
}

/// A previously owned occurrence cannot also be assigned to another ticket.
pub proof fn cannot_assign_one_occurrence_to_two_tickets(
    h: Seq<Record>, b: Book, t: Ticket, u: Ticket, i: int,
)
    requires b.wf(h), t < b.next, u < b.next, t != u, b.ids(t).contains(i),
    ensures !b.record(u, i).wf(h),
{
    let next = b.record(u, i);
    assert(next.ids(t) == b.ids(t));
    assert(next.ids(t).contains(i));
    assert(next.ids(u).contains(i));
}

} // verus!
