use vstd::prelude::*;
use crate::*;

verus! {

pub open spec fn raw_first(x: u64, y: u64) -> Seq<Record> {
    seq![Record::Effect(Event::Set(seq![x])),
        Record::Effect(Event::Set(seq![x, y])),
        Record::Effect(Event::Send(Msg::Ack(1)))]
}

pub open spec fn after_first(x: u64, y: u64) -> Seq<Record> {
    let h = raw_first(x, y);
    h.push(Record::Close { action: Action::Append(x), selected: seq![0int, 2int] })
}

pub open spec fn raw_second(x: u64, y: u64) -> Seq<Record> {
    after_first(x, y)
        .push(Record::Effect(Event::Send(Msg::Reply(false))))
        .push(Record::Effect(Event::Send(Msg::Ack(2))))
}

pub open spec fn after_second(x: u64, y: u64) -> Seq<Record> {
    let h = raw_second(x, y);
    h.push(Record::Close { action: Action::Append(y), selected: seq![1int, 5int] })
}

#[verifier::rlimit(20)]
pub proof fn certify_first(x: u64, y: u64)
    ensures
        close_ok(raw_first(x, y), Action::Append(x), seq![0int, 2int]),
        pending(after_first(x, y)) == seq![1int],
        certified(after_first(x, y)) == action(init(), Action::Append(x)),
{
    reveal_with_fuel(pending, 5);
    reveal_with_fuel(certified, 5);
    reveal_with_fuel(remove, 4);
    reveal_with_fuel(select, 4);
    reveal_with_fuel(run, 5);
    reveal_with_fuel(enabled, 5);
    reveal_with_fuel(messages, 4);
    let h = raw_first(x, y);
    let ids = seq![0int, 2int];
    assert(ids =~= seq![0int, 2int]);
    assert(pending(h) =~= seq![0int, 1int, 2int]);
    assert(remove(pending(h), ids) =~= seq![1int]);
    assert(select(h, ids) =~= seq![Event::Set(seq![x]), Event::Send(Msg::Ack(1))]);
    assert(select(h, pending(h)) =~= seq![
        Event::Set(seq![x]), Event::Set(seq![x,y]), Event::Send(Msg::Ack(1))]);
    assert(select(h, remove(pending(h), ids)) =~= seq![Event::Set(seq![x,y])]);
    assert(ids.no_duplicates());
    assert(valid_selection(h, ids));
    let s = certified(h);
    let group = select(h, ids);
    let rest = select(h, remove(pending(h), ids));
    assert(s.entries.push(x) =~= seq![x]);
    assert(seq![x].drop_last() =~= Seq::<u64>::empty());
    assert(seq![x,y].drop_last() =~= seq![x]);
    assert(group + rest =~= seq![
        Event::Set(seq![x]), Event::Send(Msg::Ack(1)), Event::Set(seq![x,y])]);
    assert(enabled(s, select(h, pending(h))));
    assert(enabled(s, group + rest));
    assert(run(s, select(h, pending(h))).sent =~= run(s, group + rest).sent);
    assert(run(s, group).sent =~= action(s, Action::Append(x)).sent);
    assert(messages(group) =~= action_messages(s, Action::Append(x)));
    assert(run(s, select(h, pending(h))) == run(s, group + rest));
    assert(run(s, group) == action(s, Action::Append(x)));
    assert(pending(after_first(x,y)) =~= seq![1int]);
    assert(after_first(x,y).drop_last() =~= h);
}

#[verifier::rlimit(30)]
pub proof fn certify_second(x: u64, y: u64)
    ensures
        close_ok(raw_second(x, y), Action::Append(y), seq![1int, 5int]),
        pending(after_second(x, y)) == seq![4int],
        certified(after_second(x, y)) == action(action(init(), Action::Append(x)), Action::Append(y)),
{
    certify_first(x, y);
    append_effect(after_first(x,y), Event::Send(Msg::Reply(false)));
    append_effect(after_first(x,y).push(Record::Effect(Event::Send(Msg::Reply(false)))),
        Event::Send(Msg::Ack(2)));
    reveal_with_fuel(remove, 4);
    reveal_with_fuel(select, 4);
    reveal_with_fuel(run, 5);
    reveal_with_fuel(enabled, 5);
    reveal_with_fuel(messages, 4);
    let h = raw_second(x, y);
    assert(h.drop_last() =~= after_first(x,y).push(Record::Effect(Event::Send(Msg::Reply(false)))));
    assert(h.drop_last().drop_last() =~= after_first(x,y));
    let ids = seq![1int, 5int];
    assert(ids =~= seq![1int, 5int]);
    assert(pending(h) =~= seq![1int, 4int, 5int]);
    assert(remove(pending(h), ids) =~= seq![4int]);
    assert(select(h, ids) =~= seq![Event::Set(seq![x,y]), Event::Send(Msg::Ack(2))]);
    assert(select(h, pending(h)) =~= seq![Event::Set(seq![x,y]),
        Event::Send(Msg::Reply(false)), Event::Send(Msg::Ack(2))]);
    assert(select(h, remove(pending(h), ids)) =~= seq![Event::Send(Msg::Reply(false))]);
    assert(ids.no_duplicates());
    assert(valid_selection(h, ids));
    let s = certified(h);
    let group = select(h, ids);
    let rest = select(h, remove(pending(h), ids));
    assert(s.entries.push(y) =~= seq![x,y]);
    assert(seq![x,y].drop_last() =~= seq![x]);
    assert(group + rest =~= seq![Event::Set(seq![x,y]),
        Event::Send(Msg::Ack(2)), Event::Send(Msg::Reply(false))]);
    assert(enabled(s, select(h, pending(h))));
    assert(enabled(s, group + rest));
    assert(run(s, select(h, pending(h))).sent =~= run(s, group + rest).sent);
    assert(run(s, group).sent =~= action(s, Action::Append(y)).sent);
    assert(messages(group) =~= action_messages(s, Action::Append(y)));
    assert(run(s, select(h, pending(h))) == run(s, group + rest));
    assert(run(s, group) == action(s, Action::Append(y)));
    assert(after_second(x,y).drop_last() =~= h);
    assert(pending(after_second(x,y)) =~= seq![4int]);
}

#[verifier::rlimit(30)]
pub proof fn certify_query(x: u64, y: u64)
    ensures
        close_ok(after_second(x,y), Action::Query(1), seq![4int]),
        pending(after_second(x,y).push(
            Record::Close { action: Action::Query(1), selected: seq![4int] })).len() == 0,
{
    certify_second(x, y);
    reveal_with_fuel(remove, 4);
    reveal_with_fuel(select, 3);
    reveal_with_fuel(run, 3);
    reveal_with_fuel(enabled, 3);
    reveal_with_fuel(messages, 3);
    let h = after_second(x,y);
    assert(h.push(Record::Close { action: Action::Query(1), selected: seq![4int] }).drop_last() =~= h);
    assert(select(h, seq![4int]) =~= seq![Event::Send(Msg::Reply(false))]);
    assert(remove(pending(h), seq![4int]) =~= Seq::<int>::empty());
    assert(valid_selection(h, seq![4int]));
    assert(run(certified(h), select(h, seq![4int])).sent
        =~= action(certified(h), Action::Query(1)).sent);
    assert(messages(select(h, seq![4int])) =~= action_messages(certified(h), Action::Query(1)));
}

/// Arbitrary payloads; the interleaving is fixed and deliberately noncontiguous.
/// The position constants above describe expected trace certificates. Executable
/// callers obtain selections only through their tickets, never from those constants.
#[verifier::rlimit(30)]
pub fn example(x: u64, y: u64) -> (s: Server)
    ensures s.inv(), pending(s.h@).len() == 0,
        s.pending_appends@.dom().is_empty(), s.pending_queries@.dom().is_empty(),
        forall|t: crate::tickets::Ticket| t < s.book@.next ==> #[trigger] s.book@.closed.contains(t),
        s.entries@ == seq![x,y],
        s.output@ == seq![Msg::Ack(1), Msg::Reply(false), Msg::Ack(2)],
        certified(s.h@) == action(action(action(init(), Action::Append(x)),
            Action::Append(y)), Action::Query(1)),
        raw_state(s.h@) == certified(s.h@),
        crate::soundness::action_path(s.h@)
            == seq![Action::Append(x), Action::Append(y), Action::Query(1)],
        crate::soundness::legal_actions(init(), crate::soundness::action_path(s.h@)),
{
    let mut s = Server::new();
    proof {
        assert(Seq::<u64>::empty().push(x) =~= seq![x]);
        assert(Seq::<u64>::empty().push(x).push(y) =~= seq![x,y]);
    }
    s.flush_two(x,y);
    s.ack(1);
    proof {
        assert(s.h@ =~= raw_first(x,y));
        certify_first(x,y);
    }
    let ghost ticket_a = s.pending_appends@[1usize];
    proof {
        assert(s.book@.ids(ticket_a) =~= seq![0int, 2int]);
        assert(s.can_close_append(1));
    }
    s.close_append(1);
    assert(!s.book@.open(ticket_a));
    assert(s.book@.open(s.pending_appends@[2usize]));
    // Couple includes B's data although only A has been certified.
    assert(s.entries@ == seq![x,y]);
    assert(certified(s.h@).entries == seq![x]);
    assert(pending(s.h@) == seq![1int]);
    let (ok, ticket_q) = s.query(1);
    assert(!ok);
    s.ack(2);
    proof {
        assert(s.h@ =~= raw_second(x,y));
        certify_second(x,y);
    }
    let ghost ticket_b = s.pending_appends@[2usize];
    proof {
        assert(s.book@.ids(ticket_b) =~= seq![1int, 5int]);
        assert(s.can_close_append(2));
    }
    s.close_append(2);
    proof {
        assert(s.h@ == after_second(x,y));
        certify_query(x,y);
    }
    proof {
        assert(s.book@.ids(ticket_q@) =~= seq![4int]);
        assert(s.can_close_query(ticket_q@));
    }
    s.close_query(ticket_q);
    proof {
        assert(s.book@.next == 3);
        assert(forall|t: crate::tickets::Ticket| t < s.book@.next ==> #[trigger] s.book@.closed.contains(t));
        crate::tickets::lemma_retired_refines(s.h@, s.book@);
        crate::soundness::lemma_complete_refines(s.h@);
        reveal_with_fuel(certified, 9);
        reveal_with_fuel(crate::soundness::action_path, 9);
        assert(crate::soundness::action_path(s.h@)
            =~= seq![Action::Append(x), Action::Append(y), Action::Query(1)]);
        assert(s.output@ =~= seq![Msg::Ack(1), Msg::Reply(false), Msg::Ack(2)]);
        assert(sends(s.h@) == s.output@);
        assert(certified(s.h@) == action(action(action(init(), Action::Append(x)),
            Action::Append(y)), Action::Query(1)));
        assert(raw_state(s.h@).sent =~= certified(s.h@).sent);
    }
    s
}

} // verus!
