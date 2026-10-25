//! Equal message contents remain distinct occurrences through their tickets.
use vstd::prelude::*;
use crate::*;
use crate::tickets::Ticket;

verus! {

pub open spec fn two_equal_replies() -> Seq<Record> {
    seq![Record::Effect(Event::Send(Msg::Reply(true))),
        Record::Effect(Event::Send(Msg::Reply(true)))]
}

pub open spec fn second_query_closed(r: usize) -> Seq<Record> {
    two_equal_replies().push(Record::Close {
        action: Action::Query(r), selected: seq![1int],
    })
}

pub proof fn certify_second_query_first(r: usize)
    ensures
        close_ok(two_equal_replies(), Action::Query(r), seq![1int]),
        pending(second_query_closed(r)) == seq![0int],
        certified(second_query_closed(r)) == action(init(), Action::Query(r)),
{
    reveal_with_fuel(pending, 4);
    reveal_with_fuel(certified, 4);
    reveal_with_fuel(remove, 4);
    reveal_with_fuel(select, 3);
    reveal_with_fuel(run, 3);
    reveal_with_fuel(enabled, 3);
    reveal_with_fuel(messages, 3);
    let h = two_equal_replies();
    let ids = seq![1int];
    assert(pending(h) =~= seq![0int, 1int]);
    assert(ids[0] == 1int);
    assert(ids.contains(1int));
    assert(!ids.contains(0int));
    assert(pending(h).drop_last() =~= seq![0int]);
    assert(seq![0int].drop_last() =~= Seq::<int>::empty());
    assert(remove(pending(h), ids) =~= seq![0int]);
    assert(valid_selection(h, ids));
    let group = select(h, ids);
    let rest = select(h, remove(pending(h), ids));
    assert(group =~= seq![Event::Send(Msg::Reply(true))]);
    assert(rest =~= seq![Event::Send(Msg::Reply(true))]);
    assert(group + rest =~= select(h, pending(h)));
    assert(run(certified(h), group).sent =~= action(certified(h), Action::Query(r)).sent);
    assert(messages(group) =~= action_messages(certified(h), Action::Query(r)));
    assert(second_query_closed(r).drop_last() =~= h);
    assert(pending(second_query_closed(r)) =~= seq![0int]);
}

pub proof fn certify_first_query_second(r0: usize, r1: usize)
    ensures
        close_ok(second_query_closed(r1), Action::Query(r0), seq![0int]),
        pending(second_query_closed(r1).push(Record::Close {
            action: Action::Query(r0), selected: seq![0int],
        })).len() == 0,
{
    certify_second_query_first(r1);
    reveal_with_fuel(remove, 2);
    reveal_with_fuel(select, 2);
    reveal_with_fuel(run, 2);
    reveal_with_fuel(enabled, 2);
    reveal_with_fuel(messages, 2);
    let h = second_query_closed(r1);
    let ids = seq![0int];
    assert(valid_selection(h, ids));
    assert(remove(pending(h), ids) =~= Seq::<int>::empty());
    let group = select(h, ids);
    assert(group =~= seq![Event::Send(Msg::Reply(true))]);
    assert(run(certified(h), group).sent =~= action(certified(h), Action::Query(r0)).sent);
    assert(messages(group) =~= action_messages(certified(h), Action::Query(r0)));
    assert(h.push(Record::Close { action: Action::Query(r0), selected: ids }).drop_last() =~= h);
}

/// Both queries return true on the empty service, even when their arguments
/// differ. Closing in reverse order consumes the distinct ticket-owned records.
#[verifier::rlimit(20)]
pub fn same_reply_distinct_tickets(r0: usize, r1: usize) -> (s: Server)
    ensures
        s.inv(), s.entries@ == Seq::<u64>::empty(),
        s.output@ == seq![Msg::Reply(true), Msg::Reply(true)],
        s.book@.next == 2,
        forall|t: Ticket| t < s.book@.next ==> #[trigger] s.book@.closed.contains(t),
        s.pending_appends@.dom().is_empty(), s.pending_queries@.dom().is_empty(),
        pending(s.h@).len() == 0,
        crate::soundness::action_path(s.h@) == seq![Action::Query(r1), Action::Query(r0)],
        crate::soundness::legal_actions(init(), crate::soundness::action_path(s.h@)),
        raw_state(s.h@) == certified(s.h@),
{
    let mut s = Server::new();
    let (ok0, t0) = s.query(r0);
    assert(ok0);
    assert(t0@ == 0);
    let (ok1, t1) = s.query(r1);
    assert(ok1);
    assert(t1@ == 1 && t0@ != t1@);
    proof {
        assert(s.pending_queries@[t0@].request == r0);
        assert(s.pending_queries@[t1@].request == r1);
        assert(s.pending_queries@[t0@].at_len == 0);
        assert(s.pending_queries@[t1@].at_len == 0);
        assert(s.book@.ids(t0@) =~= seq![0int]);
        assert(s.book@.ids(t1@) =~= seq![1int]);
        assert(s.h@ =~= two_equal_replies());
        certify_second_query_first(r1);
        assert(s.can_close_query(t1@));
    }
    s.close_query(t1);
    proof {
        assert(s.h@ == second_query_closed(r1));
        assert(s.book@.open(t0@));
        assert(!s.book@.open(t1@));
        assert(pending(s.h@) == seq![0int]);
        assert(s.pending_queries@[t0@].request == r0);
        assert(s.book@.ids(t0@) == seq![0int]);
        certify_first_query_second(r0, r1);
        assert(s.can_close_query(t0@));
    }
    s.close_query(t0);
    proof {
        assert(s.book@.next == 2);
        assert(forall|t: Ticket| t < s.book@.next ==> #[trigger] s.book@.closed.contains(t));
        crate::tickets::lemma_fully_retired(s.h@, s.book@);
        crate::soundness::lemma_complete_accounting(s.h@);
        crate::soundness::lemma_complete_refines(s.h@);
        reveal_with_fuel(crate::soundness::action_path, 5);
        assert(crate::soundness::action_path(s.h@) =~= seq![Action::Query(r1), Action::Query(r0)]);
        assert(s.output@ =~= seq![Msg::Reply(true), Msg::Reply(true)]);
        assert(s.pending_queries@.dom().is_empty());
    }
    s
}

} // verus!
