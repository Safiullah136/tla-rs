//! Business-specific Resume/Stable instances. All facts are derived from logs.
use vstd::prelude::*;
use crate::framework as f;
use crate::model::{self as m, Event, Msg, Service, State};
use crate::concurrent_framework::{extends, extends_transitive};
use crate::implementation::Server;

verus! {

pub open spec fn state(h: Seq<Event>) -> State {
    f::replay::<Service>(m::init(), h)
}

pub open spec fn at(h: Seq<Event>, start: nat, data: Seq<u64>) -> bool {
    start + data.len() <= state(h).entries.len() && state(h).entries.subrange(
        start as int,
        (start + data.len()) as int,
    ) == data
}

pub open spec fn done(h: Seq<Event>, start: nat, end: nat) -> bool {
    forall|i: usize| start < i <= end ==> #[trigger] state(h).sent.contains(Msg::Ack(i))
}

pub open spec fn indices(start: nat, end: nat) -> ISet<int> {
    ISet::new(|i: int| start <= i < end)
}

/// All effects in this service preserve existing entries and sent messages.
/// This is an event-semantics lemma, not a consequence of append-only logging alone.
pub proof fn stable(a: Seq<Event>, b: Seq<Event>)
    requires
        extends(a, b),
    ensures
        extends(state(a).entries, state(b).entries),
        state(a).sent.subset_of(state(b).sent),
    decreases b.len() - a.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
        assert(state(a).entries.take(state(a).entries.len() as int) =~= state(a).entries);
    } else {
        let p = b.drop_last();
        assert(p.take(a.len() as int) =~= a);
        assert(extends(a, p));
        stable(a, p);
        let x = state(p);
        let y = state(b);
        assert(extends(x.entries, y.entries)) by {
            if b.last() is Persist {
                assert(y.entries.take(x.entries.len() as int) =~= x.entries);
            } else {
                assert(y.entries.take(x.entries.len() as int) =~= x.entries);
            }
        }
        extends_transitive(state(a).entries, x.entries, y.entries);
        assert(state(a).sent.subset_of(y.sent));
    }
}

pub proof fn stable_batch(a: Seq<Event>, b: Seq<Event>, start: nat, data: Seq<u64>, end: nat)
    requires
        extends(a, b),
        at(a, start, data),
        done(a, start, end),
    ensures
        at(b, start, data),
        done(b, start, end),
{
    stable(a, b);
    assert(state(b).entries.subrange(start as int, (start + data.len()) as int) =~= state(
        a,
    ).entries.subrange(start as int, (start + data.len()) as int));
    assert forall|i: usize| start < i <= end implies #[trigger] state(b).sent.contains(
        Msg::Ack(i),
    ) by {
        assert(state(a).sent.contains(Msg::Ack(i)));
    }
}

pub struct AckRule;

impl crate::concurrent_framework::ResumeRule for AckRule {
    type Context = usize;

    type State = Server;

    type Event = Event;

    open spec fn inv(c: Server, h: Seq<Event>) -> bool {
        c.inv() && c.log@ == h
    }

    open spec fn past(i: usize, h: Seq<Event>) -> bool {
        0 < i <= state(h).entries.len()
    }

    open spec fn check(i: usize, h0: Seq<Event>, c: Server, h: Seq<Event>) -> bool {
        !c.logical().sent.contains(Msg::Ack(i))
    }

    open spec fn next_pre(i: usize, c: Server, h: Seq<Event>) -> bool {
        0 < i <= c.logical().entries.len() && !c.logical().sent.contains(Msg::Ack(i))
    }

    proof fn establish(i: usize, h0: Seq<Event>, c: Server, h: Seq<Event>) {
        stable(h0, h);
    }
}

/// Disjoint completed ranges of total size n cover every entry when len <= n.
pub proof fn joined_complete(h: Seq<Event>, a: nat, x: Seq<u64>, b: nat, y: Seq<u64>)
    requires
        at(h, a, x),
        at(h, b, y),
        done(h, a, a + x.len()),
        done(h, b, b + y.len()),
        indices(a, a + x.len()).disjoint(indices(b, b + y.len())),
        state(h).entries.len() <= x.len() + y.len(),
    ensures
        crate::concurrent_rules::complete(state(h)),
        state(h).entries == x + y || state(h).entries == y + x,
{
    let n = state(h).entries.len();
    if x.len() == 0 {
        assert(x =~= Seq::<u64>::empty());
        assert(b == 0 && n == y.len());
        assert(state(h).entries =~= y);
    } else if y.len() == 0 {
        assert(y =~= Seq::<u64>::empty());
        assert(a == 0 && n == x.len());
        assert(state(h).entries =~= x);
    } else if a <= b {
        if b < a + x.len() {
            assert(indices(a, a + x.len()).contains(b as int));
            assert(indices(b, b + y.len()).contains(b as int));
        }
        assert(a == 0 && b == x.len() && n == x.len() + y.len());
        assert(state(h).entries =~= x + y);
    } else {
        if a < b + y.len() {
            assert(indices(a, a + x.len()).contains(a as int));
            assert(indices(b, b + y.len()).contains(a as int));
        }
        assert(b == 0 && a == y.len() && n == x.len() + y.len());
        assert(state(h).entries =~= y + x);
    }
    assert forall|i: usize| 0 < i <= n implies #[trigger] state(h).sent.contains(Msg::Ack(i)) by {
        assert((a < i <= a + x.len()) || (b < i <= b + y.len()));
    }
    assert forall|msg: Msg| #[trigger] crate::concurrent_rules::acks(n).contains(msg) implies state(
        h,
    ).sent.contains(msg) by {
        match msg {
            Msg::Ack(i) => {
                assert(state(h).sent.contains(Msg::Ack(i)));
            },
            _ => {},
        }
    }
    assert(crate::concurrent_rules::acks(n).subset_of(state(h).sent));
}

} // verus!
