//! Normalization for arbitrary interleavings of the existing service effects.
//! This supplies a path to the existing generic Close contract; no fixed batch
//! order, number of queries, or thread schedule is assumed.
use vstd::prelude::*;
use crate::framework as f;
use crate::model::{self as m, Action, Event, Msg, Service, State};
use crate::concurrent_framework as contracts;
use crate::batch::{persist_events, batch_effect};

verus! {

pub open spec fn queries() -> spec_fn(Event) -> bool {
    |e: Event| query_event(e)
}

pub open spec fn query_event(e: Event) -> bool {
    e is SendReply || e == Event::Close
}

/// A replay consequence of the permitted event kinds. This lemma needs only
/// the history relation; validity and refinement remain separate lock duties.
#[verifier::rlimit(20)]
pub proof fn query_interference(a: Seq<Event>, b: Seq<Event>)
    requires
        crate::concurrent_framework::interference(a, b, queries()),
    ensures
        f::replay::<Service>(m::init(), a).entries == f::replay::<Service>(m::init(), b).entries,
        forall|i: usize| #[trigger]
            f::replay::<Service>(m::init(), a).sent.contains(Msg::Ack(i)) == f::replay::<Service>(
                m::init(),
                b,
            ).sent.contains(Msg::Ack(i)),
        f::replay::<Service>(m::init(), a).received == f::replay::<Service>(m::init(), b).received,
        complete(f::replay::<Service>(m::init(), a)) ==> complete(
            f::replay::<Service>(m::init(), b),
        ),
    decreases b.len() - a.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let p = b.drop_last();
        assert(b.take(p.len() as int) =~= p);
        assert(p.take(a.len() as int) =~= a);
        assert(crate::concurrent_framework::interference(a, p, queries()));
        query_interference(a, p);
        assert(query_event(b.last()));
    }
    let x = f::replay::<Service>(m::init(), a);
    let y = f::replay::<Service>(m::init(), b);
    if complete(x) {
        assert forall|msg: Msg| #[trigger]
            acks(y.entries.len()).contains(msg) implies y.sent.contains(msg) by {
            match msg {
                Msg::Ack(i) => {
                    assert(acks(x.entries.len()).contains(Msg::Ack(i)));
                    assert(x.sent.contains(Msg::Ack(i)));
                },
                _ => {},
            }
        }
    }
}

/// Derived data/message effects, deliberately absent from the exec contract.
pub proof fn persist_effect(before: Seq<Event>, after: Seq<Event>, batch: Seq<u64>)
    requires
        contracts::operation(before, after, persist_events(batch), queries()),
        f::replay::<Service>(m::init(), before).entries.len() + batch.len() <= usize::MAX,
    ensures
        f::replay::<Service>(m::init(), after).entries == f::replay::<Service>(
            m::init(),
            before,
        ).entries + batch,
        forall|i: usize| #[trigger]
            f::replay::<Service>(m::init(), after).sent.contains(Msg::Ack(i)) == f::replay::<
                Service,
            >(m::init(), before).sent.contains(Msg::Ack(i)),
        f::replay::<Service>(m::init(), after).received == f::replay::<Service>(
            m::init(),
            before,
        ).received,
        contracts::extends(before, after),
{
    let h = choose|h: Seq<Event>|
        #![auto]
        contracts::interference(before, h, queries()) && after == h + persist_events(batch);
    query_interference(before, h);
    batch_effect(f::replay::<Service>(m::init(), h), batch);
    f::concat::<Service>(m::init(), h, persist_events(batch));
    contracts::operation_extends(before, after, persist_events(batch), queries());
}

pub proof fn ack_effect(before: Seq<Event>, after: Seq<Event>, index: usize)
    requires
        contracts::operation(before, after, seq![Event::SendAck(index)], queries()),
    ensures
        f::replay::<Service>(m::init(), after).entries == f::replay::<Service>(
            m::init(),
            before,
        ).entries,
        forall|i: usize| #[trigger]
            f::replay::<Service>(m::init(), after).sent.contains(Msg::Ack(i)) == (f::replay::<
                Service,
            >(m::init(), before).sent.contains(Msg::Ack(i)) || i == index),
        f::replay::<Service>(m::init(), after).received == f::replay::<Service>(
            m::init(),
            before,
        ).received,
        contracts::extends(before, after),
{
    let h = choose|h: Seq<Event>|
        #![auto]
        contracts::interference(before, h, queries()) && after == h + seq![Event::SendAck(index)];
    query_interference(before, h);
    f::concat::<Service>(m::init(), h, seq![Event::SendAck(index)]);
    reveal_with_fuel(f::replay, 2);
    assert(seq![Event::SendAck(index)].drop_last() =~= Seq::<Event>::empty());
    contracts::operation_extends(before, after, seq![Event::SendAck(index)], queries());
}

/// The append workflow: one whole-batch critical section, then count separate
/// Ack sections. This is computed from arguments, not stored as ghost state.
pub open spec fn append_steps(batch: Seq<u64>, start: nat, count: nat) -> Seq<Seq<Event>>
    decreases count,
{
    if count == 0 {
        seq![persist_events(batch)]
    } else {
        append_steps(batch, start, (count - 1) as nat).push(
            seq![Event::SendAck((start + count) as usize)],
        )
    }
}

proof fn append_prefix_effect(before: Seq<Event>, after: Seq<Event>, batch: Seq<u64>, count: nat)
    requires
        count <= batch.len(),
        f::replay::<Service>(m::init(), before).entries.len() + batch.len() <= usize::MAX,
        contracts::operations(
            before,
            after,
            append_steps(batch, f::replay::<Service>(m::init(), before).entries.len(), count),
            queries(),
        ),
    ensures
        f::replay::<Service>(m::init(), after).entries == f::replay::<Service>(
            m::init(),
            before,
        ).entries + batch,
        f::replay::<Service>(m::init(), after).received == f::replay::<Service>(
            m::init(),
            before,
        ).received,
        forall|i: usize| #[trigger]
            f::replay::<Service>(m::init(), after).sent.contains(Msg::Ack(i)) == (f::replay::<
                Service,
            >(m::init(), before).sent.contains(Msg::Ack(i)) || f::replay::<Service>(
                m::init(),
                before,
            ).entries.len() < i <= f::replay::<Service>(m::init(), before).entries.len() + count),
        contracts::extends(before, after),
    decreases count,
{
    let start = f::replay::<Service>(m::init(), before).entries.len();
    if count == 0 {
        contracts::operations_one(before, after, persist_events(batch), queries());
        persist_effect(before, after, batch);
    } else {
        let previous = append_steps(batch, start, (count - 1) as nat);
        let delta = seq![Event::SendAck((start + count) as usize)];
        assert(previous.push(delta).drop_last() =~= previous);
        let middle = choose|h: Seq<Event>|
            #![auto]
            contracts::operations(before, h, previous, queries()) && contracts::operation(
                h,
                after,
                delta,
                queries(),
            );
        append_prefix_effect(before, middle, batch, (count - 1) as nat);
        ack_effect(middle, after, (start + count) as usize);
        contracts::extends_transitive(before, middle, after);
    }
}

/// Recover the completed workflow's data and message facts from its history.
pub proof fn append_effect(before: Seq<Event>, after: Seq<Event>, batch: Seq<u64>)
    requires
        bounded(f::replay::<Service>(m::init(), before)),
        complete(f::replay::<Service>(m::init(), before)),
        f::replay::<Service>(m::init(), before).entries.len() + batch.len() <= usize::MAX,
        contracts::operations(
            before,
            after,
            append_steps(batch, f::replay::<Service>(m::init(), before).entries.len(), batch.len()),
            queries(),
        ),
    ensures
        f::replay::<Service>(m::init(), after).entries == f::replay::<Service>(
            m::init(),
            before,
        ).entries + batch,
        f::replay::<Service>(m::init(), after).received == f::replay::<Service>(
            m::init(),
            before,
        ).received,
        bounded(f::replay::<Service>(m::init(), after)),
        complete(f::replay::<Service>(m::init(), after)),
        contracts::extends(before, after),
{
    append_prefix_effect(before, after, batch, batch.len());
    let x = f::replay::<Service>(m::init(), before);
    let y = f::replay::<Service>(m::init(), after);
    assert forall|i: usize| #[trigger]
        y.sent.contains(Msg::Ack(i)) == (0 < i <= y.entries.len()) by {
        if 0 < i <= x.entries.len() {
            assert(acks(x.entries.len()).contains(Msg::Ack(i)));
        }
    }
    complete_from_acks(y);
}

pub open spec fn acks(n: nat) -> ISet<Msg> {
    ISet::new(
        |msg: Msg|
            match msg {
                Msg::Ack(i) => 0 < i <= n,
                _ => false,
            },
    )
}

pub open spec fn bounded(s: State) -> bool {
    forall|i: usize| #[trigger] s.sent.contains(Msg::Ack(i)) ==> 0 < i <= s.entries.len()
}

pub open spec fn complete(s: State) -> bool {
    acks(s.entries.len()).subset_of(s.sent)
}

/// A client loop has acknowledged every entry; no shared ordering invariant.
pub proof fn complete_from_acks(s: State)
    requires
        forall|i: usize| #[trigger] s.sent.contains(Msg::Ack(i)) == (0 < i <= s.entries.len()),
    ensures
        bounded(s),
        complete(s),
{
    assert forall|msg: Msg| #[trigger] acks(s.entries.len()).contains(msg) implies s.sent.contains(
        msg,
    ) by {
        match msg {
            Msg::Ack(i) => {
                assert(s.sent.contains(Msg::Ack(i)));
            },
            _ => {},
        }
    }
}

pub open spec fn actions(h: Seq<Event>) -> Seq<Action>
    decreases h.len(),
{
    if h.len() == 0 {
        Seq::empty()
    } else {
        let p = actions(h.drop_last());
        match h.last() {
            Event::Persist(v) => p.push(Action::Append(v)),
            Event::SendReply { limit, .. } => p.push(Action::Query(limit)),
            Event::Receive(msg) => p.push(Action::Deliver(msg)),
            _ => p,
        }
    }
}

pub open spec fn witness(s: State, h: Seq<Event>) -> State {
    f::spec_run::<Service>(s, actions(h))
}

/// Missing physical Acks occur only in the abstract witness. Actual deliveries
/// must still have a real send, as required by valid().
#[verifier::rlimit(20)]
pub proof fn normalize(s: State, h: Seq<Event>)
    requires
        bounded(s),
        complete(s),
        f::valid::<Service>(s, h),
    ensures
        bounded(f::replay::<Service>(s, h)),
        f::spec_valid::<Service>(s, actions(h)),
        witness(s, h).entries == f::replay::<Service>(s, h).entries,
        witness(s, h).received == f::replay::<Service>(s, h).received,
        witness(s, h).sent == f::replay::<Service>(s, h).sent.union(
            acks(f::replay::<Service>(s, h).entries.len()),
        ),
        complete(f::replay::<Service>(s, h)) ==> witness(s, h) == f::replay::<Service>(s, h),
    decreases h.len(),
{
    if h.len() == 0 {
        assert(s.sent.union(acks(s.entries.len())) =~= s.sent);
    } else {
        let p = h.drop_last();
        normalize(s, p);
        let x = f::replay::<Service>(s, p);
        let y = witness(s, p);
        let e = h.last();
        match e {
            Event::Persist(v) => {
                assert(actions(h).drop_last() =~= actions(p));
                assert(actions(h).last() == Action::Append(v));
                assert(!y.sent.contains(Msg::Ack((x.entries.len() + 1) as usize)));
                assert(acks(x.entries.len() + 1) =~= acks(x.entries.len()).insert(
                    Msg::Ack((x.entries.len() + 1) as usize),
                ));
                assert(witness(s, h).sent =~= f::replay::<Service>(s, h).sent.union(
                    acks(f::replay::<Service>(s, h).entries.len()),
                ));
            },
            Event::SendReply { limit, ok } => {
                assert(actions(h).drop_last() =~= actions(p));
                assert(actions(h).last() == Action::Query(limit));
                assert(witness(s, h).sent =~= f::replay::<Service>(s, h).sent.union(
                    acks(f::replay::<Service>(s, h).entries.len()),
                ));
            },
            Event::SendAck(i) => {
                assert(acks(x.entries.len()).contains(Msg::Ack(i)));
                assert(witness(s, h).sent =~= f::replay::<Service>(s, h).sent.union(
                    acks(f::replay::<Service>(s, h).entries.len()),
                ));
            },
            Event::Receive(msg) => {
                assert(actions(h).drop_last() =~= actions(p));
                assert(actions(h).last() == Action::Deliver(msg));
                assert(y.sent.contains(msg));
            },
            _ => {},
        }
        assert(bounded(f::replay::<Service>(s, h)));
    }
    if complete(f::replay::<Service>(s, h)) {
        assert(witness(s, h).sent =~= f::replay::<Service>(s, h).sent);
    }
}

pub proof fn actions_preserve_complete(s: State, path: Seq<Action>)
    requires
        bounded(s),
        complete(s),
        f::spec_valid::<Service>(s, path),
    ensures
        bounded(f::spec_run::<Service>(s, path)),
        complete(f::spec_run::<Service>(s, path)),
    decreases path.len(),
{
    if path.len() > 0 {
        actions_preserve_complete(s, path.drop_last());
        let x = f::spec_run::<Service>(s, path.drop_last());
        match path.last() {
            Action::Append(_) => {
                assert(acks(x.entries.len() + 1) =~= acks(x.entries.len()).insert(
                    Msg::Ack((x.entries.len() + 1) as usize),
                ));
            },
            _ => {},
        }
    }
}

/// An arbitrary, fully acknowledged open interval can use the same Close as
/// the original typed, fixed-size batch. It may contain any number of queries.
#[verifier::rlimit(20)]
pub proof fn close_complete(h: Seq<Event>)
    requires
        f::log_inv::<Service>(m::init(), h),
        f::valid::<Service>(m::init(), h),
        f::last_boundary::<Service>(h) < h.len(),
        complete(f::replay::<Service>(m::init(), h)),
    ensures
        f::log_inv::<Service>(m::init(), h.push(Event::Close)),
        f::valid::<Service>(m::init(), h.push(Event::Close)),
        f::replay::<Service>(m::init(), h.push(Event::Close)) == f::replay::<Service>(m::init(), h),
        f::last_boundary::<Service>(h.push(Event::Close)) == h.len() + 1,
{
    hide(f::log_inv);
    hide(f::valid);
    hide(f::replay);
    let prefix_path = f::closed_prefix_refines::<Service>(m::init(), h);
    let b = f::last_boundary::<Service>(h);
    let prefix = h.take(b);
    let tail = h.skip(b);
    let s = f::replay::<Service>(m::init(), prefix);
    actions_preserve_complete(m::init(), prefix_path);
    f::boundary_range::<Service>(m::init(), h);
    assert(prefix + tail =~= h);
    f::concat::<Service>(m::init(), prefix, tail);
    normalize(s, tail);
    f::close_with_path::<Service>(m::init(), h, actions(tail));
}

} // verus!
