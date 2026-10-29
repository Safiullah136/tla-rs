//! Cross-window history contracts for a writer interleaved with queries.
//! Sequential and concurrent callers share the service rules in rules.rs.
use vstd::prelude::*;
use crate::framework as f;
use crate::model::{self as m, Event, Msg, Service};
use crate::concurrent_framework as contracts;
use crate::batch::{persist_events, batch_effect};
pub use crate::rules::{acks, bounded, complete, complete_from_acks, close_complete};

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

} // verus!
