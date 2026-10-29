//! Verification drivers that compose the service operations.
//! The scenarios choose call sequences; they are not service API requirements.
use vstd::prelude::*;
use crate::framework::{self as f, *};
use crate::model::{self as m, *};
use crate::implementation::{Server, Mode};
use crate::image::total;
use crate::batch::persist_events;
use crate::rules;

verus! {

pub open spec fn ack_events(start: nat, count: nat) -> Seq<Event> {
    Seq::new(count, |i: int| Event::SendAck((start + i + 1) as usize))
}

pub open spec fn ack_messages(start: nat, count: nat) -> Seq<Msg> {
    Seq::new(count, |i: int| Msg::Ack((start + i + 1) as usize))
}

pub open spec fn batch_events(start: nat, batch: Seq<u64>, limit: usize) -> Seq<Event> {
    persist_events(batch)
        + seq![Event::SendReply { limit, ok: limit >= start + batch.len() }]
        + ack_events(start, batch.len())
}

/// Verification driver for one call pattern: persist, query, Ack, then Close.
/// Batch contents, size, query limit, and the prior closed history are arbitrary.
/// Other clients may compose the service operations in other legal orders.
#[verifier::rlimit(30)]
pub fn batch_scenario(server: &mut Server, batch: &Vec<u64>, limit: usize)
    requires
        old(server).inv(), old(server).closed(), old(server).mode == Mode::Ready,
        old(server).logical().entries.len() + batch@.len() <= usize::MAX,
    ensures
        final(server).inv(), final(server).closed(), final(server).mode == Mode::Ready,
        final(server).logical().entries == old(server).logical().entries + batch@,
        final(server).log@ == (old(server).log@
            + batch_events(old(server).logical().entries.len(), batch@, limit)).push(Event::Close),
        final(server).sent@ == old(server).sent@
            + seq![Msg::Reply { limit, ok: limit >= old(server).logical().entries.len() + batch@.len() }]
            + ack_messages(old(server).logical().entries.len(), batch@.len()),
        final(server).received@ == old(server).received@,
{
    hide(f::log_inv); hide(f::valid); hide(f::replay);
    let ghost h = server.log@;
    let ghost initial = server.logical();
    let ghost initial_sent = server.sent@;
    let ghost initial_received = server.received@;
    let start = server.ram.base + server.ram.tail.len();
    proof {
        let path = server.certificate();
        rules::actions_preserve_complete(m::init(), path);
        assert forall|k: usize| #[trigger] initial.sent.contains(Msg::Ack(k))
            == (0 < k <= start) by {
            if 0 < k <= start {
                assert(rules::acks(initial.entries.len()).contains(Msg::Ack(k)));
            }
        }
    }
    server.persist_batch(batch);
    server.reply(limit);
    let ghost persisted = h + persist_events(batch@)
        + seq![Event::SendReply { limit, ok: limit >= start + batch@.len() }];
    let ghost replied = initial_sent
        + seq![Msg::Reply { limit, ok: limit >= start + batch@.len() }];
    proof {
        assert(server.log@ =~= persisted);
        assert(server.sent@ =~= replied);
        assert(ack_events(start as nat, 0) =~= Seq::<Event>::empty());
        assert(ack_messages(start as nat, 0) =~= Seq::<Msg>::empty());
    }
    let mut i = 0usize;
    while i < batch.len()
        invariant
            server.inv(), server.mode == Mode::Ready,
            start == initial.entries.len(),
            start + batch@.len() <= usize::MAX,
            i <= batch@.len(),
            server.logical().entries == initial.entries + batch@,
            server.received@ == initial_received,
            server.log@ == persisted + ack_events(start as nat, i as nat),
            f::last_boundary::<Service>(server.log@) == h.len(),
            server.sent@ == replied + ack_messages(start as nat, i as nat),
            forall|k: usize| #[trigger] server.logical().sent.contains(Msg::Ack(k))
                == (0 < k <= start + i),
        decreases batch.len() - i,
    {
        server.ack(start + i + 1);
        proof {
            assert(ack_events(start as nat, i as nat).push(Event::SendAck((start + i + 1) as usize))
                =~= ack_events(start as nat, (i + 1) as nat));
            assert(ack_messages(start as nat, i as nat).push(Msg::Ack((start + i + 1) as usize))
                =~= ack_messages(start as nat, (i + 1) as nat));
        }
        i += 1;
    }
    proof {
        rules::complete_from_acks(server.logical());
        assert(server.log@ =~= h + batch_events(initial.entries.len(), batch@, limit));
        rules::close_complete(server.log@);
        server.couple_close(server.log@);
        server.log@ = server.log@.push(Event::Close);
    }
}

#[verifier::rlimit(30)]
pub fn example() -> (server: Server)
    ensures server.inv(), server.closed(), server.mode == Mode::Ready,
        server.logical().entries == seq![10u64,20u64],
        server.received@ == seq![Msg::Reply {limit:1,ok:false}, Msg::Ack(1), Msg::Ack(2)],
        exists|acts: Seq<Action>| #[trigger] next_seq::<Service>(init(),acts,server.logical())
            && spec_run::<Service>(init(),acts).received == server.received@,
{
    hide(log_inv); hide(valid); hide(replay);
    let mut server = Server::new();
    let mut batch = Vec::new();
    batch.push(10u64);
    batch.push(20u64);
    batch_scenario(&mut server,&batch,1);
    proof {
        assert(ack_messages(0,2) =~= seq![Msg::Ack(1),Msg::Ack(2)]);
        assert(server.sent@ =~= seq![Msg::Reply {limit:1,ok:false},Msg::Ack(1),Msg::Ack(2)]);
        assert(server.logical().entries =~= seq![10u64,20u64]);
        reveal_with_fuel(total,3);
        assert(total(server.logical().entries) == 30);
    }
    server.compact();
    assert(server.ram.base == 2 && server.ram.sum == 30 && server.ram.tail.len() == 0);
    server.install();
    server.stage(30);
    server.crash();
    server.load();
    // The same crash contract also handles interruption during Loading.
    server.crash();
    server.load();
    server.restore();
    proof {
        assert(server.ram.rep(seq![10u64,20u64]));
        assert(server.private.is_none());
        assert(server.logical().sent.contains(Msg::Ack(1)));
        assert(server.logical().sent.contains(Msg::Ack(2)));
        assert(server.logical().sent.contains(Msg::Reply {limit:1,ok:false}));
    }
    server.deliver(0);
    server.deliver(1);
    server.deliver(2);
    proof { let acts = server.certificate(); }
    server
}

}
