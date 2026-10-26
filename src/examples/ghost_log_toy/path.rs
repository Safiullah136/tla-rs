//! A complete executable path through the three patterns and real deliveries:
//! a batch of two writes with a query, compaction, a durable install, private
//! work lost to a crash, a crash during loading, recovery, and the deliveries.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{trace_of, is_behavior};
use super::model::{ToyP, Msg, init};
use super::server::{Server, Mode};
use super::image::total;

verus! {

pub fn example() -> (server: Server)
    ensures server.inv(), server.closed(), server.mode == Mode::Ready,
        server.logical().entries == seq![10u64, 20u64],
        server.received@ == seq![Msg::Reply { limit: 1, ok: false }, Msg::Ack(1), Msg::Ack(2)],
        is_behavior::<ToyP>(trace_of::<ToyP>(server.log@), ()),
        trace_of::<ToyP>(server.log@).last() == server.logical(),
{
    let mut server = Server::new();
    server.batch_two(10, 20, 1);
    proof {
        assert(server.logical().entries =~= seq![10u64, 20u64]);
        reveal_with_fuel(total, 3);
        assert(total(server.logical().entries) == 30);
    }
    server.compact();
    assert(server.ram.base == 2 && server.ram.sum == 30 && server.ram.tail.len() == 0);
    server.install();
    server.stage(30);
    server.crash();
    server.load();
    // the same crash contract covers an interruption during loading
    server.crash();
    server.load();
    server.restore();
    proof {
        assert(server.ram.rep(seq![10u64, 20u64]));
        assert(server.private.is_none());
    }
    server.deliver(0);
    server.deliver(1);
    server.deliver(2);
    proof {
        assert(server.received@ =~= seq![Msg::Reply { limit: 1, ok: false }, Msg::Ack(1), Msg::Ack(2)]);
        server.certificate();
    }
    server
}

} // verus!
