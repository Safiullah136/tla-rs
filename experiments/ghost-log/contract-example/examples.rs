//! A complete executable path through the three patterns and real deliveries.
use vstd::prelude::*;
use crate::framework::*;
use crate::model::*;
use crate::implementation::{Server, Mode};
use crate::image::total;

verus! {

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
    server.batch_two(10,20,1);
    proof {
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
