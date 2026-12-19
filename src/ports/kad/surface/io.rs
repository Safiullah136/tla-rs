//! [A24, KIO] The behaviour's two I/O records, on the library's `IoRec` (`protocol/ghost_log_io.rs`;
//! `docs/ghost-log/libp2p/coupling.md` §21).
//!
//! *Send.* `Behaviour::gsent` holds every message the behaviour has put on a way out to a handler, with the packet
//! the log records for it: the event, the peer it is for, and the `Send`'s packet. There are two ways out. The swarm
//! queue (`hand_out`, the send interface): the swarm takes the queue's entries through `poll`. And the list of
//! requests parked for a dial (`Query::pending_rpcs`, `park_recorded`): a new connection's handler is given them
//! (`preload_new_handler`, outside the verified region: KG20). Nothing else extends the record
//! (`scripts/io_boundary_lint.py`).
//!
//! *Receive.* `Behaviour::grecvd` holds every event a handler handed in, with the peer it came from, crossed by the
//! entry (`on_connection_handler_event_k3`) from its own arguments before anything else. `recv_ok` (`inputs.rs`, in
//! `inv`) says every packet the log has a segment consume, an event of this record reads as.
use vstd::prelude::*;
use crate::protocol::Kademlia::types as spec;
use crate::protocol::Kademlia::ghost_log as gl;
use crate::ports::kad::shims::libp2p_identity::PeerId;
use crate::ports::kad::handler::HandlerIn;
use crate::ports::kad::surface::views::peer_rank;
use crate::ports::kad::surface::transport::{says, rpc_ok, sent_ok, send_need};

verus! {

/// One message put on a way out: the peer it is for, the event the handler is given, and the packet the log
/// records for it.
pub type Out = (PeerId, HandlerIn, spec::Packet);

/// The packets of a send record, in order: what the run model reads as the node's `sent`.
pub open spec fn pkts(s: Seq<Out>) -> Seq<spec::Packet> {
    s.map_values(|o: Out| o.2)
}

/// Node `id`'s log records packet `p` as sent, and `p` is message `ev` to `peer`: from this node to the peer's rank,
/// with a body `ev` says, on the stream `ev` names.
pub open spec fn send_rec(id: spec::PeerId, log: Seq<gl::Entry>, peer: PeerId, ev: HandlerIn, p: spec::Packet) -> bool {
    &&& gl::recorded(log, p)
    &&& p.src == id
    &&& p.dst == peer_rank(peer)
    &&& says(ev, p.body)
    &&& rpc_ok(ev, p)
}

/// Packet `p` is a `Send` the log gained between `l0` and `l1`.
pub open spec fn new_send(l0: Seq<gl::Entry>, l1: Seq<gl::Entry>, p: spec::Packet) -> bool {
    exists|k: int| l0.len() <= k < l1.len() && #[trigger] l1[k] == gl::Entry::Send(p.dst as int, p)
}

/// The log gained, between `l0` and `l1`, a `Send` of message `ev` to `peer`: the packet of the step that sends it
/// (not an earlier send that says the same).
pub open spec fn sent_new(id: spec::PeerId, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>, peer: PeerId, ev: HandlerIn) -> bool {
    exists|p: spec::Packet| #[trigger] send_rec(id, l1, peer, ev, p) && new_send(l0, l1, p)
}

/// [IOMatch, outputs] Every entry of the send record is a `Send` of the log that says it.
#[verifier::opaque]
pub open spec fn tx_ok(id: spec::PeerId, s: Seq<Out>, log: Seq<gl::Entry>) -> bool {
    forall|u: int| 0 <= u < s.len() ==> send_rec(id, log, (#[trigger] s[u]).0, s[u].1, s[u].2)
}

/// IOMatch at a step that may hand messages out, how many decided inside it (a poll runs every query that is ready;
/// a served request has one reply or none): the send record gained some messages, in order. With `tx_ok` in the
/// invariant, each is a `Send` of the log.
pub open spec fn sent_some(s0: Seq<Out>, s1: Seq<Out>) -> bool {
    exists|out: Seq<Out>| #[trigger] crate::protocol::ghost_log_io::sent_gains(s0, s1, out)
}

/// How a handed-out message stands to the log: the packet it carries is a `Send` of the log that says it.
pub open spec fn rec_in(id: spec::PeerId, log: Seq<gl::Entry>) -> spec_fn(Out) -> bool {
    |o: Out| send_rec(id, log, o.0, o.1, o.2)
}

/// [IOMatch at a step, send half, against the log; theory/contract-framework.md §8.6] The library's *among*: the
/// send record only grew, and every message it gained in this call is a `Send` of the log after the call, with the
/// packet the record holds. (Among, not equal: a request is recorded by the step that builds it and may be handed
/// out by this one or parked; and what the log sends beyond the handler messages is not in this record.)
#[verifier::opaque]
pub open spec fn sent_step(id: spec::PeerId, s0: Seq<Out>, s1: Seq<Out>, log: Seq<gl::Entry>) -> bool {
    crate::protocol::ghost_log_io::sent_among(s0, s1, rec_in(id, log))
}

/// The step's statement from the invariant's: a record every entry of which is recorded, and that only grew.
pub broadcast proof fn lemma_sent_step(id: spec::PeerId, s0: Seq<Out>, s1: Seq<Out>, log: Seq<gl::Entry>)
    requires tx_ok(id, s1, log), sent_some(s0, s1),
    ensures #[trigger] sent_step(id, s0, s1, log),
{
    reveal(sent_step);
    reveal(tx_ok);
    let out = choose|out: Seq<Out>| #[trigger] crate::protocol::ghost_log_io::sent_gains(s0, s1, out);
    crate::protocol::ghost_log_io::lemma_gain_of(s0, s1, out);
    let g = crate::protocol::ghost_log_io::gain(s0, s1);
    assert forall|k: int| 0 <= k < g.len() implies rec_in(id, log)(#[trigger] g[k]) by {
        assert(g[k] == s1[s0.len() + k]);
    }
}

/// Nothing handed out is some messages handed out (none).
pub proof fn lemma_sent_some_same(s: Seq<Out>)
    ensures sent_some(s, s),
{
    crate::protocol::ghost_log_io::lemma_crossed_none(s, s);
    assert(crate::protocol::ghost_log_io::sent_gains(s, s, Seq::<Out>::empty()));
}

/// Two gains in a row are one.
pub proof fn lemma_sent_some_then(s0: Seq<Out>, s1: Seq<Out>, s2: Seq<Out>)
    requires sent_some(s0, s1), sent_some(s1, s2),
    ensures sent_some(s0, s2),
{
    let a = choose|out: Seq<Out>| #[trigger] crate::protocol::ghost_log_io::sent_gains(s0, s1, out);
    let b = choose|out: Seq<Out>| #[trigger] crate::protocol::ghost_log_io::sent_gains(s1, s2, out);
    crate::protocol::ghost_log_io::lemma_crossed_then(s0, s1, s2, a, b);
    assert(crate::protocol::ghost_log_io::sent_gains(s0, s2, a + b));
}

/// One more message handed out.
pub proof fn lemma_sent_some_more(s0: Seq<Out>, s1: Seq<Out>, s2: Seq<Out>, o: Out)
    requires sent_some(s0, s1), crate::protocol::ghost_log_io::sent_gains(s1, s2, seq![o]),
    ensures sent_some(s0, s2),
{
    lemma_sent_some_then(s0, s1, s2);
}

/// One message handed out.
pub proof fn lemma_sent_some_one(s0: Seq<Out>, s1: Seq<Out>, o: Out)
    requires crate::protocol::ghost_log_io::sent_gains(s0, s1, seq![o]),
    ensures sent_some(s0, s1),
{
}

/// A recorded send is a record of the message's send (`transport::sent_ok`, what the queue's certificate asks).
pub proof fn lemma_send_rec_sent_ok(id: spec::PeerId, log: Seq<gl::Entry>, peer: PeerId, ev: HandlerIn, p: spec::Packet)
    requires send_rec(id, log, peer, ev, p),
    ensures sent_ok(id, log, peer, ev),
{
    crate::ports::kad::surface::transport::lemma_sent_ok_of_recorded(id, log, p, peer, ev);
}

/// A recorded send stays recorded as the log grows.
pub proof fn lemma_send_rec_grows(id: spec::PeerId, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>, peer: PeerId, ev: HandlerIn, p: spec::Packet)
    requires send_rec(id, l0, peer, ev, p), gl::log_grows(l0, l1),
    ensures send_rec(id, l1, peer, ev, p),
{
    let k = choose|k: int| 0 <= k < l0.len() && #[trigger] l0[k] == gl::Entry::Send(p.dst as int, p);
    assert(l1[k] == l0[k]);
}

/// Nothing sent: the empty record.
pub proof fn lemma_tx_ok_empty(id: spec::PeerId, log: Seq<gl::Entry>)
    ensures tx_ok(id, Seq::<Out>::empty(), log),
{
    reveal(tx_ok);
}

/// The record follows the log as it grows.
pub broadcast proof fn lemma_tx_ok_grows(id: spec::PeerId, s: Seq<Out>, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>)
    requires #[trigger] tx_ok(id, s, l0), #[trigger] gl::log_grows(l0, l1),
    ensures tx_ok(id, s, l1),
{
    reveal(tx_ok);
    assert forall|u: int| 0 <= u < s.len() implies send_rec(id, l1, (#[trigger] s[u]).0, s[u].1, s[u].2) by {
        lemma_send_rec_grows(id, l0, l1, s[u].0, s[u].1, s[u].2);
    }
}

/// One more message, recorded in the log.
pub proof fn lemma_tx_ok_push(id: spec::PeerId, s: Seq<Out>, log: Seq<gl::Entry>, o: Out)
    requires tx_ok(id, s, log), send_rec(id, log, o.0, o.1, o.2),
    ensures tx_ok(id, s.push(o), log), tx_ok(id, s + seq![o], log),
{
    reveal(tx_ok);
    assert(s + seq![o] =~= s.push(o));
}

/// Every packet of the record is a `Send` of the log.
pub proof fn lemma_tx_ok_recorded(id: spec::PeerId, s: Seq<Out>, log: Seq<gl::Entry>, u: int)
    requires tx_ok(id, s, log), 0 <= u < s.len(),
    ensures gl::recorded(log, pkts(s)[u]), pkts(s)[u].src == id,
{
    reveal(tx_ok);
    assert(send_rec(id, log, s[u].0, s[u].1, s[u].2));
}

/// A send record that gained messages: its packets grew (the run model's `grows`).
pub proof fn lemma_pkts_grows(s0: Seq<Out>, s1: Seq<Out>)
    requires sent_some(s0, s1),
    ensures crate::protocol::ghost_log_exec::grows(pkts(s0), pkts(s1)),
{
    let out = choose|out: Seq<Out>| #[trigger] crate::protocol::ghost_log_io::sent_gains(s0, s1, out);
    assert(s1 == s0 + out);
    assert(pkts(s1).take(pkts(s0).len() as int) =~= pkts(s0));
}

/// Packet `i` of a general segment is a `Send` the segment adds.
pub proof fn lemma_full_seg_new_send(log: Seq<gl::Entry>, now: nat, recv: Option<spec::Packet>, fs: Seq<gl::Field>,
    ps: Seq<spec::Packet>, step: crate::protocol::Kademlia::node::Step, i: int)
    requires 0 <= i < ps.len(),
    ensures new_send(log, gl::full_seg(log, now, recv, fs, ps, step), ps[i]),
{
    let l1 = log.push(gl::Entry::Tick);
    gl::lemma_push_sets_shape(l1, fs);
    let l2 = gl::push_sets(l1, fs);
    gl::lemma_push_sends_shape(l2, ps);
    let l3 = gl::push_sends(l2, ps);
    let whole = gl::full_seg(log, now, recv, fs, ps, step);
    let k = l2.len() + i;
    assert(l3[k] == gl::Entry::Send(ps[i].dst as int, ps[i]));
    assert(whole[k] == l3[k]);
}

/// A send new since `l1` is new since any log `l1` extends.
pub proof fn lemma_sent_new_from(id: spec::PeerId, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>, l2: Seq<gl::Entry>, peer: PeerId, ev: HandlerIn)
    requires sent_new(id, l1, l2, peer, ev), l0.len() <= l1.len(),
    ensures sent_new(id, l0, l2, peer, ev),
{
    let p = choose|p: spec::Packet| #[trigger] send_rec(id, l2, peer, ev, p) && new_send(l1, l2, p);
    let k = choose|k: int| l1.len() <= k < l2.len() && #[trigger] l2[k] == gl::Entry::Send(p.dst as int, p);
    assert(new_send(l0, l2, p));
}

/// The packet of a recorded send that the last segment added: the step's own.
pub proof fn lemma_sent_new_of(id: spec::PeerId, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>, peer: PeerId, ev: HandlerIn, p: spec::Packet)
    requires
        gl::recorded(l1, p), new_send(l0, l1, p),
        p.src == id, p.dst == peer_rank(peer), says(ev, p.body), rpc_ok(ev, p),
    ensures sent_new(id, l0, l1, peer, ev),
{
    assert(send_rec(id, l1, peer, ev, p));
}

} // verus!
