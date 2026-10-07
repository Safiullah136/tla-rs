//! Ordered application output through an append-only network/event log.
//! Loss, duplication, and reordering select prior emissions; they cannot
//! invent payload or change the connection incarnation. No fairness claim.
use vstd::prelude::*;
use super::socket::Socket;
use super::safety::{sock_ok, store_guard, store_spec, store_step_ok, recv_spec,
    recv_step_ok, delivered_spec, allocated_bound, data_nxt, consume_fin, fin_step_ok};

verus! {

pub struct Packet { pub left: bool, pub offset: nat, pub bytes: Seq<u8> }
pub struct Pair {
    pub left: Socket, pub right: Socket,
    pub left_sent: Seq<u8>, pub right_sent: Seq<u8>,
    pub left_out: Seq<u8>, pub right_out: Seq<u8>,
    pub packets: Seq<Packet>,
}

pub enum Event {
    Send { left: bool, bytes: Seq<u8> },
    Emit { left: bool, offset: nat, len: nat },
    Arrive { packet: int, skip: nat, len: nat, run: nat, holes: nat },
    Read { left: bool, len: nat, bytes: Seq<u8> },
    Close { left: bool },
    Fin { left: bool },
}

pub open spec fn packet_ok(p: Packet, s: Seq<u8>) -> bool {
    p.offset + p.bytes.len() <= s.len()
        && p.bytes == s.subrange(p.offset as int, p.offset as int + p.bytes.len())
}

pub open spec fn packets_ok(p: Pair) -> bool {
    forall |i: int| 0 <= i < p.packets.len()
        ==> packet_ok(p.packets[i], if p.packets[i].left { p.left_sent } else { p.right_sent })
}

pub open spec fn pair_ok(p: Pair) -> bool {
    &&& sock_ok(p.left, p.right_sent)
    &&& sock_ok(p.right, p.left_sent)
    &&& p.left_sent.len() <= p.left.tx_all.len()
    &&& p.left_sent == p.left.tx_all.take(p.left_sent.len() as int)
    &&& p.right_sent.len() <= p.right.tx_all.len()
    &&& p.right_sent == p.right.tx_all.take(p.right_sent.len() as int)
    &&& p.left_out == p.right_sent.take(p.left.rcv_read as int)
    &&& p.right_out == p.left_sent.take(p.right.rcv_read as int)
    &&& packets_ok(p)
}

pub open spec fn admissible(p: Pair, e: Event) -> bool {
    match e {
        Event::Send { left, bytes } => !(if left { p.left } else { p.right }).snd_fin_queued,
        Event::Emit { left, offset, len } => {
            let s = if left { p.left } else { p.right };
            let sent = if left { p.left_sent } else { p.right_sent };
            offset <= sent.len() && offset + len <= s.tx_all.len()
        },
        Event::Arrive { packet, skip, len, run, holes } => {
            &&& 0 <= packet < p.packets.len()
            &&& skip + len <= p.packets[packet].bytes.len()
            &&& store_guard(if p.packets[packet].left { p.right } else { p.left },
                p.packets[packet].bytes.subrange(skip as int, (skip + len) as int),
                p.packets[packet].offset as int + skip as int, run)
        },
        Event::Read { left, len, bytes } => {
            let s = if left { p.left } else { p.right };
            len <= s.rx_len && bytes == delivered_spec(s, len)
        },
        Event::Close { left } => true,
        Event::Fin { left } => {
            let sender = if left { p.left } else { p.right };
            let receiver = if left { p.right } else { p.left };
            let sent = if left { p.left_sent } else { p.right_sent };
            sender.snd_fin_queued && sent.len() == sender.tx_all.len()
                && !receiver.rcv_fin && data_nxt(receiver) == sent.len()
        },
    }
}

pub open spec fn next(p: Pair, e: Event) -> Pair {
    match e {
        Event::Send { left, bytes } => {
            if left { Pair { left: Socket { tx_all: p.left.tx_all + bytes, ..p.left }, ..p } }
            else { Pair { right: Socket { tx_all: p.right.tx_all + bytes, ..p.right }, ..p } }
        },
        Event::Emit { left, offset, len } => {
            let s = if left { p.left } else { p.right };
            let sent = if left { p.left_sent } else { p.right_sent };
            let hi = if offset + len > sent.len() { offset + len } else { sent.len() as nat };
            let packet = Packet { left, offset, bytes: s.tx_all.subrange(offset as int, (offset + len) as int) };
            if left { Pair { left_sent: s.tx_all.take(hi as int), packets: p.packets.push(packet), ..p } }
            else { Pair { right_sent: s.tx_all.take(hi as int), packets: p.packets.push(packet), ..p } }
        },
        Event::Arrive { packet, skip, len, run, holes } => {
            let wire = p.packets[packet];
            let payload = wire.bytes.subrange(skip as int, (skip + len) as int);
            let base = wire.offset as int + skip as int;
            if wire.left { Pair { right: store_spec(p.right, payload, base, run, holes), ..p } }
            else { Pair { left: store_spec(p.left, payload, base, run, holes), ..p } }
        },
        Event::Read { left, len, bytes } => {
            if left { Pair { left: recv_spec(p.left, len).socket, left_out: p.left_out + bytes, ..p } }
            else { Pair { right: recv_spec(p.right, len).socket, right_out: p.right_out + bytes, ..p } }
        },
        Event::Close { left } => {
            if left { Pair { left: Socket { snd_fin_queued: true, ..p.left }, ..p } }
            else { Pair { right: Socket { snd_fin_queued: true, ..p.right }, ..p } }
        },
        Event::Fin { left } => {
            if left { Pair { right: consume_fin(p.right), ..p } }
            else { Pair { left: consume_fin(p.left), ..p } }
        },
    }
}

pub proof fn extend_peer(s: Socket, old: Seq<u8>, new: Seq<u8>)
    requires sock_ok(s, old), old.len() <= new.len(), old == new.take(old.len() as int),
    ensures sock_ok(s, new),
        old.take(s.rcv_read as int) == new.take(s.rcv_read as int),
{
    allocated_bound(s, old);
    assert forall |i: nat| s.rcv_data.dom().contains(i)
        implies i < new.len() && s.rcv_data[i] == new[i as int] by {
        assert(i < old.len());
        assert(old[i as int] == new[i as int]);
    };
    assert(old.take(s.rcv_read as int) =~= new.take(s.rcv_read as int));
}

pub proof fn packet_extend(packet: Packet, old: Seq<u8>, new: Seq<u8>)
    requires packet_ok(packet, old), old.len() <= new.len(), old == new.take(old.len() as int),
    ensures packet_ok(packet, new),
{
    assert(packet.bytes =~= new.subrange(packet.offset as int, packet.offset as int + packet.bytes.len()));
}

pub proof fn read_append(s: Socket, n: nat, peer: Seq<u8>)
    requires sock_ok(s, peer), n <= s.rx_len,
    ensures peer.take(s.rcv_read as int) + delivered_spec(s, n)
        == peer.take(s.rcv_read as int + n as int),
{
    allocated_bound(s, peer);
    let out = peer.take(s.rcv_read as int) + delivered_spec(s, n);
    assert(out =~= peer.take(s.rcv_read as int + n as int)) by {
        assert forall |i: int| 0 <= i < out.len()
            implies out[i] == peer[i] by {
            if i >= s.rcv_read {
                assert(s.rcv_data.dom().contains(i as nat));
                assert(s.rcv_data[i as nat] == peer[i]);
            }
        };
    };
}

pub proof fn pair_step_ok(p: Pair, e: Event)
    requires pair_ok(p), admissible(p, e),
    ensures pair_ok(next(p, e)),
{
    let q = next(p, e);
    match e {
        Event::Send { left, bytes } => {
            if left { assert(q.left_sent =~= q.left.tx_all.take(q.left_sent.len() as int)); }
            else { assert(q.right_sent =~= q.right.tx_all.take(q.right_sent.len() as int)); }
        },
        Event::Emit { left, offset, len } => {
            let old = if left { p.left_sent } else { p.right_sent };
            let new = if left { q.left_sent } else { q.right_sent };
            assert(old == new.take(old.len() as int)) by { assert(old =~= new.take(old.len() as int)); };
            extend_peer(if left { p.right } else { p.left }, old, new);
            assert forall |i: int| 0 <= i < q.packets.len()
                implies packet_ok(q.packets[i], if q.packets[i].left { q.left_sent } else { q.right_sent }) by {
                if i < p.packets.len() {
                    assert(packet_ok(p.packets[i], if p.packets[i].left { p.left_sent } else { p.right_sent }));
                    if p.packets[i].left == left { packet_extend(p.packets[i], old, new); }
                } else {
                    assert(i == p.packets.len());
                    assert(packet_ok(q.packets[i], new)) by {
                        assert(q.packets[i].bytes =~= new.subrange(offset as int, (offset + len) as int));
                    };
                }
            };
        },
        Event::Arrive { packet, skip, len, run, holes } => {
            let wire = p.packets[packet];
            let peer = if wire.left { p.left_sent } else { p.right_sent };
            let s = if wire.left { p.right } else { p.left };
            assert(packet_ok(wire, peer));
            let payload = wire.bytes.subrange(skip as int, (skip + len) as int);
            let base = wire.offset as int + skip as int;
            assert forall |j: int| 0 <= j < payload.len()
                implies base + j < peer.len() && payload[j] == peer[base + j] by {
                assert(payload[j] == wire.bytes[skip as int + j]);
                assert(wire.bytes[skip as int + j] == peer[base + j]);
            };
            store_step_ok(s, payload, base, run, holes, peer);
        },
        Event::Read { left, len, bytes } => {
            let s = if left { p.left } else { p.right };
            let peer = if left { p.right_sent } else { p.left_sent };
            read_append(s, len, peer);
            recv_step_ok(s, len, peer);
        },
        Event::Close { left } => {},
        Event::Fin { left } => {
            fin_step_ok(if left { p.right } else { p.left }, if left { p.left_sent } else { p.right_sent });
        },
    }
}

/// Replay and legality are defined independently: append-only input events
/// must satisfy their source-derived guards at every prefix.
pub open spec fn replay(initial: Pair, log: Seq<Event>, n: nat) -> Pair
    decreases n,
{
    if n == 0 { initial } else { next(replay(initial, log, (n - 1) as nat), log[n - 1]) }
}

pub open spec fn log_wf(initial: Pair, log: Seq<Event>) -> bool {
    forall |i: int| 0 <= i < log.len() ==> admissible(replay(initial, log, i as nat), log[i])
}

pub proof fn every_prefix_safe(initial: Pair, log: Seq<Event>, n: nat)
    requires pair_ok(initial), log_wf(initial, log), n <= log.len(),
    ensures pair_ok(replay(initial, log, n)),
    decreases n,
{
    if n > 0 {
        let i = (n - 1) as nat;
        every_prefix_safe(initial, log, i);
        assert(admissible(replay(initial, log, i), log[i as int]));
        pair_step_ok(replay(initial, log, i), log[i as int]);
    }
}

/// Two-endpoint theorem on ACTUAL ordered read-return events. The model
/// does not replace wire transmission with a peer-coherence assumption.
pub proof fn two_endpoint_prefix(initial: Pair, log: Seq<Event>)
    requires pair_ok(initial), log_wf(initial, log),
    ensures ({
        let p = replay(initial, log, log.len() as nat);
        p.left_out.is_prefix_of(p.right_sent) && p.right_out.is_prefix_of(p.left_sent)
    }),
{
    every_prefix_safe(initial, log, log.len() as nat);
    let p = replay(initial, log, log.len() as nat);
    allocated_bound(p.left, p.right_sent);
    allocated_bound(p.right, p.left_sent);
}

} // verus!
