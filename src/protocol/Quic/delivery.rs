//! [Q4] P6 on the two-endpoint model of `dist.rs` (docs/ghost-log/quinn/spec.md §4): what a read hands the
//! application is what the peer application wrote at those offsets, and no offset of a stream is delivered twice.
//!
//! The skeleton is TCP's (`protocol::Tcp::stream`). A frame invariant relates every STREAM frame in flight to its
//! sender's stream (`pkt_ok`). A receiver invariant relates what each receive part stored to the peer's stream
//! (`dir_ok`). A read takes its bytes from what was stored (its guard says they are there), so they are the peer's.
//! Both invariants survive the sender's later steps because the application only appends (`kept`, `safety.rs`). "Once"
//! is the read's guard (the offsets were not delivered) and `kept` again (nothing delivered is taken back).
//!
//! [Q4b] The same invariants discharge the port's premise D14 for a peer that follows the spec (`theorem_d14`): a STREAM
//! frame such a peer emits agrees with what the receiver stored. That needs one more invariant (`ids_ok`): a frame
//! names a stream its sender has, so a peer never names a stream of ours we have not opened.
use vstd::prelude::*;
use super::types::*;
use super::bytes::*;
use super::endpoint::*;
use super::safety::*;
use super::dist::*;

verus! {

/// A frame names a stream its sender has, and a STREAM frame's data is its sender's stream at the frame's offsets.
pub open spec fn pkt_ok(x: Endpoint, f: Frame) -> bool {
    &&& match frame_sid(f) {
        Some(id) => opened(x, id),
        None => true,
    }
    &&& match f {
        Frame::Stream { id, off, data, fin } => {
            &&& can_send(x.me, id)
            &&& off + data.len() <= tx_of(x, id).out.len()
            &&& data == tx_of(x, id).out.subrange(off as int, (off + data.len()) as int)
        },
        _ => true,
    }
}

/// [Q4b] Every stream of `y`'s own that `x` knows of, `y` opened.
pub open spec fn ids_ok(x: Endpoint, y: Endpoint) -> bool {
    forall|id: Sid| id.initiator == y.me && #[trigger] opened(x, id) ==> opened(y, id)
}

/// The bytes `m` stored for stream `id` are what `x` wrote there.
pub open spec fn data_from(x: Endpoint, id: Sid, m: Map<nat, u8>) -> bool {
    forall|k: nat| #[trigger] m.contains_key(k) ==> opened(x, id) && k < tx_of(x, id).out.len()
        && m[k] == tx_of(x, id).out[k as int]
}

/// The direction from `x` (sender) to `y` (receiver): every receive part of `y` stored only what `x` wrote.
pub open spec fn dir_ok(x: Endpoint, y: Endpoint) -> bool {
    forall|id: Sid| can_recv(y.me, id) && opened(y, id) ==> #[trigger] data_from(x, id, rx_of(y, id).data)
}

pub open spec fn dinv(ds: DState) -> bool {
    &&& ds.client.me == Side::Client && ds.server.me == Side::Server
    &&& inv(ds.client) && inv(ds.server)
    &&& dir_ok(ds.client, ds.server) && dir_ok(ds.server, ds.client)
    &&& ids_ok(ds.client, ds.server) && ids_ok(ds.server, ds.client)
    &&& forall|pk: Packet| #[trigger] ds.net.contains(pk) ==> pkt_ok(ep(ds, pk.src), pk.frame)
}

// ---- P6, stated

/// The bytes a read of `n` offsets from `off` hands the application. The spec's `Read` and `ReadAny` take them from
/// what the stream stored; the port's IOMatch says that the bytes quinn returns are these (coupling.md §8.13).
pub open spec fn read_bytes(r: Rx, off: nat, n: nat) -> Seq<u8> {
    Seq::new(n, |i: int| r.data[(off + i) as nat])
}

/// The stream, first offset and length a step reads, if it reads.
pub open spec fn read_of(s: Endpoint, step: Step) -> Option<(Sid, nat, nat)> {
    match step {
        Step::Read { id, n } => Some((id, rx_of(s, id).read, n)),
        Step::ReadAny { id, off, n } => Some((id, off, n)),
        _ => None,
    }
}

/// P6 (one step of `y`, whose peer is `x`): a read of a live receive part hands the application what the peer
/// application wrote at those offsets; none of them was delivered before, and all are delivered after.
pub open spec fn p6_read(x: Endpoint, y: Endpoint, y2: Endpoint, step: Step) -> bool {
    match read_of(y, step) {
        Some((id, off, n)) => {
            &&& rx_live(y, id)
            &&& n > 0 ==> off + n <= tx_of(x, id).out.len()
                && read_bytes(rx_of(y, id), off, n) == tx_of(x, id).out.subrange(off as int, (off + n) as int)
            &&& forall|k: nat| off <= k < off + n ==> !rx_of(y, id).delivered.contains(k)
                && #[trigger] rx_of(y2, id).delivered.contains(k)
        },
        None => true,
    }
}

// ---- the sender's side: the application only appends

proof fn lemma_peer_send(x: Endpoint, y: Endpoint, id: Sid)
    requires x.me == other(y.me), can_recv(y.me, id),
    ensures can_send(x.me, id),
{
}

proof fn lemma_pkt_kept(x: Endpoint, x2: Endpoint, f: Frame)
    requires kept(x, x2), pkt_ok(x, f),
    ensures pkt_ok(x2, f),
{
    match frame_sid(f) {
        Some(id) => {
            if can_send(x.me, id) {
                assert(tx_kept_at(x, x2, id));
            } else {
                assert(rx_kept_at(x, x2, id));
            }
        },
        None => {},
    }
    match f {
        Frame::Stream { id, off, data, fin } => {
            assert(tx_kept_at(x, x2, id));
            let end = (off + data.len()) as int;
            assert(tx_of(x2, id).out.subrange(off as int, end) =~= tx_of(x, id).out.subrange(off as int, end));
        },
        _ => {},
    }
}

proof fn lemma_dir_sender(x: Endpoint, x2: Endpoint, y: Endpoint)
    requires kept(x, x2), dir_ok(x, y), x.me == other(y.me),
    ensures dir_ok(x2, y),
{
    assert forall|id: Sid| can_recv(y.me, id) && opened(y, id) implies #[trigger] data_from(x2, id, rx_of(y, id).data) by {
        assert(data_from(x, id, rx_of(y, id).data));
        lemma_peer_send(x, y, id);
        assert forall|k: nat| #[trigger] rx_of(y, id).data.contains_key(k) implies opened(x2, id)
            && k < tx_of(x2, id).out.len() && rx_of(y, id).data[k] == tx_of(x2, id).out[k as int] by {
            assert(opened(x, id));
            assert(tx_kept_at(x, x2, id));
        }
    }
}

/// A frame just emitted is its sender's stream at its offsets.
proof fn lemma_emit_pkt(y: Endpoint, f: Frame, y2: Endpoint)
    requires inv(y), emit(y, f, y2),
    ensures pkt_ok(y2, f),
{
    match f {
        Frame::Stream { id, off, data, fin } => {
            let t = tx_of(y, id);
            let t2 = Tx { sent_hw: max_nat(t.sent_hw, frame_end(off, data)), ..t };
            lemma_tx_of_with_tx(y, id, t2, id);
        },
        Frame::MaxStreamData { id, max } => {
            let r = rx_of(y, id);
            lemma_rx_of_with_rx(y, id, Rx { credit: max_nat(r.credit, max), ..r }, id);
        },
        _ => {},
    }
}

// ---- the receiver's side: what it stores comes from frames the peer emitted

proof fn lemma_dir_fields(x: Endpoint, y: Endpoint, y2: Endpoint)
    requires
        dir_ok(x, y), y2.me == y.me,
        y2.rx_lb == y.rx_lb, y2.rx_rb == y.rx_rb, y2.rx_ru == y.rx_ru,
        y2.tx_lb.len() == y.tx_lb.len(), y2.tx_lu.len() == y.tx_lu.len(), y2.tx_rb.len() == y.tx_rb.len(),
    ensures dir_ok(x, y2),
{
    assert forall|id: Sid| can_recv(y2.me, id) && opened(y2, id) implies #[trigger] data_from(x, id, rx_of(y2, id).data) by {
        assert(opened(y, id));
        assert(rx_of(y2, id) == rx_of(y, id));
        assert(data_from(x, id, rx_of(y, id).data));
    }
}

proof fn lemma_dir_with_tx(x: Endpoint, y: Endpoint, id: Sid, t: Tx)
    requires inv(y), dir_ok(x, y), can_send(y.me, id), opened(y, id),
    ensures dir_ok(x, with_tx(y, id, t)),
{
    lemma_kind_tx(y.me, id);
    lemma_opened_index(y, id);
    lemma_dir_fields(x, y, with_tx(y, id, t));
}

proof fn lemma_dir_with_rx(x: Endpoint, y: Endpoint, id: Sid, r: Rx)
    requires inv(y), dir_ok(x, y), can_recv(y.me, id), opened(y, id), data_from(x, id, r.data),
    ensures dir_ok(x, with_rx(y, id, r)),
{
    let y2 = with_rx(y, id, r);
    lemma_kind_rx(y.me, id);
    lemma_opened_index(y, id);
    assert forall|j: Sid| can_recv(y2.me, j) && opened(y2, j) implies #[trigger] data_from(x, j, rx_of(y2, j).data) by {
        assert(opened(y, j));
        lemma_rx_of_with_rx(y, id, r, j);
        if j != id {
            assert(data_from(x, j, rx_of(y, j).data));
        }
    }
}

/// The peer's implicit opening adds receive parts that stored nothing.
proof fn lemma_dir_open_remote(c: Config, x: Endpoint, y: Endpoint, id: Sid)
    requires inv(y), dir_ok(x, y), id.initiator != y.me ==> id.index < y.remote_limit.get(id.dir),
    ensures dir_ok(x, open_remote(c, y, id)),
{
    let y1 = open_remote(c, y, id);
    lemma_open_remote(c, y, id);
    assert forall|j: Sid| can_recv(y1.me, j) && opened(y1, j) implies #[trigger] data_from(x, j, rx_of(y1, j).data) by {
        if opened(y, j) {
            assert(rx_of(y1, j) == rx_of(y, j));
            assert(data_from(x, j, rx_of(y, j).data));
        } else {
            let i = j.index as int;
            assert(j.initiator != y.me);
            assert(id.initiator != y.me && id.dir == j.dir && id.index >= remote_opened(y, id.dir));
            match j.dir {
                Dir::Bi => assert(y1.rx_rb[i] == fresh_rx(c.rx_init_remote_bi)),
                Dir::Uni => assert(y1.rx_ru[i] == fresh_rx(c.rx_init_remote_uni)),
            }
            assert(rx_of(y1, j).data == Map::<nat, u8>::empty());
        }
    }
}

/// Opening a stream of ours adds a receive part that stored nothing.
proof fn lemma_dir_open(c: Config, x: Endpoint, y: Endpoint, y2: Endpoint, dir: Dir)
    requires inv(y), dir_ok(x, y), endpoint_step(c, y, y2, None, None, Step::Open { dir }),
    ensures dir_ok(x, y2),
{
    assert forall|j: Sid| can_recv(y2.me, j) && opened(y2, j) implies #[trigger] data_from(x, j, rx_of(y2, j).data) by {
        lemma_kind_rx(y.me, j);
        if opened(y, j) {
            lemma_opened_index(y, j);
            assert(rx_of(y2, j) == rx_of(y, j));
            assert(data_from(x, j, rx_of(y, j).data));
        } else {
            assert(rx_of(y2, j).data == Map::<nat, u8>::empty());
        }
    }
}

/// A received frame the checks accepted, which the peer emitted.
proof fn lemma_dir_apply(c: Config, x: Endpoint, y: Endpoint, f: Frame)
    requires inv(y), dir_ok(x, y), x.me == other(y.me), frame_error(c, y, f).is_none(), pkt_ok(x, f),
    ensures dir_ok(x, frame_apply(c, y, f)),
{
    let y2 = frame_apply(c, y, f);
    match f {
        Frame::Stream { id, off, data, fin } => {
            lemma_open_remote(c, y, id);
            lemma_dir_open_remote(c, x, y, id);
            let y1 = open_remote(c, y, id);
            let r = rx_of(y1, id);
            let end = frame_end(off, data);
            let r1 = Rx {
                data: if r.stopped { r.data } else { store(r.data, off, data, data.len()) },
                hw: max_nat(r.hw, end),
                final_size: if fin { Some(end) } else { r.final_size },
                ..r
            };
            let r2 = Rx { consumed: if r.stopped { extent(r1) } else { r.consumed }, ..r1 };
            assert(data_from(x, id, r.data));
            if !r.stopped {
                lemma_store(r.data, off, data, data.len());
                let out = tx_of(x, id).out;
                assert forall|k: nat| #[trigger] r2.data.contains_key(k) implies opened(x, id) && k < out.len()
                    && r2.data[k] == out[k as int] by {
                    if off <= k < off + data.len() {
                        assert(data[k - off] == out.subrange(off as int, (off + data.len()) as int)[k - off]);
                    } else {
                        assert(r.data.contains_key(k));
                    }
                }
            }
            lemma_dir_with_rx(x, y1, id, r2);
        },
        Frame::ResetStream { id, final_size } => {
            lemma_open_remote(c, y, id);
            lemma_dir_open_remote(c, x, y, id);
            let y1 = open_remote(c, y, id);
            let r = rx_of(y1, id);
            assert(data_from(x, id, r.data));
            lemma_dir_with_rx(x, y1, id,
                Rx { hw: max_nat(r.hw, final_size), final_size: Some(final_size), reset: true, consumed: final_size, ..r });
        },
        Frame::StopSending { id } => {
            lemma_open_remote(c, y, id);
            lemma_dir_open_remote(c, x, y, id);
            let y1 = open_remote(c, y, id);
            lemma_dir_with_tx(x, y1, id, Tx { stop_rcvd: true, ..tx_of(y1, id) });
        },
        Frame::MaxStreamData { id, max } => {
            lemma_open_remote(c, y, id);
            lemma_dir_open_remote(c, x, y, id);
            let y1 = open_remote(c, y, id);
            let t = tx_of(y1, id);
            lemma_dir_with_tx(x, y1, id, Tx { peer_credit: max_nat(t.peer_credit, max), ..t });
        },
        Frame::MaxData { max } => lemma_dir_fields(x, y, y2),
        Frame::MaxStreams { dir, max } => lemma_dir_fields(x, y, y2),
    }
}

/// A step of the receiver keeps the direction into it, given that a frame it consumes was the peer's.
proof fn lemma_step_dir(c: Config, x: Endpoint, y: Endpoint, y2: Endpoint, recv: Option<Frame>, sent: Option<Frame>,
    step: Step)
    requires
        inv(y), dir_ok(x, y), x.me == other(y.me), endpoint_step(c, y, y2, recv, sent, step),
        match recv {
            Some(f) => pkt_ok(x, f),
            None => true,
        },
    ensures dir_ok(x, y2),
{
    match step {
        Step::Open { dir } => lemma_dir_open(c, x, y, y2, dir),
        Step::Write { id, bytes } => lemma_dir_with_tx(x, y, id, Tx { out: tx_of(y, id).out + bytes, ..tx_of(y, id) }),
        Step::Finish { id } => lemma_dir_with_tx(x, y, id, Tx { fin: true, ..tx_of(y, id) }),
        Step::Reset { id, final_size } => {
            let t = tx_of(y, id);
            lemma_dir_with_tx(x, y, id, Tx { reset: Some(final_size), sent_hw: final_size, ..t });
        },
        Step::Read { id, n } => {
            let r = rx_of(y, id);
            assert(data_from(x, id, r.data));
            lemma_dir_with_rx(x, y, id, Rx { read: r.read + n, delivered: mark(r.delivered, r.read, n), consumed: r.consumed + n, ..r });
        },
        Step::ReadAny { id, off, n } => {
            let r = rx_of(y, id);
            assert(data_from(x, id, r.data));
            lemma_dir_with_rx(x, y, id, Rx { delivered: mark(r.delivered, off, n), consumed: r.consumed + n, ..r });
        },
        Step::Stop { id } => {
            let r = rx_of(y, id);
            assert(data_from(x, id, r.data));
            lemma_dir_with_rx(x, y, id, Rx { stopped: true, consumed: max_nat(r.consumed, extent(r)), ..r });
        },
        Step::Free { id } => {
            let r = rx_of(y, id);
            assert(data_from(x, id, r.data));
            lemma_dir_with_rx(x, y, id, Rx { freed: true, ..r });
        },
        Step::SetWindow { window } => lemma_dir_fields(x, y, y2),
        Step::Close => lemma_dir_fields(x, y, y2),
        Step::Emit => {
            match sent.unwrap() {
                Frame::Stream { id, off, data, fin } => {
                    let t = tx_of(y, id);
                    lemma_dir_with_tx(x, y, id, Tx { sent_hw: max_nat(t.sent_hw, frame_end(off, data)), ..t });
                },
                Frame::MaxStreamData { id, max } => {
                    let r = rx_of(y, id);
                    assert(data_from(x, id, r.data));
                    lemma_dir_with_rx(x, y, id, Rx { credit: max_nat(r.credit, max), ..r });
                },
                _ => lemma_dir_fields(x, y, y2),
            }
        },
        Step::Recv => {
            let f = recv.unwrap();
            if ignorable(y, f) && y2 == y {
            } else {
                match frame_error(c, y, f) {
                    Some(e) => lemma_dir_fields(x, y, y2),
                    None => lemma_dir_apply(c, x, y, f),
                }
            }
        },
    }
}

// ---- [Q4b] which peer streams a step opens

/// The peer streams of directionality `d` a received frame opens: up to and including its own, if it is the peer's.
pub open spec fn opens_up_to(me: Side, recv: Option<Frame>, d: Dir) -> nat {
    match recv {
        Some(f) => match frame_sid(f) {
            Some(id) => if id.initiator != me && id.dir == d { id.index + 1 } else { 0 },
            None => 0,
        },
        None => 0,
    }
}

proof fn lemma_remote_with_rx(s: Endpoint, id: Sid, r: Rx)
    requires inv(s), can_recv(s.me, id), opened(s, id),
    ensures
        remote_opened(with_rx(s, id, r), Dir::Bi) == remote_opened(s, Dir::Bi),
        remote_opened(with_rx(s, id, r), Dir::Uni) == remote_opened(s, Dir::Uni),
{
    lemma_kind_rx(s.me, id);
    lemma_opened_index(s, id);
}

/// A received frame the checks accepted opens the peer's streams only up to its own.
proof fn lemma_remote_apply(c: Config, s: Endpoint, f: Frame)
    requires inv(s), frame_error(c, s, f).is_none(),
    ensures
        remote_opened(frame_apply(c, s, f), Dir::Bi) <= max_nat(remote_opened(s, Dir::Bi), opens_up_to(s.me, Some(f), Dir::Bi)),
        remote_opened(frame_apply(c, s, f), Dir::Uni) <= max_nat(remote_opened(s, Dir::Uni), opens_up_to(s.me, Some(f), Dir::Uni)),
{
    match f {
        Frame::Stream { id, off, data, fin } => {
            lemma_open_remote(c, s, id);
            let s1 = open_remote(c, s, id);
            let r = rx_of(s1, id);
            let end = frame_end(off, data);
            let r1 = Rx {
                data: if r.stopped { r.data } else { store(r.data, off, data, data.len()) },
                hw: max_nat(r.hw, end),
                final_size: if fin { Some(end) } else { r.final_size },
                ..r
            };
            lemma_remote_with_rx(s1, id, Rx { consumed: if r.stopped { extent(r1) } else { r.consumed }, ..r1 });
        },
        Frame::ResetStream { id, final_size } => {
            lemma_open_remote(c, s, id);
            let s1 = open_remote(c, s, id);
            let r = rx_of(s1, id);
            lemma_remote_with_rx(s1, id,
                Rx { hw: max_nat(r.hw, final_size), final_size: Some(final_size), reset: true, consumed: final_size, ..r });
        },
        Frame::StopSending { id } => {
            lemma_open_remote(c, s, id);
        },
        Frame::MaxStreamData { id, max } => {
            lemma_open_remote(c, s, id);
        },
        _ => {},
    }
}

/// A step opens the peer's streams only up to the one the frame it consumed names.
proof fn lemma_step_remote(c: Config, s: Endpoint, s2: Endpoint, recv: Option<Frame>, sent: Option<Frame>, step: Step)
    requires inv(s), endpoint_step(c, s, s2, recv, sent, step),
    ensures
        remote_opened(s2, Dir::Bi) <= max_nat(remote_opened(s, Dir::Bi), opens_up_to(s.me, recv, Dir::Bi)),
        remote_opened(s2, Dir::Uni) <= max_nat(remote_opened(s, Dir::Uni), opens_up_to(s.me, recv, Dir::Uni)),
{
    match step {
        Step::Read { id, n } => {
            let r = rx_of(s, id);
            lemma_remote_with_rx(s, id, Rx { read: r.read + n, delivered: mark(r.delivered, r.read, n), consumed: r.consumed + n, ..r });
        },
        Step::ReadAny { id, off, n } => {
            let r = rx_of(s, id);
            lemma_remote_with_rx(s, id, Rx { delivered: mark(r.delivered, off, n), consumed: r.consumed + n, ..r });
        },
        Step::Stop { id } => {
            let r = rx_of(s, id);
            lemma_remote_with_rx(s, id, Rx { stopped: true, consumed: max_nat(r.consumed, extent(r)), ..r });
        },
        Step::Free { id } => {
            lemma_remote_with_rx(s, id, Rx { freed: true, ..rx_of(s, id) });
        },
        Step::Emit => {
            match sent.unwrap() {
                Frame::MaxStreamData { id, max } => {
                    let r = rx_of(s, id);
                    lemma_remote_with_rx(s, id, Rx { credit: max_nat(r.credit, max), ..r });
                },
                _ => {},
            }
        },
        Step::Recv => {
            let f = recv.unwrap();
            if ignorable(s, f) && s2 == s {
            } else {
                match frame_error(c, s, f) {
                    Some(e) => {},
                    None => lemma_remote_apply(c, s, f),
                }
            }
        },
        _ => {},
    }
}

// ---- the invariant of the two-endpoint model

pub proof fn lemma_dinit(ds: DState)
    requires init(ds),
    ensures dinv(ds),
{
    let c = ds.client;
    let s = ds.server;
    lemma_init(Side::Client, c.local_limit, c.remote_limit, c.window, c.peer_max_data);
    lemma_init(Side::Server, s.local_limit, s.remote_limit, s.window, s.peer_max_data);
}

pub proof fn lemma_dnext(cc: Config, cs: Config, ds: DState, ds2: DState, d: DStep)
    requires dinv(ds), next(cc, cs, ds, ds2, d),
    ensures dinv(ds2),
{
    let p = d.p;
    let c = cfg(cc, cs, p);
    let y = ep(ds, p);
    let y2 = ep(ds2, p);
    let x = ep(ds, other(p));
    assert(inv(y) && inv(x) && dir_ok(x, y) && dir_ok(y, x) && x.me == other(y.me));
    lemma_step_inv(c, y, y2, d.recv, d.sent, d.step);
    lemma_step_kept(c, y, y2, d.recv, d.sent, d.step);
    match d.recv {
        Some(f) => {
            assert(ds.net.contains(Packet { src: other(p), frame: f }));
        },
        None => {},
    }
    lemma_step_dir(c, x, y, y2, d.recv, d.sent, d.step);
    lemma_dir_sender(y, y2, x);
    // [Q4b] the streams each side knows of the other's
    assert forall|id: Sid| id.initiator == y2.me && #[trigger] opened(x, id) implies opened(y2, id) by {
        assert(opened(y, id));
        assert(tx_kept_at(y, y2, id));
    }
    lemma_step_remote(c, y, y2, d.recv, d.sent, d.step);
    assert forall|id: Sid| id.initiator == x.me && #[trigger] opened(y2, id) implies opened(x, id) by {
        if id.index >= remote_opened(y, id.dir) {
            let f = d.recv.unwrap();
            let fid = frame_sid(f).unwrap();
            assert(pkt_ok(x, f));
            assert(opened(x, fid));
            assert(fid.initiator == x.me && fid.dir == id.dir && id.index <= fid.index);
        } else {
            assert(opened(y, id));
        }
    }
    assert forall|pk: Packet| #[trigger] ds2.net.contains(pk) implies pkt_ok(ep(ds2, pk.src), pk.frame) by {
        if ds.net.contains(pk) {
            if pk.src == p {
                lemma_pkt_kept(y, y2, pk.frame);
            } else {
                assert(pk.src == other(p));
            }
        } else {
            lemma_emit_pkt(y, d.sent.unwrap(), y2);
        }
    }
    match p {
        Side::Client => {},
        Side::Server => {},
    }
}

pub proof fn lemma_behavior_dinv(cc: Config, cs: Config, b: Seq<DState>, steps: Seq<DStep>, i: int)
    requires is_behavior(cc, cs, b, steps), 0 <= i < b.len(),
    ensures dinv(b[i]),
    decreases i,
{
    if i == 0 {
        lemma_dinit(b[0]);
    } else {
        let m = i - 1;
        lemma_behavior_dinv(cc, cs, b, steps, m);
        assert(next(cc, cs, b[m], b[m + 1], steps[m]));
        lemma_dnext(cc, cs, b[m], b[m + 1], steps[m]);
    }
}

/// What an endpoint keeps from one state of a behavior to a later one (`kept`): the other endpoint's steps leave it
/// as it is.
pub proof fn lemma_kept_run(cc: Config, cs: Config, b: Seq<DState>, steps: Seq<DStep>, p: Side, i: int, j: int)
    requires is_behavior(cc, cs, b, steps), 0 <= i <= j < b.len(),
    ensures kept(ep(b[i], p), ep(b[j], p)),
    decreases j - i,
{
    if j == i {
        lemma_kept_refl(ep(b[i], p));
    } else {
        let m = j - 1;
        lemma_kept_run(cc, cs, b, steps, p, i, m);
        assert(next(cc, cs, b[m], b[m + 1], steps[m]));
        lemma_behavior_dinv(cc, cs, b, steps, m);
        let d = steps[m];
        if d.p == p {
            assert(inv(ep(b[m], p)));
            lemma_step_kept(cfg(cc, cs, p), ep(b[m], p), ep(b[j], p), d.recv, d.sent, d.step);
        } else {
            assert(other(d.p) == p);
            lemma_kept_refl(ep(b[m], p));
        }
        lemma_kept_trans(ep(b[i], p), ep(b[m], p), ep(b[j], p));
    }
}

// ---- P6

/// A read that the guard allows, at the receiver `y` of the direction from `x`.
proof fn lemma_read_bytes(x: Endpoint, y: Endpoint, id: Sid, off: nat, n: nat)
    requires
        dir_ok(x, y), can_recv(y.me, id), opened(y, id),
        forall|k: nat| off <= k < off + n ==> #[trigger] rx_of(y, id).data.contains_key(k)
            && !rx_of(y, id).delivered.contains(k),
    ensures
        n > 0 ==> off + n <= tx_of(x, id).out.len()
            && read_bytes(rx_of(y, id), off, n) == tx_of(x, id).out.subrange(off as int, (off + n) as int),
{
    let r = rx_of(y, id);
    let out = tx_of(x, id).out;
    assert(data_from(x, id, r.data));
    if n > 0 {
        assert(r.data.contains_key((off + n - 1) as nat));
        assert forall|i: int| 0 <= i < n implies #[trigger] read_bytes(r, off, n)[i] == out.subrange(off as int, (off + n) as int)[i] by {
            assert(r.data.contains_key((off + i) as nat));
        }
        assert(read_bytes(r, off, n) =~= out.subrange(off as int, (off + n) as int));
    }
}

/// P6 for one step of the model.
pub proof fn theorem_p6_step(cc: Config, cs: Config, ds: DState, ds2: DState, d: DStep)
    requires dinv(ds), next(cc, cs, ds, ds2, d),
    ensures dinv(ds2), p6_read(ep(ds, other(d.p)), ep(ds, d.p), ep(ds2, d.p), d.step),
{
    lemma_dnext(cc, cs, ds, ds2, d);
    let y = ep(ds, d.p);
    let y2 = ep(ds2, d.p);
    let x = ep(ds, other(d.p));
    assert(inv(y) && dir_ok(x, y));
    match d.step {
        Step::Read { id, n } => {
            let r = rx_of(y, id);
            lemma_read_bytes(x, y, id, r.read, n);
            lemma_mark(r.delivered, r.read, n);
            let r2 = Rx { read: r.read + n, delivered: mark(r.delivered, r.read, n), consumed: r.consumed + n, ..r };
            lemma_rx_of_with_rx(y, id, r2, id);
            assert forall|k: nat| r.read <= k < r.read + n implies !r.delivered.contains(k)
                && #[trigger] rx_of(y2, id).delivered.contains(k) by {
                assert(r.data.contains_key(k));
            }
        },
        Step::ReadAny { id, off, n } => {
            let r = rx_of(y, id);
            lemma_read_bytes(x, y, id, off, n);
            lemma_mark(r.delivered, off, n);
            let r2 = Rx { delivered: mark(r.delivered, off, n), consumed: r.consumed + n, ..r };
            lemma_rx_of_with_rx(y, id, r2, id);
            assert forall|k: nat| off <= k < off + n implies !r.delivered.contains(k)
                && #[trigger] rx_of(y2, id).delivered.contains(k) by {
                assert(r.data.contains_key(k));
            }
        },
        _ => {},
    }
}

/// P6 on a behavior: every read hands the application what the peer application wrote at those offsets.
pub proof fn theorem_p6(cc: Config, cs: Config, b: Seq<DState>, steps: Seq<DStep>, i: int)
    requires is_behavior(cc, cs, b, steps), 0 <= i < steps.len(),
    ensures p6_read(ep(b[i], other(steps[i].p)), ep(b[i], steps[i].p), ep(b[i + 1], steps[i].p), steps[i].step),
{
    lemma_behavior_dinv(cc, cs, b, steps, i);
    assert(next(cc, cs, b[i], b[i + 1], steps[i]));
    theorem_p6_step(cc, cs, b[i], b[i + 1], steps[i]);
}

/// P6's "once": two reads of one stream at one endpoint never deliver the same offset.
pub proof fn theorem_p6_once(cc: Config, cs: Config, b: Seq<DState>, steps: Seq<DStep>, i: int, j: int, id: Sid,
    o1: nat, n1: nat, o2: nat, n2: nat, k: nat)
    requires
        is_behavior(cc, cs, b, steps), 0 <= i < j < steps.len(), steps[i].p == steps[j].p,
        read_of(ep(b[i], steps[i].p), steps[i].step) == Some((id, o1, n1)),
        read_of(ep(b[j], steps[j].p), steps[j].step) == Some((id, o2, n2)),
    ensures !(o1 <= k < o1 + n1 && o2 <= k < o2 + n2),
{
    let p = steps[i].p;
    theorem_p6(cc, cs, b, steps, i);
    theorem_p6(cc, cs, b, steps, j);
    lemma_kept_run(cc, cs, b, steps, p, i, i + 1);
    lemma_kept_run(cc, cs, b, steps, p, i + 1, j);
    if o1 <= k < o1 + n1 && o2 <= k < o2 + n2 {
        let y = ep(b[i], p);
        assert(rx_live(y, id));
        assert(rx_kept_at(y, ep(b[i + 1], p), id));
        assert(rx_of(ep(b[i + 1], p), id).delivered.contains(k));
        assert(rx_kept_at(ep(b[i + 1], p), ep(b[j], p), id));
        assert(rx_of(ep(b[j], p), id).delivered.contains(k));
        // the second read's guard: k was not delivered before it
        assert(rx_of(ep(b[j + 1], p), id).delivered.contains(k));
        assert(!rx_of(ep(b[j], p), id).delivered.contains(k));
    }
}


// ---- [Q4b] premise D14 for a peer that follows the spec

/// Every STREAM frame in flight to `y` agrees with what `y` stored for its stream, as the frame opens it, for any
/// configuration. This is the port's premise D14 (`peer_bytes_ok`, `state.rs`): RFC 9000 §2.2's "the data at a given
/// offset MUST NOT change", which a peer that follows the spec keeps.
pub proof fn theorem_d14(ds: DState, p: Side, c: Config, id: Sid, off: nat, data: Seq<u8>, fin: bool)
    requires dinv(ds), ds.net.contains(Packet { src: other(p), frame: Frame::Stream { id, off, data, fin } }),
    ensures bytes_agree(off, data, rx_of(open_remote(c, ep(ds, p), id), id).data),
{
    let y = ep(ds, p);
    let x = ep(ds, other(p));
    assert(inv(y) && dir_ok(x, y) && ids_ok(x, y) && x.me == other(y.me));
    let f = Frame::Stream { id, off, data, fin };
    assert(pkt_ok(x, f));
    let y1 = open_remote(c, y, id);
    let m = rx_of(y1, id).data;
    if opened(y, id) {
        assert(y1 == y);
        assert(data_from(x, id, m));
        let out = tx_of(x, id).out;
        assert forall|k: nat| off <= k < off + data.len() && #[trigger] m.contains_key(k) implies m[k] == data[k - off] by {
            assert(data[k - off] == out.subrange(off as int, (off + data.len()) as int)[k - off]);
        }
    } else {
        // not one of `y`'s own streams (`ids_ok`): a peer stream the frame opens, fresh
        assert(id.initiator != y.me);
        let i = id.index as int;
        match id.dir {
            Dir::Bi => assert(y1.rx_rb[i] == fresh_rx(c.rx_init_remote_bi)),
            Dir::Uni => assert(y1.rx_ru[i] == fresh_rx(c.rx_init_remote_uni)),
        }
        assert(m == Map::<nat, u8>::empty());
    }
}

} // verus!
