//! Proof-only integration of physical socket I/O with the independent model.
//! This module is included by the refinement root, not the native port driver.
//! Network processing does not universally refine RFC 9293: the witnesses below
//! retain the source behavior and expose the failing obligations.
use vstd::prelude::*;
use crate::protocol::Smoltcp::{socket as model, types as mt, safety, trans};
use crate::ports::smoltcp::{socket::{Socket, IoError, Reply}, types as pt, ring::Ring};

verus! {

pub open spec fn state(s: pt::TcpState) -> mt::TcpState {
    match s {
        pt::TcpState::Closed => mt::TcpState::Closed,
        pt::TcpState::Listen => mt::TcpState::Listen,
        pt::TcpState::SynSent => mt::TcpState::SynSent,
        pt::TcpState::SynReceived => mt::TcpState::SynReceived,
        pt::TcpState::Established => mt::TcpState::Established,
        pt::TcpState::FinWait1 => mt::TcpState::FinWait1,
        pt::TcpState::FinWait2 => mt::TcpState::FinWait2,
        pt::TcpState::CloseWait => mt::TcpState::CloseWait,
        pt::TcpState::LastAck => mt::TcpState::LastAck,
        pt::TcpState::Closing => mt::TcpState::Closing,
        pt::TcpState::TimeWait => mt::TcpState::TimeWait,
    }
}

pub open spec fn endpoint(e: pt::Endpoint) -> mt::Endpoint {
    mt::Endpoint { addr: e.addr, port: e.port }
}

pub open spec fn tuple(t: Option<pt::Tuple>) -> Option<mt::Tuple> {
    match t {
        None => None,
        Some(t) => Some(mt::Tuple { local: endpoint(t.local), remote: endpoint(t.remote) }),
    }
}

/// Relates real allocated bytes and sequence cursors; no post-state or output
/// is supplied by the model. Consumed history remains in the model's map.
pub open spec fn represents(c: &Socket, m: model::Socket) -> bool {
    &&& c.valid()
    &&& state(c.state) == m.state
    &&& tuple(c.tuple) == m.tuple
    &&& c.local_seq_no == m.snd_una
    &&& c.remote_last_seq == m.snd_nxt
    &&& c.remote_win_len == m.snd_wnd
    &&& c.remote_last_ack == m.rcv_adv_anchor
    &&& c.remote_last_win == m.rcv_adv_win
    &&& c.rx.bytes.len() == m.rcv_capacity
    &&& c.rx.len == m.rx_len
    &&& c.rx_fin_received == m.rcv_fin
    &&& m.rcv_irs.is_some()
    &&& c.remote_seq_no as int == (m.rcv_irs.unwrap() as int + m.rcv_read as int
        + if m.rcv_fin { 1int } else { 0int }) % pt::SEQ_SPACE as int
    &&& c.rx.view() == safety::delivered_spec(m, m.rx_len)
    &&& m.tx_buf_start <= m.tx_all.len()
    &&& c.tx.view() == m.tx_all.skip(m.tx_buf_start as int)
}

pub enum IoEvent {
    Send { bytes: Seq<u8> },
    Read { len: nat, bytes: Seq<u8> },
}

pub open spec fn io_admissible(m: model::Socket, e: IoEvent) -> bool {
    match e {
        IoEvent::Send { bytes } => m.state == mt::TcpState::Established
            || m.state == mt::TcpState::CloseWait,
        IoEvent::Read { len, bytes } => len <= m.rx_len
            && bytes == safety::delivered_spec(m, len),
    }
}

pub open spec fn io_next(m: model::Socket, e: IoEvent) -> model::Socket {
    match e {
        IoEvent::Send { bytes } => model::Socket { tx_all: m.tx_all + bytes, ..m },
        IoEvent::Read { len, bytes } => safety::recv_spec(m, len).socket,
    }
}

pub open spec fn io_replay(initial: model::Socket, log: Seq<IoEvent>, n: nat) -> model::Socket
    decreases n,
{
    if n == 0 { initial }
    else { io_next(io_replay(initial, log, (n - 1) as nat), log[n - 1]) }
}

pub closed spec fn io_log_wf(initial: model::Socket, log: Seq<IoEvent>) -> bool {
    forall |i: int| 0 <= i < log.len()
        ==> io_admissible(io_replay(initial, log, i as nat), log[i])
}

pub proof fn empty_io_log_wf(initial: model::Socket)
    ensures io_log_wf(initial, Seq::empty()),
        io_replay(initial, Seq::empty(), 0) == initial,
{
    reveal(io_log_wf);
}

proof fn unchanged_prefix(initial: model::Socket, log: Seq<IoEvent>, e: IoEvent, n: nat)
    requires n <= log.len(),
    ensures io_replay(initial, log.push(e), n) == io_replay(initial, log, n),
    decreases n,
{
    if n > 0 { unchanged_prefix(initial, log, e, (n - 1) as nat); }
}

proof fn append_legal(initial: model::Socket, log: Seq<IoEvent>, e: IoEvent)
    requires io_log_wf(initial, log), io_admissible(io_replay(initial, log, log.len() as nat), e),
    ensures io_log_wf(initial, log.push(e)),
        io_replay(initial, log.push(e), log.len() as nat + 1)
            == io_next(io_replay(initial, log, log.len() as nat), e),
{
    reveal(io_log_wf);
    unchanged_prefix(initial, log, e, log.len() as nat);
    assert forall |i: int| 0 <= i < log.push(e).len()
        implies io_admissible(io_replay(initial, log.push(e), i as nat), log.push(e)[i]) by {
        unchanged_prefix(initial, log, e, i as nat);
        if i < log.len() { assert(io_admissible(io_replay(initial, log, i as nat), log[i])); }
        else { assert(i == log.len()); }
    };
}

proof fn append_and_skip(old: Seq<u8>, bytes: Seq<u8>, start: nat)
    requires start <= old.len(),
    ensures (old + bytes).skip(start as int) == old.skip(start as int) + bytes,
{
    assert((old + bytes).skip(start as int) =~= old.skip(start as int) + bytes);
}

proof fn ring_image_view(a: &Ring, b: &Ring)
    requires a.image() == b.image(),
    ensures a.view() == b.view(),
{
    assert(a.view() =~= b.view());
}

proof fn record_io(initial: model::Socket, before: model::Socket,
    log: Seq<IoEvent>, e: IoEvent) -> (result: (model::Socket, Seq<IoEvent>))
    requires io_log_wf(initial, log),
        before == io_replay(initial, log, log.len() as nat), io_admissible(before, e),
    ensures io_log_wf(initial, result.1),
        result.0 == io_replay(initial, result.1, result.1.len() as nat),
        result.0 == io_next(before, e), result.1 == log.push(e),
{
    append_legal(initial, log, e);
    (io_next(before, e), log.push(e))
}

/// Erased instrumentation only. The real handler chooses the accepted prefix,
/// then the log records exactly that prefix; errors stutter.
#[verifier::rlimit(20)]
pub fn send(c: &mut Socket, data: &Vec<u8>, initial: Ghost<model::Socket>,
    m: &mut Ghost<model::Socket>, log: &mut Ghost<Seq<IoEvent>>) -> (r: Result<usize, IoError>)
    requires represents(old(c), old(m)@), io_log_wf(initial@, old(log)@),
        old(m)@ == io_replay(initial@, old(log)@, old(log)@.len() as nat),
    ensures represents(final(c), final(m)@), io_log_wf(initial@, final(log)@),
        final(m)@ == io_replay(initial@, final(log)@, final(log)@.len() as nat),
        r.is_ok() ==> final(log)@ == old(log)@.push(IoEvent::Send { bytes: data@.take(r.unwrap() as int) }),
        r.is_err() ==> final(log)@ == old(log)@ && final(m)@ == old(m)@,
{
    let ghost before = m@;
    let r = c.send(data);
    proof { ring_image_view(&old(c).rx, &c.rx); }
    if let Ok(n) = r {
        proof {
            let bytes = data@.take(n as int);
            let e = IoEvent::Send { bytes };
            let next = io_next(before, e);
            append_and_skip(before.tx_all, bytes, before.tx_buf_start);
            assert(represents(c, next));
            assert(io_admissible(before, e));
            let (new_model, new_log) = record_io(initial@, before, log@, e);
            *m = Ghost(new_model);
            *log = Ghost(new_log);
            assert(represents(c, m@));
        }
    }
    proof { assert(represents(c, m@)); }
    r
}

/// The returned bytes come from the physical RX ring, not a model echo. FIN
/// contributes one wire sequence slot and zero application bytes.
#[verifier::rlimit(20)]
pub fn recv(c: &mut Socket, out: &mut Vec<u8>, initial: Ghost<model::Socket>,
    m: &mut Ghost<model::Socket>, log: &mut Ghost<Seq<IoEvent>>) -> (r: Result<usize, IoError>)
    requires represents(old(c), old(m)@), io_log_wf(initial@, old(log)@),
        old(m)@ == io_replay(initial@, old(log)@, old(log)@.len() as nat),
    ensures represents(final(c), final(m)@), io_log_wf(initial@, final(log)@),
        final(m)@ == io_replay(initial@, final(log)@, final(log)@.len() as nat),
        r.is_ok() ==> final(log)@ == old(log)@.push(IoEvent::Read {
            len: r.unwrap() as nat, bytes: final(out)@.take(r.unwrap() as int) })
            && final(out)@.take(r.unwrap() as int) == safety::delivered_spec(old(m)@, r.unwrap() as nat),
        r.is_err() ==> final(log)@ == old(log)@ && final(m)@ == old(m)@,
{
    let ghost before = m@;
    let r = c.recv(out);
    proof { ring_image_view(&old(c).tx, &c.tx); }
    if let Ok(n) = r {
        proof {
            let bytes = out@.take(n as int);
            let e = IoEvent::Read { len: n as nat, bytes };
            let next = io_next(before, e);
            assert(bytes =~= safety::delivered_spec(before, n as nat));
            assert(c.rx.view() =~= safety::delivered_spec(next, next.rx_len));
            assert(c.rx.len as int == before.rx_len as int - n as int);
            assert(c.rx.bytes.len() == before.rcv_capacity);
            assert(c.tx.view() == before.tx_all.skip(before.tx_buf_start as int));
            let base = before.rcv_irs.unwrap() as int + before.rcv_read as int
                + if before.rcv_fin { 1int } else { 0int };
            vstd::arithmetic::div_mod::lemma_add_mod_noop(base, n as int, pt::SEQ_SPACE as int);
            assert(n as int % pt::SEQ_SPACE as int == n as int);
            assert(c.remote_seq_no as int == (base + n as int) % pt::SEQ_SPACE as int);
            assert(represents(c, next));
            let (new_model, new_log) = record_io(initial@, before, log@, e);
            *m = Ghost(new_model);
            *log = Ghost(new_log);
            assert(represents(c, m@));
        }
    } else {
        proof {
            ring_image_view(&old(c).rx, &c.rx);
            assert(represents(c, before));
        }
    }
    proof { assert(represents(c, m@)); }
    r
}

/// Connects an actual successful read-return log row to the model's proved
/// peer prefix. The peer relation is established by history::two_endpoint_prefix.
pub proof fn read_prefix(m: model::Socket, peer: Seq<u8>, n: nat, actual: Seq<u8>)
    requires safety::sock_ok(m, peer), n <= m.rx_len,
        actual == safety::delivered_spec(m, n),
    ensures peer.take(m.rcv_read as int) + actual
        == peer.take(m.rcv_read as int + n as int),
{
    crate::protocol::Smoltcp::history::read_append(m, n, peer);
}

pub open spec fn control(c: pt::Control) -> mt::Control {
    match c {
        pt::Control::None => mt::Control::None,
        pt::Control::Psh => mt::Control::Psh,
        pt::Control::Syn => mt::Control::Syn,
        pt::Control::Fin => mt::Control::Fin,
        pt::Control::Rst => mt::Control::Rst,
    }
}

pub open spec fn reply_agrees(actual: Option<Reply>, expected: Seq<model::Reply>) -> bool {
    match actual {
        None => expected.len() == 0,
        Some(r) => expected.len() == 1 && expected[0] == model::Reply {
            seq: r.seq, ack: r.ack, control: control(r.control), window: r.window,
        },
    }
}

pub open spec fn process_refines(c: &Socket, actual: Option<Reply>, expected: model::Effect) -> bool {
    represents(c, expected.socket) && reply_agrees(actual, expected.replies)
}

/// This is the pre-state reached by the native handshake vectors, not an
/// assumption that an incoming packet or its resulting state is RFC-legal.
pub open spec fn witness_state(c: &Socket, m: model::Socket) -> bool {
    &&& represents(c, m)
    &&& c.state == pt::TcpState::Established
    &&& c.tuple == Some(pt::Tuple {
        local: pt::Endpoint { addr: 3232235777, port: 80 },
        remote: pt::Endpoint { addr: 3232235778, port: 40000 },
    })
    &&& c.local_seq_no == 10001
    &&& c.remote_last_ack == Some(20001)
    &&& c.remote_last_win == 64
    &&& c.rx.bytes.len() == 64
    &&& c.challenge_ack_timer == 0
    &&& (c.rtt.timestamp.is_some() ==> c.rtt.timestamp.unwrap().0 <= 20)
    &&& c.keep_alive.is_none()
    &&& m.rcv_irs == Some(20001)
    &&& m.rcv_read == 0
    &&& m.rx_len == 0
    &&& !m.rcv_fin
    &&& m.challenge_ready
}

pub open spec fn witness_packet(c: mt::Control, seq: u64, ack: Option<u64>) -> mt::Segment {
    mt::Segment {
        src: mt::Endpoint { addr: 3232235778, port: 40000 },
        dst: mt::Endpoint { addr: 3232235777, port: 80 },
        seq, ack, control: c, payload: Seq::empty(), window: 64,
        window_scale: None, mss: None,
    }
}

/// A proof about the actual handler's return value, not a fabricated post-state.
pub fn rejects_synchronized_syn(c: &mut Socket, m: Ghost<model::Socket>) -> (r: Option<Reply>)
    requires witness_state(old(c), m@), old(c).tx.len == 0, old(c).remote_last_seq == 10001,
    ensures !process_refines(final(c), r, trans::process_spec(m@,
        witness_packet(mt::Control::Syn, 20001, Some(10001)), false, 0, 0, 10000)),
{
    let seg = pt::Segment { seq: 20001, ack: Some(10001), control: pt::Control::Syn,
        payload: Vec::new(), window: 64, window_scale: None, mss: None, wire_len: 40,
        sack_permitted: false };
    c.process(20, pt::Endpoint { addr: 3232235778, port: 40000 },
        pt::Endpoint { addr: 3232235777, port: 80 }, &seg)
}

pub fn rejects_nonexact_rst(c: &mut Socket, m: Ghost<model::Socket>) -> (r: Option<Reply>)
    requires witness_state(old(c), m@), old(c).tx.len == 0, old(c).remote_last_seq == 10001,
    ensures !process_refines(final(c), r, trans::process_spec(m@,
        witness_packet(mt::Control::Rst, 20002, None), false, 0, 0, 10000)),
{
    let seg = pt::Segment { seq: 20002, ack: None, control: pt::Control::Rst,
        payload: Vec::new(), window: 64, window_scale: None, mss: None, wire_len: 40,
        sack_permitted: false };
    c.process(20, pt::Endpoint { addr: 3232235778, port: 40000 },
        pt::Endpoint { addr: 3232235777, port: 80 }, &seg)
}

pub fn rejects_unsent_ack(c: &mut Socket, m: Ghost<model::Socket>) -> (r: Option<Reply>)
    requires witness_state(old(c), m@), old(c).tx.len == 3, old(c).remote_last_seq == 10001,
    ensures !process_refines(final(c), r, trans::process_spec(m@,
        witness_packet(mt::Control::None, 20001, Some(10004)), false, 0, 0, 10000)),
{
    let seg = pt::Segment { seq: 20001, ack: Some(10004), control: pt::Control::None,
        payload: Vec::new(), window: 64, window_scale: None, mss: None, wire_len: 40,
        sack_permitted: false };
    c.process(20, pt::Endpoint { addr: 3232235778, port: 40000 },
        pt::Endpoint { addr: 3232235777, port: 80 }, &seg)
}

/// Positive sibling of the unsent-ACK finding: the same ACK is legal after
/// dispatch has actually transmitted the queued bytes.
pub fn transmitted_ack_refines(c: &mut Socket, m: Ghost<model::Socket>) -> (r: Option<Reply>)
    requires witness_state(old(c), m@), old(c).tx.len == 3, old(c).remote_last_seq == 10004,
    ensures process_refines(final(c), r, trans::process_spec(m@,
        witness_packet(mt::Control::None, 20001, Some(10004)), false, 0, m@.rcv_holes, 10000)),
{
    let seg = pt::Segment { seq: 20001, ack: Some(10004), control: pt::Control::None,
        payload: Vec::new(), window: 64, window_scale: None, mss: None, wire_len: 40,
        sack_permitted: false };
    let ghost expected = trans::process_spec(m@,
        witness_packet(mt::Control::None, 20001, Some(10004)), false, 0, m@.rcv_holes, 10000);
    proof {
        assert(m@.state == mt::TcpState::Established);
        assert(m@.snd_una == 10001 && m@.snd_nxt == 10004);
        assert(c.tx.view().len() == 3);
        assert(m@.tx_all.skip(m@.tx_buf_start as int).len() == 3);
        assert(m@.tx_all.skip(m@.tx_buf_start as int).len() == m@.tx_all.len() - m@.tx_buf_start);
        assert(trans::tx_buf_len(m@) == 3);
        assert(expected.socket == model::Socket {
            snd_una: 10004, snd_wnd: 64, tx_buf_start: m@.tx_buf_start + 3, ..m@ });
        assert(expected.replies == Seq::<model::Reply>::empty());
    }
    let r = c.process(20, pt::Endpoint { addr: 3232235778, port: 40000 },
        pt::Endpoint { addr: 3232235777, port: 80 }, &seg);
    proof {
        ring_image_view(&old(c).rx, &c.rx);
        assert(c.tx.view().len() == 0);
        assert(c.tx.view() =~= expected.socket.tx_all.skip(expected.socket.tx_buf_start as int));
        assert(c.remote_win_len == 64);
        assert(represents(c, expected.socket));
        assert(process_refines(c, r, expected));
    }
    r
}

pub open spec fn decoded(src: pt::Endpoint, dst: pt::Endpoint, seg: &pt::Segment) -> mt::Segment {
    mt::Segment { src: endpoint(src), dst: endpoint(dst), seq: seg.seq, ack: seg.ack,
        control: control(seg.control), payload: seg.payload@, window: seg.window,
        window_scale: seg.window_scale, mss: seg.mss }
}

/// Positive packet-data cell. Bytes are written by the real port, then related
/// to the model's map insertion; no executable model supplies the RX contents.
pub fn in_order_data_refines(c: &mut Socket, m: Ghost<model::Socket>, seg: &pt::Segment) -> (r: Option<Reply>)
    requires witness_state(old(c), m@), old(c).tx.len == 0, old(c).remote_last_seq == 10001,
        old(c).assembler.len == 0, seg.seq == 20001, seg.ack == Some(10001),
        seg.control == pt::Control::None || seg.control == pt::Control::Psh,
        0 < seg.payload.len() <= 64, seg.window == 64, seg.window_scale.is_none(),
    ensures process_refines(final(c), r, trans::process_spec(m@, decoded(
        pt::Endpoint { addr: 3232235778, port: 40000 }, pt::Endpoint { addr: 3232235777, port: 80 }, seg),
        false, seg.payload.len() as nat, 0, 10000)),
{
    let src = pt::Endpoint { addr: 3232235778, port: 40000 };
    let dst = pt::Endpoint { addr: 3232235777, port: 80 };
    let ghost expected = trans::process_spec(m@, decoded(src, dst, seg),
        false, seg.payload.len() as nat, 0, 10000);
    proof {
        assert(m@.state == mt::TcpState::Established);
        assert(model::rcv_nxt(m@) == 0);
        assert(model::acceptable_spec(m@, decoded(src, dst, seg)));
        assert(trans::gate_spec(m@, decoded(src, dst, seg)) == trans::Gate::Proceed);
        assert(expected.socket.rx_len == seg.payload.len());
        assert(expected.socket.rcv_read == 0);
        assert(c.tx.view().len() == 0);
        assert(m@.tx_all.skip(m@.tx_buf_start as int).len() == 0);
        assert(trans::trimmed_payload(m@, decoded(src, dst, seg), 0, seg.payload.len() as nat) =~= seg.payload@);
        assert(expected.socket.rcv_data == trans::put_seq(m@.rcv_data, seg.payload@, 0, seg.payload.len() as nat));
    }
    proof { assert(c.rx.view().len() == 0); assert(c.rx.view() =~= Seq::<u8>::empty()); }
    let r = c.process(20, src, dst, seg);
    proof {
        trans::put_seq_useful(m@.rcv_data, seg.payload@, 0, seg.payload.len() as nat);
        assert(safety::delivered_spec(expected.socket, expected.socket.rx_len) =~= seg.payload@);
        assert(c.rx.view() =~= seg.payload@);
        assert(c.tx.view().len() == 0);
        ring_image_view(&old(c).tx, &c.tx);
        assert(c.tx.view() =~= expected.socket.tx_all.skip(expected.socket.tx_buf_start as int));
        assert(c.remote_win_len == 64);
        assert(represents(c, expected.socket));
        assert(reply_agrees(r, expected.replies));
        assert(process_refines(c, r, expected));
    }
    r
}

/// The native FIN vector reaches CLOSE-WAIT with an empty RX queue. A further
/// data packet is buffered by the source; RFC 9293 says to ignore its text.
pub fn rejects_post_fin_text(c: &mut Socket, m: Ghost<model::Socket>, seg: &pt::Segment) -> (r: Option<Reply>)
    requires represents(old(c), m@), old(c).state == pt::TcpState::CloseWait,
        old(c).tuple == Some(pt::Tuple {
            local: pt::Endpoint { addr: 3232235777, port: 80 },
            remote: pt::Endpoint { addr: 3232235778, port: 40000 } }),
        old(c).local_seq_no == 10001, old(c).remote_last_seq == 10001,
        old(c).remote_last_ack == Some(20002), old(c).remote_last_win == 64,
        old(c).rx.bytes.len() == 64, old(c).tx.len == 0, old(c).assembler.len == 0,
        old(c).rtt.timestamp.is_none(), old(c).keep_alive.is_none(),
        m@.rcv_irs == Some(20001), m@.rcv_read == 0, m@.rx_len == 0, m@.rcv_fin,
        seg.seq == 20002, seg.ack == Some(10001), seg.control == pt::Control::None,
        0 < seg.payload.len() <= 64, seg.window == 64, seg.window_scale.is_none(),
    ensures !process_refines(final(c), r, trans::process_spec(m@, decoded(
        pt::Endpoint { addr: 3232235778, port: 40000 }, pt::Endpoint { addr: 3232235777, port: 80 }, seg),
        false, seg.payload.len() as nat, 0, 10000)),
{
    c.process(20, pt::Endpoint { addr: 3232235778, port: 40000 },
        pt::Endpoint { addr: 3232235777, port: 80 }, seg)
}

} // verus!
