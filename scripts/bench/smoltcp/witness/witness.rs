//! N5 witnesses for the smoltcp candidates of docs/ghost-log/smoltcp/failure-log.md.
//!
//! Compiled as a test-only child module of an UNMODIFIED `src/socket/tcp.rs` (see run.sh). Each test
//! drives the socket only through its public calls (`listen`, `connect`, `send_slice`, `recv_slice`,
//! `close`, the setters) and through `process`/`dispatch`/`poll_at`, the interface's entry points,
//! with segments a peer could send. No internal field is written. A test passes when the flagged
//! behaviour happens; it prints one `WITNESS` line with what it observed.
use super::*;
use crate::wire::{IpRepr, Ipv4Address, Ipv4Repr};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::vec;
use std::vec::Vec;

const LA: Ipv4Address = Ipv4Address::new(192, 168, 1, 1);
const RA: Ipv4Address = Ipv4Address::new(192, 168, 1, 2);
const LP: u16 = 80;
const RP: u16 = 49500;

#[derive(Debug, Clone, PartialEq)]
struct Out {
    control: TcpControl,
    seq: TcpSeqNumber,
    ack: Option<TcpSeqNumber>,
    win: u16,
    payload: Vec<u8>,
}

impl Out {
    fn of(t: &TcpRepr) -> Out {
        Out { control: t.control, seq: t.seq_number, ack: t.ack_number, win: t.window_len, payload: t.payload.to_vec() }
    }
}

struct W {
    s: Socket<'static>,
    cx: Context,
}

impl W {
    fn new(tx: usize, rx: usize) -> W {
        let (iface, _, _) = crate::tests::setup(crate::phy::Medium::Ip);
        let mut s = Socket::new(SocketBuffer::new(vec![0; rx]), SocketBuffer::new(vec![0; tx]));
        s.set_ack_delay(None);
        W { s, cx: iface.inner }
    }

    fn at(&mut self, ms: i64) {
        self.cx.set_now(Instant::from_millis(ms));
    }

    /// The peer's segment arrives (the interface checked `accepts`).
    fn feed(&mut self, ms: i64, r: TcpRepr) -> Option<Out> {
        self.at(ms);
        let ip = IpRepr::Ipv4(Ipv4Repr {
            src_addr: RA,
            dst_addr: LA,
            next_header: IpProtocol::Tcp,
            payload_len: r.buffer_len(),
            hop_limit: 64,
        });
        assert!(self.s.accepts(&mut self.cx, &ip, &r), "segment not accepted");
        self.s.process(&mut self.cx, &ip, &r).map(|(_, t)| Out::of(&t))
    }

    /// The interface polls the socket for egress; the device takes the packet.
    fn poll(&mut self, ms: i64) -> Option<Out> {
        self.at(ms);
        let mut got = None;
        let _: Result<(), ()> = self.s.dispatch(&mut self.cx, |_, _, (_, t)| {
            got = Some(Out::of(&t));
            Ok(())
        });
        got
    }

    /// As `poll`, but the device refuses the packet (a full queue, a neighbour not yet resolved).
    fn poll_refused(&mut self, ms: i64) -> Option<Out> {
        self.at(ms);
        let mut got = None;
        let _: Result<(), ()> = self.s.dispatch(&mut self.cx, |_, _, (_, t)| {
            got = Some(Out::of(&t));
            Err(())
        });
        got
    }
}

fn seg(control: TcpControl, seq: i32, ack: Option<i32>, win: u16, payload: &[u8]) -> TcpRepr<'static> {
    TcpRepr {
        src_port: RP,
        dst_port: LP,
        control,
        seq_number: TcpSeqNumber(seq),
        ack_number: ack.map(TcpSeqNumber),
        window_len: win,
        window_scale: None,
        max_seg_size: None,
        sack_permitted: false,
        sack_ranges: [None, None, None],
        timestamp: None,
        payload: Vec::leak(payload.to_vec()),
    }
}

const PEER_ISN: i32 = 5000;

/// A server socket in ESTABLISHED with `tx`/`rx` buffers: LISTEN, the peer's SYN, our SYN|ACK, the
/// peer's ACK. Returns the socket and our ISN.
fn established(tx: usize, rx: usize, peer_win: u16) -> (W, i32) {
    let mut w = W::new(tx, rx);
    w.s.listen(LP).unwrap();
    w.feed(0, seg(TcpControl::Syn, PEER_ISN, None, peer_win, &[]));
    let synack = w.poll(0).expect("SYN|ACK");
    assert_eq!(synack.control, TcpControl::Syn);
    let iss = synack.seq.0;
    w.feed(0, seg(TcpControl::None, PEER_ISN + 1, Some(iss + 1), peer_win, &[]));
    assert_eq!(w.s.state(), State::Established);
    (w, iss)
}

// ------------------------------------------------------------------------------------------------
// TCP-05 (failure-log #5): after a SYN|ACK, the window checked is our SYN's *unscaled* window read
// with the scale, up to twice the receive buffer. Text past the buffer is accepted.
#[test]
fn witness_tcp05_synack_window_doubled() {
    let mut w = W::new(64, 100_000); // > 65535: window shift 1
    w.s.connect(&mut w.cx, (RA, RP), (LA, LP)).unwrap();
    let syn = w.poll(0).expect("SYN");
    let mut synack = seg(TcpControl::Syn, PEER_ISN, Some(syn.seq.0 + 1), 1000, &[]);
    synack.window_scale = Some(0);
    w.feed(0, synack);
    assert_eq!(w.s.state(), State::Established);
    // Before our first ACK goes out, the peer sends 2000 octets at offset 99000 (inside 65535 << 1).
    let data = vec![7u8; 2000];
    let r = catch_unwind(AssertUnwindSafe(|| {
        w.feed(0, seg(TcpControl::None, PEER_ISN + 1 + 99_000, Some(syn.seq.0 + 1), 1000, &data))
    }));
    println!("WITNESS TCP-05: text at 99000..101000 into a 100000-octet buffer: panicked = {}", r.is_err());
    // a debug build stops at `debug_assert!(len_written == payload_len)`; a release build records the
    // unwritten text and panics later, once the hole is filled (`witness_tcp05_release_fill_panics`)
    assert_eq!(r.is_err(), cfg!(debug_assertions));
}

// ------------------------------------------------------------------------------------------------
// TCP-06 (failure-log #6): simultaneous open before our SYN went out. The window relation is broken
// (last_ack = the peer's ISN, last_win = 0) and `poll_at` panics in `last_scaled_window`.
#[test]
fn witness_tcp06_simultaneous_open_poll_at_panics() {
    let mut w = W::new(64, 64);
    w.s.connect(&mut w.cx, (RA, RP), (LA, LP)).unwrap();
    // The peer's SYN arrives in the same poll cycle, before our egress.
    w.feed(0, seg(TcpControl::Syn, PEER_ISN, None, 1000, &[]));
    assert_eq!(w.s.state(), State::SynReceived);
    let r = catch_unwind(AssertUnwindSafe(|| w.s.poll_at(&mut w.cx)));
    println!("WITNESS TCP-06: poll_at after a SYN in SYN-SENT: panicked = {}", r.is_err());
    assert!(r.is_err(), "expected poll_at to panic (sequence number underflow)");
}

// ------------------------------------------------------------------------------------------------
// TCP-07 (failure-log #7): an RST in SYN-RECEIVED returns to LISTEN keeping the old window record;
// a new SYN far from the old one. Probe whether `poll_at` (or `dispatch`) reaches the broken relation.
#[test]
fn witness_tcp07_relisten_stale_window() {
    let mut w = W::new(64, 64);
    w.s.listen(LP).unwrap();
    w.feed(0, seg(TcpControl::Syn, PEER_ISN, None, 1000, &[]));
    let synack = w.poll(0).expect("SYN|ACK");
    w.feed(0, seg(TcpControl::Rst, PEER_ISN + 1, None, 0, &[]));
    assert_eq!(w.s.state(), State::Listen);
    let isn2 = PEER_ISN + 1 + 64 + 1000; // RCV.NXT past the old right edge
    w.feed(0, seg(TcpControl::Syn, isn2, None, 1000, &[]));
    assert_eq!(w.s.state(), State::SynReceived);
    let p = catch_unwind(AssertUnwindSafe(|| w.s.poll_at(&mut w.cx)));
    let d = catch_unwind(AssertUnwindSafe(|| w.poll(0)));
    println!(
        "WITNESS TCP-07: after RST+SYN in LISTEN: poll_at panicked = {}, dispatch panicked = {} (first SYN|ACK seq {})",
        p.is_err(), d.is_err(), synack.seq.0
    );
}

// ------------------------------------------------------------------------------------------------
// TCP-08 (failure-log #8): a bare FIN on a zero window is taken (RFC 9293 §3.10.7.4: not acceptable).
#[test]
fn witness_tcp08_fin_on_zero_window() {
    let (mut w, iss) = established(64, 64, 1000);
    let fill = vec![1u8; 64];
    w.feed(0, seg(TcpControl::None, PEER_ISN + 1, Some(iss + 1), 1000, &fill));
    let ack = w.poll(0).expect("ACK");
    println!("ack window after filling: {}", ack.win);
    w.feed(0, seg(TcpControl::Fin, PEER_ISN + 1 + 64, Some(iss + 1), 1000, &[]));
    println!("WITNESS TCP-08: FIN at RCV.NXT on a zero window (advertised {}): state = {}", ack.win, w.s.state());
    assert_eq!(ack.win, 0);
    assert_eq!(w.s.state(), State::CloseWait);
}

// ------------------------------------------------------------------------------------------------
// TCP-09 (failure-log #15): a FIN whose text the window cuts is taken; the stream ends early.
#[test]
fn witness_tcp09_fin_with_cut_text_truncates() {
    let (mut w, iss) = established(64, 64, 1000);
    let text: Vec<u8> = (0..100u8).collect(); // 100 octets + FIN; window 64
    let reply = w.feed(0, seg(TcpControl::Fin, PEER_ISN + 1, Some(iss + 1), 1000, &text));
    let reply = reply.or_else(|| w.poll(0));
    let mut buf = [0u8; 200];
    let n = w.s.recv_slice(&mut buf).unwrap_or(0);
    let eof = matches!(w.s.recv_slice(&mut buf), Err(RecvError::Finished));
    println!(
        "WITNESS TCP-09: sent 100 octets + FIN into a 64-octet window: state = {}, application read {} octets, then EOF = {}, ACK = {:?} (peer's FIN at {})",
        w.s.state(), n, eof, reply.as_ref().and_then(|r| r.ack).map(|a| a.0 - PEER_ISN), 101
    );
    assert_eq!(w.s.state(), State::CloseWait);
    assert!(n < 100 && eof);
}

// ------------------------------------------------------------------------------------------------
// TCP-10 (failure-log #10): `close()` in SYN-RECEIVED before the SYN|ACK went out: the FIN goes out
// on the ISN, without a SYN; the SYN|ACK is never sent.
#[test]
fn witness_tcp10a_fin_on_isn() {
    let mut w = W::new(64, 64);
    w.s.listen(LP).unwrap();
    w.feed(0, seg(TcpControl::Syn, PEER_ISN, None, 1000, &[]));
    w.s.close();
    assert_eq!(w.s.state(), State::FinWait1);
    let mut outs = Vec::new();
    for t in 0..5 {
        if let Some(o) = w.poll(t * 1000) { outs.push(o); }
    }
    let first = outs.first().cloned().expect("a segment");
    println!(
        "WITNESS TCP-10a: close() in SYN-RECEIVED, then polls: {:?}",
        outs.iter().map(|o| (o.control, o.seq.0, o.ack.map(|a| a.0))).collect::<Vec<_>>()
    );
    assert_eq!(first.control, TcpControl::Fin);
    assert!(outs.iter().all(|o| o.control != TcpControl::Syn), "no SYN|ACK is ever sent");
}

// TCP-10, receive side: `close()` after the SYN|ACK went out; the ACK of the SYN is read as the ACK
// of the FIN, the socket moves to FIN-WAIT-2 and its FIN is never sent.
#[test]
fn witness_tcp10b_syn_ack_read_as_fin_ack() {
    let mut w = W::new(64, 64);
    w.s.listen(LP).unwrap();
    w.feed(0, seg(TcpControl::Syn, PEER_ISN, None, 1000, &[]));
    let synack = w.poll(0).expect("SYN|ACK");
    w.s.close();
    assert_eq!(w.s.state(), State::FinWait1);
    // The peer acknowledges our SYN (and nothing else).
    w.feed(0, seg(TcpControl::None, PEER_ISN + 1, Some(synack.seq.0 + 1), 1000, &[]));
    let state = w.s.state();
    let mut fins = 0;
    for t in 1..20 {
        if let Some(o) = w.poll(t * 1000) { if o.control == TcpControl::Fin { fins += 1; } }
    }
    println!("WITNESS TCP-10b: ACK of the SYN in FIN-WAIT-1: state = {}, FINs sent afterwards = {}", state, fins);
    assert_eq!(state, State::FinWait2);
    assert_eq!(fins, 0);
}

// ------------------------------------------------------------------------------------------------
// TCP-11 (failure-log #11): a fast retransmission sends up to an MSS from SND.UNA, past the window.
#[test]
fn witness_tcp11_fast_retransmit_past_window() {
    let (mut w, iss) = established(4096, 64, 100); // the peer's window: 100 octets
    let data = vec![3u8; 1000];
    assert_eq!(w.s.send_slice(&data).unwrap(), 1000);
    let first = w.poll(0).expect("data");
    let sent = first.payload.len();
    // Three duplicate ACKs of SND.UNA (after one that records it), window unchanged.
    for _ in 0..4 {
        w.feed(0, seg(TcpControl::None, PEER_ISN + 1, Some(iss + 1), 100, &[]));
    }
    let rtx = w.poll(0).expect("fast retransmission");
    println!(
        "WITNESS TCP-11: window 100, first segment {} octets; fast retransmission {} octets from SND.UNA (seq offset {})",
        sent, rtx.payload.len(), rtx.seq.0 - (iss + 1)
    );
    assert_eq!(sent, 100);
    assert!(rtx.payload.len() > 101, "new text past the window (and the 1-octet probe allowance)");
}

// ------------------------------------------------------------------------------------------------
// TCP-12 (failure-log #12): a keep-alive with text in flight puts a zero octet on the sequence number
// of an unacknowledged byte. The timer is idle with text in flight after a fast retransmission the
// device refused.
#[test]
fn witness_tcp12_keepalive_over_unacked_byte() {
    let (mut w, iss) = established(4096, 64, 1000);
    w.s.set_keep_alive(Some(Duration::from_secs(1)));
    let data = vec![9u8; 50];
    w.s.send_slice(&data).unwrap();
    let first = w.poll(0).expect("data");
    assert_eq!(first.payload.len(), 50);
    for _ in 0..4 {
        w.feed(10, seg(TcpControl::None, PEER_ISN + 1, Some(iss + 1), 1000, &[]));
    }
    let refused = w.poll_refused(20);
    println!("fast retransmission refused by the device: {:?}", refused.map(|o| o.payload.len()));
    let mut ka = None;
    for t in 21..5000 {
        if let Some(o) = w.poll(t) { ka = Some((t, o)); break; }
    }
    let (t, ka) = ka.expect("a segment");
    let off = ka.seq.0 - (iss + 1);
    println!(
        "WITNESS TCP-12: at t={}ms the socket sends {:?} at seq offset {} with payload {:?} (bytes 0..50 unacknowledged, byte {} is 9)",
        t, ka.control, off, ka.payload, off
    );
    assert_eq!(ka.payload, vec![0u8]);
    assert!(off >= 0 && off < 50, "the garbage octet sits on an unacknowledged byte");
}

// ------------------------------------------------------------------------------------------------
// TCP-13 (failure-log #13 = first cut #3): an ACK of queued but never-sent text is taken; the text is
// dequeued as delivered.
#[test]
fn witness_tcp13_ack_of_unsent_data() {
    let (mut w, iss) = established(4096, 64, 1000);
    w.s.send_slice(&[5u8; 100]).unwrap();
    // Nothing was sent; the peer acknowledges all 100 octets.
    w.feed(0, seg(TcpControl::None, PEER_ISN + 1, Some(iss + 1 + 100), 1000, &[]));
    let queued = w.s.send_queue();
    let after = w.poll(0);
    println!(
        "WITNESS TCP-13: 100 octets queued, none sent, ACK of all 100: send queue now {}, next segment {:?}",
        queued, after.map(|o| o.payload.len())
    );
    assert_eq!(queued, 0);
}

// ------------------------------------------------------------------------------------------------
// TCP-14 (failure-log #14 = first cut #4): text after the peer's FIN is stored and read.
#[test]
fn witness_tcp14_text_after_fin() {
    let (mut w, iss) = established(64, 64, 1000);
    w.feed(0, seg(TcpControl::Fin, PEER_ISN + 1, Some(iss + 1), 1000, &[]));
    assert_eq!(w.s.state(), State::CloseWait);
    w.feed(0, seg(TcpControl::None, PEER_ISN + 2, Some(iss + 1), 1000, b"after"));
    let mut buf = [0u8; 16];
    let r = w.s.recv_slice(&mut buf);
    println!("WITNESS TCP-14: text after the peer's FIN: recv_slice = {:?}, bytes {:?}", r, r.as_ref().ok().map(|&n| &buf[..n]));
    assert_eq!(r, Ok(5));
}

// ------------------------------------------------------------------------------------------------
// P4 / NG-tw (failure-log #9): TIME-WAIT ends 10 s after the peer's FIN arrived, whenever the ACK of
// that FIN actually went out.
#[test]
fn witness_p4_timewait_from_fin_not_last_ack() {
    let (mut w, iss) = established(64, 64, 1000);
    w.s.close();
    let fin = w.poll(0).expect("FIN");
    assert_eq!(fin.control, TcpControl::Fin);
    w.feed(0, seg(TcpControl::None, PEER_ISN + 1, Some(iss + 2), 1000, &[]));
    assert_eq!(w.s.state(), State::FinWait2);
    // The peer's FIN arrives at t = 0; the egress poll that sends its ACK runs late, at t = 9.5 s.
    w.feed(0, seg(TcpControl::Fin, PEER_ISN + 1, Some(iss + 2), 1000, &[]));
    assert_eq!(w.s.state(), State::TimeWait);
    let ack = w.poll(9_500).expect("ACK of the FIN");
    let mut closed_at = None;
    for t in (9_600..=20_000).step_by(100) {
        w.poll(t);
        if w.s.state() == State::Closed { closed_at = Some(t); break; }
    }
    println!(
        "WITNESS P4: FIN in at 0 ms, its ACK ({:?}) out at 9500 ms, CLOSED at {:?} ms: {:?} ms of quiet after the last emission",
        ack.control, closed_at, closed_at.map(|c| c - 9_500)
    );
    assert!(closed_at.unwrap() - 9_500 < 1_000);
}

// TCP-05 in a release build (no `debug_assert!`): the text past the buffer is recorded in the
// reassembler but not written; once the hole before it is filled, `enqueue_unallocated`'s `assert!`
// fires. Run with `--release`.
#[test]
fn witness_tcp05_release_fill_panics() {
    let mut w = W::new(64, 100_000);
    w.s.connect(&mut w.cx, (RA, RP), (LA, LP)).unwrap();
    let syn = w.poll(0).expect("SYN");
    let mut synack = seg(TcpControl::Syn, PEER_ISN, Some(syn.seq.0 + 1), 1000, &[]);
    synack.window_scale = Some(0);
    w.feed(0, synack);
    let a = Some(syn.seq.0 + 1);
    let r = catch_unwind(AssertUnwindSafe(|| {
        w.feed(0, seg(TcpControl::None, PEER_ISN + 1 + 99_000, a, 1000, &vec![7u8; 2000]));
        w.feed(0, seg(TcpControl::None, PEER_ISN + 1, a, 1000, &vec![1u8; 60_000]));
        w.feed(0, seg(TcpControl::None, PEER_ISN + 1 + 60_000, a, 1000, &vec![2u8; 39_000]));
    }));
    println!("WITNESS TCP-05 (fill, debug_assertions = {}): panicked = {}", cfg!(debug_assertions), r.is_err());
    assert!(r.is_err());
}

// ------------------------------------------------------------------------------------------------
// TCP-02 (failure-log #2): a keep-alive interval near the top of `Duration` overflows `Instant + Duration`
// when the timer is set (the application's configuration).
#[test]
fn witness_tcp02_huge_keepalive_overflows() {
    let (mut w, _iss) = established(64, 64, 1000);
    let r = catch_unwind(AssertUnwindSafe(|| {
        w.s.set_keep_alive(Some(Duration::from_micros(i64::MAX as u64)));
        w.poll(1);
        w.feed(2, seg(TcpControl::None, PEER_ISN + 1, Some(_iss + 1), 1000, &[]));
        w.s.poll_at(&mut w.cx)
    }));
    println!("WITNESS TCP-02: keep-alive of 2^63-1 us: panicked = {} (debug_assertions = {})", r.is_err(), cfg!(debug_assertions));
}
