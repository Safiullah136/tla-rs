//! N6 performance body, compiled twice: against the unmodified smoltcp (cargo release) and against
//! the port (`verus --compile --no-verify -C opt-level=3`, ghost code erased). It drives two TCP
//! sockets directly through `accepts`/`process`/`dispatch`, moving each emitted segment to the other
//! socket, so what is timed is the TCP socket (and its buffers), not an interface or a device.
//!
//! Workloads:
//! - `bulk`: one connection, the client writes `total` octets, the server reads them; MTU 1500 and
//!   9000. Reports throughput and the time spent inside `process` and `dispatch`.
//! - `rr`: request/response, 64-octet messages back and forth; reports time per round trip.
//!
//! Every figure is the median of `RUNS` runs. Output is CSV: workload,side,metric,value.
use super::env::*;
use std::time::Instant as Clock;
use std::vec::Vec;

const RUNS: usize = 5;
const PORT_S: u16 = 80;
const PORT_C: u16 = 49152;

fn a_server() -> IpAddress { IpAddress::v4(10, 0, 0, 1) }
fn a_client() -> IpAddress { IpAddress::v4(10, 0, 0, 2) }

/// An emitted segment, copied out of the sender's transmit buffer.
struct Seg {
    sport: u16,
    dport: u16,
    control: TcpControl,
    seq: TcpSeqNumber,
    ack: Option<TcpSeqNumber>,
    win: u16,
    ws: Option<u8>,
    mss: Option<u16>,
    sackp: bool,
    sack: [Option<(u32, u32)>; 3],
    ts: Option<TcpTimestampRepr>,
    payload: Vec<u8>,
}

impl Seg {
    fn of(r: &TcpRepr) -> Seg {
        Seg {
            sport: r.src_port, dport: r.dst_port, control: r.control, seq: r.seq_number, ack: r.ack_number,
            win: r.window_len, ws: r.window_scale, mss: r.max_seg_size, sackp: r.sack_permitted,
            sack: r.sack_ranges, ts: r.timestamp, payload: r.payload.to_vec(),
        }
    }
    fn repr(&self) -> TcpRepr<'_> {
        TcpRepr {
            src_port: self.sport, dst_port: self.dport, control: self.control, seq_number: self.seq,
            ack_number: self.ack, window_len: self.win, window_scale: self.ws, max_seg_size: self.mss,
            sack_permitted: self.sackp, sack_ranges: self.sack, timestamp: self.ts, payload: &self.payload,
        }
    }
}

struct End {
    s: Socket<'static>,
    cx: Context,
    addr: IpAddress,
}

#[derive(Default, Clone, Copy)]
struct Tally {
    process_ns: u128,
    dispatch_ns: u128,
    segments: u64,
}

fn new_end(addr: IpAddress, buf: usize, mtu: usize) -> End {
    let s = Socket::new(SocketBuffer::new(vec![0u8; buf]), SocketBuffer::new(vec![0u8; buf]));
    End { s, cx: cx(mtu), addr }
}

/// Deliver `seg` from `from` to `to`; a reply goes back to `from`.
fn deliver(from: &mut End, to: &mut End, seg: &Seg, t: &mut Tally) {
    let r = seg.repr();
    let ip = IpRepr::new(from.addr, to.addr, IpProtocol::Tcp, r.buffer_len(), 64);
    if !to.s.accepts(&mut to.cx, &ip, &r) {
        return;
    }
    let c = Clock::now();
    let reply = to.s.process(&mut to.cx, &ip, &r).map(|(_, rr)| Seg::of(&rr));
    t.process_ns += c.elapsed().as_nanos();
    if let Some(rs) = reply {
        let rr = rs.repr();
        let ip2 = IpRepr::new(to.addr, from.addr, IpProtocol::Tcp, rr.buffer_len(), 64);
        if from.s.accepts(&mut from.cx, &ip2, &rr) {
            let c = Clock::now();
            let _ = from.s.process(&mut from.cx, &ip2, &rr);
            t.process_ns += c.elapsed().as_nanos();
        }
    }
}

/// Let `from` emit everything it wants to now, delivering each segment to `to`.
fn pump(from: &mut End, to: &mut End, t: &mut Tally) -> u64 {
    let mut n = 0;
    loop {
        let mut out = None;
        let c = Clock::now();
        let _: Result<(), ()> = from.s.dispatch(&mut from.cx, |_, _, (_, r)| {
            out = Some(Seg::of(&r));
            Ok(())
        });
        t.dispatch_ns += c.elapsed().as_nanos();
        match out {
            Some(seg) => {
                n += 1;
                t.segments += 1;
                deliver(from, to, &seg, t);
            }
            None => return n,
        }
    }
}

fn tick(a: &mut End, b: &mut End, now: &mut i64) {
    *now += 10;
    set_now(&mut a.cx, Instant::from_micros(*now));
    set_now(&mut b.cx, Instant::from_micros(*now));
}

fn connect(buf: usize, mtu: usize, now: &mut i64, t: &mut Tally) -> (End, End) {
    let mut srv = new_end(a_server(), buf, mtu);
    let mut cli = new_end(a_client(), buf, mtu);
    srv.s.set_ack_delay(None);
    cli.s.set_ack_delay(None);
    srv.s.listen(PORT_S).unwrap();
    cli.s.connect(&mut cli.cx, (a_server(), PORT_S), (a_client(), PORT_C)).unwrap();
    for _ in 0..8 {
        tick(&mut cli, &mut srv, now);
        pump(&mut cli, &mut srv, t);
        pump(&mut srv, &mut cli, t);
    }
    assert!(cli.s.state() == State::Established && srv.s.state() == State::Established, "handshake");
    (cli, srv)
}

/// One bulk transfer: (elapsed ns, tally, checksum).
fn bulk_once(mtu: usize, total: usize, buf: usize) -> (u128, Tally, u64) {
    let mut now = 0i64;
    let mut t0 = Tally::default();
    let (mut cli, mut srv) = connect(buf, mtu, &mut now, &mut t0);
    let data: Vec<u8> = (0..65536u32).map(|i| (i * 7 + 3) as u8).collect();
    let mut rbuf = vec![0u8; buf];
    let mut t = Tally::default();
    let (mut written, mut read, mut sum) = (0usize, 0usize, 0u64);
    let start = Clock::now();
    while read < total {
        tick(&mut cli, &mut srv, &mut now);
        while written < total {
            let off = written % data.len();
            let end = (off + (total - written)).min(data.len());
            match cli.s.send_slice(&data[off..end]) {
                Ok(0) | Err(_) => break,
                Ok(n) => written += n,
            }
        }
        pump(&mut cli, &mut srv, &mut t);
        loop {
            match srv.s.recv_slice(&mut rbuf) {
                Ok(0) | Err(_) => break,
                Ok(n) => {
                    for &b in &rbuf[..n] { sum = sum.wrapping_mul(31).wrapping_add(b as u64); }
                    read += n;
                }
            }
        }
        pump(&mut srv, &mut cli, &mut t);
    }
    (start.elapsed().as_nanos(), t, sum)
}

/// `n` request/response exchanges of 64 octets: (elapsed ns, tally).
fn rr_once(n: usize, mtu: usize) -> (u128, Tally, u64) {
    let mut now = 0i64;
    let mut t0 = Tally::default();
    let (mut cli, mut srv) = connect(4096, mtu, &mut now, &mut t0);
    let msg = [0x5au8; 64];
    let mut rbuf = [0u8; 64];
    let mut t = Tally::default();
    let mut sum = 0u64;
    let start = Clock::now();
    for _ in 0..n {
        tick(&mut cli, &mut srv, &mut now);
        assert_eq!(cli.s.send_slice(&msg).unwrap(), 64);
        pump(&mut cli, &mut srv, &mut t);
        let k = srv.s.recv_slice(&mut rbuf).unwrap();
        assert_eq!(k, 64);
        assert_eq!(srv.s.send_slice(&rbuf[..k]).unwrap(), 64);
        pump(&mut srv, &mut cli, &mut t);
        let k = cli.s.recv_slice(&mut rbuf).unwrap();
        assert_eq!(k, 64);
        sum = sum.wrapping_add(rbuf[0] as u64);
        pump(&mut cli, &mut srv, &mut t);
    }
    (start.elapsed().as_nanos(), t, sum)
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

pub fn main() {
    let only = std::env::var("BENCH_ONLY").unwrap_or_default();
    let total: usize = std::env::var("BENCH_BYTES").ok().and_then(|s| s.parse().ok()).unwrap_or(256 << 20);
    println!("workload,side,metric,value");
    println!("size,{},size_of::<Socket>() bytes,{}", SIDE, core::mem::size_of::<Socket<'static>>());
    for &mtu in &[1500usize, 9000] {
        let w = format!("bulk_mtu{}", mtu);
        if !only.is_empty() && !w.starts_with(&only) { continue; }
        let mut mbps = Vec::new();
        let mut pseg = Vec::new();
        let mut dseg = Vec::new();
        let mut segs = 0;
        let mut chk = 0;
        for _ in 0..RUNS {
            let (ns, t, sum) = bulk_once(mtu, total, 65536);
            mbps.push(total as f64 / (ns as f64 / 1e9) / 1e6);
            pseg.push(t.process_ns as f64 / t.segments as f64);
            dseg.push(t.dispatch_ns as f64 / t.segments as f64);
            segs = t.segments;
            chk = sum;
        }
        println!("{},{},MB/s,{:.1}", w, SIDE, median(mbps));
        println!("{},{},process ns/segment,{:.1}", w, SIDE, median(pseg));
        println!("{},{},dispatch ns/segment,{:.1}", w, SIDE, median(dseg));
        println!("{},{},segments,{}", w, SIDE, segs);
        println!("{},{},checksum,{}", w, SIDE, chk);
    }
    if only.is_empty() || "rr".starts_with(&only) || only == "rr" {
        let n = 200_000;
        let mut us = Vec::new();
        let mut chk = 0;
        for _ in 0..RUNS {
            let (ns, _t, sum) = rr_once(n, 1500);
            us.push(ns as f64 / n as f64);
            chk = sum;
        }
        println!("rr64,{},ns/round trip,{:.1}", SIDE, median(us));
        println!("rr64,{},checksum,{}", SIDE, chk);
    }
}
