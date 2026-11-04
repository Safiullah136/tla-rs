//! [perf S1] The socket alone (docs/ghost-log/smoltcp/perf.md §2), N6's body (`bench_common.rs`) made
//! configurable for the grid. Compiled into the original and into the fork alike, as a child module of
//! `socket::tcp` with `env_orig.rs` (both crates have smoltcp's interface, so one environment serves both).
//! It drives two TCP sockets directly through `accepts`/`process`/`dispatch`, moving each emitted segment to
//! the other socket: what is timed is the TCP socket and its buffers, not an interface or a device. The clock
//! stays fixed; no timer fires in these workloads.
//!
//! One run per process, configured by the environment:
//! - `MODE`: `bulk` (the client writes `BYTES` octets in `send_slice` calls of at most `WRITE` octets, the
//!   server reads them) or `rr` (`COUNT` exchanges of `MSG` octets, Nagle off as an RPC client sets it);
//! - `MTU` (the IP MTU; MSS = MTU - 40), `BUF` (each socket's receive and transmit buffer).
//!
//! Prints one line `CSV,` + the fields of `FIELDS`.
use super::env::*;
use std::time::Instant as Clock;
use std::vec::Vec;

const PORT_S: u16 = 80;
const PORT_C: u16 = 49152;
pub const FIELDS: &str = "mode,mtu,buf,write,msg,bytes,count,secs,mb_per_s,ns_per_rt,process_ns_per_seg,dispatch_ns_per_seg,segments,checksum,socket_bytes";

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
fn bulk(mtu: usize, buf: usize, write: usize, total: usize) -> (u128, Tally, u64) {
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
            let end = (off + (total - written)).min(data.len()).min(off + write);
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

/// Read exactly `want` octets from `rx`, pumping both directions until they arrive.
fn read_msg(tx: &mut End, rx: &mut End, rbuf: &mut [u8], want: usize, t: &mut Tally, sum: &mut u64) {
    let mut got = 0;
    loop {
        pump(tx, rx, t);
        while got < want {
            match rx.s.recv_slice(&mut rbuf[got..want]) {
                Ok(0) | Err(_) => break,
                Ok(n) => got += n,
            }
        }
        if got == want { break; }
        let before = t.segments;
        pump(rx, tx, t);
        pump(tx, rx, t);
        assert!(t.segments > before || got > 0, "rr: no progress");
    }
    *sum = sum.wrapping_mul(31).wrapping_add(rbuf[want - 1] as u64);
}

/// `count` request/response exchanges of `msg` octets: (elapsed ns, tally, checksum).
fn rr(mtu: usize, buf: usize, msg: usize, count: usize) -> (u128, Tally, u64) {
    assert!(msg >= 1 && msg <= buf, "rr: MSG must fit the buffers");
    let mut now = 0i64;
    let mut t0 = Tally::default();
    let (mut cli, mut srv) = connect(buf, mtu, &mut now, &mut t0);
    cli.s.set_nagle_enabled(false);
    srv.s.set_nagle_enabled(false);
    let req: Vec<u8> = (0..msg).map(|i| (i * 13 + 1) as u8).collect();
    let mut rbuf = vec![0u8; msg];
    let mut t = Tally::default();
    let mut sum = 0u64;
    let start = Clock::now();
    for _ in 0..count {
        tick(&mut cli, &mut srv, &mut now);
        assert_eq!(cli.s.send_slice(&req).unwrap(), msg);
        read_msg(&mut cli, &mut srv, &mut rbuf, msg, &mut t, &mut sum);
        assert_eq!(srv.s.send_slice(&rbuf).unwrap(), msg);
        read_msg(&mut srv, &mut cli, &mut rbuf, msg, &mut t, &mut sum);
        pump(&mut cli, &mut srv, &mut t);
    }
    (start.elapsed().as_nanos(), t, sum)
}

fn var(k: &str, d: usize) -> usize {
    std::env::var(k).ok().and_then(|s| s.parse().ok()).unwrap_or(d)
}

pub fn main() {
    let mode = std::env::var("MODE").unwrap_or_else(|_| "bulk".into());
    let mtu = var("MTU", 1500);
    let buf = var("BUF", 65536);
    let write = var("WRITE", 65536);
    let msg = var("MSG", 64);
    let bytes = var("BYTES", 256 << 20);
    let count = var("COUNT", 200_000);
    let (ns, t, sum) = match mode.as_str() {
        "bulk" => bulk(mtu, buf, write, bytes),
        "rr" => rr(mtu, buf, msg, count),
        m => panic!("MODE {m}?"),
    };
    let secs = ns as f64 / 1e9;
    let (mbps, nsrt) = if mode == "bulk" { (bytes as f64 / secs / 1e6, 0.0) } else { (0.0, ns as f64 / count as f64) };
    println!("# {} {}", SIDE, FIELDS);
    println!(
        "CSV,{},{},{},{},{},{},{},{:.4},{:.2},{:.1},{:.2},{:.2},{},{},{}",
        mode, mtu, buf, write, msg, if mode == "bulk" { bytes } else { 0 }, if mode == "rr" { count } else { 0 },
        secs, mbps, nsrt, t.process_ns as f64 / t.segments as f64, t.dispatch_ns as f64 / t.segments as f64,
        t.segments, sum, core::mem::size_of::<Socket<'static>>()
    );
}
