//! [N6] Differential trace harness (port-audit.md §6.2): the same randomized scenarios run against
//! the original smoltcp and the fork (the verified TCP socket in place), through the public API only.
//! Two interfaces are joined by an in-memory network that loses, duplicates and reorders frames;
//! an application script (send, receive, close, abort, reopen, time advance) and the socket options
//! (buffer sizes, Nagle, delayed ACK, keep-alive, timeout) are drawn from a seeded generator. The
//! trace records every frame emitted (its bytes), every application call's result and every state
//! after each step; `diff.sh` builds the harness against both crates and compares the traces.
//! Usage: diff_harness FIRST_SEED COUNT STEPS   (prints one `seed hash` line per seed; TRACE=1 dumps)
use smoltcp::iface::{Config, Interface, SocketHandle, SocketSet};
use smoltcp::phy::{self, Device, DeviceCapabilities, Medium};
use smoltcp::socket::tcp;
use smoltcp::time::{Duration, Instant};
use smoltcp::wire::{HardwareAddress, IpAddress, IpCidr};
use std::collections::VecDeque;
use std::fmt::Write;
use std::panic::{catch_unwind, AssertUnwindSafe};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n.max(1) }
    fn chance(&mut self, pct: u64) -> bool { self.below(100) < pct }
}

struct Dev { rx: VecDeque<Vec<u8>>, tx: VecDeque<Vec<u8>>, mtu: usize }
struct RxT(Vec<u8>);
struct TxT<'a>(&'a mut VecDeque<Vec<u8>>);
impl phy::RxToken for RxT {
    fn consume<R, F>(self, f: F) -> R where F: FnOnce(&[u8]) -> R { f(&self.0) }
}
impl<'a> phy::TxToken for TxT<'a> {
    fn consume<R, F>(self, len: usize, f: F) -> R where F: FnOnce(&mut [u8]) -> R {
        let mut b = vec![0u8; len]; let r = f(&mut b); self.0.push_back(b); r
    }
}
impl Device for Dev {
    type RxToken<'a> = RxT;
    type TxToken<'a> = TxT<'a>;
    fn receive(&mut self, _t: Instant) -> Option<(RxT, TxT<'_>)> {
        let p = self.rx.pop_front()?; Some((RxT(p), TxT(&mut self.tx)))
    }
    fn transmit(&mut self, _t: Instant) -> Option<TxT<'_>> { Some(TxT(&mut self.tx)) }
    fn capabilities(&self) -> DeviceCapabilities {
        let mut c = DeviceCapabilities::default(); c.medium = Medium::Ip; c.max_transmission_unit = self.mtu; c
    }
}

struct Host { iface: Interface, dev: Dev, set: SocketSet<'static>, h: SocketHandle, addr: IpAddress }

fn host(addr: IpAddress, seed: u64, rng: &mut Rng, mtu: usize) -> Host {
    let mut dev = Dev { rx: VecDeque::new(), tx: VecDeque::new(), mtu };
    let mut cfg = Config::new(HardwareAddress::Ip);
    cfg.random_seed = seed;
    let mut iface = Interface::new(cfg, &mut dev, Instant::ZERO);
    iface.update_ip_addrs(|a| { a.push(IpCidr::new(addr, 24)).unwrap(); });
    let sizes = [64usize, 256, 1500, 4096, 65535, 100_000];
    let rx = sizes[rng.below(sizes.len() as u64) as usize];
    let tx = sizes[rng.below(sizes.len() as u64) as usize];
    let mut s = tcp::Socket::new(tcp::SocketBuffer::new(vec![0u8; rx]), tcp::SocketBuffer::new(vec![0u8; tx]));
    s.set_nagle_enabled(rng.chance(50));
    s.set_ack_delay(if rng.chance(50) { None } else { Some(Duration::from_millis(rng.below(300))) });
    if rng.chance(30) { s.set_keep_alive(Some(Duration::from_millis(100 + rng.below(2000)))); }
    if rng.chance(30) { s.set_timeout(Some(Duration::from_millis(1000 + rng.below(10_000)))); }
    let mut set = SocketSet::new(vec![]);
    let h = set.add(s);
    Host { iface, dev, set, h, addr }
}

fn run(seed: u64, steps: usize, out: &mut String) {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mtu = [576usize, 1500, 9000][rng.below(3) as usize];
    let mut a = host(IpAddress::v4(10, 0, 0, 1), seed ^ 1, &mut rng, mtu);
    let mut b = host(IpAddress::v4(10, 0, 0, 2), seed ^ 2, &mut rng, mtu);
    let (loss, dup, reorder) = (rng.below(20), rng.below(10), rng.below(30));
    writeln!(out, "seed {} mtu {} loss {} dup {} reorder {}", seed, mtu, loss, dup, reorder).unwrap();
    a.set.get_mut::<tcp::Socket>(a.h).listen(80).unwrap();
    let mut now = Instant::ZERO;
    {
        let s = b.set.get_mut::<tcp::Socket>(b.h);
        let r = s.connect(b.iface.context(), (a.addr, 80), (b.addr, 49152));
        writeln!(out, "connect {:?}", r.is_ok()).unwrap();
    }
    let mut in_flight: Vec<(u8, Vec<u8>)> = Vec::new();
    let mut buf = vec![0u8; 4096];
    let mut counter = 0u8;
    for step in 0..steps {
        now += Duration::from_millis(rng.below(150));
        for (name, hst) in [("A", &mut a), ("B", &mut b)] {
            let r = hst.iface.poll(now, &mut hst.dev, &mut hst.set);
            let _ = r;
            while let Some(f) = hst.dev.tx.pop_front() {
                writeln!(out, "{} {} tx {}", step, name, f.iter().map(|x| format!("{:02x}", x)).collect::<String>()).unwrap();
                in_flight.push((if name == "A" { 1 } else { 0 }, f));
            }
        }
        // the network: loss, duplication, reordering
        let mut keep = Vec::new();
        for (to, f) in in_flight.drain(..) {
            if rng.chance(loss) { continue; }
            if rng.chance(dup) { keep.push((to, f.clone())); }
            keep.push((to, f));
        }
        if keep.len() > 1 && rng.chance(reorder) {
            let i = rng.below(keep.len() as u64) as usize; let j = rng.below(keep.len() as u64) as usize; keep.swap(i, j);
        }
        let hold = if rng.chance(reorder) && !keep.is_empty() { Some(keep.remove(rng.below(keep.len() as u64) as usize)) } else { None };
        for (to, f) in keep { if to == 0 { a.dev.rx.push_back(f) } else { b.dev.rx.push_back(f) } }
        if let Some(h) = hold { in_flight.push(h); }
        // the applications
        for (name, hst) in [("A", &mut a), ("B", &mut b)] {
            let s = hst.set.get_mut::<tcp::Socket>(hst.h);
            match rng.below(20) {
                0..=7 => {
                    let n = rng.below(2000) as usize;
                    let data: Vec<u8> = (0..n).map(|_| { counter = counter.wrapping_add(1); counter }).collect();
                    writeln!(out, "{} {} send {} -> {:?}", step, name, n, s.send_slice(&data)).unwrap();
                }
                8..=15 => {
                    let n = rng.below(buf.len() as u64) as usize;
                    match s.recv_slice(&mut buf[..n]) {
                        Ok(k) => writeln!(out, "{} {} recv {} -> Ok({}) {}", step, name, n, k,
                            buf[..k].iter().fold(0u64, |h, &x| h.wrapping_mul(131).wrapping_add(x as u64))).unwrap(),
                        Err(e) => writeln!(out, "{} {} recv {} -> Err({:?})", step, name, n, e).unwrap(),
                    }
                }
                16 => { s.close(); writeln!(out, "{} {} close", step, name).unwrap(); }
                17 if rng.chance(20) => { s.abort(); writeln!(out, "{} {} abort", step, name).unwrap(); }
                18 if !s.is_open() => {
                    if name == "A" { writeln!(out, "{} A listen -> {:?}", step, s.listen(80).is_ok()).unwrap(); }
                    else {
                        let cx = hst.iface.context();
                        let s = hst.set.get_mut::<tcp::Socket>(hst.h);
                        writeln!(out, "{} B connect -> {:?}", step, s.connect(cx, (IpAddress::v4(10, 0, 0, 1), 80), (IpAddress::v4(10, 0, 0, 2), 49152)).is_ok()).unwrap();
                    }
                }
                _ => {}
            }
            let s = hst.set.get_mut::<tcp::Socket>(hst.h);
            writeln!(out, "{} {} state {} sq {} rq {}", step, name, s.state(), s.send_queue(), s.recv_queue()).unwrap();
        }
    }
}

fn main() {
    let args: Vec<u64> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect();
    let (first, count, steps) = (args[0], args[1], args[2] as usize);
    std::panic::set_hook(Box::new(|_| {}));
    let dump = std::env::var("TRACE").is_ok();
    for seed in first..first + count {
        let mut out = String::new();
        let r = catch_unwind(AssertUnwindSafe(|| run(seed, steps, &mut out)));
        if let Err(e) = r {
            let msg = e.downcast_ref::<&str>().map(|s| s.to_string()).or_else(|| e.downcast_ref::<String>().cloned()).unwrap_or_default();
            writeln!(out, "PANIC {}", msg).unwrap();
        }
        let h = out.bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
        if dump { print!("{}", out); }
        println!("{} {:016x} {}", seed, h, if out.contains("PANIC") { "panic" } else { "" });
    }
}
