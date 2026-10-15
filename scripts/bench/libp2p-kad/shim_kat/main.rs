// [K5] Known-answer tests: each faithful shim the kad crate's protocol core runs (port-audit.md §3.2) against the real
// crate, on random inputs from a fixed seed. Prints one KAT line per shim: cases, mismatches, and the known deviations
// counted apart (display only, or listed in §3.2).
#![allow(dead_code, unused_imports)]
mod shims;
use shims::ports::kad::shims as s;

struct Mix(u64);
impl Mix {
    fn u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn bytes(&mut self, n: usize) -> Vec<u8> { (0..n).map(|_| self.u64() as u8).collect() }
    fn below(&mut self, n: u64) -> u64 { self.u64() % n }
    fn some_bytes(&mut self, max: u64) -> Vec<u8> { let n = self.below(max) as usize; self.bytes(n) }
}

fn report(name: &str, cases: usize, bad: usize, extra: &str) {
    println!("KAT {name}: cases={cases} mismatches={bad}{extra}");
}

fn sha2_kat(r: &mut Mix) {
    use s::sha2::Digest as _;
    use sha2::Digest as _;
    let (mut n, mut bad) = (0, 0);
    let lens: Vec<usize> = (0..=300).chain((0..700).map(|_| r.below(5000) as usize)).collect();
    for len in lens {
        let data = r.bytes(len);
        let a = s::sha2::Sha256::digest(&data);
        let b = sha2::Sha256::digest(&data);
        n += 1;
        if a.as_slice() != b.as_slice() { bad += 1; }
    }
    report("sha2 Sha256::digest", n, bad, "");
}

fn fnv_kat(r: &mut Mix) {
    use std::hash::{BuildHasher, Hash, Hasher};
    let (mut n, mut bad) = (0, 0);
    for _ in 0..2000 {
        let data = r.some_bytes(100);
        let mut a = s::fnv::FnvHasher::default();
        let mut b = fnv::FnvHasher::default();
        a.write(&data);
        b.write(&data);
        let (x, y) = (r.u64(), r.u64() as usize);
        x.hash(&mut a); x.hash(&mut b);
        y.hash(&mut a); y.hash(&mut b);
        n += 1;
        if a.finish() != b.finish() { bad += 1; }
    }
    // iteration order of the map aliases (the query pool and the address books iterate them)
    let mut ma: s::fnv::FnvHashMap<u64, usize> = Default::default();
    let mut mb: fnv::FnvHashMap<u64, usize> = Default::default();
    for i in 0..5000 {
        let k = r.below(20000);
        ma.insert(k, i);
        mb.insert(k, i);
        if r.below(4) == 0 { let d = r.below(20000); ma.remove(&d); mb.remove(&d); }
    }
    n += 1;
    if !ma.iter().eq(mb.iter()) { bad += 1; }
    let _ = s::fnv::FnvBuildHasher::default().build_hasher();
    report("fnv FnvHasher + FnvHashMap order", n, bad, "");
}

uint::construct_uint! { pub struct U256(4); }

fn uint_kat(r: &mut Mix) {
    type A = s::uint::U256Impl;
    let (mut n, mut bad, mut display) = (0, 0, 0);
    let mut check = |ok: bool| { n += 1; if !ok { bad += 1; } };
    for _ in 0..20000 {
        let la = [32, 32, 8, 1, 0][r.below(5) as usize];
        let lb = [32, 32, 8, 1, 0][r.below(5) as usize];
        let (ba, bb) = (r.bytes(la), r.bytes(lb));
        let (a, b) = (A::from_big_endian(&ba), A::from_big_endian(&bb));
        let (x, y) = (U256::from_big_endian(&ba), U256::from_big_endian(&bb));
        check(a.to_big_endian() == x.to_big_endian());
        check((a ^ b).to_big_endian() == (x ^ y).to_big_endian());
        check(a.leading_zeros() == x.leading_zeros());
        check(a.is_zero() == x.is_zero());
        check(a.cmp(&b) == x.cmp(&y));
        let i = r.below(260) as usize;
        check(a.bit(i) == (i < 256 && x.bit(i)));
        let (sa, oa) = a.overflowing_add(b);
        let (sx, ox) = x.overflowing_add(y);
        check(sa.to_big_endian() == sx.to_big_endian() && oa == ox);
        let (da, ua) = a.overflowing_sub(b);
        let (dx, ux) = x.overflowing_sub(y);
        check(da.to_big_endian() == dx.to_big_endian() && ua == ux);
        let (ma, va) = a.overflowing_mul(b);
        let (mx, vx) = x.overflowing_mul(y);
        check(ma.to_big_endian() == mx.to_big_endian() && va == vx);
        let e = r.below(300);
        let base = r.below(5);
        let pa = A::from(base).checked_pow(A::from(e));
        let px = U256::from(base).checked_pow(U256::from(e));
        check(pa.map(|v| v.to_big_endian()) == px.map(|v| v.to_big_endian()));
        let small = r.below(1 << 20);
        check(A::from(small).to_big_endian() == U256::from(small).to_big_endian());
        if format!("{}", a) != format!("{}", x) { display += 1; }
    }
    report("uint U256", n, bad, &format!(" known: Display differs in {display} (hex, display only)"));
}

fn multihash_peer_kat(r: &mut Mix) {
    use libp2p_core::multihash::Multihash as RealMh;
    type Mh = s::libp2p_core::multihash::Multihash<64>;
    let (mut n, mut bad, mut display) = (0, 0, 0);
    for _ in 0..3000 {
        let sh = r.below(64); let wild = r.u64() >> sh; let code = [0u64, 0x12, 0x13, 300, wild][r.below(5) as usize];
        let input = r.some_bytes(70);
        let a = Mh::wrap(code, &input).ok();
        let b = RealMh::<64>::wrap(code, &input).ok();
        n += 1;
        if a.map(|m| m.to_bytes()) != b.map(|m| m.to_bytes()) { bad += 1; }
    }
    // PeerId: real ids (ed25519 keys, inlined under the identity hash; random ids) through the shim's byte encoding
    for k in 0..2000 {
        let real = if k % 2 == 0 { libp2p_identity::Keypair::generate_ed25519().public().to_peer_id() } else { libp2p_identity::PeerId::random() };
        let shim = s::libp2p_identity::PeerId::from_bytes(&real.to_bytes());
        n += 1;
        match shim {
            Ok(p) => { if p.to_bytes() != real.to_bytes() { bad += 1; } if p.to_base58() != real.to_base58() { display += 1; } }
            Err(_) => bad += 1,
        }
    }
    // from_bytes on arbitrary and mutated encodings: accept and reject alike, the same id when accepted
    for k in 0..20000 {
        let data = if k % 2 == 0 {
            let mut v = libp2p_identity::PeerId::random().to_bytes();
            let len = v.len() as u64; let i = r.below(len) as usize;
            match r.below(3) { 0 => { let b = r.below(8); v[i] ^= 1 << b } 1 => { v.truncate(i); } _ => { let b = r.u64() as u8; v.push(b) } }
            v
        } else {
            let c = [0x00u8, 0x12, 0x13][r.below(3) as usize]; let l = r.below(80) as u8; let mut v = vec![c, l];
            v.extend(r.some_bytes(80));
            v
        };
        let a = s::libp2p_identity::PeerId::from_bytes(&data).ok().map(|p| p.to_bytes());
        let b = libp2p_identity::PeerId::from_bytes(&data).ok().map(|p| p.to_bytes());
        n += 1;
        if a != b { bad += 1; }
    }
    // equality and order of ids (the crate keys maps and sets by them)
    let ids: Vec<libp2p_identity::PeerId> = (0..200).map(|k| if k % 3 == 0 { libp2p_identity::Keypair::generate_ed25519().public().to_peer_id() } else { libp2p_identity::PeerId::random() }).collect();
    let mut order = 0;
    for x in &ids {
        for y in &ids {
            let (a, b) = (s::libp2p_identity::PeerId::from_bytes(&x.to_bytes()).unwrap(), s::libp2p_identity::PeerId::from_bytes(&y.to_bytes()).unwrap());
            n += 1;
            if (a == b) != (x == y) { bad += 1; }
            if a.cmp(&b) != x.cmp(y) { order += 1; }
        }
    }
    report("multihash Multihash<64> + PeerId bytes", n, bad, &format!(" known: to_base58/Display differ in {display} (hex, display only); Ord differs in {order} pairs"));
}

fn multiaddr_kat(r: &mut Mix) {
    use libp2p_core::Multiaddr as Real;
    let (mut n, mut bad, mut other_peer) = (0, 0, 0);
    for k in 0..5000 {
        let base: Real = match r.below(3) {
            0 => { let q = [r.below(256), r.below(256), r.below(256), r.below(256), r.below(65536)]; format!("/ip4/{}.{}.{}.{}/tcp/{}", q[0], q[1], q[2], q[3], q[4]).parse().unwrap() }
            1 => { let m = r.u64() >> 1; format!("/memory/{m}").parse().unwrap() }
            _ => { let (h, u) = (r.below(1000), r.below(65536)); format!("/dns/h{h}.example/udp/{u}/quic-v1").parse().unwrap() }
        };
        let real_peer = if k % 2 == 0 { libp2p_identity::PeerId::random() } else { libp2p_identity::Keypair::generate_ed25519().public().to_peer_id() };
        let shim_peer = s::libp2p_identity::PeerId::from_bytes(&real_peer.to_bytes()).unwrap();
        // three shapes: no /p2p, this peer's /p2p already, another peer's /p2p
        let shape = r.below(3);
        let addr = match shape {
            0 => base,
            1 => base.with_p2p(real_peer).unwrap(),
            _ => base.with_p2p(libp2p_identity::PeerId::random()).unwrap(),
        };
        let a = s::libp2p_core::Multiaddr::try_from(addr.to_vec()).unwrap().with_p2p(shim_peer).map(|m| m.to_vec()).map_err(|m| m.to_vec());
        let b = addr.clone().with_p2p(real_peer).map(|m| m.to_vec()).map_err(|m| m.to_vec());
        if shape == 2 {
            // §3.2's approximation: the crate refuses, the shim appends
            if a == b { n += 1; } else { other_peer += 1; }
            continue;
        }
        n += 1;
        if a != b { bad += 1; }
    }
    report("libp2p_core Multiaddr::with_p2p", n, bad, &format!(" known: ends with another peer's /p2p: {other_peer} differ (§3.2)"));
}

fn main() {
    let mut r = Mix(0x6b61645f6b6174);
    sha2_kat(&mut r);
    fnv_kat(&mut r);
    uint_kat(&mut r);
    multihash_peer_kat(&mut r);
    multiaddr_kat(&mut r);
}
