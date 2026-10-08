// [K5] Performance: the kad crate the build links (upstream, or the fork whose kad crate is the verified port), the
// same workloads, release build. Each workload runs REPS times; the median wall time is printed.
// Usage: run.sh (LIBP2P_UPSTREAM=<tree>, KAD_TARGET_SUFFIX=<tag>). For profiling, PERF_ONLY=queries runs the query
// workload once, with PERF_QUERIES lookups (default 2000).
use std::{task::{Context, Poll}, time::{Duration, Instant}};

use libp2p_identity::PeerId;
use libp2p_kad::{store::{MemoryStore, RecordStore}, Behaviour, Config, Mode, ProviderRecord, Record, RecordKey, PROTOCOL_NAME};
use libp2p_swarm::{NetworkBehaviour, Swarm, SwarmEvent};
use libp2p_swarm_test::SwarmExt;

const REPS: usize = 7;

fn median(mut v: Vec<Duration>) -> Duration { v.sort(); v[v.len() / 2] }

fn report(name: &str, v: Vec<Duration>) {
    let m = median(v.clone());
    let lo = *v.iter().min().unwrap();
    let hi = *v.iter().max().unwrap();
    println!("PERF {name}: median_ms={:.3} min_ms={:.3} max_ms={:.3}", m.as_secs_f64() * 1e3, lo.as_secs_f64() * 1e3, hi.as_secs_f64() * 1e3);
}

fn behaviour(disjoint: bool) -> Behaviour<MemoryStore> {
    let local = PeerId::random();
    let mut cfg = Config::new(PROTOCOL_NAME);
    cfg.set_periodic_bootstrap_interval(None);
    cfg.disjoint_query_paths(disjoint); // [K7-2] the disjoint workloads
    let mut b = Behaviour::with_config(local, MemoryStore::new(local), cfg);
    b.set_mode(Some(Mode::Server));
    b
}


/// Routing-table inserts: `add_address` for 5000 peers.
fn add_addresses() -> Duration {
    let mut b = behaviour(false);
    let peers: Vec<PeerId> = (0..5000).map(|_| PeerId::random()).collect();
    let t = Instant::now();
    for (n, p) in peers.iter().enumerate() { b.add_address(p, format!("/memory/{}", 1_000_000 + n).parse().unwrap()); }
    t.elapsed()
}

/// Query start and poll: 2000 lookups over a table of 1000 peers, then `poll` until nothing is ready ([K7-2] with
/// disjoint paths: `parallelism` paths per lookup).
fn queries_and_poll(disjoint: bool) -> Duration {
    let mut b = behaviour(disjoint);
    for n in 0..1000u64 { b.add_address(&PeerId::random(), format!("/memory/{}", 1_000_000 + n).parse().unwrap()); }
    let waker = futures::task::noop_waker();
    let mut cx = Context::from_waker(&waker);
    let t = Instant::now();
    let nq: usize = std::env::var("PERF_QUERIES").ok().and_then(|v| v.parse().ok()).unwrap_or(2000);
    for _ in 0..nq { b.get_closest_peers(PeerId::random()); }
    let mut events = 0u64;
    loop {
        match b.poll(&mut cx) { Poll::Ready(_) => events += 1, Poll::Pending => break }
        if events > 2_000_000 { break; }
    }
    std::hint::black_box(events);
    t.elapsed()
}

/// MemoryStore: 100,000 puts, gets and removes (records), 10,000 provider adds and lookups.
fn store_ops() -> Duration {
    let local = PeerId::random();
    let mut s = MemoryStore::with_config(local, libp2p_kad::store::MemoryStoreConfig { max_records: 200_000, max_provided_keys: 20_000, ..Default::default() });
    let keys: Vec<RecordKey> = (0..100_000u32).map(|i| RecordKey::new(&i.to_be_bytes().to_vec())).collect();
    let provs: Vec<PeerId> = (0..20).map(|_| PeerId::random()).collect();
    let t = Instant::now();
    for k in &keys { s.put(Record::new(k.clone(), vec![1u8; 32])).unwrap(); }
    let mut hits = 0;
    for k in &keys { if s.get(k).is_some() { hits += 1; } }
    for k in &keys[..10_000] {
        for p in &provs[..5] { s.add_provider(ProviderRecord::new(k.clone(), *p, vec![])).unwrap(); }
    }
    let mut n = 0;
    for k in &keys[..10_000] { n += s.providers(k).len(); }
    for k in &keys { s.remove(k); }
    std::hint::black_box((hits, n));
    t.elapsed()
}

/// End to end: 30 in-memory swarms in a ring (each knows its two neighbours), 60 lookups, one at a time ([K7-2] with
/// disjoint paths when `disjoint`).
async fn network_lookups(disjoint: bool) -> Duration {
    let mut swarms: Vec<Swarm<Behaviour<MemoryStore>>> = Vec::new();
    let mut addrs = Vec::new();
    for _ in 0..30 {
        let mut s = Swarm::new_ephemeral_tokio(|k| {
            let local = k.public().to_peer_id();
            let mut cfg = Config::new(PROTOCOL_NAME);
            cfg.set_periodic_bootstrap_interval(None);
            cfg.disjoint_query_paths(disjoint);
            Behaviour::with_config(local, MemoryStore::new(local), cfg)
        });
        let (a, _) = s.listen().with_memory_addr_external().await;
        s.behaviour_mut().set_mode(Some(Mode::Server));
        addrs.push(a);
        swarms.push(s);
    }
    let ids: Vec<PeerId> = swarms.iter().map(|s| *s.local_peer_id()).collect();
    for i in 0..30 {
        for j in [(i + 1) % 30, (i + 29) % 30] {
            let a = addrs[j].clone();
            swarms[i].behaviour_mut().add_address(&ids[j], a);
        }
    }
    let t = Instant::now();
    let mut done = 0;
    let mut slow = Vec::new(); // lookups over 1 s (`PERF_SLOW` prints them)
    for q in 0..60 {
        let who = q % 30;
        let t_q = Instant::now();
        let qid = swarms[who].behaviour_mut().get_closest_peers(PeerId::random());
        let deadline = Instant::now() + Duration::from_secs(20);
        'wait: loop {
            if Instant::now() > deadline { break; }
            let futs = swarms.iter_mut().enumerate().map(|(i, s)| Box::pin(async move { (i, s.next_swarm_event().await) }));
            let ((i, ev), _, _) = futures::future::select_all(futs).await;
            if i == who {
                if let SwarmEvent::Behaviour(libp2p_kad::Event::OutboundQueryProgressed { id, step, .. }) = ev {
                    if id == qid && step.last {
                        done += 1;
                        if t_q.elapsed() > Duration::from_secs(1) { slow.push((q, t_q.elapsed().as_millis())); }
                        break 'wait;
                    }
                }
            }
        }
    }
    let e = t.elapsed();
    if std::env::var("PERF_SLOW").is_ok() { println!("PERF slow lookups (index, ms): {:?}", slow); }
    assert_eq!(done, 60, "every lookup finished");
    e
}

#[tokio::main]
async fn main() {
    if std::env::var("PERF_ONLY").as_deref() == Ok("net") {
        // [K7-2] the network workload alone, PERF_REPS times, each run printed
        let reps: usize = std::env::var("PERF_REPS").ok().and_then(|v| v.parse().ok()).unwrap_or(10);
        let disjoint = std::env::var("PERF_DISJOINT").is_ok();
        for _ in 0..reps { println!("PERF net_run: disjoint={disjoint} ms={:.0}", network_lookups(disjoint).await.as_secs_f64() * 1e3); }
        return;
    }
    if std::env::var("PERF_ONLY").as_deref() == Ok("queries") {
        // profiling: the query workload once
        let d = queries_and_poll(std::env::var("PERF_DISJOINT").is_ok());
        println!("PERF queries_once: ms={:.3}", d.as_secs_f64() * 1e3);
        return;
    }
    report("add_addresses_5000", (0..REPS).map(|_| add_addresses()).collect());
    report("queries_2000_and_poll", (0..REPS).map(|_| queries_and_poll(false)).collect());
    report("queries_2000_and_poll_disjoint", (0..REPS).map(|_| queries_and_poll(true)).collect());
    report("store_ops", (0..REPS).map(|_| store_ops()).collect());
    let mut v = Vec::new();
    for _ in 0..3 { v.push(network_lookups(false).await); }
    report("network_lookups_30nodes_60", v);
    let mut v = Vec::new();
    for _ in 0..3 { v.push(network_lookups(true).await); }
    report("network_lookups_30nodes_60_disjoint", v);
}
