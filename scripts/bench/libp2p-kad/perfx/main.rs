// [perf] The kad performance harness (docs/ghost-log/libp2p/perf.md), built against a rust-libp2p tree (upstream, upstream
// with one patch, or the fork whose kad crate is the verified port). One run per invocation, configured by environment
// variables; it prints CSV lines (`CSV,...`, and with the network mode one `LAT,...` line per operation).
//
// MODE=micro: WORKLOAD = add_addresses (N peers) | queries (Q lookups started over a table of N peers, then `poll` until
//   idle; DISJOINT=1 for disjoint paths) | store (N records put, got and removed; N/10 keys with 5 providers each).
// MODE=net: NODES in-memory swarms, each in a task of its own; TOPO = ring (each knows its two neighbours) | random (each
//   knows DEGREE others, SEED); then OPS operations, at most CONCURRENCY at a time, issued from the nodes in turn:
//   OP = lookup (get_closest_peers of a random id) | putget (put_record with quorum 1, then get_record of the key from
//   another node). DISJOINT=1 for disjoint paths; ALPHA the parallelism (default 3). WARMUP_MS (default 0): idle time
//   before the first operation, for the automatic bootstrap every node starts 500 ms after its table first changes (a
//   burst of queries that otherwise lands in the measured window, in every build alike). OP_TIMEOUT_MS (default 90,000,
//   past kad's 60 s query timeout): an operation without an outcome by then is hung (kad checks its timeouts only when
//   the swarm is polled, and nothing wakes an idle node). Per operation: latency, outcome, requests sent (QueryStats).
//   Summary: total time, completed, stalls (over 1 s), latency percentiles, mean requests, the process's CPU time, hung.
use std::{
    collections::HashMap,
    num::NonZeroUsize,
    sync::{atomic::{AtomicUsize, Ordering}, Arc},
    task::{Context, Poll},
    time::{Duration, Instant},
};

use futures::StreamExt;
use libp2p_identity::PeerId;
use libp2p_kad::{
    store::{MemoryStore, RecordStore},
    Behaviour, Config, Event, GetRecordOk, Mode, ProviderRecord, QueryId, QueryResult, Quorum, Record, RecordKey,
    PROTOCOL_NAME,
};
use libp2p_swarm::{NetworkBehaviour, Swarm, SwarmEvent};
use libp2p_swarm_test::SwarmExt;
use tokio::sync::{mpsc, oneshot};

fn env_u64(k: &str, d: u64) -> u64 {
    std::env::var(k).ok().and_then(|v| v.replace('_', "").parse().ok()).unwrap_or(d)
}

fn env_flag(k: &str) -> bool {
    matches!(std::env::var(k).as_deref(), Ok("1") | Ok("true"))
}

/// The process's user + system CPU time in seconds (`/proc/self/stat`, clock ticks at 100 Hz).
fn cpu_seconds() -> f64 {
    let s = std::fs::read_to_string("/proc/self/stat").unwrap_or_default();
    let rest = s.rsplit_once(')').map(|(_, r)| r).unwrap_or("");
    let f: Vec<&str> = rest.split_whitespace().collect();
    let ticks = |i: usize| f.get(i - 3).and_then(|v| v.parse::<u64>().ok()).unwrap_or(0);
    (ticks(14) + ticks(15)) as f64 / 100.0
}

/// A small deterministic generator (xorshift64*), for reproducible topologies.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545F4914F6CDD1D)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn kad_config(disjoint: bool, alpha: usize) -> Config {
    let mut cfg = Config::new(PROTOCOL_NAME);
    cfg.set_periodic_bootstrap_interval(None);
    cfg.disjoint_query_paths(disjoint);
    cfg.set_parallelism(NonZeroUsize::new(alpha.max(1)).unwrap());
    cfg
}

fn local_behaviour(disjoint: bool) -> Behaviour<MemoryStore> {
    let local = PeerId::random();
    let mut b = Behaviour::with_config(local, MemoryStore::new(local), kad_config(disjoint, 3));
    b.set_mode(Some(Mode::Server));
    b
}

fn micro() {
    let workload = std::env::var("WORKLOAD").unwrap_or_else(|_| "queries".into());
    let n = env_u64("N", 1000) as usize;
    let q = env_u64("Q", 2000) as usize;
    let disjoint = env_flag("DISJOINT");
    let c0 = cpu_seconds();
    match workload.as_str() {
        "add_addresses" => {
            let mut b = local_behaviour(false);
            let peers: Vec<PeerId> = (0..n).map(|_| PeerId::random()).collect();
            let t = Instant::now();
            for (i, p) in peers.iter().enumerate() {
                b.add_address(p, format!("/memory/{}", 1_000_000 + i).parse().unwrap());
            }
            report_micro(&workload, n, 0, false, t.elapsed(), c0);
            return;
        }
        "queries" => {
            let mut b = local_behaviour(disjoint);
            for i in 0..n as u64 {
                b.add_address(&PeerId::random(), format!("/memory/{}", 1_000_000 + i).parse().unwrap());
            }
            let waker = futures::task::noop_waker();
            let mut cx = Context::from_waker(&waker);
            let t = Instant::now();
            for _ in 0..q {
                b.get_closest_peers(PeerId::random());
            }
            let mut events = 0u64;
            loop {
                match b.poll(&mut cx) {
                    Poll::Ready(_) => events += 1,
                    Poll::Pending => break,
                }
                if events > 20_000_000 {
                    break;
                }
            }
            std::hint::black_box(events);
            report_micro(&workload, n, q, disjoint, t.elapsed(), c0);
            return;
        }
        "store" => {
            let local = PeerId::random();
            let mut s = MemoryStore::with_config(
                local,
                libp2p_kad::store::MemoryStoreConfig { max_records: 2 * n, max_provided_keys: 2 * n, ..Default::default() },
            );
            let keys: Vec<RecordKey> = (0..n as u32).map(|i| RecordKey::new(&i.to_be_bytes().to_vec())).collect();
            let provs: Vec<PeerId> = (0..5).map(|_| PeerId::random()).collect();
            let t = Instant::now();
            for k in &keys {
                s.put(Record::new(k.clone(), vec![1u8; 32])).unwrap();
            }
            let mut hits = 0;
            for k in &keys {
                if s.get(k).is_some() {
                    hits += 1;
                }
            }
            for k in &keys[..n / 10] {
                for p in &provs {
                    s.add_provider(ProviderRecord::new(k.clone(), *p, vec![])).unwrap();
                }
            }
            let mut m = 0;
            for k in &keys[..n / 10] {
                m += s.providers(k).len();
            }
            for k in &keys {
                s.remove(k);
            }
            std::hint::black_box((hits, m));
            report_micro(&workload, n, 0, false, t.elapsed(), c0);
            return;
        }
        w => panic!("unknown WORKLOAD {w}"),
    }
}

fn report_micro(workload: &str, n: usize, q: usize, disjoint: bool, d: Duration, c0: f64) {
    let cpu = cpu_seconds() - c0;
    println!("CSV,micro,{workload},{n},{q},{},{:.3},{:.1}", disjoint as u8, d.as_secs_f64() * 1e3, cpu * 1e3);
}

enum Cmd {
    Lookup(PeerId, oneshot::Sender<Outcome>),
    Put(RecordKey, oneshot::Sender<Outcome>),
    Get(RecordKey, oneshot::Sender<Outcome>),
    Table(oneshot::Sender<usize>),
}

struct Outcome {
    ok: bool,
    latency: Duration,
    requests: u32,
    found: usize,
}

type Pending = HashMap<QueryId, (Instant, oneshot::Sender<Outcome>)>;

fn finish(pending: &mut Pending, id: QueryId, ok: bool, requests: u32, found: usize) {
    if let Some((t0, tx)) = pending.remove(&id) {
        let _ = tx.send(Outcome { ok, latency: t0.elapsed(), requests, found });
    }
}

async fn node_task(mut swarm: Swarm<Behaviour<MemoryStore>>, mut rx: mpsc::UnboundedReceiver<Cmd>) {
    let mut pending: Pending = HashMap::new();
    loop {
        tokio::select! {
            cmd = rx.recv() => match cmd {
                None => return,
                Some(Cmd::Lookup(target, tx)) => {
                    let id = swarm.behaviour_mut().get_closest_peers(target);
                    pending.insert(id, (Instant::now(), tx));
                }
                Some(Cmd::Put(key, tx)) => {
                    let id = swarm.behaviour_mut().put_record(Record::new(key, vec![7u8; 64]), Quorum::One).expect("store accepts");
                    pending.insert(id, (Instant::now(), tx));
                }
                Some(Cmd::Get(key, tx)) => {
                    let id = swarm.behaviour_mut().get_record(key);
                    pending.insert(id, (Instant::now(), tx));
                }
                Some(Cmd::Table(tx)) => {
                    let _ = tx.send(swarm.behaviour_mut().kbuckets().map(|b| b.num_entries()).sum());
                }
            },
            ev = swarm.select_next_some() => {
                if let SwarmEvent::Behaviour(Event::OutboundQueryProgressed { id, result, stats, step }) = ev {
                    match result {
                        QueryResult::GetClosestPeers(r) => {
                            if step.last {
                                let found = r.as_ref().map(|ok| ok.peers.len()).unwrap_or(0);
                                finish(&mut pending, id, r.is_ok(), stats.num_requests(), found);
                            }
                        }
                        QueryResult::PutRecord(r) => {
                            if step.last {
                                finish(&mut pending, id, r.is_ok(), stats.num_requests(), 0);
                            }
                        }
                        QueryResult::GetRecord(r) => {
                            // the first record found completes the operation (the query may go on to collect more)
                            let found = matches!(r, Ok(GetRecordOk::FoundRecord(_)));
                            if found || step.last {
                                finish(&mut pending, id, found, stats.num_requests(), found as usize);
                                if found {
                                    if let Some(mut q) = swarm.behaviour_mut().query_mut(&id) {
                                        q.finish();
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }
}

async fn net() {
    let nodes = env_u64("NODES", 30) as usize;
    let topo = std::env::var("TOPO").unwrap_or_else(|_| "ring".into());
    let degree = env_u64("DEGREE", 5) as usize;
    let ops = env_u64("OPS", 60) as usize;
    let concurrency = env_u64("CONCURRENCY", 1).max(1) as usize;
    let disjoint = env_flag("DISJOINT");
    let alpha = env_u64("ALPHA", 3) as usize;
    let op = std::env::var("OP").unwrap_or_else(|_| "lookup".into());
    let op_timeout = Duration::from_millis(env_u64("OP_TIMEOUT_MS", 90_000));
    let mut rng = Rng(env_u64("SEED", 1).max(1));

    let mut swarms: Vec<Swarm<Behaviour<MemoryStore>>> = Vec::new();
    let mut addrs = Vec::new();
    for _ in 0..nodes {
        let mut s = Swarm::new_ephemeral_tokio(|k| {
            let local = k.public().to_peer_id();
            Behaviour::with_config(local, MemoryStore::new(local), kad_config(disjoint, alpha))
        });
        let (a, _) = s.listen().with_memory_addr_external().await;
        s.behaviour_mut().set_mode(Some(Mode::Server));
        addrs.push(a);
        swarms.push(s);
    }
    let ids: Vec<PeerId> = swarms.iter().map(|s| *s.local_peer_id()).collect();
    for i in 0..nodes {
        let known: Vec<usize> = match topo.as_str() {
            "ring" => vec![(i + 1) % nodes, (i + nodes - 1) % nodes],
            _ => {
                let mut v = Vec::new();
                while v.len() < degree.min(nodes - 1) {
                    let j = rng.below(nodes);
                    if j != i && !v.contains(&j) {
                        v.push(j);
                    }
                }
                v
            }
        };
        for j in known {
            let a = addrs[j].clone();
            swarms[i].behaviour_mut().add_address(&ids[j], a);
        }
    }
    let mut txs = Vec::new();
    for s in swarms {
        let (tx, rx) = mpsc::unbounded_channel();
        tokio::spawn(node_task(s, rx));
        txs.push(tx);
    }
    let txs = Arc::new(txs);
    tokio::time::sleep(Duration::from_millis(env_u64("WARMUP_MS", 0))).await;
    // the routing tables the operations start from (a line of its own, not in the summary)
    let mut sizes = Vec::new();
    for tx in txs.iter() {
        let (t, r) = oneshot::channel();
        tx.send(Cmd::Table(t)).ok();
        sizes.push(r.await.unwrap_or(0));
    }
    println!(
        "TABLE,{:.2},{},{}",
        sizes.iter().sum::<usize>() as f64 / sizes.len().max(1) as f64,
        sizes.iter().min().unwrap_or(&0),
        sizes.iter().max().unwrap_or(&0)
    );

    // for `putget`, the keys are put first (from the nodes in turn, CONCURRENCY at a time, not measured as gets)
    let keys: Arc<Vec<RecordKey>> = Arc::new((0..ops).map(|i| RecordKey::new(&format!("perf-key-{i}"))).collect());
    let next = Arc::new(AtomicUsize::new(0));
    let c0 = cpu_seconds();
    let t = Instant::now();
    let mut workers = Vec::new();
    for _ in 0..concurrency {
        let txs = txs.clone();
        let next = next.clone();
        let keys = keys.clone();
        let op = op.clone();
        workers.push(tokio::spawn(async move {
            let mut out = Vec::new();
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= ops {
                    break;
                }
                let from = i % txs.len();
                let o = match op.as_str() {
                    "lookup" => {
                        let (tx, rx) = oneshot::channel();
                        txs[from].send(Cmd::Lookup(PeerId::random(), tx)).ok();
                        tokio::time::timeout(op_timeout, rx).await.ok().and_then(|r| r.ok())
                    }
                    _ => {
                        let (tx, rx) = oneshot::channel();
                        txs[from].send(Cmd::Put(keys[i].clone(), tx)).ok();
                        let put = tokio::time::timeout(op_timeout, rx).await.ok().and_then(|r| r.ok());
                        let (tx, rx) = oneshot::channel();
                        txs[(from + txs.len() / 2) % txs.len()].send(Cmd::Get(keys[i].clone(), tx)).ok();
                        let get = tokio::time::timeout(op_timeout, rx).await.ok().and_then(|r| r.ok());
                        match (put, get) {
                            (Some(p), Some(g)) => Some(Outcome {
                                ok: p.ok && g.ok,
                                latency: p.latency + g.latency,
                                requests: p.requests + g.requests,
                                found: g.found,
                            }),
                            _ => None,
                        }
                    }
                };
                out.push((i, o));
            }
            out
        }));
    }
    let mut results = Vec::new();
    for w in workers {
        results.extend(w.await.unwrap());
    }
    let total = t.elapsed();
    let cpu = cpu_seconds() - c0;
    results.sort_by_key(|(i, _)| *i);
    let mut lats: Vec<f64> = Vec::new();
    let (mut ok, mut stalls, mut reqs, mut hung) = (0usize, 0usize, 0u64, 0usize);
    for (i, o) in &results {
        match o {
            Some(o) => {
                let ms = o.latency.as_secs_f64() * 1e3;
                println!("LAT,{i},{ms:.3},{},{},{}", o.ok as u8, o.requests, o.found);
                lats.push(ms);
                ok += o.ok as usize;
                stalls += (ms > 1000.0) as usize;
                reqs += o.requests as u64;
            }
            None => {
                println!("LAT,{i},-1,0,0,0");
                hung += 1;
            }
        }
    }
    lats.sort_by(|a, b| a.partial_cmp(b).unwrap());
    let pct = |q: f64| if lats.is_empty() { 0.0 } else { lats[((q * lats.len() as f64).ceil() as usize).clamp(1, lats.len()) - 1] };
    println!(
        "CSV,net,{nodes},{topo},{op},{ops},{concurrency},{},{alpha},{:.1},{ok},{stalls},{:.3},{:.3},{:.3},{:.3},{:.2},{:.1},{hung}",
        disjoint as u8,
        total.as_secs_f64() * 1e3,
        pct(0.5),
        pct(0.9),
        pct(0.99),
        pct(1.0),
        reqs as f64 / results.len().max(1) as f64,
        cpu * 1e3
    );
    std::process::exit(0);
}

#[tokio::main]
async fn main() {
    match std::env::var("MODE").as_deref() {
        Ok("net") => net().await,
        _ => micro(),
    }
}
