// Shared benchmark body: compiled once against the original raft-rs (cargo) and
// once against the port (verus --compile --no-verify). Only `super::prelude`
// differs between the two builds.
use super::prelude::*;
use std::time::Instant;

fn make_node(id: u64, voters: Vec<u64>) -> RawNode<MemStorage> {
    let cs = ConfState::from((voters, vec![]));
    let storage = MemStorage::new_with_conf_state(cs);
    let mut cfg = Config::new(id);
    cfg.election_tick = 10;
    cfg.heartbeat_tick = 3;
    RawNode::new(&cfg, storage, &logger()).unwrap()
}

fn bench_new(iters: usize) {
    let t = Instant::now();
    let mut acc = 0u64;
    for _ in 0..iters {
        let n = make_node(1, vec![1]);
        acc = acc.wrapping_add(n.raft.term);
    }
    let el = t.elapsed();
    println!("RawNode::new,{},{:.1},ns/op,{}", iters, el.as_nanos() as f64 / iters as f64, acc);
}

fn bench_leader_propose() {
    for &size in &[0usize, 32, 128, 512, 1024, 4096, 16384] {
        let iters = if size == 0 { 200_000 } else { std::cmp::min(200_000, (256usize << 20) / size) };
        let mut node = make_node(1, vec![1]);
        node.raft.become_candidate();
        node.raft.become_leader();
        let t = Instant::now();
        for _ in 0..iters {
            node.propose(vec![0u8; 8], vec![0u8; size]).unwrap();
        }
        let el = t.elapsed();
        let ns = el.as_nanos() as f64 / iters as f64;
        let mbps = if size > 0 { (size as f64 * iters as f64) / el.as_secs_f64() / (1024.0 * 1024.0) } else { 0.0 };
        println!("leader_propose/{},{},{:.1},ns/op,{:.0} MiB/s", size, iters, ns, mbps);
    }
}

// Mirrors raft-rs benches/suites/raw_node.rs::test_ready_raft_node (minus the
// snapshot it builds and never uses): 100 new 32 KiB entries, 100 committed
// 32 KiB entries, 100 messages.
fn ready_node() -> RawNode<MemStorage> {
    let mut node = make_node(1, vec![1]);
    node.raft.become_candidate();
    node.raft.become_leader();
    let unstable = node.raft.raft_log.unstable_entries().to_vec();
    log_mut(&mut node.raft).stable_entries(1, 1);
    log_mut(&mut node.raft).store.wl().append(&unstable).unwrap();
    node.raft.on_persist_entries(1, 1);
    node.raft.commit_apply(1);
    let mut entries = vec![];
    for i in 1..101u64 {
        let mut e = Entry::default();
        e.data = vec![0u8; 32 * 1024].into();
        e.context = vec![].into();
        e.index = i;
        e.term = 1;
        entries.push(e);
    }
    let _ = node.raft.append_entry(&mut entries);
    let unstable = node.raft.raft_log.unstable_entries().to_vec();
    log_mut(&mut node.raft).stable_entries(101, 1);
    log_mut(&mut node.raft).store.wl().append(&unstable).unwrap();
    node.raft.on_persist_entries(101, 1);
    for _ in 0..100 {
        node.raft.msgs.push(Message::default());
    }
    log_mut(&mut node.raft).committed = 1;
    node
}

fn bench_ready(iters: usize) {
    let mut total = 0u128;
    let mut acc = 0usize;
    for _ in 0..iters {
        let mut node = ready_node();
        let t = Instant::now();
        let rd = node.ready();
        total += t.elapsed().as_nanos();
        acc += rd.entries().len() + rd.committed_entries().len() + rd.messages().len();
    }
    println!("RawNode::ready,{},{:.1},ns/op,{}", iters, total as f64 / iters as f64, acc);
}

struct Cluster {
    nodes: Vec<RawNode<MemStorage>>,
    leader_committed: usize,
}

impl Cluster {
    fn new(n: u64) -> Cluster {
        let voters: Vec<u64> = (1..=n).collect();
        let nodes = (1..=n).map(|id| make_node(id, voters.clone())).collect();
        Cluster { nodes, leader_committed: 0 }
    }

    /// Runs the ready/persist/advance loop and delivers every message until quiet.
    fn process(&mut self, leader: usize) {
        loop {
            let mut any = false;
            let n = self.nodes.len();
            for i in 0..n {
                if !self.nodes[i].has_ready() {
                    continue;
                }
                any = true;
                let mut rd = self.nodes[i].ready();
                let mut msgs = rd.take_messages();
                if let Some(hs) = rd.hs() {
                    let hs = hs.clone();
                    log_mut(&mut self.nodes[i].raft).store.wl().set_hardstate(hs);
                }
                let ents = rd.take_entries();
                if !ents.is_empty() {
                    log_mut(&mut self.nodes[i].raft).store.wl().append(&ents).unwrap();
                }
                let c = rd.take_committed_entries().len();
                // non-leaders hand out their messages only after persisting (raft-rs protocol)
                msgs.extend(rd.take_persisted_messages());
                let mut light = self.nodes[i].advance(rd);
                msgs.extend(light.take_messages());
                let c2 = light.take_committed_entries().len();
                if i == leader {
                    self.leader_committed += c + c2;
                }
                self.nodes[i].advance_apply();
                for m in msgs {
                    let to = m.to as usize;
                    if to >= 1 && to <= n {
                        let _ = self.nodes[to - 1].step(m);
                    }
                }
            }
            if !any {
                break;
            }
        }
    }
}

fn bench_cluster(n: u64, batch: usize, size: usize, proposals: usize) {
    let mut c = Cluster::new(n);
    c.nodes[0].campaign().unwrap();
    c.process(0);
    assert!(c.nodes[0].raft.state == StateRole::Leader, "node 1 should lead");
    c.leader_committed = 0;
    let rounds = proposals / batch;
    let t = Instant::now();
    for _ in 0..rounds {
        for _ in 0..batch {
            c.nodes[0].propose(vec![], vec![0u8; size]).unwrap();
        }
        c.process(0);
    }
    let el = t.elapsed();
    let done = c.leader_committed;
    println!(
        "cluster/n{}/batch{}/size{},{},{:.1},ns/op,{:.0} props/s",
        n, batch, size, done, el.as_nanos() as f64 / done as f64, done as f64 / el.as_secs_f64()
    );
}

/// Throughput: `proposals` entries of `size` bytes, `batch` per round; reports
/// committed entries per second on the leader.
fn bench_throughput(n: u64, batch: usize, size: usize, proposals: usize) {
    let mut c = Cluster::new(n);
    c.nodes[0].campaign().unwrap();
    c.process(0);
    assert!(c.nodes[0].raft.state == StateRole::Leader, "node 1 should lead");
    c.leader_committed = 0;
    let rounds = proposals / batch;
    let t = Instant::now();
    for _ in 0..rounds {
        for _ in 0..batch {
            c.nodes[0].propose(vec![], vec![0u8; size]).unwrap();
        }
        c.process(0);
    }
    let el = t.elapsed();
    let done = c.leader_committed;
    println!(
        "throughput,n{},batch{},size{},{} props/s,{} committed in {:.3} s",
        n, batch, size, (done as f64 / el.as_secs_f64()) as u64, done, el.as_secs_f64()
    );
}

/// Latency: one proposal at a time, propose → leader commit (the full
/// append / persist / response / commit round trip, in-process, no network).
fn bench_latency(n: u64, size: usize, samples: usize) {
    let mut c = Cluster::new(n);
    c.nodes[0].campaign().unwrap();
    c.process(0);
    assert!(c.nodes[0].raft.state == StateRole::Leader, "node 1 should lead");
    let mut lat: Vec<u64> = Vec::with_capacity(samples);
    for _ in 0..samples {
        let before = c.leader_committed;
        let t = Instant::now();
        c.nodes[0].propose(vec![], vec![0u8; size]).unwrap();
        c.process(0);
        let el = t.elapsed().as_nanos() as u64;
        assert!(c.leader_committed == before + 1, "exactly one commit per proposal");
        lat.push(el);
    }
    lat.sort_unstable();
    let pct = |q: f64| lat[((lat.len() as f64 - 1.0) * q) as usize];
    let mean = lat.iter().sum::<u64>() as f64 / lat.len() as f64;
    println!(
        "latency,n{},size{},p50={} ns,p90={} ns,p99={} ns,mean={:.0} ns",
        n, size, pct(0.5), pct(0.9), pct(0.99), mean
    );
}

pub fn main() {
    let only = std::env::var("BENCH_ONLY").unwrap_or_default();
    if only == "tput" {
        for &(n, batch, size) in &[(3u64, 1usize, 64usize), (3, 16, 64), (3, 64, 64), (3, 256, 64), (3, 16, 1024), (5, 16, 64), (5, 64, 64)] {
            bench_throughput(n, batch, size, 200_000);
        }
        for &(n, size) in &[(3u64, 64usize), (3, 1024), (5, 64)] {
            bench_latency(n, size, 100_000);
        }
        return;
    }
    if only == "propose" {
        bench_leader_propose();
        return;
    }
    if only == "cluster" {
        bench_cluster(3, 16, 64, 200_000);
        return;
    }
    // warm-up
    bench_new(2000);
    for _round in 0..2 {
        println!("--- round");
        bench_new(20_000);
        bench_leader_propose();
        bench_ready(100);
        bench_cluster(3, 1, 64, 30_000);
        bench_cluster(3, 16, 64, 60_000);
        bench_cluster(3, 16, 1024, 60_000);
        bench_cluster(5, 16, 64, 60_000);
    }
}
