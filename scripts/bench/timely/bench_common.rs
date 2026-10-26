// Shared benchmark body (port-audit §6): compiled once against the original
// timely progress module (cargo) and once against the port (verus --compile
// --no-verify). Only `super::prelude` differs. Each line: name,iters,ns/op,checksum.
use super::prelude::*;
use super::diff_common::build_chain;
use std::time::Instant;

fn report(name: &str, iters: usize, t: Instant, acc: u64) {
    let el = t.elapsed();
    println!("{},{},{:.1},ns/op,{}", name, iters, el.as_nanos() as f64 / iters as f64, acc);
}

/// ChangeBatch<u64>: `update` over a small key range (T10: SmallVec in the port is a Vec).
fn bench_change_batch() {
    for &keys in &[4u64, 64, 1024] {
        let iters = 2_000_000usize;
        let mut b: ChangeBatch<u64> = ChangeBatch::new();
        let mut acc = 0u64;
        let mut x = 0x9E37_79B9_7F4A_7C15u64;
        let t = Instant::now();
        for i in 0..iters {
            x ^= x << 13; x ^= x >> 7; x ^= x << 17;
            b.update(x % keys, if i % 2 == 0 { 1 } else { -1 });
            if i % 4096 == 4095 { acc = acc.wrapping_add(b.len() as u64); }
        }
        acc = acc.wrapping_add(b.len() as u64);
        report(&format!("ChangeBatch::update keys={}", keys), iters, t, acc);
    }
    // the frontier-sized case: a 2-element batch moved through drain_into
    let iters = 2_000_000usize;
    let mut a: ChangeBatch<u64> = ChangeBatch::new();
    let mut b: ChangeBatch<u64> = ChangeBatch::new();
    let mut acc = 0u64;
    let t = Instant::now();
    for i in 0..iters {
        a.update(i as u64, 1);
        a.update(i as u64 + 1, -1);
        a.drain_into(&mut b);
        acc = acc.wrapping_add(b.len() as u64);
        if i % 64 == 63 { b.clear(); }
    }
    report("ChangeBatch::drain_into 2-elem", iters, t, acc);
}

/// MutableAntichain<Product<u64,u64>>: `update_iter` with a precomputed nonneg walk.
fn bench_mutable_antichain() {
    let iters = 400_000usize;
    let mut x = 0x2545_F491_4F6C_DD1Du64;
    let mut counts = std::collections::BTreeMap::new();
    let mut updates: Vec<(Product<u64, u64>, i64)> = Vec::with_capacity(iters);
    for _ in 0..iters {
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        let tm = Product::new((x >> 8) % 8, (x >> 16) % 8);
        let cur = *counts.get(&tm).unwrap_or(&0i64);
        let v = if cur > 0 && x % 2 == 0 { -1 } else { 1 };
        *counts.entry(tm).or_insert(0) += v;
        updates.push((tm, v));
    }
    let mut ma: MutableAntichain<Product<u64, u64>> = MutableAntichain::new();
    let mut acc = 0u64;
    let t = Instant::now();
    for u in updates.iter() {
        acc = acc.wrapping_add(ma.update_iter(std::iter::once(*u)).count() as u64);
    }
    report("MutableAntichain::update_iter", iters, t, acc);
}

/// reachability Tracker: a chain of `nodes` operators, one pointstamp moving
/// forward in time at the chain's head, `propagate_all` each step.
fn bench_tracker() {
    for &nodes in &[4usize, 16, 64] {
        let mut builder: Builder<u64> = Builder::new();
        for n in 0..nodes {
            let mut pc = PortConnectivityBuilder::default();
            pc.insert(0, 0u64);
            builder.add_node(n, 1, 1, vec![pc.freeze()]);
        }
        for n in 0..nodes - 1 { builder.add_edge(Source::new(n, 0), Target::new(n + 1, 0)); }
        let (mut tracker, _) = builder.build(None);
        tracker.update_source(Source::new(0, 0), 0, 1);
        tracker.propagate_all();
        let _ = tracker.pushed().0.drain().count();
        let iters = 200_000usize;
        let mut acc = 0u64;
        let t = Instant::now();
        for i in 0..iters as u64 {
            tracker.update_source(Source::new(0, 0), i + 1, 1);
            tracker.update_source(Source::new(0, 0), i, -1);
            tracker.propagate_all();
            acc = acc.wrapping_add(tracker.pushed().0.drain().count() as u64);
        }
        report(&format!("Tracker::propagate_all chain={}", nodes), iters, t, acc);
    }
}

/// Subgraph<RootT, u64>: a chain of toys; each iteration sends one message at the
/// current time, advances the parent position, and schedules the subgraph once.
fn bench_subgraph() {
    for &(children, eager) in &[(2usize, true), (8, true), (8, false)] {
        let worker = worker(eager);
        let (input_counts, first_inbox, sub) = build_chain(&worker, children, false);
        let (_summary, shared, mut sched) = Box::new(sub).initialize();
        shared.borrow_mut().frontiers[0].update(ROOT, 1);
        let iters = 200_000usize;
        let mut acc = 0u64;
        let t = Instant::now();
        for i in 0..iters as u64 {
            input_counts.borrow_mut().update(i, 1);
            first_inbox.borrow_mut().update(i, 1);
            worker.activations().borrow_mut().activate(&[0, 1]);
            worker.activations().borrow_mut().advance();
            let more = sched.schedule();
            acc = acc.wrapping_add(more as u64);
            let mut sp = shared.borrow_mut();
            acc = acc.wrapping_add(sp.produceds[0].drain().count() as u64);
            sp.consumeds[0].clear(); sp.internals[0].clear();
        }
        report(&format!("Subgraph::schedule chain={} eager={}", children, eager), iters, t, acc);
    }
}

/// Construction-heavy use (where SmallVec's inline storage avoids a heap
/// allocation per instance): a fresh one-element batch and antichain per
/// iteration, as `vec![ChangeBatch::new(); n]` / `Antichain::from_elem` sites do.
fn bench_alloc() {
    let iters = 2_000_000usize;
    let mut acc = 0u64;
    let t = Instant::now();
    for i in 0..iters as u64 {
        // black_box: with inline storage the whole body is pure and would be optimized away
        let b: ChangeBatch<u64> = std::hint::black_box(ChangeBatch::new_from(std::hint::black_box(i), 1));
        let a: Antichain<u64> = std::hint::black_box(Antichain::from_elem(std::hint::black_box(i)));
        acc = acc.wrapping_add(b.unstable_internal_updates().len() as u64 + a.len() as u64);
    }
    report("ChangeBatch::new_from + Antichain::from_elem", iters, t, acc);
    let iters = 1_000_000usize;
    let mut acc = 0u64;
    let t = Instant::now();
    for i in 0..iters as u64 {
        let mut ma: MutableAntichain<u64> = std::hint::black_box(MutableAntichain::new());
        acc = acc.wrapping_add(ma.update_iter([(std::hint::black_box(i), 1), (i + 1, 1)].into_iter()).count() as u64);
    }
    report("MutableAntichain::new + 2 updates", iters, t, acc);
}

pub fn main() {
    let only = std::env::var("BENCH_ONLY").unwrap_or_default();
    if only.is_empty() || only == "alloc" { bench_alloc(); }
    if only.is_empty() || only == "batch" { bench_change_batch(); }
    if only.is_empty() || only == "antichain" { bench_mutable_antichain(); }
    if only.is_empty() || only == "tracker" { bench_tracker(); }
    if only.is_empty() || only == "subgraph" { bench_subgraph(); }
}
