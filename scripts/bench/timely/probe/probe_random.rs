//! [D5 probe] Random dataflows from timely's operator library, run under the monitors that
//! probe_patch.py adds (the frontier property at every `builder_rc` input; per-channel sequence
//! numbers of progress messages). Usage: probe_random SEED_FROM SEED_TO
//! Each (seed, configuration) prints one line: the pipeline, a digest of the (time, value) outputs,
//! the record count, the monitor counters, and whether every worker completed within its budget.
//! The digest is compared between the original and the fork by probe.sh.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::atomic::Ordering;

use timely::dataflow::channels::pact::{Exchange, Pipeline};
use timely::dataflow::operators::generic::Operator;
use timely::dataflow::operators::generic::builder_rc::OperatorBuilder;
use timely::dataflow::operators::{CapabilitySet, Concat, Input, ConnectLoop, Enter, Exchange as ExchangeOp, Inspect, Leave, LoopVariable, Probe};
use timely::dataflow::operators::vec::{Filter, Map, Partition, Broadcast};
use timely::dataflow::{InputHandle, ProbeHandle, Scope, Stream};
use timely::order::Product;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 { let mut x = self.0; x ^= x << 13; x ^= x >> 7; x ^= x << 17; self.0 = x; x }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

#[derive(Clone, Copy, Debug)]
enum Stage { Map(u64), Filter(u64), Exchange, Broadcast, ConcatCopy, Partition(u64), Stash, Batch, Region(Inner), Iterate(Inner, u64) }
#[derive(Clone, Copy, Debug)]
enum Inner { Exchange, Stash, Batch, Map(u64), MultiStamp, Region }

fn pipeline(seed: u64) -> Vec<Stage> {
    let mut r = Rng(seed.wrapping_mul(0x9E3779B97F4A7C15) | 1);
    let n = 2 + r.below(6);
    let inner = |r: &mut Rng, it: bool| match r.below(if it { 6 } else { 4 }) { 0 => Inner::Exchange, 1 => Inner::Stash, 2 => Inner::Map(1 + r.below(7)), 3 => Inner::Batch, 4 => Inner::MultiStamp, _ => Inner::Region };
    (0..n).map(|_| match r.below(10) {
        0 => Stage::Map(1 + r.below(13)),
        1 => Stage::Filter(2 + r.below(5)),
        2 => Stage::Exchange,
        3 => Stage::Broadcast,
        4 => Stage::ConcatCopy,
        5 => Stage::Partition(2 + r.below(3)),
        6 => Stage::Stash,
        7 => Stage::Batch,
        8 => { let i = inner(&mut r, false); Stage::Region(i) }
        _ => { let i = inner(&mut r, true); Stage::Iterate(i, 1 + r.below(2)) }
    }).collect()
}

/// Holds records under a capability for their time until the input frontier passes it.
fn stash<'s, T: timely::progress::Timestamp + std::hash::Hash>(s: Stream<'s, T, Vec<u64>>) -> Stream<'s, T, Vec<u64>> {
    s.unary_frontier::<timely::container::CapacityContainerBuilder<Vec<u64>>, _, _, _>(Pipeline, "Stash", |_cap, _info| {
        let mut stash: HashMap<timely::dataflow::operators::Capability<T>, Vec<u64>> = HashMap::new();
        move |(input, frontier), output| {
            input.for_each_stamp(|cap, data| {
                // once per message, under its stamp's first element (a multi-element stamp's
                // records are not duplicated)
                if let Some(t) = cap.stamp().iter().next() {
                    let c = cap.delayed(t, output.output_index());
                    stash.entry(c).or_insert_with(Vec::new).extend(data.flat_map(|d| d.drain(..)));
                }
            });
            stash.retain(|cap, vec| {
                if frontier.frontier().less_equal(cap.time()) { true } else {
                    output.session(cap).give_iterator(vec.drain(..));
                    false
                }
            });
        }
    })
}

/// Buffers records under one `CapabilitySet` holding a capability for each stamp element of the
/// buffered messages (minimal elements kept); whenever the input frontier moves, the buffer is
/// sent under the set (a stamp with as many elements as the set, PR #813's batching use) and the
/// set released. Capabilities are held only for pending data, so the operator terminates in loops.
fn batch<'s, T: timely::progress::Timestamp>(s: Stream<'s, T, Vec<u64>>) -> Stream<'s, T, Vec<u64>> {
    let mut builder = OperatorBuilder::new("Batch".to_owned(), s.scope());
    let mut input = builder.new_input(s, Pipeline);
    let (mut output, stream) = builder.new_output::<Vec<u64>>();
    builder.build(move |_caps| {
        let mut set: CapabilitySet<T> = CapabilitySet::new();
        let mut buffer: Vec<u64> = Vec::new();
        let mut last: Option<timely::progress::Antichain<T>> = None;
        move |frontiers| {
            input.for_each_stamp(|cap, data| {
                for t in cap.stamp().iter() { set.insert(cap.delayed(t, 0)); }
                for d in data { buffer.extend(d.drain(..)); }
            });
            let now = frontiers[0].frontier().to_owned();
            if last.as_ref() != Some(&now) {
                if !buffer.is_empty() {
                    let mut out = output.activate();
                    out.give(&set, &mut buffer);
                    buffer.clear();
                }
                set = CapabilitySet::new();
                last = Some(now);
            }
        }
    });
    stream
}

/// Re-sends each message inside an iterative scope under two incomparable times, `(o, i+1)` and
/// `(o+1, i)` for each stamp element `(o, i)` (a multi-element stamp, PR #813).
fn multi_stamp<'s>(s: Stream<'s, Product<u64, u64>, Vec<u64>>) -> Stream<'s, Product<u64, u64>, Vec<u64>> {
    let mut builder = OperatorBuilder::new("MultiStamp".to_owned(), s.scope());
    let mut input = builder.new_input(s, Pipeline);
    let (mut output, stream) = builder.new_output::<Vec<u64>>();
    builder.build(move |_caps| {
        move |_frontiers| {
            let mut out = output.activate();
            input.for_each_stamp(|cap, data| {
                let mut set = CapabilitySet::new();
                for t in cap.stamp().iter() {
                    set.insert(cap.delayed(&Product::new(t.outer, t.inner + 1), 0));
                    set.insert(cap.delayed(&Product::new(t.outer + 1, t.inner), 0));
                }
                for d in data { out.give(&set, d); }
            });
        }
    });
    stream
}

fn apply_inner<'s, T: timely::progress::Timestamp + std::hash::Hash>(s: Stream<'s, T, Vec<u64>>, i: Inner) -> Stream<'s, T, Vec<u64>> {
    match i {
        Inner::Exchange => s.exchange(|x: &u64| x.wrapping_mul(31)),
        Inner::Stash => stash(s),
        Inner::Batch => batch(s),
        Inner::Map(k) => s.map(move |x| x + 4 * k),
        Inner::MultiStamp => s, // only inside an iterative scope (handled there)
        Inner::Region => { let sc = s.scope(); sc.region(move |r| s.enter(r).exchange(|x: &u64| x.wrapping_mul(17)).leave(sc)) }
    }
}

fn build<'s>(scope: Scope<'s, u64>, mut s: Stream<'s, u64, Vec<u64>>, stages: &[Stage]) -> Stream<'s, u64, Vec<u64>> {
    for st in stages {
        s = match *st {
            Stage::Map(k) => s.map(move |x| (x * k + 1) % 100_003),
            Stage::Filter(m) => s.filter(move |x| x % m != 0),
            Stage::Exchange => s.exchange(|x: &u64| *x),
            Stage::Broadcast => s.filter(|x| x % 5 == 0).broadcast(),
            Stage::ConcatCopy => { let c = s.clone().map(|x| (x + 7) % 100_003).filter(|x| x % 3 == 0); s.concat(c) }
            Stage::Partition(p) => {
                let parts = s.partition(p, move |x| (x % p, x));
                let mut it = parts.into_iter();
                let mut acc = it.next().unwrap();
                for q in it { acc = acc.concat(q.exchange(|x: &u64| *x + 1)); }
                acc
            }
            Stage::Stash => stash(s),
            Stage::Batch => batch(s),
            Stage::Region(i) => { let outer = scope; scope.region(move |r| apply_inner(s.enter(r), i).leave(outer)) }
            Stage::Iterate(i, step) => {
                let outer = scope;
                scope.iterative::<u64, _, _>(move |inner| {
                    // each record goes around the loop `x % 3` times
                    let (handle, cycle) = inner.loop_variable::<Vec<u64>>(step);
                    let entered = s.enter(inner).map(|x| (x % 25_000) * 4 + (x % 3));
                    let mut body = entered.concat(cycle);
                    body = match i { Inner::MultiStamp => multi_stamp(body), other => apply_inner(body, other) };
                    body.clone().filter(|x| x % 4 > 0).map(|x| x - 1).connect_loop(handle);
                    body.filter(|x| x % 4 == 0).map(|x| (x / 4) % 100_003).leave(outer)
                })
            }
        };
    }
    s
}

fn run(seed: u64, config: timely::Config, cname: &str) {
    let stages = pipeline(seed);
    timely::monitor::reset();
    let st2 = stages.clone();
    let guards = timely::execute(config, move |worker| {
        let index = worker.index();
        let mut input = InputHandle::new();
        let probe = ProbeHandle::new();
        let seen = Rc::new(RefCell::new(Vec::new()));
        let seen2 = Rc::clone(&seen);
        let st3 = st2.clone();
        worker.dataflow::<u64, _, _>(|scope| {
            let s = scope.input_from(&mut input);
            build(scope, s, &st3).inspect_core(move |e| if let Ok((stamp, data)) = e {
                for x in data.iter() { seen2.borrow_mut().push((stamp.elements().to_vec(), *x)); }
            }).probe_with(&probe);
        });
        let mut r = Rng(seed ^ (index as u64 + 1) * 7919);
        let mut stuck = false;
        let mut epoch = 0u64;
        for _ in 0..(3 + r.below(5)) {
            for _ in 0..(1 + r.below(20)) { input.send(r.below(1000)); }
            epoch += 1 + r.below(2);
            input.advance_to(epoch);
            for _ in 0..r.below(30) { worker.step(); }
        }
        drop(input);
        let mut steps = 0;
        while worker.step() { steps += 1; if steps > 2_000_000 { stuck = true; break; } }
        let _ = &probe;
        for id in worker.installed_dataflows() { worker.drop_dataflow(id); }
        let s = seen.borrow().clone();
        (s, stuck)
    }).unwrap();
    let mut all = Vec::new(); let mut stuck = 0;
    for g in guards.join() { let (s, k) = g.unwrap(); all.extend(s); if k { stuck += 1; } }
    all.sort();
    // over the record values only: the stamps a batching operator sends depend on scheduling
    let mut values: Vec<u64> = all.iter().map(|(_, x)| *x).collect();
    values.sort();
    let digest = values.iter().fold(1469598103934665603u64, |h, x| (h ^ (x + 1_000_003)).wrapping_mul(1099511628211));
    println!("seed {} {} records {} digest {:016x} frontier {}/{} seq {}/{} stuck {} stages {:?}",
        seed, cname, all.len(), digest,
        timely::monitor::FRONTIER_VIOLATIONS.load(Ordering::Relaxed), timely::monitor::FRONTIER_CHECKED.load(Ordering::Relaxed),
        timely::monitor::SEQ_VIOLATIONS.load(Ordering::Relaxed), timely::monitor::SEQ_CHECKED.load(Ordering::Relaxed),
        stuck, stages);
}

fn main() {
    let from: u64 = std::env::args().nth(1).map(|s| s.parse().unwrap()).unwrap_or(0);
    let to: u64 = std::env::args().nth(2).map(|s| s.parse().unwrap()).unwrap_or(50);
    for seed in from..to {
        run(seed, timely::Config::process(1), "process-1");
        run(seed, timely::Config::process(2), "process-2");
        run(seed, timely::Config::process(4), "process-4");
        run(seed, timely::Config { communication: timely::CommunicationConfig::ProcessBinary(2), worker: timely::WorkerConfig::default() }, "binary-2");
        run(seed, timely::Config { communication: timely::CommunicationConfig::ProcessBinary(4), worker: timely::WorkerConfig::default() }, "binary-4");
    }
}
