// Differential test (port-audit §6): the same deterministic scenarios are
// driven against the original timely progress module and against the port;
// every observable (batch contents, frontiers, pushed pointstamp changes,
// per-operator implications, the subgraph's reported progress) is printed and
// the two traces must be byte-identical. Compiled twice like bench_common.rs;
// only `super::prelude` differs.
//
// Scenarios (DIFF_CFG):
//   0  ChangeBatch<u64>: random update/compact/drain_into/len/is_empty
//   1  MutableAntichain<Product<u64,u64>>: random update_iter on a nonneg multiset
//   2  reachability Tracker: random DAG with +1 back edges, random source/target
//      pointstamp updates, propagate_all, pushed changes and implications
//   3  Subgraph<RootT, u64> with a chain of toy child operators driven by input
//      counts and parent frontier changes, scheduled until quiescent
//   4  as 3 in demand (non-eager) progress mode
//   5  [D7] nested scope: Subgraph<RootT, u64> holding a Subgraph<u64, Product<u64,u64>>
//      (a non-local child) with a chain of toy operators over Product timestamps
//   6  as 5 in demand progress mode
use super::prelude::*;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::rc::Rc;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: u64) -> u64 { self.next() % n }
}

fn env(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn show_batch<T: Clone + Ord + std::fmt::Debug>(name: &str, b: &mut ChangeBatch<T>) {
    let mut v: Vec<(T, i64)> = b.iter().cloned().collect();
    v.sort();
    println!("{} len={} {:?}", name, v.len(), v);
}

// ---------------------------------------------------------------- cfg 0
fn cfg_change_batch(rng: &mut Rng, steps: u64) {
    let mut a: ChangeBatch<u64> = ChangeBatch::new();
    let mut b: ChangeBatch<u64> = ChangeBatch::new();
    for step in 0..steps {
        match rng.below(10) {
            0..=5 => {
                let t = rng.below(16);
                let v = rng.below(5) as i64 - 2;
                a.update(t, v);
            }
            6 => { a.compact(); println!("compact dirty={} len={}", a.is_dirty(), a.len()); }
            7 => { a.drain_into(&mut b); println!("drain_into b.len={} a.empty={}", b.len(), a.is_empty()); }
            8 => { let c: Vec<(u64, i64)> = a.drain().collect(); println!("drain {:?}", c); }
            _ => {
                let t = rng.below(16);
                let n = rng.below(4) as usize;
                a.extend((0..n).map(|i| (t + i as u64, 1i64)));
                println!("extend n={} len={}", n, a.len());
            }
        }
        if step % 25 == 24 { show_batch("a", &mut a); show_batch("b", &mut b); }
    }
    show_batch("a", &mut a);
    show_batch("b", &mut b);
}

// ---------------------------------------------------------------- cfg 1
fn cfg_mutable_antichain(rng: &mut Rng, steps: u64) {
    let mut ma: MutableAntichain<Product<u64, u64>> = MutableAntichain::new();
    let mut counts: BTreeMap<Product<u64, u64>, i64> = BTreeMap::new();
    for step in 0..steps {
        let n = 1 + rng.below(4) as usize;
        let mut updates = Vec::new();
        for _ in 0..n {
            let t = Product::new(rng.below(6), rng.below(6));
            let cur = *counts.get(&t).unwrap_or(&0);
            // keep the multiset nonneg: remove only what is there
            let v = if cur > 0 && rng.below(2) == 0 { -(1 + rng.below(cur as u64) as i64) } else { 1 + rng.below(3) as i64 };
            *counts.entry(t).or_insert(0) += v;
            updates.push((t, v));
        }
        let changes: Vec<(Product<u64, u64>, i64)> = ma.update_iter(updates.into_iter()).collect(); // `.into_iter()`: the port's update_iter takes an Iterator (T3)
        let frontier: Vec<Product<u64, u64>> = ma.frontier().iter().cloned().collect();
        println!("step {} changes {:?} frontier {:?}", step, changes.iter().map(|(t, d)| (t.outer, t.inner, *d)).collect::<Vec<_>>(), frontier.iter().map(|t| (t.outer, t.inner)).collect::<Vec<_>>());
        let q = Product::new(rng.below(6), rng.below(6));
        println!("  less_than({},{})={} less_equal={} count_for={} empty={}", q.outer, q.inner, ma.less_than(&q), ma.less_equal(&q), ma.count_for(&q), ma.is_empty());
    }
}

// ---------------------------------------------------------------- cfg 2
fn random_builder(rng: &mut Rng, nodes: usize) -> (Builder<u64>, Vec<(usize, usize)>) {
    let mut builder: Builder<u64> = Builder::new();
    let mut shape = Vec::new();
    // node 0 is "the outside": `outs` outputs feed the graph, `ins` inputs receive from it
    for index in 0..nodes {
        let inputs = 1 + rng.below(2) as usize;
        let outputs = 1 + rng.below(2) as usize;
        let mut summary: Connectivity<u64> = Vec::new();
        for _i in 0..inputs {
            let mut pc = PortConnectivityBuilder::default();
            for o in 0..outputs {
                if rng.below(4) != 0 { pc.insert(o, rng.below(2)); }
            }
            summary.push(pc.freeze());
        }
        builder.add_node(index, inputs, outputs, summary);
        shape.push((inputs, outputs));
    }
    // forward edges carry summary 0 implicitly; a back edge is only safe if the
    // target node's own summaries increment, so back edges go to nodes whose
    // summaries we force to +1 below (we simply skip them: acyclic graphs here)
    for s in 0..nodes {
        for sp in 0..shape[s].1 {
            let k = rng.below(3);
            for _ in 0..k {
                let t = s + 1 + rng.below((nodes - s) as u64) as usize;
                if t < nodes { builder.add_edge(Source::new(s, sp), Target::new(t, rng.below(shape[t].0 as u64) as usize)); }
            }
        }
    }
    (builder, shape)
}

fn show_tracker(tracker: &mut Tracker<u64>, nodes: usize) {
    let (pushed, per_op) = tracker.pushed();
    let mut v: Vec<((usize, u8, usize), u64, i64)> = pushed.drain().map(|((l, t), d)| ((l.node, if l.is_target() { 0 } else { 1 }, match l.port { Port::Target(p) => p, Port::Source(p) => p }), t, d)).collect();
    v.sort();
    println!("pushed {:?}", v);
    for n in 0..nodes {
        let st = &per_op[n];
        let targets: Vec<Vec<u64>> = st.targets.iter().map(|p| p.implications.frontier().iter().cloned().collect()).collect();
        let sources: Vec<Vec<u64>> = st.sources.iter().map(|p| p.implications.frontier().iter().cloned().collect()).collect();
        println!("  node {} caps={} targets {:?} sources {:?}", n, st.cap_counts, targets, sources);
    }
}

fn cfg_tracker(rng: &mut Rng, steps: u64) {
    let nodes = 3 + rng.below(4) as usize;
    let (builder, shape) = random_builder(rng, nodes);
    println!("acyclic={} nodes={} shape={:?}", builder.is_acyclic(), nodes, shape);
    let (mut tracker, summary) = builder.build(None);
    for (i, pc) in summary.iter().enumerate() {
        let ports: Vec<(usize, Vec<u64>)> = pc.iter_ports().map(|(o, a)| (o, a.elements().to_vec())).collect();
        println!("scope summary in {} -> {:?}", i, ports);
    }
    let mut counts: BTreeMap<(usize, u8, usize, u64), i64> = BTreeMap::new();
    for step in 0..steps {
        let n = 1 + rng.below(3) as usize;
        for _ in 0..n {
            let node = rng.below(nodes as u64) as usize;
            let is_target = rng.below(2) == 0;
            let port = rng.below(if is_target { shape[node].0 } else { shape[node].1 } as u64) as usize;
            let t = rng.below(8);
            let key = (node, is_target as u8, port, t);
            let cur = *counts.get(&key).unwrap_or(&0);
            let v = if cur > 0 && rng.below(2) == 0 { -(1 + rng.below(cur as u64) as i64) } else { 1 + rng.below(2) as i64 };
            *counts.entry(key).or_insert(0) += v;
            if is_target { tracker.update_target(Target::new(node, port), t, v); } else { tracker.update_source(Source::new(node, port), t, v); }
        }
        tracker.propagate_all();
        println!("step {} tracking={}", step, tracker.tracking_anything());
        show_tracker(&mut tracker, nodes);
        let q = rng.below(8);
        let node = rng.below(nodes as u64) as usize;
        println!("  is_global(target {} 0, {})={}", node, q, tracker.is_global(Location::new_target(node, 0), &q));
    }
}

// ---------------------------------------------------------------- cfg 3/4
/// A toy operator: one input, one output, identity summary, one capability.
/// Each schedule it consumes whatever its inbox holds, produces the same
/// counts downstream, and moves its capability to the input frontier (or
/// drops it once the input frontier is empty). Deterministic given its inputs.
pub struct Toy<T: Timestamp> {
    pub name: String,
    pub path: Vec<usize>,
    pub shared: Rc<RefCell<SharedProgress<T>>>,
    pub inbox: Rc<RefCell<ChangeBatch<T>>>,
    pub outbox: Rc<RefCell<ChangeBatch<T>>>,
    pub input_frontier: MutableAntichain<T>,
    pub cap: Option<T>,
    pub notify: Vec<FrontierInterest>,
    pub rounds: usize,
    /// print the trace (the benchmark runs silent)
    pub verbose: bool,
    /// the worker's activation tracker and the downstream toy's path: in
    /// timely a data message activates its receiver through the pusher's
    /// activator; the harness has no data plane, so the producer does it
    pub activations: Rc<RefCell<Activations>>,
    pub next_path: Option<Vec<usize>>,
}

impl<T: Timestamp> Operate<T> for Toy<T> {
    fn inputs(&self) -> usize { 1 }
    fn outputs(&self) -> usize { 1 }
    fn initialize(self: Box<Self>) -> (Connectivity<T::Summary>, Rc<RefCell<SharedProgress<T>>>, Box<dyn Schedule>) {
        let mut pc = PortConnectivityBuilder::default();
        pc.insert(0, <T::Summary as Default>::default());
        let conn: Connectivity<T::Summary> = vec![pc.freeze()];
        if let Some(c) = self.cap.clone() { self.shared.borrow_mut().internals[0].update(c, 1); }
        let shared = Rc::clone(&self.shared);
        (conn, shared, self)
    }
    fn notify_me(&self) -> &[FrontierInterest] { &self.notify }
}

impl<T: Timestamp> Schedule for Toy<T> {
    fn name(&self) -> &str { &self.name }
    fn path(&self) -> &[usize] { &self.path }
    fn schedule(&mut self) -> bool {
        self.rounds += 1;
        let mut sp = self.shared.borrow_mut();
        let changes: Vec<(T, i64)> = sp.frontiers[0].drain().collect();
        if !changes.is_empty() {
            let _ = self.input_frontier.update_iter(changes.iter().cloned());
            let f: Vec<T> = self.input_frontier.frontier().iter().cloned().collect();
            if self.verbose { println!("    {} frontier changes {:?} -> {:?}", self.name, changes, f); }
        }
        let incoming: Vec<(T, i64)> = self.inbox.borrow_mut().drain().collect();
        for (t, n) in incoming.iter() {
            sp.consumeds[0].update(t.clone(), *n);
            sp.produceds[0].update(t.clone(), *n);
            self.outbox.borrow_mut().update(t.clone(), *n);
        }
        if !incoming.is_empty() { if let Some(p) = &self.next_path { self.activations.borrow_mut().activate(&p[..]); } }
        if self.verbose && !incoming.is_empty() { println!("    {} consumed {:?}", self.name, incoming); }
        // capability: follow the input frontier, drop when the input is closed
        let target = self.input_frontier.frontier().iter().cloned().next();
        match (self.cap.clone(), target) {
            (Some(c), None) => { sp.internals[0].update(c.clone(), -1); self.cap = None; if self.verbose { println!("    {} drops cap {:?}", self.name, c); } }
            (Some(c), Some(t)) if t > c => { sp.internals[0].update(c.clone(), -1); sp.internals[0].update(t.clone(), 1); self.cap = Some(t.clone()); if self.verbose { println!("    {} cap {:?} -> {:?}", self.name, c, t); } }
            _ => {}
        }
        self.cap.is_some()
    }
}

fn show_shared(name: &str, sp: &mut SharedProgress<RootT>) {
    let c: Vec<(RootT, i64)> = sp.consumeds[0].drain().collect();
    let i: Vec<(RootT, i64)> = sp.internals[0].drain().collect();
    let p: Vec<(RootT, i64)> = sp.produceds[0].drain().collect();
    println!("  {} consumed {:?} internal {:?} produced {:?}", name, c, i, p);
}

/// A subgraph holding a chain of `children` toys between one input and one
/// output. Returns the input message counter (the subgraph's view), the first
/// toy's inbox (the toys' view; the driver keeps the two consistent) and the
/// built subgraph.
pub fn build_chain(worker: &Worker, children: usize, verbose: bool) -> (Rc<RefCell<ChangeBatch<u64>>>, Rc<RefCell<ChangeBatch<u64>>>, Subgraph<RootT, u64>) {
    let mut builder: SubgraphBuilder<u64> = SubgraphBuilder::new_from(Rc::from(vec![0usize]), worker.new_identifier(), "sub");
    let input_counts: Rc<RefCell<ChangeBatch<u64>>> = Rc::new(RefCell::new(ChangeBatch::new()));
    let input = builder.new_input(Rc::clone(&input_counts));
    let output = builder.new_output();
    // chain: input -> child 1 -> ... -> child k -> output; each toy's outbox is the next inbox
    let mut inbox = Rc::new(RefCell::new(ChangeBatch::new()));
    let first_inbox = Rc::clone(&inbox);
    let mut prev: Source = Source::new(0, input.port);
    for _ in 0..children {
        let index = builder.allocate_child_id(); // 1-based; the last toy has index == children
        let identifier = worker.new_identifier();
        let outbox = Rc::new(RefCell::new(ChangeBatch::new()));
        let toy = Toy {
            name: format!("toy{}", index),
            path: vec![0, index],
            shared: Rc::new(RefCell::new(SharedProgress::new(1, 1))),
            inbox: Rc::clone(&inbox),
            outbox: Rc::clone(&outbox),
            input_frontier: MutableAntichain::new(),
            cap: Some(0),
            notify: vec![FrontierInterest::Always],
            rounds: 0,
            verbose,
            activations: worker.activations(),
            next_path: if index < children { Some(vec![0, index + 1]) } else { None },
        };
        builder.add_child(Box::new(toy), index, identifier);
        builder.connect(prev, Target::new(index, 0));
        prev = Source::new(index, 0);
        inbox = outbox;
    }
    builder.connect(prev, Target::new(0, output.port));
    let sub: Subgraph<RootT, u64> = builder.build(worker);
    (input_counts, first_inbox, sub)
}

fn cfg_subgraph(rng: &mut Rng, steps: u64, eager: bool) {
    let worker = worker(eager);
    let children = 2 + rng.below(3) as usize;
    let (input_counts, first_inbox, sub) = build_chain(&worker, children, true);
    let (summary, shared, mut sched) = Box::new(sub).initialize();
    println!("children={} summary {:?}", children, summary.iter().map(|pc| pc.iter_ports().map(|(o, a)| (o, a.len())).collect::<Vec<_>>()).collect::<Vec<_>>());
    show_shared("init", &mut shared.borrow_mut());
    // parent frontier at the subgraph input: {0} initially (the parent holds the input open)
    shared.borrow_mut().frontiers[0].update(ROOT, 1);
    let mut frontier_open = true;
    let mut sent_upto: u64 = 0; // messages are sent at times >= the parent's position
    for step in 0..steps {
        match rng.below(6) {
            0..=3 if frontier_open => {
                let t = sent_upto + rng.below(3);
                let n = 1 + rng.below(3) as i64;
                input_counts.borrow_mut().update(t, n);
                first_inbox.borrow_mut().update(t, n);
                worker.activations().borrow_mut().activate(&[0, 1]);
                println!("step {} send t={} n={}", step, t, n);
            }
            4 if frontier_open => {
                sent_upto += 1 + rng.below(2);
                println!("step {} advance parent frontier (inner position {})", step, sent_upto);
            }
            5 if frontier_open && step > steps / 2 => {
                shared.borrow_mut().frontiers[0].update(ROOT, -1);
                frontier_open = false;
                println!("step {} close parent frontier", step);
            }
            _ => { println!("step {} idle", step); }
        }
        let mut rounds = 0;
        loop {
            worker.activations().borrow_mut().advance(); // what the worker's `step` does before scheduling
            let more = sched.schedule();
            rounds += 1;
            show_shared(&format!("round {} more={}", rounds, more), &mut shared.borrow_mut());
            if !more || rounds >= 8 { break; }
        }
    }
    // drain to quiescence
    for r in 0..16 {
        worker.activations().borrow_mut().advance();
        let more = sched.schedule();
        show_shared(&format!("final {} more={}", r, more), &mut shared.borrow_mut());
        if !more { break; }
    }
}

/// [D7] A scope inside a scope: the root-driven `Subgraph<RootT, u64>` holds one child, a
/// `Subgraph<u64, Product<u64, u64>>` (a non-local child) with a chain of `children` toys over
/// `Product` timestamps between its input and output. Returns the outer input counter, the inner
/// scope's input counter and the first inner toy's inbox (the driver keeps the three consistent),
/// and the outer subgraph.
pub fn build_nested(worker: &Worker, children: usize, verbose: bool)
    -> (Rc<RefCell<ChangeBatch<u64>>>, Rc<RefCell<ChangeBatch<Product<u64, u64>>>>, Rc<RefCell<ChangeBatch<Product<u64, u64>>>>, Subgraph<RootT, u64>) {
    let mut outer: SubgraphBuilder<u64> = SubgraphBuilder::new_from(Rc::from(vec![0usize]), worker.new_identifier(), "outer");
    let outer_counts: Rc<RefCell<ChangeBatch<u64>>> = Rc::new(RefCell::new(ChangeBatch::new()));
    let outer_input = outer.new_input(Rc::clone(&outer_counts));
    let outer_output = outer.new_output();
    let scope_index = outer.allocate_child_id();
    let mut inner: SubgraphBuilder<Product<u64, u64>> = SubgraphBuilder::new_from(Rc::from(vec![0usize, scope_index]), worker.new_identifier(), "inner");
    let inner_counts: Rc<RefCell<ChangeBatch<Product<u64, u64>>>> = Rc::new(RefCell::new(ChangeBatch::new()));
    let inner_input = inner.new_input(Rc::clone(&inner_counts));
    let inner_output = inner.new_output();
    let mut inbox: Rc<RefCell<ChangeBatch<Product<u64, u64>>>> = Rc::new(RefCell::new(ChangeBatch::new()));
    let first_inbox = Rc::clone(&inbox);
    let mut prev: Source = Source::new(0, inner_input.port);
    for _ in 0..children {
        let index = inner.allocate_child_id();
        let identifier = worker.new_identifier();
        let outbox = Rc::new(RefCell::new(ChangeBatch::new()));
        let toy: Toy<Product<u64, u64>> = Toy {
            name: format!("itoy{}", index),
            path: vec![0, scope_index, index],
            shared: Rc::new(RefCell::new(SharedProgress::new(1, 1))),
            inbox: Rc::clone(&inbox),
            outbox: Rc::clone(&outbox),
            input_frontier: MutableAntichain::new(),
            cap: Some(Product::new(0, 0)),
            notify: vec![FrontierInterest::Always],
            rounds: 0,
            verbose,
            activations: worker.activations(),
            next_path: if index < children { Some(vec![0, scope_index, index + 1]) } else { None },
        };
        inner.add_child(Box::new(toy), index, identifier);
        inner.connect(prev, Target::new(index, 0));
        prev = Source::new(index, 0);
        inbox = outbox;
    }
    inner.connect(prev, Target::new(0, inner_output.port));
    let scope: Subgraph<u64, Product<u64, u64>> = inner.build(worker);
    outer.add_child(Box::new(scope), scope_index, worker.new_identifier());
    outer.connect(Source::new(0, outer_input.port), Target::new(scope_index, 0));
    outer.connect(Source::new(scope_index, 0), Target::new(0, outer_output.port));
    let sub: Subgraph<RootT, u64> = outer.build(worker);
    (outer_counts, inner_counts, first_inbox, sub)
}

fn cfg_nested(rng: &mut Rng, steps: u64, eager: bool) {
    let worker = worker(eager);
    let children = 1 + rng.below(3) as usize;
    let (outer_counts, inner_counts, first_inbox, sub) = build_nested(&worker, children, true);
    let (summary, shared, mut sched) = Box::new(sub).initialize();
    println!("nested children={} summary {:?}", children, summary.iter().map(|pc| pc.iter_ports().map(|(o, a)| (o, a.len())).collect::<Vec<_>>()).collect::<Vec<_>>());
    show_shared("init", &mut shared.borrow_mut());
    shared.borrow_mut().frontiers[0].update(ROOT, 1);
    let mut frontier_open = true;
    let mut sent_upto: u64 = 0;
    for step in 0..steps {
        match rng.below(6) {
            0..=3 if frontier_open => {
                let t = sent_upto + rng.below(3);
                let n = 1 + rng.below(3) as i64;
                // a record enters the outer scope, crosses into the inner scope, reaches the first toy
                outer_counts.borrow_mut().update(t, n);
                inner_counts.borrow_mut().update(Product::new(t, 0), n);
                first_inbox.borrow_mut().update(Product::new(t, 0), n);
                worker.activations().borrow_mut().activate(&[0, 1, 1]);
                println!("step {} send t={} n={}", step, t, n);
            }
            4 if frontier_open => {
                sent_upto += 1 + rng.below(2);
                println!("step {} advance parent frontier (position {})", step, sent_upto);
            }
            5 if frontier_open && step > steps / 2 => {
                shared.borrow_mut().frontiers[0].update(ROOT, -1);
                frontier_open = false;
                println!("step {} close parent frontier", step);
            }
            _ => { println!("step {} idle", step); }
        }
        let mut rounds = 0;
        loop {
            // the worker activates a scope when its progress channel has data; the shim has no
            // channel events, so the driver activates the inner scope every round (a superset)
            worker.activations().borrow_mut().activate(&[0, 1]);
            worker.activations().borrow_mut().advance();
            let more = sched.schedule();
            rounds += 1;
            show_shared(&format!("round {} more={}", rounds, more), &mut shared.borrow_mut());
            if !more || rounds >= 8 { break; }
        }
    }
    for r in 0..16 {
        worker.activations().borrow_mut().activate(&[0, 1]);
        worker.activations().borrow_mut().advance();
        let more = sched.schedule();
        show_shared(&format!("final {} more={}", r, more), &mut shared.borrow_mut());
        if !more { break; }
    }
}

pub fn main() {
    let cfg = env("DIFF_CFG", 0);
    let seed = env("DIFF_SEED", 1);
    let steps = env("DIFF_STEPS", 200);
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15 ^ (seed.wrapping_mul(0x1000_0000_01B3)) | 1);
    println!("cfg={} seed={} steps={}", cfg, seed, steps);
    match cfg {
        0 => cfg_change_batch(&mut rng, steps),
        1 => cfg_mutable_antichain(&mut rng, steps),
        2 => cfg_tracker(&mut rng, steps),
        3 => cfg_subgraph(&mut rng, steps, true),
        4 => cfg_subgraph(&mut rng, steps, false),
        5 => cfg_nested(&mut rng, steps, true),
        6 => cfg_nested(&mut rng, steps, false),
        _ => println!("unknown cfg"),
    }
}
