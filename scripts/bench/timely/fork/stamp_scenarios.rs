//! [D5] PR #813's stamps under several workers (scripts/bench/timely/fork/stamps.sh runs this test
//! file on the original and on the fork). Each scenario sends records under a stamp from a source,
//! routes them through exchanges, a feedback loop and scope boundaries, and collects them in a sink
//! that checks the frontier property on every message: when a message with a non-empty stamp is
//! received, the sink's input frontier has not passed every element of the stamp (a frontier told
//! too early would have). A run reports the records received, the frontier violations, and whether
//! the dataflow completed within a step budget.

use std::cell::RefCell;
use std::rc::Rc;

use timely::Config;
use timely::dataflow::channels::pact::{Exchange, Pipeline};
use timely::dataflow::operators::CapabilitySet;
use timely::dataflow::operators::generic::builder_rc::OperatorBuilder;
use timely::dataflow::{Scope, Stream};
use timely::order::Product;
use timely::progress::Timestamp;

const STEP_BUDGET: usize = 2_000_000;

/// A sink that records every record and checks the frontier property; `seen` and `violations`
/// are shared with the caller.
fn sink<'a, T: Timestamp>(stream: Stream<'a, T, Vec<u64>>, seen: Rc<RefCell<Vec<u64>>>, violations: Rc<RefCell<usize>>) {
    let mut builder = OperatorBuilder::new("checking sink".to_owned(), stream.scope());
    let mut input = builder.new_input(stream, Pipeline);
    builder.build(move |_caps| {
        move |frontiers| {
            input.for_each_stamp(|cap, data| {
                let stamp = cap.stamp().clone();
                if !stamp.is_empty() && !stamp.iter().any(|e| frontiers[0].frontier().less_equal(e)) {
                    *violations.borrow_mut() += 1;
                }
                for d in data { seen.borrow_mut().extend(d.drain(..)); }
            });
        }
    });
}

/// Runs `build` on `workers` workers; returns the sorted records seen by all sinks, the frontier
/// violations, and the workers that did not complete within the step budget.
fn run<F>(workers: usize, build: F) -> (Vec<u64>, usize, usize)
where F: Fn(&mut timely::worker::Worker, usize, Rc<RefCell<Vec<u64>>>, Rc<RefCell<usize>>) + Send + Sync + 'static {
    let guards = timely::execute(Config::process(workers), move |worker| {
        let seen = Rc::new(RefCell::new(Vec::new()));
        let violations = Rc::new(RefCell::new(0usize));
        let index = worker.index();
        build(worker, index, Rc::clone(&seen), Rc::clone(&violations));
        let mut steps = 0;
        let mut stuck = false;
        while worker.step() {
            steps += 1;
            if steps > STEP_BUDGET { stuck = true; break; }
        }
        // a dataflow that has not completed is dropped, so that the run returns
        for id in worker.installed_dataflows() { worker.drop_dataflow(id); }
        let s = seen.borrow().clone();
        let v = *violations.borrow();
        (s, v, stuck)
    }).unwrap();
    let mut all = Vec::new(); let mut viol = 0; let mut stuck = 0;
    for r in guards.join() {
        let (s, v, k) = r.unwrap();
        all.extend(s); viol += v; if k { stuck += 1; }
    }
    all.sort();
    (all, viol, stuck)
}

fn report(name: &str, workers: usize, expected: &[u64], got: (Vec<u64>, usize, usize)) {
    let (seen, viol, stuck) = got;
    let ok = seen == expected && viol == 0 && stuck == 0;
    println!("SCENARIO {} workers={} received={}/{} violations={} stuck_workers={} {}",
        name, workers, seen.len(), expected.len(), viol, stuck, if ok { "OK" } else { "ANOMALY" });
}

/// S1: a multi-element stamp `{(0,1), (1,0)}` inside an iterative scope, around a feedback loop
/// with an exchange in the body; each record circulates `r` times, then leaves the scope.
fn s1_loop(workers: usize) {
    let expected: Vec<u64> = (0..20).map(|x| x * 1000).collect();
    let got = run(workers, |worker, index, seen, violations| {
        worker.dataflow::<u64, _, _>(move |scope| {
            use timely::dataflow::operators::{Concat, ConnectLoop, Exchange as ExchangeOp, Leave, LoopVariable};
            use timely::dataflow::operators::vec::{Filter, Map};
            let outer = scope.clone();
            let out = scope.iterative::<u64, _, _>(move |inner| {
                let (handle, cycle) = inner.loop_variable::<Vec<u64>>(1);
                let mut builder = OperatorBuilder::new("multi-stamp source".to_owned(), inner.clone());
                let (mut output, stream) = builder.new_output::<Vec<u64>>();
                builder.build(move |mut caps| {
                    let cap = caps.pop().unwrap();
                    let mut set = (index == 0).then(|| CapabilitySet::from(vec![
                        cap.delayed(&Product::new(0, 1)), cap.delayed(&Product::new(1, 0))]));
                    move |_f| {
                        if let Some(set) = set.take() {
                            let mut data: Vec<u64> = (0..20).map(|x| x * 1000 + 3).collect();
                            output.activate().give(&set, &mut data);
                        }
                    }
                });
                let body = stream.concat(cycle).exchange(|x: &u64| *x / 1000);
                body.clone().filter(|x| x % 1000 > 0).map(|x| x - 1).connect_loop(handle);
                body.filter(|x| x % 1000 == 0).leave(outer)
            });
            sink(out, seen, violations);
        });
    });
    report("S1 multi-stamp feedback loop + exchange", workers, &expected, got);
}

/// S2: a stamp `{(0,1), (1,0)}` inside an iterative scope enters a region nested in it, crosses an
/// exchange inside, leaves the region, crosses another exchange, and leaves the iterative scope.
fn s2_enter_leave(workers: usize) {
    let expected: Vec<u64> = (0..50).collect();
    let got = run(workers, |worker, index, seen, violations| {
        worker.dataflow::<u64, _, _>(move |scope| {
            use timely::dataflow::operators::{Enter, Exchange as ExchangeOp, Leave};
            let top = scope.clone();
            let out = scope.iterative::<u64, _, _>(move |inner| {
                let mut builder = OperatorBuilder::new("multi-stamp source".to_owned(), inner.clone());
                let (mut output, stream) = builder.new_output::<Vec<u64>>();
                builder.build(move |mut caps| {
                    let cap = caps.pop().unwrap();
                    let mut set = (index == 0).then(|| CapabilitySet::from(vec![
                        cap.delayed(&Product::new(0, 1)), cap.delayed(&Product::new(1, 0))]));
                    move |_f| {
                        if let Some(set) = set.take() {
                            let mut data: Vec<u64> = (0..50).collect();
                            output.activate().give(&set, &mut data);
                        }
                    }
                });
                let mid = inner.clone();
                let back = inner.region(move |r| stream.enter(r).exchange(|x: &u64| *x).leave(mid));
                back.exchange(|x: &u64| *x + 1).leave(top)
            });
            sink(out, seen, violations);
        });
    });
    report("S2 multi-stamp enter/exchange/leave/exchange", workers, &expected, got);
}

/// S3: a multi-element stamp leaving an iterative scope where projection makes the elements
/// comparable (`{(0,1),(1,0)}` → `{0, 1}`), then an exchange and a second loop-free hop.
fn s3_leave_collapse(workers: usize) {
    let expected: Vec<u64> = (0..30).collect();
    let got = run(workers, |worker, index, seen, violations| {
        worker.dataflow::<u64, _, _>(move |scope| {
            use timely::dataflow::operators::{Exchange as ExchangeOp, Leave};
            let outer = scope.clone();
            let out = scope.iterative::<u64, _, _>(move |inner| {
                let mut builder = OperatorBuilder::new("multi-stamp source".to_owned(), inner.clone());
                let (mut output, stream) = builder.new_output::<Vec<u64>>();
                builder.build(move |mut caps| {
                    let cap = caps.pop().unwrap();
                    let mut set = (index == 0).then(|| CapabilitySet::from(vec![
                        cap.delayed(&Product::new(0, 1)), cap.delayed(&Product::new(1, 0))]));
                    move |_f| {
                        if let Some(set) = set.take() {
                            let mut data: Vec<u64> = (0..30).collect();
                            output.activate().give(&set, &mut data);
                        }
                    }
                });
                stream.exchange(|x: &u64| *x).leave(outer)
            });
            sink(out.exchange(|x: &u64| *x + 7), seen, violations);
        });
    });
    report("S3 multi-stamp leave collapse + exchange", workers, &expected, got);
}

/// S4: records under an empty capability set through an exchange (D6-1) while the source holds
/// its capability for a while, then releases it.
fn s4_empty_exchange(workers: usize) {
    let expected: Vec<u64> = (0..10).collect();
    let got = run(workers, |worker, index, seen, violations| {
        worker.dataflow::<u64, _, _>(move |scope| {
            use timely::dataflow::operators::Exchange as ExchangeOp;
            let mut builder = OperatorBuilder::new("empty-stamp source".to_owned(), scope.clone());
            let (mut output, stream) = builder.new_output::<Vec<u64>>();
            // the source reschedules itself for 100 rounds (holding its capability), then releases it
            let activator = scope.activator_for(builder.operator_info().address);
            builder.build(move |caps| {
                let mut held = Some(caps);
                let mut rounds = 0;
                move |_f| {
                    rounds += 1;
                    if rounds == 1 && index == 0 {
                        let mut data: Vec<u64> = (0..10).collect();
                        output.activate().give(&CapabilitySet::<u64>::new(), &mut data);
                    }
                    if rounds > 100 { held = None; } else { activator.activate(); }
                    let _ = &held;
                }
            });
            sink(stream.exchange(|x: &u64| *x), seen, violations);
        });
    });
    report("S4 empty stamp + exchange (D6-1)", workers, &expected, got);
}

/// S5: an empty stamp entering a region whose first operator exchanges (D6-1 via `enter`).
fn s5_empty_enter(workers: usize) {
    let expected: Vec<u64> = (0..10).collect();
    let got = run(workers, |worker, index, seen, violations| {
        worker.dataflow::<u64, _, _>(move |scope| {
            use timely::dataflow::operators::{Enter, Exchange as ExchangeOp, Leave};
            let mut builder = OperatorBuilder::new("empty-stamp source".to_owned(), scope.clone());
            let (mut output, stream) = builder.new_output::<Vec<u64>>();
            // the source reschedules itself for 100 rounds (holding its capability), then releases it
            let activator = scope.activator_for(builder.operator_info().address);
            builder.build(move |caps| {
                let mut held = Some(caps);
                let mut rounds = 0;
                move |_f| {
                    rounds += 1;
                    if rounds == 1 && index == 0 {
                        let mut data: Vec<u64> = (0..10).collect();
                        output.activate().give(&CapabilitySet::<u64>::new(), &mut data);
                    }
                    if rounds > 100 { held = None; } else { activator.activate(); }
                    let _ = &held;
                }
            });
            let outer = scope.clone();
            let back = scope.region(move |inner| stream.enter(inner).exchange(|x: &u64| *x).leave(outer));
            sink(back, seen, violations);
        });
    });
    report("S5 empty stamp + enter/exchange (D6-1 via enter)", workers, &expected, got);
}

#[test]
fn stamp_scenarios() {
    for workers in [1, 2, 4] {
        s1_loop(workers);
        s2_enter_leave(workers);
        s3_leave_collapse(workers);
        s4_empty_exchange(workers);
        s5_empty_enter(workers);
    }
}
