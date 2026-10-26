//! G1 witness (port-audit §4.6): a root-scope dataflow with a feedback cycle whose summary is 0.
//! `Builder::build` only prints "Cycle detected without timestamp increment" for such a graph; the
//! progress model's safety proof assumes `no_zero_cycle`. This program asks what actually happens.
//!
//! Records enter at time `t` with hop count 0, go around the loop until `rounds` hops, then exit to
//! an inspect + probe. Two checks, per worker step:
//!   safety:   a record at time t reaches the exit although the probe had already reported t done
//!   liveness: after the input closes, does the probe's frontier ever empty (all times done)?
//!
//! Usage: g1witness <summary 0|1> <rounds> <times> [-w N]
use std::cell::RefCell;
use std::rc::Rc;
use timely::dataflow::operators::vec::{Filter, Map};
use timely::dataflow::operators::{Concat, ConnectLoop, Feedback, Input, Inspect, Probe};
use timely::dataflow::{InputHandle, ProbeHandle};

fn main() {
    let mut args = std::env::args();
    args.next();
    let summary: u64 = args.next().expect("summary").parse().expect("summary must be 0 or 1");
    let rounds: u64 = args.next().expect("rounds").parse().expect("rounds");
    let times: u64 = args.next().expect("times").parse().expect("times");
    timely::execute_from_args(args, move |worker| {
        let index = worker.index();
        let mut input = InputHandle::new();
        let probe = ProbeHandle::new();
        let seen: Rc<RefCell<Vec<(u64, usize)>>> = Rc::new(RefCell::new(Vec::new()));
        let seen_in = seen.clone();
        worker.dataflow::<u64, _, _>(|scope| {
            let stream = scope.input_from(&mut input);
            let (handle, loop_stream) = scope.feedback(summary);
            let step = stream.concat(loop_stream).map(|h: u64| h + 1);
            step.clone().filter(move |h| *h < rounds).connect_loop(handle);
            step.filter(move |h| *h >= rounds)
                .inspect_core(move |r| {
                    if let Ok((stamp, xs)) = r {
                        // a stamp is a set of times here; each exit record is accounted at every time of its stamp
                        for t in stamp.iter() {
                            seen_in.borrow_mut().push((*t, xs.len()));
                        }
                    }
                })
                .probe_with(&probe);
        });
        let mut violations = 0usize;
        let mut exited = 0usize;
        let mut check = |probe: &ProbeHandle<u64>, done_before: &Vec<bool>, seen: &Rc<RefCell<Vec<(u64, usize)>>>| {
            for (t, n) in seen.borrow_mut().drain(..) {
                exited += n;
                if (t as usize) < done_before.len() && done_before[t as usize] {
                    violations += 1;
                    println!("worker {index}: SAFETY VIOLATION: {n} record(s) at time {t} arrived after the probe reported {t} complete");
                }
            }
            let _ = probe;
        };
        for t in 0..times {
            input.advance_to(t);
            input.send(0u64);
            let done_before: Vec<bool> = (0..times).map(|u| !probe.less_than(&u) && !probe.less_equal(&u)).collect();
            worker.step();
            check(&probe, &done_before, &seen);
        }
        input.close();
        let mut steps = 0usize;
        let mut live = false;
        while steps < 10_000 {
            let done_before: Vec<bool> = (0..times).map(|u| !probe.less_than(&u) && !probe.less_equal(&u)).collect();
            worker.step();
            steps += 1;
            check(&probe, &done_before, &seen);
            if probe.done() {
                live = true;
                break;
            }
        }
        let frontier: Vec<u64> = probe.with_frontier(|f| f.to_vec());
        println!(
            "worker {index}: summary={summary} rounds={rounds} times={times}: exited {exited} record(s) (expected {times}), \
             safety violations {violations}, frontier after close and {steps} step(s): {frontier:?} => {}",
            if live { "LIVE (all times complete)" } else { "STUCK (frontier never emptied)" }
        );
        // a stuck dataflow never completes, and `execute` keeps stepping until all dataflows are
        // gone: drop it so the process can exit (the stall itself is the liveness result above)
        for id in worker.installed_dataflows() {
            worker.drop_dataflow(id);
        }
    })
    .unwrap();
}
