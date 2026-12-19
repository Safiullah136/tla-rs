//! D6-1 witness (port-audit.md §4.14): records sent under an empty capability set through an
//! exchange pact are never delivered. Run by d6witness.sh against the pinned original.
use std::cell::RefCell;
use std::rc::Rc;
use timely::dataflow::channels::pact::Exchange;
use timely::dataflow::operators::CapabilitySet;
use timely::dataflow::operators::generic::builder_rc::OperatorBuilder;

fn run(steps_while_open: usize, mode: u8) -> Vec<(usize, Vec<u64>, Vec<u64>)> {
    let guards = timely::execute(timely::Config::process(2), move |worker| {
        let index = worker.index();
        let seen = Rc::new(RefCell::new(Vec::new()));
        let seen2 = Rc::clone(&seen);
        let release = Rc::new(RefCell::new(false));
        let release2 = Rc::clone(&release);
        worker.dataflow::<u64, _, _>(move |scope| {
            let mut builder = OperatorBuilder::new("source".to_owned(), scope.clone());
            let (mut output, stream) = builder.new_output::<Vec<u64>>();
            builder.build(move |init_caps| {
                // Hold the initial capability (the dataflow stays open) until released.
                let mut held = Some(init_caps);
                let mut sent = false;
                move |_frontiers| {
                    if !sent && index == 0 {
                        sent = true;
                        let mut data = vec![1u64, 2, 3];
                        if mode == 1 {
                            // control: under the held capability (a singleton stamp)
                            let cap = &held.as_ref().unwrap()[0];
                            output.activate().give(cap, &mut data);
                        } else {
                            let empty = CapabilitySet::<u64>::new();
                            output.activate().give(&empty, &mut data);
                        }
                    }
                    if *release2.borrow() { held = None; }
                    let _ = &held;
                }
            });
            let mut builder = OperatorBuilder::new("sink".to_owned(), scope.clone());
            if mode == 2 {
                let mut input = builder.new_input(stream, timely::dataflow::channels::pact::Pipeline);
                builder.build(move |_init_caps| {
                    move |_frontiers| {
                        input.for_each(|_cap, data| { seen2.borrow_mut().extend(data.drain(..)); });
                    }
                });
            } else {
                let mut input = builder.new_input(stream, Exchange::new(|x: &u64| *x));
                builder.build(move |_init_caps| {
                    move |_frontiers| {
                        input.for_each(|_cap, data| { seen2.borrow_mut().extend(data.drain(..)); });
                    }
                });
            }
        });
        for _ in 0..steps_while_open { worker.step(); }
        let while_open = seen.borrow().clone();
        *release.borrow_mut() = true;
        worker.activations().borrow_mut().activate(&[0, 1]);  // wake the source so it drops its capability
        while worker.step() { }
        let at_end = seen.borrow().clone();
        (index, while_open, at_end)
    }).unwrap();
    guards.join().into_iter().map(|r| r.unwrap()).collect()
}

fn report(mode: u8) -> (usize, usize) {
    let results = run(1000, mode);
    for (w, open, end) in results.iter() {
        println!("mode {} worker {}: received while open {:?}; by completion {:?}", mode, w, open, end);
    }
    (results.iter().map(|r| r.1.len()).sum(), results.iter().map(|r| r.2.len()).sum())
}

#[test]
fn control_singleton_stamp_through_exchange() { assert_eq!(report(1).0, 3); }

#[test]
fn control_empty_stamp_through_pipeline() { assert_eq!(report(2).0, 3); }

#[test]
fn empty_stamp_through_exchange() {
    let results = run(1000, 0);
    for (w, open, end) in results.iter() {
        println!("worker {}: received while open {:?}; by completion {:?}", w, open, end);
    }
    let open: usize = results.iter().map(|r| r.1.len()).sum();
    let end: usize = results.iter().map(|r| r.2.len()).sum();
    println!("records sent 3; received while open {}; by completion {}", open, end);
    assert_eq!(open, 3, "records sent under an empty stamp were not delivered while the dataflow ran");
}
