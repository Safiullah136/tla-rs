//! Port of timely-dataflow `timely/src/dataflow/channels/pushers/counter.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! A wrapper which counts the number of records pushed past and updates a shared count map.

use std::rc::Rc;
use std::cell::RefCell;

use crate::ports::timely::progress::ChangeBatch;
use crate::ports::timely::dataflow::channels::Message;
use crate::ports::timely::shims::communication::Push;
use crate::ports::timely::Accountable;

/// A wrapper which updates shared `produced` based on the number of records pushed.
#[derive(Debug)]
pub struct Counter<T, P> {
    pushee: P,
    produced: Rc<RefCell<ChangeBatch<T>>>,
}

impl<T: Clone+Ord, C: Accountable, P> Push<Message<T, C>> for Counter<T, P> where P: Push<Message<T, C>> {
    #[inline]
    fn push(&mut self, message: &mut Option<Message<T, C>>) {
        if let Some(message) = message {
            let mut produced = self.produced.borrow_mut();
            for time in message.stamp.iter() {
                produced.update(time.clone(), message.data.record_count());
            }
        }

        // only propagate `None` if dirty (indicates flush)
        if message.is_some() || !self.produced.borrow_mut().is_empty() {
            self.pushee.push(message);
        }
    }
}

impl<T, P> Counter<T, P> where T : Ord+Clone+'static {
    /// Allocates a new `Counter` from a pushee and shared counts.
    pub fn new(pushee: P) -> Counter<T, P> {
        Counter {
            pushee,
            produced: Rc::new(RefCell::new(ChangeBatch::new())),
        }
    }
    /// A references to shared changes in counts, for cloning or draining.
    #[inline]
    pub fn produced(&self) -> &Rc<RefCell<ChangeBatch<T>>> {
        &self.produced
    }
}
