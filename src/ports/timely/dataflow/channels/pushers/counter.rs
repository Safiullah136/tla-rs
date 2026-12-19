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
use crate::ports::timely::shims::sharing::{CountCell, count_inv};
use crate::ports::timely::alpha::{zmset_of, zmset_step, key_laws};
use crate::protocol::Timely::zmset::{ZMset, lemma_zcount_add, lemma_zcount_single};
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

// [port, D6] Inside `verus!` (ledger: docs/ghost-log/timely/port-audit.md §4.15).
verus! {

/// A wrapper which updates shared `produced` based on the number of records pushed.
#[derive(Debug)]
#[verifier::reject_recursive_types(T)]
pub struct Counter<T, P> {
    pushee: P,
    // [port, D6, T32] `Rc<RefCell<ChangeBatch<T>>>` as `CountCell`, the cell with the counter's
    // invariant (`count_inv`: while records await a flush, some count is positive).
    produced: CountCell<T>,
}

impl<T: Clone+Ord, C: Accountable, P> Push<Message<T, C>> for Counter<T, P> where P: Push<Message<T, C>> {
    #[inline]
    fn push(&mut self, message: &mut Option<Message<T, C>>) {
        if let Some(message) = message {
            // [D6-1, G18] Gate: a message carrying records carries a time. PR #813 lets an empty
            // `CapabilitySet` stamp records with none; then `count_inv` cannot be restored at the
            // `release` below and the flush gate can swallow the flush (port-audit.md §4.15; remove
            // this line to see the verifier's failure: scripts/bench/timely/d6witness/verify_d6_1.sh).
            proof { assume(message.data.spec_record_count() > 0 ==> message.stamp@.len() > 0); } // D6-1-GATE
            let mut produced = self.produced.borrow_mut();
            // [D6] ghost: whether this push accounted a record (a count > 0 at some stamp element)
            let ghost p0 = produced.pending();
            let ghost mut accounted = false;
            // [port, D6, T3] the loop's iterator named (its position is what the proof uses)
            for time in it: message.stamp.iter()
                invariant
                    it.seq() == message.stamp@.as_ref(),
                    it.index() > 0 && message.data.spec_record_count() > 0 ==> accounted,
                    produced.batch().wf(), produced.batch().wf_ord(), produced.pending() == p0,
                    produced.batch().exact() && key_laws::<T>() ==> zmset_of(produced.batch()@).nonneg(),
                    (p0 || accounted) && produced.batch().exact() && key_laws::<T>() ==>
                        exists|t: T| #[trigger] zmset_of(produced.batch()@).zcount(t) > 0,
                    accounted ==> message.data.spec_record_count() > 0,
            {
                // [port, D6, T32] the call's two arguments named (the key is ghost-read below)
                let ghost before = produced.batch();
                let key = time.clone();
                let count = message.data.record_count();
                let ghost k = key;
                produced.update(key, count);
                proof { lemma_count_step(before, produced.batch(), k, count, p0 || accounted); }
                proof { if count > 0 { accounted = true; } }
            }
            // [D6] ghost: the message is forwarded below (`message.is_some()`), so if it carries
            // records, records now await a flush; the invariant must hold when the borrow ends.
            proof { assert(message.stamp@.len() > 0 && message.data.spec_record_count() > 0 ==> accounted); }
            let ghost pend = p0 || message.data.spec_record_count() > 0;
            produced.set_pending(Ghost(pend));
            produced.release();
        }

        // only propagate `None` if dirty (indicates flush)
        // [port, D6, T32] the temporary borrow named, so the cell's invariant is read and restored;
        // `a || { b }` as `if a { true } else { b }` (Verus rejects ghost code in that block)
        let forward = if message.is_some() { true } else {
            let mut produced = self.produced.borrow_mut();
            let ghost p0 = produced.pending();
            let dirty = !produced.is_empty();
            // [D6] the gate drops a flush only when nothing awaits one (under exactness)
            proof {
                if !dirty && produced.batch().exact() && key_laws::<T>() {
                    if p0 {
                        let t = choose|t: T| #[trigger] zmset_of(produced.batch()@).zcount(t) > 0;
                        crate::protocol::Timely::zmset::lemma_zcount_empty(t);
                    }
                }
            }
            // a forwarded flush clears `pending`
            let ghost pend = p0 && !dirty;
            produced.set_pending(Ghost(pend));
            produced.release();
            dirty
        };
        if forward {
            self.pushee.push(message);
        }
    }
}

/// [D6] One accounted stamp element keeps the counts non-negative, and positive somewhere if
/// they were or the element's count is.
proof fn lemma_count_step<T: Ord>(before: ChangeBatch<T>, after: ChangeBatch<T>, t: T, count: i64, was: bool)
    requires
        count >= 0,
        after.exact() ==> before.exact(),
        before.exact() && key_laws::<T>() ==> zmset_of(before@).nonneg(),
        was && before.exact() && key_laws::<T>() ==> exists|u: T| #[trigger] zmset_of(before@).zcount(u) > 0,
        after.exact() && key_laws::<T>() ==> zmset_of(after@) == zmset_step(zmset_of(before@), (t, count)),
    ensures
        after.exact() && key_laws::<T>() ==> zmset_of(after@).nonneg(),
        (was || count > 0) && after.exact() && key_laws::<T>() ==> exists|u: T| #[trigger] zmset_of(after@).zcount(u) > 0,
{
    if after.exact() && key_laws::<T>() {
        let m0 = zmset_of(before@);
        let m1 = zmset_of(after@);
        assert forall|u: T| #[trigger] m1.zcount(u) >= m0.zcount(u) by {
            lemma_zcount_add(m0, ZMset::single(t, count as int), u);
            lemma_zcount_single(t, count as int, u);
        }
        if count > 0 {
            lemma_zcount_add(m0, ZMset::single(t, count as int), t);
            lemma_zcount_single(t, count as int, t);
            assert(m1.zcount(t) > 0);
        } else if was {
            let u = choose|u: T| #[trigger] m0.zcount(u) > 0;
            assert(m1.zcount(u) >= m0.zcount(u));
        }
    }
}

impl<T, P> Counter<T, P> where T : Ord+Clone+'static {
    /// Allocates a new `Counter` from a pushee and shared counts.
    // [port, D6, T32] `Rc::new(RefCell::new(ChangeBatch::new()))` → `CountCell::from_batch(ChangeBatch::new())`.
    pub fn new(pushee: P) -> Counter<T, P> {
        let batch = ChangeBatch::new();
        proof { assert(zmset_of(batch@) =~= ZMset::<T>::empty()); }
        Counter {
            pushee,
            produced: CountCell::from_batch(batch),
        }
    }
}

} // verus!

// [port, D6, T32] `RefCell` in a signature: outside `verus!`.
impl<T, P> Counter<T, P> where T : Ord+Clone+'static {
    /// A references to shared changes in counts, for cloning or draining.
    #[inline]
    pub fn produced(&self) -> &Rc<RefCell<ChangeBatch<T>>> {
        self.produced.rc()
    }
}
