//! Port of timely-dataflow `timely/src/progress/operate.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! Methods which describe an operators topology, and the progress it makes.

use std::rc::Rc;
use std::cell::RefCell;

use crate::ports::timely::shims::scheduling::Schedule;
use crate::ports::timely::progress::{Timestamp, ChangeBatch, Antichain};
use vstd::prelude::*;

// [port, D2] The connectivity types (`PortConnectivity`, its builder, the
// `Connectivity` alias), `FrontierInterest` and `SharedProgress` are inside
// `verus!` (reachability.rs reads them). The `Operate` trait (`Box<Self>`,
// `Box<dyn Schedule>`, `Rc<RefCell<_>>`: the child interface, T13) stays
// outside until subgraph.rs; so do the `FromIterator` / `IntoIterator` impls.

/// A dataflow operator that progress with a specific timestamp type.
///
/// This trait describes the methods necessary to present as a dataflow operator.
/// This trait is a "builder" for operators, in that it reveals the structure of the operator
/// and its requirements, but then (through `initialize`) consumes itself to produce a boxed
/// schedulable object. At the moment of initialization, the values of the other methods are
/// captured and frozen.
pub trait Operate<T: Timestamp> {

    /// Indicates if the operator is strictly local to this worker.
    ///
    /// A parent scope must understand whether the progress information returned by the worker
    /// reflects only this worker's progress, so that it knows whether to send and receive the
    /// corresponding progress messages to its peers. If the operator is strictly local, it must
    /// exchange this information, whereas if the operator is itself implemented by the same set
    /// of workers, the parent scope understands that progress information already reflects the
    /// aggregate information among the workers.
    ///
    /// This is a coarse approximation to refined worker sets. In a future better world, operators
    /// would explain how their implementations are partitioned, so that a parent scope knows what
    /// progress information to exchange with which peers. Right now the two choices are either
    /// "all" or "none", but it could be more detailed. In the more detailed case, this method
    /// should / could return a pair (index, peers), indicating the group id of the worker out of
    /// how many groups. This becomes complicated, as a full all-to-all exchange would result in
    /// multiple copies of the same progress messages (but aggregated variously) arriving at
    /// arbitrary times.
    fn local(&self) -> bool { true }

    /// The number of inputs.
    fn inputs(&self) -> usize;
    /// The number of outputs.
    fn outputs(&self) -> usize;

    /// Initializes the operator, converting the operator builder to a schedulable object.
    ///
    /// In addition, initialization produces internal connectivity, and a shared progress conduit
    /// which must contain any initial output capabilities the operator would like to hold.
    ///
    /// The internal connectivity summarizes the operator by a map from pairs `(input, output)`
    /// to an antichain of timestamp summaries, indicating how a timestamp on any of its inputs may
    /// be transformed to timestamps on any of its outputs. The conservative and most common result
    /// is full connectivity between all inputs and outputs, each with the identity summary.
    ///
    /// The shared progress object allows information to move between the host and the schedulable.
    /// Importantly, it also indicates the initial internal capabilities for all of its outputs.
    /// This must happen at this moment, as it is the only moment where an operator is allowed to
    /// safely "create" capabilities without basing them on other, prior capabilities.
    fn initialize(self: Box<Self>) -> (Connectivity<T::Summary>, Rc<RefCell<SharedProgress<T>>>, Box<dyn Schedule>);

    /// Indicates for each input whether the operator should be invoked when that input's frontier changes.
    ///
    /// Returns a `Vec<FrontierInterest>` with one entry per input. Each entry describes whether
    /// frontier changes on that input should cause the operator to be scheduled. The conservative
    /// default is `Always` for each input.
    fn notify_me(&self) -> &[FrontierInterest];// { &vec![FrontierInterest::Always; self.inputs()] }
}

/// The ways in which an operator can express interest in activation when an input frontier changes.
verus! {

#[derive(Ord, PartialOrd, Eq, PartialEq, Copy, Clone, Debug)]
pub enum FrontierInterest {
    /// Never interested in frontier changes, as for example the `map()` and `filter()` operators.
    Never,
    /// Interested when the operator holds capabilities.
    IfCapability,
    /// Always interested in frontier changes, as for example the `probe()` and `capture()` operators.
    Always,
}

/// Operator internal connectivity, from inputs to outputs.
pub type Connectivity<TS> = Vec<PortConnectivity<TS>>;

/// Append-only accumulation of port summaries, prior to canonicalization.
///
/// Summaries may be introduced in any order, and repeatedly for the same port.
/// The `freeze` method canonicalizes the accumulation into a `PortConnectivity`,
/// which is the only way to read the contents back out.
// [port, D2, T4] `Clone` is written by hand below (Verus does not specify a derived Clone).
#[derive(Debug)]
pub struct PortConnectivityBuilder<TS> {
    /// Pairs of port and path summary antichain, in insertion order.
    entries: Vec<(usize, Antichain<TS>)>,
}

impl<TS> PortConnectivityBuilder<TS> {
    /// [D2] The number of entries, for contracts (the field is private).
    pub closed spec fn spec_len(&self) -> int {
        self.entries@.len() as int
    }
}

impl<TS: Clone> Clone for PortConnectivityBuilder<TS> {
    fn clone(&self) -> (r: Self)
        ensures r.spec_len() == self.spec_len(),
    {
        Self { entries: self.entries.clone() }
    }
}

impl<TS> Default for PortConnectivityBuilder<TS> {
    fn default() -> Self {
        Self { entries: Vec::new() }
    }
}

impl<TS> PortConnectivityBuilder<TS> {
    /// Inserts a summary element for `index`.
    ///
    /// Equivalent to `add_port` with a single-element antichain.
    pub fn insert(&mut self, index: usize, element: TS) {
        self.add_port(index, Antichain::from_elem(element));
    }
    /// Introduces a summary for `port`, which `freeze` will merge with any other
    /// summaries for the same port.
    ///
    /// Summaries for the same port are merged by antichain insertion, and describe the
    /// union of the claimed paths. Empty summaries are discarded.
    pub fn add_port(&mut self, port: usize, summary: Antichain<TS>) {
        if !summary.is_empty() {
            self.entries.push((port, summary));
        }
    }
    /// Canonicalizes the accumulated summaries into a readable `PortConnectivity`.
    ///
    /// Duplicate ports are merged by antichain insertion, whose result is independent of
    /// the order in which elements were introduced.
    // [port, D2, T3] `mut self` → a local; `sort_unstable_by_key` → the shim's (a permutation) with a
    // plain-identifier closure parameter; the `Some((last, antichain)) if ..` pattern on a `&mut` pair
    // → a binding; `for element in summary` (the `IntoIterator` impl is outside `verus!`) → `drain()`.
    pub fn freeze(self) -> PortConnectivity<TS> where TS : crate::ports::timely::order::PartialOrder {
        let mut this = self;
        crate::ports::timely::shims::collections::sort_unstable_by_key(&mut this.entries, |e| e.0);
        let mut entries: Vec<(usize, Antichain<TS>)> = Vec::with_capacity(this.entries.len());
        for (port, summary) in this.entries {
            match entries.last_mut() {
                Some(last) if last.0 == port => {
                    let mut summary = summary;
                    for element in summary.drain() { last.1.insert(element); }
                }
                _ => { entries.push((port, summary)); }
            }
        }
        PortConnectivity { entries }
    }
}

} // verus!

impl<TS> FromIterator<(usize, Antichain<TS>)> for PortConnectivityBuilder<TS> {
    fn from_iter<T>(iter: T) -> Self where T: IntoIterator<Item = (usize, Antichain<TS>)> {
        Self { entries: iter.into_iter().filter(|(_,p)| !p.is_empty()).collect() }
    }
}

/// Internal connectivity from one port to any number of opposing ports.
///
/// Always in canonical form: ports sorted and distinct, antichains non-empty.
/// Values are constructed by `PortConnectivityBuilder::freeze` (or collected from
/// an iterator), and offer no mutation.
verus! {

// [port, D2, T4] `Clone` is written by hand below (Verus does not specify a derived Clone).
#[derive(Debug, Eq, PartialEq)]
pub struct PortConnectivity<TS> {
    /// Pairs of port and path summary antichain, sorted by distinct port.
    entries: Vec<(usize, Antichain<TS>)>,
}

impl<TS> PortConnectivity<TS> {
    /// [D2] The entries, for contracts (the field is private).
    pub closed spec fn spec_entries(&self) -> Seq<(usize, Antichain<TS>)> {
        self.entries@
    }
}

impl<TS: Clone> Clone for PortConnectivity<TS> {
    fn clone(&self) -> (r: Self)
        ensures r.spec_entries().len() == self.spec_entries().len(),
    {
        Self { entries: self.entries.clone() }
    }
}

/// [port, D2, T3] The iterator `iter_ports` returns (`impl Iterator` with a
/// `map` closure in the original): the same items, `(port, &antichain)`.
pub struct PortIter<'a, TS> {
    entries: &'a [(usize, Antichain<TS>)],
    pos: usize,
}

impl<'a, TS> vstd::std_specs::iter::IteratorSpecImpl for PortIter<'a, TS> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { false }
    uninterp spec fn remaining(&self) -> Seq<Self::Item>;
    uninterp spec fn will_return_none(&self) -> bool;
    open spec fn decrease(&self) -> Option<nat> { None }
    open spec fn peek(&self, index: int) -> Option<Self::Item> { None }
}

impl<'a, TS> Iterator for PortIter<'a, TS> {
    type Item = (usize, &'a Antichain<TS>);
    fn next(&mut self) -> (r: Option<(usize, &'a Antichain<TS>)>) {
        if self.pos < self.entries.len() {
            let e = &self.entries[self.pos];
            self.pos = self.pos + 1;
            Some((e.0, &e.1))
        } else {
            None
        }
    }
}

impl<TS> Default for PortConnectivity<TS> {
    fn default() -> (r: Self)
        ensures r.spec_entries().len() == 0,
    {
        Self { entries: Vec::new() }
    }
}

} // verus!

impl<TS> IntoIterator for PortConnectivity<TS> {
    type Item = (usize, Antichain<TS>);
    type IntoIter = std::vec::IntoIter<(usize, Antichain<TS>)>;
    /// Consumes the connectivity, yielding each port and its antichain.
    fn into_iter(self) -> Self::IntoIter { self.entries.into_iter() }
}

verus! {

impl<TS> PortConnectivity<TS> {
    /// Borrowing iterator of port identifiers and antichains.
    // [port, D2, T3] `impl Iterator` with a `map` closure → the `PortIter` above (the same items).
    pub fn iter_ports<'a>(&'a self) -> PortIter<'a, TS> {
        PortIter { entries: &self.entries, pos: 0 }
    }
    /// Returns the associated path summary, if it exists.
    // [port, D2, T3] `binary_search_by_key(..).ok().map(..)` → the shim's search and a match.
    pub fn get(&self, index: usize) -> Option<&Antichain<TS>> {
        match crate::ports::timely::shims::collections::binary_search_port(&self.entries, index) {
            Some(position) => Some(&self.entries[position].1),
            None => None,
        }
    }
}

} // verus!

impl<TS: crate::ports::timely::order::PartialOrder> FromIterator<(usize, Antichain<TS>)> for PortConnectivity<TS> {
    fn from_iter<T>(iter: T) -> Self where T: IntoIterator<Item = (usize, Antichain<TS>)> {
        iter.into_iter().collect::<PortConnectivityBuilder<TS>>().freeze()
    }
}

/// Progress information shared between parent and child.
verus! {

#[derive(Debug)]
pub struct SharedProgress<T: Timestamp> {
    /// Frontier capability changes reported by the parent scope.
    pub frontiers: Vec<ChangeBatch<T>>,
    /// Consumed message changes reported by the child operator.
    pub consumeds: Vec<ChangeBatch<T>>,
    /// Internal capability changes reported by the child operator.
    pub internals: Vec<ChangeBatch<T>>,
    /// Produced message changes reported by the child operator.
    pub produceds: Vec<ChangeBatch<T>>,
}

impl<T: Timestamp> SharedProgress<T> {
    /// Allocates a new shared progress structure.
    // [port, D2, T3] `vec![ChangeBatch::new(); n]` clones a fresh batch `n` times; vstd's `vec![x; n]`
    // spec says only that the elements are clones, so the batches are pushed one by one (the same
    // values) and are known well-formed.
    pub fn new(inputs: usize, outputs: usize) -> (r: Self)
        ensures r.wf(), r.frontiers@.len() == inputs, r.consumeds@.len() == inputs,
            r.internals@.len() == outputs, r.produceds@.len() == outputs,
    {
        SharedProgress {
            frontiers: new_batches(inputs),
            consumeds: new_batches(inputs),
            internals: new_batches(outputs),
            produceds: new_batches(outputs),
        }
    }
}

impl<T: Timestamp> SharedProgress<T> {
    /// [D2] Every batch is well-formed.
    pub open spec fn wf(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.frontiers@.len() ==> #[trigger] self.frontiers@[i].wf()
        &&& forall|i: int| 0 <= i < self.frontiers@.len() ==> #[trigger] self.frontiers@[i].wf_ord()
        &&& forall|i: int| 0 <= i < self.consumeds@.len() ==> #[trigger] self.consumeds@[i].wf()
        &&& forall|i: int| 0 <= i < self.consumeds@.len() ==> #[trigger] self.consumeds@[i].wf_ord()
        &&& forall|i: int| 0 <= i < self.internals@.len() ==> #[trigger] self.internals@[i].wf()
        &&& forall|i: int| 0 <= i < self.internals@.len() ==> #[trigger] self.internals@[i].wf_ord()
        &&& forall|i: int| 0 <= i < self.produceds@.len() ==> #[trigger] self.produceds@[i].wf()
        &&& forall|i: int| 0 <= i < self.produceds@.len() ==> #[trigger] self.produceds@[i].wf_ord()
    }
}

/// [D2] `n` fresh change batches (what `vec![ChangeBatch::new(); n]` builds).
pub fn new_batches<T: Ord>(n: usize) -> (r: Vec<ChangeBatch<T>>)
    ensures r@.len() == n,
        forall|i: int| 0 <= i < n ==> #[trigger] r@[i].wf() && r@[i]@.len() == 0,
        forall|i: int| 0 <= i < n ==> #[trigger] r@[i].wf_ord(),
{
    let mut r: Vec<ChangeBatch<T>> = Vec::with_capacity(n);
    for k in 0..n
        invariant r@.len() == k,
            forall|i: int| 0 <= i < k ==> (#[trigger] r@[i]).wf() && r@[i]@.len() == 0,
            forall|i: int| 0 <= i < k ==> (#[trigger] r@[i]).wf_ord(),
    {
        let b = ChangeBatch::new();
        proof { b.lemma_fresh_wf_ord(); }
        r.push(b);
        assert(r@[k as int] == b);
    }
    r
}

} // verus!
