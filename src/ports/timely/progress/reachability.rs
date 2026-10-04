//! Port of timely-dataflow `timely/src/progress/reachability.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! Manages pointstamp reachability within a timely dataflow graph.
//!
//! Timely dataflow is concerned with understanding and communicating the potential
//! for capabilities to reach nodes in a directed graph, by following paths through
//! the graph (along edges and through nodes). This module contains one abstraction
//! for managing this information.
//!
//! # Examples
//!
//! ```rust
//! use timely::progress::{Location, Port};
//! use timely::progress::frontier::Antichain;
//! use timely::progress::{Source, Target};
//! use timely::progress::reachability::{Builder, Tracker};
//!
//! // allocate a new empty topology builder.
//! let mut builder = Builder::<usize>::new();
//!
//! // Each node with one input connected to one output.
//! builder.add_node(0, 1, 1, vec![[(0, Antichain::from_elem(0))].into_iter().collect()]);
//! builder.add_node(1, 1, 1, vec![[(0, Antichain::from_elem(0))].into_iter().collect()]);
//! builder.add_node(2, 1, 1, vec![[(0, Antichain::from_elem(1))].into_iter().collect()]);
//!
//! // Connect nodes in sequence, looping around to the first from the last.
//! builder.add_edge(Source::new(0, 0), Target::new(1, 0));
//! builder.add_edge(Source::new(1, 0), Target::new(2, 0));
//! builder.add_edge(Source::new(2, 0), Target::new(0, 0));
//!
//! // Construct a reachability tracker.
//! let (mut tracker, _) = builder.build(None);
//!
//! // Introduce a pointstamp at the output of the first node.
//! tracker.update_source(Source::new(0, 0), 17, 1);
//!
//! // Propagate changes; until this call updates are simply buffered.
//! tracker.propagate_all();
//!
//! let mut results =
//! tracker
//!     .pushed()
//!     .0
//!     .drain()
//!     .filter(|((location, time), delta)| location.is_target())
//!     .collect::<Vec<_>>();
//!
//! results.sort();
//!
//! println!("{:?}", results);
//!
//! assert_eq!(results.len(), 3);
//! assert_eq!(results[0], ((Location::new_target(0, 0), 18), 1));
//! assert_eq!(results[1], ((Location::new_target(1, 0), 17), 1));
//! assert_eq!(results[2], ((Location::new_target(2, 0), 17), 1));
//!
//! // Introduce a pointstamp at the output of the first node.
//! tracker.update_source(Source::new(0, 0), 17, -1);
//!
//! // Propagate changes; until this call updates are simply buffered.
//! tracker.propagate_all();
//!
//! let mut results =
//! tracker
//!     .pushed()
//!     .0
//!     .drain()
//!     .filter(|((location, time), delta)| location.is_target())
//!     .collect::<Vec<_>>();
//!
//! results.sort();
//!
//! assert_eq!(results.len(), 3);
//! assert_eq!(results[0], ((Location::new_target(0, 0), 18), -1));
//! assert_eq!(results[1], ((Location::new_target(1, 0), 17), -1));
//! assert_eq!(results[2], ((Location::new_target(2, 0), 17), -1));
//! ```

// [port, D2, T12] std's heap and `Reverse`, as the shim's (the worklist is a verified-code value).
use crate::ports::timely::shims::collections::{BinaryHeap, Reverse};

use crate::ports::timely::shims::columnar::{Vecs, Index as ColumnarIndex};

use crate::ports::timely::progress::Timestamp;
use crate::ports::timely::progress::{Source, Target};
use crate::ports::timely::progress::ChangeBatch;
use crate::ports::timely::progress::{Location, Port};
use crate::ports::timely::progress::operate::{Connectivity, PortConnectivity, PortConnectivityBuilder};
use crate::ports::timely::progress::frontier::{Antichain, MutableAntichain};
use crate::ports::timely::progress::timestamp::PathSummary;
use crate::ports::timely::shims::smallvec::SmallVec;
use vstd::prelude::*;

/// Build a `Vecs<Vecs<Vec<S>>>` from nested iterators.
///
/// The outer iterator yields nodes, each node yields ports, each port yields data items.
fn build_nested_vecs<S>(nodes: impl Iterator<Item = impl Iterator<Item = impl Iterator<Item = S>>>) -> Vecs<Vecs<Vec<S>>> {
    let mut result: Vecs<Vecs<Vec<S>>> = Default::default();
    for node in nodes {
        for port in node {
            result.values.push_iter(port);
        }
        result.bounds.push(result.values.bounds.len() as u64);
    }
    result
}

// [port, D2] Inside `verus!` (ledger: docs/ghost-log/timely/port-audit.md §4.3): the builder,
// the tracker and `propagate_all`; the constructor and the summary computation are trusted (below).
verus! {

/// [port, D2] The second `debug_assert` of `Builder::add_node`, verbatim, as a trusted helper:
/// every port a connectivity names is below `outputs`.
#[verifier::external_body]
fn connectivity_ports_below<TS>(summary: &Connectivity<TS>, outputs: usize) -> (r: bool)
    ensures r == (forall|i: int, j: int| 0 <= i < summary@.len() && 0 <= j < summary@[i].spec_entries().len()
        ==> (#[trigger] summary@[i].spec_entries()[j]).0 < outputs),
{
    summary.iter().all(|os| os.iter_ports().all(|(o,_)| o < outputs))
}


/// A topology builder, which can summarize reachability along paths.
///
/// A `Builder` takes descriptions of the nodes and edges in a graph, and compiles
/// a static summary of the minimal actions a timestamp must endure going from any
/// input or output port to a destination input port.
///
/// A graph is provides as (i) several indexed nodes, each with some number of input
/// and output ports, and each with a summary of the internal paths connecting each
/// input to each output, and (ii) a set of edges connecting output ports to input
/// ports. Edges do not adjust timestamps; only nodes do this.
///
/// The resulting summary describes, for each origin port in the graph and destination
/// input port, a set of incomparable path summaries, each describing what happens to
/// a timestamp as it moves along the path. There may be multiple summaries for each
/// part of origin and destination due to the fact that the actions on timestamps may
/// not be totally ordered (e.g., "increment the timestamp" and "take the maximum of
/// the timestamp and seven").
///
/// # Examples
///
/// ```rust
/// use timely::progress::frontier::Antichain;
/// use timely::progress::{Source, Target};
/// use timely::progress::reachability::Builder;
///
/// // allocate a new empty topology builder.
/// let mut builder = Builder::<usize>::new();
///
/// // Each node with one input connected to one output.
/// builder.add_node(0, 1, 1, vec![[(0, Antichain::from_elem(0))].into_iter().collect()]);
/// builder.add_node(1, 1, 1, vec![[(0, Antichain::from_elem(0))].into_iter().collect()]);
/// builder.add_node(2, 1, 1, vec![[(0, Antichain::from_elem(1))].into_iter().collect()]);
///
/// // Connect nodes in sequence, looping around to the first from the last.
/// builder.add_edge(Source::new(0, 0), Target::new(1, 0));
/// builder.add_edge(Source::new(1, 0), Target::new(2, 0));
/// builder.add_edge(Source::new(2, 0), Target::new(0, 0));
///
/// // Summarize reachability information.
/// let (tracker, _) = builder.build(None);
/// ```
// [port, D2, T4] `Clone` is written by hand below (Verus does not specify a derived Clone).
#[derive(Debug)]
pub struct Builder<T: Timestamp> {
    /// Internal connections within hosted operators.
    ///
    /// Indexed by operator index, then input port, then output port. This is the
    /// same format returned by `initialize`, as if we simply appended
    /// all of the summaries for the hosted nodes.
    pub nodes: Vec<Connectivity<T::Summary>>,
    /// Direct connections from sources to targets.
    ///
    /// Edges do not affect timestamps, so we only need to know the connectivity.
    /// Indexed by operator index then output port.
    pub edges: Vec<Vec<Vec<Target>>>,
    /// Numbers of inputs and outputs for each node.
    pub shape: Vec<(usize, usize)>,
}

impl<T: Timestamp> Builder<T> {
    /// [D2] The three lists describe the same operators; every operator's edge list has one
    /// entry per output.
    pub open spec fn wf(&self) -> bool {
        &&& self.nodes@.len() == self.shape@.len()
        &&& self.edges@.len() == self.shape@.len()
        &&& forall|n: int| 0 <= n < self.shape@.len() ==> (#[trigger] self.edges@[n])@.len() == self.shape@[n].1
    }
}

impl<T: Timestamp> Clone for Builder<T> {
    fn clone(&self) -> Self {
        Builder { nodes: self.nodes.clone(), edges: self.edges.clone(), shape: self.shape.clone() }
    }
}


impl<T: Timestamp> Builder<T> {

    /// Create a new empty topology builder.
    pub fn new() -> (r: Self)
        ensures r.wf(), r.shape@.len() == 0,
    {
        Builder {
            nodes: Vec::new(),
            edges: Vec::new(),
            shape: Vec::new(),
        }
    }

    /// Add links internal to operators.
    ///
    /// This method overwrites any existing summary, instead of anything more sophisticated.
    // [port, D2] The two `debug_assert`s are the preconditions (prove-or-find); the runtime checks stay,
    // the second through a trusted helper (its iterator chain has no vstd spec).
    pub fn add_node(&mut self, index: usize, inputs: usize, outputs: usize, summary: Connectivity<T::Summary>)
        requires old(self).wf(), index < usize::MAX,
            inputs == summary@.len(),
            forall|i: int, j: int| 0 <= i < summary@.len() && 0 <= j < summary@[i].spec_entries().len()
                ==> (#[trigger] summary@[i].spec_entries()[j]).0 < outputs,
        ensures self.wf(), self.shape@.len() > index, self.shape@[index as int] == (inputs, outputs),
            self.shape@.len() as int == if old(self).shape@.len() > index { old(self).shape@.len() as int } else { index + 1 },
    {

        // Assert that all summaries exist.
        debug_assert_eq!(inputs, summary.len());
        debug_assert!(connectivity_ports_below(&summary, outputs));

        while self.nodes.len() <= index
            invariant self.wf(), index < usize::MAX,
                self.shape@.len() >= old(self).shape@.len(),
                self.shape@.len() <= old(self).shape@.len() || self.shape@.len() <= index + 1,
                forall|n: int| 0 <= n < old(self).shape@.len() ==> self.shape@[n] == old(self).shape@[n],
            decreases index + 1 - self.nodes@.len(),
        {
            self.nodes.push(Vec::new());
            self.edges.push(Vec::new());
            self.shape.push((0, 0));
        }

        self.nodes[index] = summary;
        if self.edges[index].len() != outputs {
            self.edges[index] = vec![Vec::new(); outputs];
        }
        self.shape[index] = (inputs, outputs);
    }

    /// Add links between operators.
    ///
    /// This method does not check that the associated nodes and ports exist. References to
    /// missing nodes or ports are discovered in `build`.
    // [port, D2] The two `debug_assert`s are the preconditions (prove-or-find); the runtime checks stay.
    pub fn add_edge(&mut self, source: Source, target: Target)
        requires old(self).wf(),
            source.node < old(self).shape@.len(), source.port < old(self).shape@[source.node as int].1,
            target.node < old(self).shape@.len(), target.port < old(self).shape@[target.node as int].0,
        ensures self.wf(), self.shape@ == old(self).shape@,
    {

        // Assert that the edge is between existing ports.
        debug_assert!(source.port < self.shape[source.node].1);
        debug_assert!(target.port < self.shape[target.node].0);

        self.edges[source.node][source.port].push(target);
    }

    /// Compiles the current nodes and edges into immutable path summaries.
    ///
    /// This method has the opportunity to perform some error checking that the path summaries
    /// are valid, including references to undefined nodes and ports, as well as self-loops with
    /// default summaries (a serious liveness issue).
    ///
    /// The optional logger information is baked into the resulting tracker.
    // [port, D2] Trusted at D2 (it prints on a cycle, then calls the trusted constructor); the
    // postcondition is the tracker's well-formedness.
    #[verifier::external_body]
    pub fn build(self, logger: Option<logging::TrackerLogger<T>>) -> (r: (Tracker<T>, Connectivity<T::Summary>))
        ensures r.0.wf(),
    {

        if !self.is_acyclic() {
            println!("Cycle detected without timestamp increment");
            println!("{:?}", self);
        }

        Tracker::allocate_from(self, logger)
    }

    /// Tests whether the graph includes a cycle of default path summaries.
    ///
    /// Graphs containing cycles of default path summaries will most likely
    /// not work well with progress tracking, as a timestamp can result in
    /// itself. Such computations can still *run*, but one should not block
    /// on frontier information before yielding results, as you many never
    /// unblock.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use timely::progress::frontier::Antichain;
    /// use timely::progress::{Source, Target};
    /// use timely::progress::reachability::Builder;
    ///
    /// // allocate a new empty topology builder.
    /// let mut builder = Builder::<usize>::new();
    ///
    /// // Each node with one input connected to one output.
    /// builder.add_node(0, 1, 1, vec![[(0, Antichain::from_elem(0))].into_iter().collect()]);
    /// builder.add_node(1, 1, 1, vec![[(0, Antichain::from_elem(0))].into_iter().collect()]);
    /// builder.add_node(2, 1, 1, vec![[(0, Antichain::from_elem(0))].into_iter().collect()]);
    ///
    /// // Connect nodes in sequence, looping around to the first from the last.
    /// builder.add_edge(Source::new(0, 0), Target::new(1, 0));
    /// builder.add_edge(Source::new(1, 0), Target::new(2, 0));
    ///
    /// assert!(builder.is_acyclic());
    ///
    /// builder.add_edge(Source::new(2, 0), Target::new(0, 0));
    ///
    /// assert!(!builder.is_acyclic());
    /// ```
    ///
    /// This test exists because it is possible to describe dataflow graphs that
    /// do not contain non-incrementing cycles, but without feedback nodes that
    /// strictly increment timestamps. For example,
    ///
    /// ```rust
    /// use timely::progress::frontier::Antichain;
    /// use timely::progress::{Source, Target};
    /// use timely::progress::reachability::Builder;
    ///
    /// // allocate a new empty topology builder.
    /// let mut builder = Builder::<usize>::new();
    ///
    /// // Two inputs and outputs, only one of which advances.
    /// builder.add_node(0, 2, 2, vec![
    ///     [(0,Antichain::from_elem(0)),(1,Antichain::new())].into_iter().collect(),
    ///     [(0,Antichain::new()),(1,Antichain::from_elem(1))].into_iter().collect(),
    /// ]);
    ///
    /// // Connect each output to the opposite input.
    /// builder.add_edge(Source::new(0, 0), Target::new(0, 1));
    /// builder.add_edge(Source::new(0, 1), Target::new(0, 0));
    ///
    /// assert!(builder.is_acyclic());
    /// ```
    // [port, D2] A diagnostic (its result is printed); trusted at D2, outside the proof's concerns.
    #[verifier::external_body]
    pub fn is_acyclic(&self) -> bool {

        // Dense per-location in-degree counts, with each node's targets and
        // then sources laid out contiguously at a per-node offset.
        let mut offsets = Vec::with_capacity(self.shape.len());
        let mut locations = 0;
        for (targets, sources) in self.shape.iter() {
            offsets.push(locations);
            locations += targets + sources;
        }
        let index_of = |location: &Location| {
            let (targets, _) = self.shape[location.node];
            match location.port {
                Port::Target(port) => offsets[location.node] + port,
                Port::Source(port) => offsets[location.node] + targets + port,
            }
        };
        let mut in_degree = vec![0usize; locations];

        // Load edges as default summaries.
        for ports in self.edges.iter() {
            for targets in ports.iter() {
                for &target in targets.iter() {
                    in_degree[index_of(&Location::from(target))] += 1;
                }
            }
        }

        // Load default intra-node summaries.
        for (index, summary) in self.nodes.iter().enumerate() {
            for outputs in summary.iter() {
                for (output, summaries) in outputs.iter_ports() {
                    let source = Location::new_source(index, output);
                    for summary in summaries.elements().iter() {
                        if summary == &Default::default() {
                            in_degree[index_of(&source)] += 1;
                        }
                    }
                }
            }
        }

        // A worklist of nodes that cannot be reached from the whole graph.
        // Initially this list contains locations with no incoming edges, but
        // as the algorithm develops we add to it any locations that can only
        // be reached by nodes that have been on this list.
        let mut remaining = in_degree.iter().filter(|count| **count > 0).count();
        let mut worklist = Vec::with_capacity(locations);
        for (node, &(targets, sources)) in self.shape.iter().enumerate() {
            for port in 0 .. targets {
                let location = Location::new_target(node, port);
                if in_degree[index_of(&location)] == 0 { worklist.push(location); }
            }
            for port in 0 .. sources {
                let location = Location::new_source(node, port);
                if in_degree[index_of(&location)] == 0 { worklist.push(location); }
            }
        }

        // Repeatedly remove nodes and update adjacent in-edges.
        while let Some(Location { node, port }) = worklist.pop() {
            match port {
                Port::Source(port) => {
                    for target in self.edges[node][port].iter() {
                        let target = Location::from(*target);
                        let index = index_of(&target);
                        in_degree[index] -= 1;
                        if in_degree[index] == 0 {
                            remaining -= 1;
                            worklist.push(target);
                        }
                    }
                },
                Port::Target(port) => {
                    for (output, summaries) in self.nodes[node][port].iter_ports() {
                        let source = Location::new_source(node, output);
                        let index = index_of(&source);
                        for summary in summaries.elements().iter() {
                            if summary == &Default::default() {
                                in_degree[index] -= 1;
                                if in_degree[index] == 0 {
                                    remaining -= 1;
                                    worklist.push(source);
                                }
                            }
                        }
                    }
                },
            }
        }

        // Acyclic graphs should drain every positive in-degree to zero.
        remaining == 0
    }
}

impl<T: Timestamp> Default for Builder<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// An interactive tracker of propagated reachability information.
///
/// A `Tracker` tracks, for a fixed graph topology, the implications of
/// pointstamp changes at various node input and output ports. These changes may
/// alter the potential pointstamps that could arrive at downstream input ports.
// [port, D2] `T` sits under the opaque logger type, which Verus treats as a non-positive position.
#[verifier::reject_recursive_types(T)]
pub struct Tracker<T:Timestamp> {

    /// Internal operator connectivity, columnar form of `Vec<Vec<PortConnectivity<T::Summary>>>`.
    /// Indexed by `(node, input_port)` to yield `(output_port, summary)` pairs.
    nodes: Vecs<Vecs<Vec<(usize, T::Summary)>>>,
    /// Edge connectivity, columnar form of `Vec<Vec<Vec<Target>>>`.
    /// Indexed by `(node, output_port)` to yield target slices.
    edges: Vecs<Vecs<Vec<Target>>>,

    /// Summaries from each target (operator input) to scope outputs.
    /// Indexed by `(node, target_port)` to yield `(scope_output, summary)` pairs.
    target_summaries: Vecs<Vecs<Vec<(usize, T::Summary)>>>,
    /// Summaries from each source (operator output) to scope outputs.
    /// Indexed by `(node, source_port)` to yield `(scope_output, summary)` pairs.
    source_summaries: Vecs<Vecs<Vec<(usize, T::Summary)>>>,

    /// Each source and target has a mutable antichain to ensure that we track their discrete frontiers,
    /// rather than their multiplicities. We separately track the frontiers resulting from propagated
    /// frontiers, to protect them from transient negativity in inbound target updates.
    per_operator: Vec<PerOperator<T>>,

    /// Source and target changes are buffered, which allows us to delay processing until propagation,
    /// and so consolidate updates, but to leap directly to those frontiers that may have changed.
    target_changes: ChangeBatch<(Target, T)>,
    source_changes: ChangeBatch<(Source, T)>,

    /// Worklist of updates to perform, ordered by increasing timestamp and target.
    worklist: BinaryHeap<Reverse<(T, Location, i64)>>,

    /// Buffer of consequent changes.
    pushed_changes: ChangeBatch<(Location, T)>,

    /// Compiled summaries from each internal location (not scope inputs) to each scope output.
    output_changes: Vec<ChangeBatch<T>>,

    /// A non-negative sum of post-filtration input changes.
    ///
    /// This sum should be zero exactly when the accumulated input changes are zero,
    /// indicating that the progress tracker is currently tracking nothing. It should
    /// always be exactly equal to the sum across all operators of the frontier sizes
    /// of the target and source `pointstamps` member.
    total_counts: i64,

    /// Optionally, a unique logging identifier and logging for tracking events.
    logger: Option<logging::TrackerLogger<T>>,
}

/// Target and source information for each operator.
pub struct PerOperator<T: Timestamp> {
    /// Port information for each target.
    pub targets: Vec<PortInformation<T>>,
    /// Port information for each source.
    pub sources: Vec<PortInformation<T>>,
    /// Sum across outputs of capabilities.
    pub cap_counts: i64,
}

impl<T: Timestamp> PerOperator<T> {
    /// [D2] Every port's antichains are well-formed.
    pub open spec fn wf(&self) -> bool {
        &&& forall|i: int| 0 <= i < self.targets@.len() ==> (#[trigger] self.targets@[i]).wf()
        &&& forall|i: int| 0 <= i < self.sources@.len() ==> (#[trigger] self.sources@[i]).wf()
    }
}


impl<T: Timestamp> PerOperator<T> {
    /// A new PerOperator bundle from numbers of input and output ports.
    // [port, D2, T3] `vec![PortInformation::new(); n]` → `n` pushes of a fresh port (the same values;
    // vstd's `vec![x; n]` spec says only that the elements are clones).
    pub fn new(inputs: usize, outputs: usize) -> (r: Self)
        ensures r.wf(), r.targets@.len() == inputs, r.sources@.len() == outputs, r.cap_counts == 0,
    {
        let mut targets: Vec<PortInformation<T>> = Vec::with_capacity(inputs);
        for k in 0..inputs
            invariant targets@.len() == k, forall|i: int| 0 <= i < k ==> (#[trigger] targets@[i]).wf(),
        {
            let port = PortInformation::new();
            targets.push(port);
            assert(targets@[k as int] == port);
        }
        let mut sources: Vec<PortInformation<T>> = Vec::with_capacity(outputs);
        for k in 0..outputs
            invariant sources@.len() == k, forall|i: int| 0 <= i < k ==> (#[trigger] sources@[i]).wf(),
        {
            let port = PortInformation::new();
            sources.push(port);
            assert(sources@[k as int] == port);
        }
        PerOperator {
            targets,
            sources,
            cap_counts: 0,
        }
    }
}

/// Per-port progress-tracking information.
// [port, D2, T4] `Clone` is written by hand below (Verus does not specify a derived Clone).
pub struct PortInformation<T: Timestamp> {
    /// Current counts of active pointstamps.
    pub pointstamps: MutableAntichain<T>,
    /// Current implications of active pointstamps across the dataflow.
    pub implications: MutableAntichain<T>,
}

impl<T: Timestamp> PortInformation<T> {
    /// [D2] Both antichains are well-formed ([D3] with canonical compacted prefixes, and each
    /// frontier listing the frontier of its updates' multiset: `tracks`).
    pub open spec fn wf(&self) -> bool {
        &&& self.pointstamps.wf() && self.pointstamps.wf_ord() && self.pointstamps.tracks()
        &&& self.implications.wf() && self.implications.wf_ord() && self.implications.tracks()
    }
}

impl<T: Timestamp> Clone for PortInformation<T> {
    fn clone(&self) -> (r: Self)
        ensures self.wf() ==> r.pointstamps.wf() && r.implications.wf(),
    {
        PortInformation { pointstamps: self.pointstamps.clone(), implications: self.implications.clone() }
    }
}


impl<T: Timestamp> PortInformation<T> {
    /// Creates empty port information.
    pub fn new() -> (r: Self)
        ensures r.wf(),
    {
        let r = PortInformation {
            pointstamps: MutableAntichain::new(),
            implications: MutableAntichain::new(),
        };
        proof {
            r.pointstamps.lemma_fresh_wf_ord(); r.implications.lemma_fresh_wf_ord();
            r.pointstamps.lemma_fresh_tracks(); r.implications.lemma_fresh_tracks();
        }
        r
    }

    /// Returns `true` if updates at this pointstamp uniquely block progress.
    ///
    /// This method returns `true` if the currently maintained pointstamp
    /// counts are such that zeroing out outstanding updates at *this*
    /// pointstamp would change the frontiers at this operator. When the
    /// method returns `false` it means that, temporarily at least, there
    /// are outstanding pointstamp updates that are strictly less than
    /// this pointstamp.
    #[inline]
    pub fn is_global(&self, time: &T) -> bool
        requires self.wf(),
    {
        let dominated = self.implications.frontier().iter().any(|t| t.less_than(time));
        let redundant = self.implications.count_for(time) > 1;
        !dominated && !redundant
    }
}

impl<T: Timestamp> Default for PortInformation<T> {
    fn default() -> Self {
        Self::new()
    }
}

/// [port, D2, T14] The run of changes at one location, as `peeking_take_while(..).map(..)`
/// yielded it: `(time, diff)` for each entry of a slice of the compacted batch.
struct Run<'a, K, T> {
    items: &'a [((K, T), i64)],
    pos: usize,
}

/// [D3] What a run yields: the `(time, diff)` pairs of its entries from the position on.
pub open spec fn run_remaining<K, T>(items: Seq<((K, T), i64)>, pos: int) -> Seq<(T, i64)> {
    items.skip(pos).map(|i: int, e: ((K, T), i64)| (e.0.1, e.1))
}

// [D3] The run iterator obeys vstd's iterator laws (its `remaining` is `run_remaining`), so the
// `update_iter` of a run in `propagate_all` has its functional contract.
impl<'a, K, T: Clone> vstd::std_specs::iter::IteratorSpecImpl for Run<'a, K, T> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { true }
    closed spec fn remaining(&self) -> Seq<Self::Item> {
        if self.pos <= self.items@.len() { run_remaining(self.items@, self.pos as int) } else { Seq::empty() }
    }
    open spec fn will_return_none(&self) -> bool { true }
    closed spec fn decrease(&self) -> Option<nat> { Some(run_len(self)) }
    closed spec fn peek(&self, index: int) -> Option<Self::Item> {
        if 0 <= index < run_len(self) { Some(run_remaining(self.items@, self.pos as int)[index]) } else { None }
    }
}

closed spec fn run_len<K, T>(r: &Run<K, T>) -> nat {
    if r.pos <= r.items@.len() { (r.items@.len() - r.pos) as nat } else { 0 }
}

impl<'a, K, T: Clone> Iterator for Run<'a, K, T> {
    type Item = (T, i64);
    #[inline]
    fn next(&mut self) -> (r: Option<(T, i64)>) {
        if self.pos < self.items.len() {
            let x = &self.items[self.pos];
            self.pos = self.pos + 1;
            // [port, D3, T16] `.clone()` as the shim `clone_of` (G10: the clone is the value)
            let r = Some((crate::ports::timely::shims::ghost::clone_of(&x.0.1), x.1));
            proof {
                assert(run_remaining(self.items@, old(self).pos as int) =~= run_remaining(self.items@, self.pos as int).insert(0, (x.0.1, x.1)));
                assert(run_remaining(self.items@, old(self).pos as int).drop_first() =~= run_remaining(self.items@, self.pos as int));
            }
            r
        } else {
            None
        }
    }
}

impl<T: Timestamp> Tracker<T> {
    /// [D2] The number of input and output ports of every operator.
    pub open spec fn shape_of(ops: Seq<PerOperator<T>>) -> Seq<(int, int)> {
        ops.map(|i: int, po: PerOperator<T>| (po.targets@.len() as int, po.sources@.len() as int))
    }
    pub open spec fn target_ok(shape: Seq<(int, int)>, t: Target) -> bool {
        t.node < shape.len() && t.port < shape[t.node as int].0
    }
    pub open spec fn source_ok(shape: Seq<(int, int)>, s: Source) -> bool {
        s.node < shape.len() && s.port < shape[s.node as int].1
    }
    pub open spec fn loc_ok(shape: Seq<(int, int)>, l: Location) -> bool {
        l.node < shape.len() && match l.port {
            Port::Target(p) => p < shape[l.node as int].0,
            Port::Source(p) => p < shape[l.node as int].1,
        }
    }

    /// [D2] What `propagate_all` keeps while one operator's port is borrowed, over the fields
    /// themselves (a borrowed `per_operator` forbids mentioning `self`): the nested lists agree
    /// with `shape`, every index they hold is in range, the batches are well-formed, and the
    /// worklist holds only locations in range.
    pub closed spec fn frame_parts(
        shape: Seq<(int, int)>,
        nodes: Vecs<Vecs<Vec<(usize, T::Summary)>>>,
        edges: Vecs<Vecs<Vec<Target>>>,
        target_summaries: Vecs<Vecs<Vec<(usize, T::Summary)>>>,
        source_summaries: Vecs<Vecs<Vec<(usize, T::Summary)>>>,
        output_changes: Vec<ChangeBatch<T>>,
        target_changes: ChangeBatch<(Target, T)>,
        source_changes: ChangeBatch<(Source, T)>,
        pushed_changes: ChangeBatch<(Location, T)>,
        worklist: BinaryHeap<Reverse<(T, Location, i64)>>,
    ) -> bool {
        &&& nodes.wf() && edges.wf() && target_summaries.wf() && source_summaries.wf()
        &&& nodes.spec_len() == shape.len()
        &&& edges.spec_len() == shape.len()
        &&& target_summaries.spec_len() == shape.len()
        &&& source_summaries.spec_len() == shape.len()
        &&& forall|n: int| 0 <= n < shape.len() ==> #[trigger] nodes.spec_ports(n) == shape[n].0
        &&& forall|n: int| 0 <= n < shape.len() ==> #[trigger] target_summaries.spec_ports(n) == shape[n].0
        &&& forall|n: int| 0 <= n < shape.len() ==> #[trigger] edges.spec_ports(n) == shape[n].1
        &&& forall|n: int| 0 <= n < shape.len() ==> #[trigger] source_summaries.spec_ports(n) == shape[n].1
        &&& forall|n: int, p: int, k: int| 0 <= n < shape.len() && 0 <= p < shape[n].0 && 0 <= k < nodes.spec_entries(n, p).len()
            ==> (#[trigger] nodes.spec_entries(n, p)[k]).0 < shape[n].1
        &&& forall|n: int, p: int, k: int| 0 <= n < shape.len() && 0 <= p < shape[n].0 && 0 <= k < target_summaries.spec_entries(n, p).len()
            ==> (#[trigger] target_summaries.spec_entries(n, p)[k]).0 < output_changes@.len()
        &&& forall|n: int, p: int, k: int| 0 <= n < shape.len() && 0 <= p < shape[n].1 && 0 <= k < source_summaries.spec_entries(n, p).len()
            ==> (#[trigger] source_summaries.spec_entries(n, p)[k]).0 < output_changes@.len()
        &&& forall|n: int, p: int, k: int| 0 <= n < shape.len() && 0 <= p < shape[n].1 && 0 <= k < edges.spec_entries(n, p).len()
            ==> Self::target_ok(shape, #[trigger] edges.spec_entries(n, p)[k])
        &&& forall|i: int| 0 <= i < output_changes@.len() ==> #[trigger] output_changes@[i].wf()
        &&& forall|i: int| 0 <= i < output_changes@.len() ==> #[trigger] output_changes@[i].wf_ord()
        &&& target_changes.wf() && target_changes.wf_ord() && source_changes.wf() && source_changes.wf_ord() && pushed_changes.wf() && pushed_changes.wf_ord()
        &&& forall|i: int| 0 <= i < pushed_changes@.len() ==> Self::loc_ok(shape, (#[trigger] pushed_changes@[i]).0.0)
        &&& forall|i: int| 0 <= i < worklist@.len() ==> Self::loc_ok(shape, (#[trigger] worklist@[i]).0.1)
    }

    pub closed spec fn frame_ok(&self, shape: Seq<(int, int)>) -> bool {
        Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries,
            self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist)
    }

    /// [D2] The tracker's shape, for contracts (the field is private).
    pub closed spec fn shape(&self) -> Seq<(int, int)> {
        Self::shape_of(self.per_operator@)
    }
    /// [D2] The number of operators, for contracts.
    pub closed spec fn spec_num_operators(&self) -> int {
        self.per_operator@.len() as int
    }
    /// [D2] Operator `index`'s state, for contracts.
    pub closed spec fn spec_operator(&self, index: int) -> PerOperator<T> {
        self.per_operator@[index]
    }
    /// [D2] The shape has one entry per operator.
    pub proof fn lemma_shape_len(&self)
        ensures self.shape().len() == self.spec_num_operators(),
    {
    }
    /// [D2] The number of scope outputs (`output_changes.len()`), for contracts.
    pub closed spec fn spec_outputs(&self) -> int {
        self.output_changes@.len() as int
    }
    /// [D2] The pushed changes, for contracts.
    pub closed spec fn spec_pushed(&self) -> Seq<((Location, T), i64)> {
        self.pushed_changes@
    }

    /// [D3] The state of a port (its pointstamps and implications), for the view.
    pub closed spec fn spec_port(&self, l: Location) -> PortInformation<T> {
        match l.port {
            Port::Target(p) => self.per_operator@[l.node as int].targets@[p as int],
            Port::Source(p) => self.per_operator@[l.node as int].sources@[p as int],
        }
    }

    /// [D3] The worklist's entries, for the view.
    pub closed spec fn spec_worklist(&self) -> Seq<Reverse<(T, Location, i64)>> {
        self.worklist@
    }

    /// [D3] An operator's internal connectivity from input `p`: `(output, summary)` pairs.
    pub open spec fn spec_node_entries(&self, n: int, p: int) -> Seq<(usize, T::Summary)> {
        self.spec_nodes().spec_entries(n, p)
    }

    /// [D3] The connectivity tables themselves (fixed at construction): what the spec's
    /// dataflow is built from, so that it is one value across the tracker's states.
    pub closed spec fn spec_nodes(&self) -> Vecs<Vecs<Vec<(usize, T::Summary)>>> {
        self.nodes
    }
    pub closed spec fn spec_edges(&self) -> Vecs<Vecs<Vec<Target>>> {
        self.edges
    }

    /// [D3] The targets of the edges from output `o` of operator `n`.
    pub open spec fn spec_edge_entries(&self, n: int, o: int) -> Seq<Target> {
        self.spec_edges().spec_entries(n, o)
    }

    pub closed spec fn wf(&self) -> bool {
        let shape = Self::shape_of(self.per_operator@);
        &&& self.frame_ok(shape)
        &&& forall|n: int| 0 <= n < self.per_operator@.len() ==> (#[trigger] self.per_operator@[n]).wf()
        &&& forall|i: int| 0 <= i < self.target_changes@.len() ==> Self::target_ok(shape, (#[trigger] self.target_changes@[i]).0.0)
        &&& forall|i: int| 0 <= i < self.source_changes@.len() ==> Self::source_ok(shape, (#[trigger] self.source_changes@[i]).0.0)
    }
}


impl<T:Timestamp> Tracker<T> {

    /// Updates the count for a time at a location.
    #[inline]
    pub fn update(&mut self, location: Location, time: T, value: i64)
        requires old(self).wf(), Self::loc_ok(old(self).shape(), location),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
    {
        match location.port {
            Port::Target(port) => self.update_target(Target::new(location.node, port), time, value),
            Port::Source(port) => self.update_source(Source::new(location.node, port), time, value),
        };
    }

    /// Updates the count for a time at a target (operator input, scope output).
    #[inline]
    pub fn update_target(&mut self, target: Target, time: T, value: i64)
        requires old(self).wf(), Self::target_ok(old(self).shape(), target),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
    {
        self.target_changes.update((target, time), value);
    }
    /// Updates the count for a time at a source (operator output, scope input).
    #[inline]
    pub fn update_source(&mut self, source: Source, time: T, value: i64)
        requires old(self).wf(), Self::source_ok(old(self).shape(), source),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
    {
        self.source_changes.update((source, time), value);
    }

    /// Indicates if any pointstamps have positive count.
    pub fn tracking_anything(&mut self) -> bool
        requires old(self).wf(),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
    {
        !self.source_changes.is_empty() ||
        !self.target_changes.is_empty() ||
        self.total_counts > 0
    }

    /// Allocate a new `Tracker` using the shape from `summaries`.
    ///
    /// The result is a pair of tracker, and the summaries from each input port to each
    /// output port.
    ///
    /// If the optional logger is provided, it will be used to log various tracker events.
    // [port, D2] The constructor is trusted at D2: it builds the four nested lists and the
    // scope summaries by iterator chains (`build_nested_vecs`, `summarize_outputs`), and its
    // postcondition is the tracker's well-formedness. D3 states what it delivers.
    #[verifier::external_body]
    pub fn allocate_from(builder: Builder<T>, logger: Option<logging::TrackerLogger<T>>) -> (r: (Self, Connectivity<T::Summary>))
        ensures r.0.wf(),
    {

        // Allocate buffer space for each input and input port.
        let per_operator =
        builder
            .shape
            .iter()
            .map(|&(inputs, outputs)| PerOperator::new(inputs, outputs))
            .collect::<Vec<_>>();

        // Summary of scope inputs to scope outputs.
        let mut builder_summary = vec![PortConnectivity::default(); builder.shape[0].1];

        // Compile summaries from each location to each scope output.
        // Collect into per-node, per-port buckets for flattening.
        let output_summaries = summarize_outputs::<T>(&builder.nodes, &builder.edges);

        // Temporary storage: target_sum[node][port] and source_sum[node][port].
        let mut target_sum: Vec<Vec<PortConnectivity<T::Summary>>> = builder.shape.iter()
            .map(|&(inputs, _)| vec![PortConnectivity::default(); inputs])
            .collect();
        let mut source_sum: Vec<Vec<PortConnectivity<T::Summary>>> = builder.shape.iter()
            .map(|&(_, outputs)| vec![PortConnectivity::default(); outputs])
            .collect();

        for (location, summaries) in output_summaries.into_iter() {
            // Summaries from scope inputs are useful in summarizing the scope.
            if location.node == 0 {
                if let Port::Source(port) = location.port {
                    builder_summary[port] = summaries;
                }
                else {
                    // Ignore (ideally trivial) output to output summaries.
                }
            }
            // Summaries from internal nodes are important for projecting capabilities.
            else {
                match location.port {
                    Port::Target(port) => {
                        target_sum[location.node][port] = summaries;
                    },
                    Port::Source(port) => {
                        source_sum[location.node][port] = summaries;
                    },
                }
            }
        }

        // Build columnar nodes: Vecs<Vecs<Vec<(usize, T::Summary)>>>.
        let nodes = build_nested_vecs(builder.nodes.into_iter().map(|connectivity| {
            connectivity.into_iter().map(|port_conn| {
                port_conn.into_iter().flat_map(|(port, antichain)| {
                    antichain.into_iter().map(move |s| (port, s))
                })
            })
        }));

        // Build columnar edges: Vecs<Vecs<Vec<Target>>>.
        let edges = build_nested_vecs(builder.edges.iter().map(|node_edges| {
            node_edges.iter().map(|port_edges| port_edges.iter().cloned())
        }));

        // Build columnar target and source summaries.
        let target_summaries = build_nested_vecs(target_sum.into_iter().map(|ports| {
            ports.into_iter().map(|port_conn| {
                port_conn.into_iter().flat_map(|(port, antichain)| {
                    antichain.into_iter().map(move |s| (port, s))
                })
            })
        }));
        let source_summaries = build_nested_vecs(source_sum.into_iter().map(|ports| {
            ports.into_iter().map(|port_conn| {
                port_conn.into_iter().flat_map(|(port, antichain)| {
                    antichain.into_iter().map(move |s| (port, s))
                })
            })
        }));

        let scope_outputs = builder.shape[0].0;
        let output_changes = vec![ChangeBatch::new(); scope_outputs];

        let tracker =
        Tracker {
            nodes,
            edges,
            target_summaries,
            source_summaries,
            per_operator,
            target_changes: ChangeBatch::new(),
            source_changes: ChangeBatch::new(),
            worklist: BinaryHeap::new(),
            pushed_changes: ChangeBatch::new(),
            output_changes,
            total_counts: 0,
            logger,
        };

        (tracker, builder_summary)
    }

    /// Propagates all pending updates.
    ///
    /// The method drains `self.input_changes` and circulates their implications
    /// until we cease deriving new implications.
    // [port, D2] The worklist loop has no measure: its termination is the no-zero-cycle property
    // of the dataflow (a liveness fact the spec states as `no_zero_cycle`), not an exec obligation.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn propagate_all(&mut self)
        requires old(self).wf(),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
    {
        // [port, D2] The logging branch of the original, verbatim inside a trusted helper
        // (G7: logging is outside the proof).
        self.log_changes();

        // [port, D2, T14] `drain().peekable()` with `peeking_take_while(..).map(..)` (itertools) has no
        // vstd spec. The same runs of changes are read in place from the compacted batch (`drain`
        // compacts first) and the batch is cleared afterwards (`drain` leaves it empty); `Run` yields
        // the `(time, diff)` pairs of one location, as the `map` did. [T8] `+=` on the counts wraps as
        // the original's does in release (finding D2-1). [T11] the nested lists are read through
        // `get2` (the same elements) instead of columnar's `Index` chain.
        let ghost shape = Self::shape_of(self.per_operator@);
        self.target_changes.compact();
        {
            let items = self.target_changes.unstable_internal_updates();
            let mut start: usize = 0;
            while start < items.len()
                invariant
                    self.output_changes@.len() == old(self).output_changes@.len(),
                    self.wf(),
                    Self::shape_of(self.per_operator@) == shape,
                    items@ == self.target_changes@,
                decreases items@.len() - start,
            {
                let target = items[start].0.0;
                // (the run starts with `items[start]` itself, so the scan may begin one past it)
                let mut end = start + 1;
                while end < items.len() && items[end].0.0 == target
                    invariant start < end <= items@.len(),
                    decreases items@.len() - end,
                {
                    end = end + 1;
                }
                assert(Self::target_ok(shape, target));
                let operator = &mut self.per_operator[target.node].targets[target.port];
                let target_updates = Run { items: &items[start..end], pos: 0 };
                let changes = operator.pointstamps.update_iter(target_updates);
                for (time, diff) in changes
                    invariant
                        self.output_changes@.len() == old(self).output_changes@.len(),
                        Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                        Self::target_ok(shape, target),
                {
                    self.total_counts = crate::ports::timely::shims::num::wrapping_add_i64(self.total_counts, diff);
                    // [port, D2, T3] `for entry in <slice>.iter()` as an index loop (the same elements, in order):
                    // the verifier relates each element to the list's specification by its index.
                    let summaries = self.target_summaries.get2(target.node, target.port);
                    for k in 0..summaries.len()
                        invariant
                            self.output_changes@.len() == old(self).output_changes@.len(),
                            Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                            Self::target_ok(shape, target),
                            summaries@ == self.target_summaries.spec_entries(target.node as int, target.port as int),
                    {
                        let entry = &summaries[k];
                        let output = entry.0;
                        let summary = &entry.1;
                        if let Some(out_time) = summary.results_in(&time) {
                            self.output_changes[output].update(out_time, diff);
                        }
                    }
                    self.worklist.push(Reverse((time, Location::from(target), diff)));
                }
                start = end;
            }
        }
        self.target_changes.clear();

        self.source_changes.compact();
        {
            let items = self.source_changes.unstable_internal_updates();
            let mut start: usize = 0;
            while start < items.len()
                invariant
                    self.output_changes@.len() == old(self).output_changes@.len(),
                    self.wf(),
                    Self::shape_of(self.per_operator@) == shape,
                    items@ == self.source_changes@,
                decreases items@.len() - start,
            {
                let source = items[start].0.0;
                let mut end = start + 1;
                while end < items.len() && items[end].0.0 == source
                    invariant start < end <= items@.len(),
                    decreases items@.len() - end,
                {
                    end = end + 1;
                }
                assert(Self::source_ok(shape, source));
                let operator = &mut self.per_operator[source.node];
                let op_source = &mut operator.sources[source.port];
                let source_updates = Run { items: &items[start..end], pos: 0 };
                let changes = op_source.pointstamps.update_iter(source_updates);
                for (time, diff) in changes
                    invariant
                        self.output_changes@.len() == old(self).output_changes@.len(),
                        Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                        Self::source_ok(shape, source),
                {
                    self.total_counts = crate::ports::timely::shims::num::wrapping_add_i64(self.total_counts, diff);
                    operator.cap_counts = crate::ports::timely::shims::num::wrapping_add_i64(operator.cap_counts, diff);
                    let summaries = self.source_summaries.get2(source.node, source.port);
                    for k in 0..summaries.len()
                        invariant
                            self.output_changes@.len() == old(self).output_changes@.len(),
                            Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                            Self::source_ok(shape, source),
                            summaries@ == self.source_summaries.spec_entries(source.node as int, source.port as int),
                    {
                        let entry = &summaries[k];
                        let output = entry.0;
                        let summary = &entry.1;
                        if let Some(out_time) = summary.results_in(&time) {
                            self.output_changes[output].update(out_time, diff);
                        }
                    }
                    self.worklist.push(Reverse((time, Location::from(source), diff)));
                }
                start = end;
            }
        }
        self.source_changes.clear();

        // Step 3: Drain the worklist, propagating implications along summaries and edges.
        // [port, D2, T3] `peek().map(..).unwrap_or(false)` as a match; the loop has no measure
        // (termination is the no-zero-cycle property, not an exec obligation).
        while let Some(Reverse((time, location, diff))) = self.worklist.pop()
            invariant
                self.output_changes@.len() == old(self).output_changes@.len(),
                self.wf(),
                Self::shape_of(self.per_operator@) == shape,
        {
            let mut diff = diff;
            while (match self.worklist.peek() { Some(x) => (x.0).0 == time && (x.0).1 == location, None => false })
                invariant
                    self.output_changes@.len() == old(self).output_changes@.len(),
                    self.wf(),
                    Self::shape_of(self.per_operator@) == shape,
                decreases self.worklist@.len(),
            {
                diff = crate::ports::timely::shims::num::wrapping_add_i64(diff, (self.worklist.pop().unwrap().0).2);
            }

            if diff != 0 {
                match location.port {
                    Port::Target(port_index) => {
                        let changes =
                        self.per_operator[location.node]
                            .targets[port_index]
                            .implications
                            .update_iter(crate::ports::timely::shims::collections::once((time, diff))); // [port, D2, T3] `update_iter` takes an `Iterator`; `Some(x).into_iter()` has no vstd spec
                        for (time, diff) in changes
                            invariant
                                self.output_changes@.len() == old(self).output_changes@.len(),
                                Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                                Self::loc_ok(shape, location),
                                location.port == Port::Target(port_index),
                        {
                            let entries = self.nodes.get2(location.node, port_index);
                            for k in 0..entries.len()
                                invariant
                                    self.output_changes@.len() == old(self).output_changes@.len(),
                                    Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                                    Self::loc_ok(shape, location),
                                    location.port == Port::Target(port_index),
                                    entries@ == self.nodes.spec_entries(location.node as int, port_index as int),
                            {
                                let entry = &entries[k];
                                assert(*entry == self.nodes.spec_entries(location.node as int, port_index as int)[k as int]);
                                let output_port = entry.0;
                                assert(output_port < shape[location.node as int].1);
                                let summary = &entry.1;
                                if let Some(new_time) = summary.results_in(&time) {
                                    let source = Location { node: location.node, port: Port::Source(output_port) };
                                    self.worklist.push(Reverse((new_time, source, diff)));
                                }
                            }
                            self.pushed_changes.update((location, time), diff);
                        }
                    }
                    Port::Source(port_index) => {
                        let changes =
                        self.per_operator[location.node]
                            .sources[port_index]
                            .implications
                            .update_iter(crate::ports::timely::shims::collections::once((time, diff))); // [port, D2, T3] `update_iter` takes an `Iterator`; `Some(x).into_iter()` has no vstd spec
                        for (time, diff) in changes
                            invariant
                                self.output_changes@.len() == old(self).output_changes@.len(),
                                Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                                Self::loc_ok(shape, location),
                                location.port == Port::Source(port_index),
                        {
                            let targets = self.edges.get2(location.node, port_index);
                            for k in 0..targets.len()
                                invariant
                                    self.output_changes@.len() == old(self).output_changes@.len(),
                                    Self::frame_parts(shape, self.nodes, self.edges, self.target_summaries, self.source_summaries, self.output_changes, self.target_changes, self.source_changes, self.pushed_changes, self.worklist),
                                    Self::loc_ok(shape, location),
                                    location.port == Port::Source(port_index),
                                    targets@ == self.edges.spec_entries(location.node as int, port_index as int),
                            {
                                let new_target = &targets[k];
                                assert(*new_target == self.edges.spec_entries(location.node as int, port_index as int)[k as int]);
                                assert(Self::target_ok(shape, *new_target));
                                self.worklist.push(Reverse((
                                    time.clone(),
                                    Location::from(*new_target),
                                    diff,
                                )));
                            }
                            self.pushed_changes.update((location, time), diff);
                        }
                    },
                };
            }
        }
    }

    /// [port, D2] The logging branch at the head of `propagate_all`, verbatim; trusted (G7).
    /// `iter()` compacts the batches, which keeps them well-formed and changes nothing else
    /// the proof tracks.
    #[verifier::external_body]
    fn log_changes(&mut self)
        requires old(self).wf(),
        ensures *self == *old(self),
    {
        if let Some(logger) = &mut self.logger {
            let target_changes =
            self.target_changes
                .iter()
                .map(|((target, time), diff)| (target.node, target.port, time, *diff));
            logger.log_target_updates(target_changes);
            let source_changes =
            self.source_changes
                .iter()
                .map(|((source, time), diff)| (source.node, source.port, time, *diff));
            logger.log_source_updates(source_changes);
        }
    }

    /// Implications of maintained capabilities projected to each output.
    // [port, D2, T3] `&mut v[..]` (a `RangeFull` index) has no vstd spec: `as_mut_slice`.
    pub fn pushed_output(&mut self) -> &mut [ChangeBatch<T>] {
        self.output_changes.as_mut_slice()
    }

    /// A mutable reference to the pushed results of changes.
    /// [port, D2] The three steps `pushed().0.drain()` performs, as tracker methods (the subgraph
    /// reads the pushed changes in place while it also reads operator states): compact, read, clear.
    pub fn pushed_compact(&mut self)
        requires old(self).wf(),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
    {
        self.pushed_changes.compact();
    }

    pub fn pushed_entries(&self) -> (r: &SmallVec<[((Location, T), i64); 2]>)
        requires self.wf(),
        ensures r@ == self.spec_pushed(),
            forall|i: int| 0 <= i < r@.len() ==> Self::loc_ok(self.shape(), (#[trigger] r@[i]).0.0),
    {
        self.pushed_changes.unstable_internal_updates()
    }

    pub fn pushed_clear(&mut self)
        requires old(self).wf(),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
    {
        self.pushed_changes.clear();
    }

    /// [port, D2] `pushed_output()[output].drain()` as one method (the tracker stays well-formed).
    pub fn drain_output_at<'a>(&'a mut self, output: usize) -> (d: crate::ports::timely::shims::smallvec::Drain<'a, [(T, i64); 2]>)
        requires old(self).wf(), output < old(self).spec_outputs(),
        ensures self.wf(), self.shape() == old(self).shape(), self.spec_outputs() == old(self).spec_outputs(),
            vstd::std_specs::iter::IteratorSpec::decrease(&d) is Some,
    {
        self.output_changes[output].drain()
    }

    pub fn pushed(&mut self) -> (&mut ChangeBatch<(Location, T)>, &[PerOperator<T>]) {
        (&mut self.pushed_changes, &self.per_operator)
    }

    /// Reveals per-operator frontier state.
    pub fn node_state(&self, index: usize) -> (r: &PerOperator<T>)
        requires index < self.shape().len(),
        ensures *r == self.spec_operator(index as int),
    {
        &self.per_operator[index]
    }

    /// Indicates if pointstamp is in the scope-wide frontier.
    ///
    /// Such a pointstamp would, if removed from `self.pointstamps`, cause a change
    /// to `self.implications`, which is what we track for per operator input frontiers.
    /// If the above do not hold, then its removal either 1. shouldn't be possible,
    /// or 2. will not affect the output of `self.implications`.
    pub fn is_global(&self, location: Location, time: &T) -> bool
        requires self.wf(), Self::loc_ok(self.shape(), location),
    {
        match location.port {
            Port::Target(port) => self.per_operator[location.node].targets[port].is_global(time),
            Port::Source(port) => self.per_operator[location.node].sources[port].is_global(time),
        }
    }
}

} // verus!

// [port, D2] The summary computation below (`BinaryRuns`, `summarize_outputs`) runs once, at
// construction, inside the trusted `allocate_from`; it stays outside `verus!` (iterator chains
// throughout). D3 states what the constructor delivers (the dataflow's path summaries).

/// A sorted map maintained as a single vector of power-of-two sorted runs.
///
/// The vector's length always reveals the run structure: the binary
/// representation of the length, read from the high bit down, gives the
/// sizes of the sorted runs in order. Adjacent runs may in fact be parts
/// of larger sorted runs, but we make no attempt to claim those wins.
///
/// Keys are distinct across all runs. Novel keys are introduced by
/// re-sorting the suffix whose run structure their addition changes, as
/// in binary addition. Each element is re-sorted at most logarithmically
/// often (so `O(n log^2 n)` comparisons in total, a log factor more than
/// merging would cost, for much less code), and lookups visit at most
/// logarithmically many runs.
struct BinaryRuns<K, V> { entries: Vec<(K, V)> }

impl<K: Ord, V> Default for BinaryRuns<K, V> {
    fn default() -> Self { Self { entries: Vec::new() } }
}

impl<K: Ord, V> BinaryRuns<K, V> {
    /// A mutable reference to the value at `key`, if present.
    fn get_mut(&mut self, key: &K) -> Option<&mut V> {
        let mut position = None;
        let mut offset = 0;
        for bit in (0..usize::BITS).rev() {
            let size = 1usize << bit;
            if self.entries.len() & size != 0 {
                let run = &self.entries[offset .. offset + size];
                if let Ok(index) = run.binary_search_by(|(k, _)| k.cmp(key)) {
                    position = Some(offset + index);
                    break;
                }
                offset += size;
            }
        }
        position.map(|index| &mut self.entries[index].1)
    }

    /// Introduces a batch of keys distinct from each other and from those present.
    fn insert_batch(&mut self, batch: Vec<(K, V)>) {
        if batch.is_empty() { return; }
        let total = self.entries.len() + batch.len();
        // Runs at the leading bits on which the lengths agree are unaffected; mask
        // away the highest differing bit (the xor is non-zero) and below.
        let stable = total & !(usize::MAX >> (self.entries.len() ^ total).leading_zeros());
        self.entries.extend(batch);
        self.entries[stable..].sort_unstable_by(|x, y| x.0.cmp(&y.0));
    }

    /// Merges all runs into one sorted vector.
    fn into_sorted(mut self) -> Vec<(K, V)> {
        self.entries.sort_unstable_by(|x, y| x.0.cmp(&y.0));
        self.entries
    }
}

/// Determines summaries from locations to scope outputs.
///
/// Specifically, for each location whose node identifier is non-zero, we compile
/// the summaries along which they can reach each output.
///
/// Graph locations may be missing from the output, in which case they have no
/// paths to scope outputs. The result is sorted by location.
fn summarize_outputs<T: Timestamp>(
    nodes: &[Connectivity<T::Summary>],
    edges: &[Vec<Vec<Target>>],
    ) -> Vec<(Location, PortConnectivity<T::Summary>)>
{
    // A reverse edge map, to allow us to walk back up the dataflow graph.
    // Sorted by target location; each target should have at most one source.
    let mut reverse_edges = Vec::new();
    for (node, outputs) in edges.iter().enumerate() {
        for (output, targets) in outputs.iter().enumerate() {
            for target in targets.iter() {
                reverse_edges.push((
                    Location::from(*target),
                    Location { node, port: Port::Source(output) }
                ));
            }
        }
    }
    reverse_edges.sort_unstable();
    reverse_edges.dedup();

    // A reverse map from operator outputs to inputs, along their internal summaries.
    // Sorted by source location, so that the entries for a location are contiguous.
    let mut reverse_internal = Vec::new();
    for (node, connectivity) in nodes.iter().enumerate() {
        for (input, outputs) in connectivity.iter().enumerate() {
            for (output, summary) in outputs.iter_ports() {
                reverse_internal.push((Location::new_source(node, output), input, summary));
            }
        }
    }
    reverse_internal.sort_unstable_by(|x, y| (x.0, x.1).cmp(&(y.0, y.1)));

    // Accumulated summaries to scope outputs, keyed by `(location, output)`.
    let mut accumulated: BinaryRuns<(Location, usize), Antichain<T::Summary>> = BinaryRuns::default();

    // Round-based (semi-naive) fixed point. Each round walks reverse edges and reverse
    // internal summaries from the triples that changed last round, and the proposals
    // that improve the accumulated antichains form the next round's work.
    // The scope may have no outputs, in which case we can do no work.
    let mut todo: Vec<(Location, usize, T::Summary)> =
    edges
        .iter()
        .flat_map(|x| x.iter())
        .flat_map(|x| x.iter())
        .filter(|target| target.node == 0)
        .map(|target| (Location::from(*target), target.port, Default::default()))
        .collect();

    let mut proposals: Vec<((Location, usize), T::Summary)> = Vec::new();

    // Loop until we stop discovering novel reachability paths.
    while !todo.is_empty() {

        // Collect proposed summaries from the triples changed last round.
        for (location, output, summary) in todo.drain(..) {
            match location.port {

                // This is an output port of an operator, or a scope input.
                // We want to crawl up the operator, to its inputs.
                Port::Source(_output_port) => {
                    let start = reverse_internal.partition_point(|(source, _, _)| *source < location);
                    let inputs = reverse_internal[start..].iter().take_while(|(source, _, _)| *source == location);
                    for (_, input_port, operator_summary) in inputs {
                        let new_location = Location::new_target(location.node, *input_port);
                        for op_summary in operator_summary.elements().iter() {
                            if let Some(combined) = op_summary.followed_by(&summary) {
                                proposals.push(((new_location, output), combined));
                            }
                        }
                    }
                }

                // This is an input port of an operator, or a scope output.
                // We want to walk back the (unique) edge leading to it.
                Port::Target(_port) => {
                    if let Ok(index) = reverse_edges.binary_search_by_key(&location, |(target, _)| *target) {
                        proposals.push(((reverse_edges[index].1, output), summary));
                    }
                }
            }
        }

        // Merge the batch of proposals into the accumulated summaries. Proposals are
        // first collapsed per key into an antichain, so that only elements novel to
        // the accumulated antichain (in an order-independent sense) seed the next round.
        proposals.sort_unstable_by(|x, y| x.0.cmp(&y.0));
        let mut fresh: Vec<((Location, usize), Antichain<T::Summary>)> = Vec::new();
        let mut batch: Antichain<T::Summary> = Antichain::new();
        let mut iter = proposals.drain(..).peekable();
        while let Some(((location, output), summary)) = iter.next() {
            // Collapse this round's proposals for the key into one antichain.
            batch.insert(summary);
            while iter.peek().map(|(key, _)| *key == (location, output)).unwrap_or(false) {
                batch.insert(iter.next().unwrap().1);
            }
            if let Some(antichain) = accumulated.get_mut(&(location, output)) {
                for summary in batch.drain() {
                    if antichain.insert_ref(&summary) {
                        todo.push((location, output, summary));
                    }
                }
            }
            else {
                todo.extend(batch.elements().iter().map(|summary| (location, output, summary.clone())));
                fresh.push(((location, output), std::mem::take(&mut batch)));
            }
        }

        // Introduce the novel keys.
        accumulated.insert_batch(fresh);
    }

    // Merge all runs into one sorted list, and group it by location.
    let mut results: Vec<(Location, PortConnectivityBuilder<T::Summary>)> = Vec::new();
    for ((location, output), antichain) in accumulated.into_sorted() {
        match results.last_mut() {
            Some((last, connectivity)) if *last == location => { connectivity.add_port(output, antichain); }
            _ => {
                let mut connectivity = PortConnectivityBuilder::default();
                connectivity.add_port(output, antichain);
                results.push((location, connectivity));
            }
        }
    }
    results.into_iter().map(|(location, builder)| (location, builder.freeze())).collect()
}

/// Logging types for reachability tracking events.
pub mod logging {
    use std::time::Duration;

    use crate::ports::timely::shims::timely_container::CapacityContainerBuilder;
    use crate::ports::timely::shims::timely_logging::TypedLogger;
    use crate::ports::timely::shims::logging_core::Logger;

    /// A container builder for tracker events.
    pub type TrackerEventBuilder<T> = CapacityContainerBuilder<Vec<(Duration, TrackerEvent<T>)>>;

    /// A logger with additional identifying information about the tracker.
    use vstd::prelude::*;

    verus! {

    /// [port, D2] Opaque to the verifier (G7): the tracker holds an `Option` of it.
    #[verifier::external_body]
    #[verifier::reject_recursive_types(T)]
    pub struct TrackerLogger<T: Clone + 'static> {
        identifier: usize,
        logger: TypedLogger<TrackerEventBuilder<T>, TrackerEvent<T>>,
    }

    } // verus!

    impl<T: Clone + 'static> TrackerLogger<T> {
        /// Create a new tracker logger from its fields.
        pub fn new(identifier: usize, logger: Logger<TrackerEventBuilder<T>>) -> Self {
            Self { identifier, logger: logger.into() }
        }

        /// Log source update events with additional identifying information.
        pub fn log_source_updates<'a, I>(&mut self, updates: I)
        where
            I: IntoIterator<Item = (usize, usize, &'a T, i64)>
        {
            let updates: Vec<_> = updates.into_iter().map(|(a,b,c,d)| (a,b,c.clone(),d)).collect();
            if !updates.is_empty() {
                self.logger.log({
                    SourceUpdate {
                        tracker_id: self.identifier,
                        updates
                    }
                });
            }
        }
        /// Log target update events with additional identifying information.
        pub fn log_target_updates<'a, I>(&mut self, updates: I)
        where
            I: IntoIterator<Item = (usize, usize, &'a T, i64)>
        {
            let updates: Vec<_> = updates.into_iter().map(|(a,b,c,d)| (a,b,c.clone(),d)).collect();
            if !updates.is_empty() {
                self.logger.log({
                    TargetUpdate {
                        tracker_id: self.identifier,
                        updates
                    }
                });
            }
        }
    }

    /// Events that the tracker may record.
    #[derive(Debug, Clone)]
    pub enum TrackerEvent<T> {
        /// Updates made at a source of data.
        SourceUpdate(SourceUpdate<T>),
        /// Updates made at a target of data.
        TargetUpdate(TargetUpdate<T>),
    }

    /// An update made at a source of data.
    #[derive(Debug, Clone)]
    pub struct SourceUpdate<T> {
        /// An identifier for the tracker.
        pub tracker_id: usize,
        /// Updates themselves, as `(node, port, time, diff)`.
        pub updates: Vec<(usize, usize, T, i64)>,
    }

    /// An update made at a target of data.
    #[derive(Debug, Clone)]
    pub struct TargetUpdate<T> {
        /// An identifier for the tracker.
        pub tracker_id: usize,
        /// Updates themselves, as `(node, port, time, diff)`.
        pub updates: Vec<(usize, usize, T, i64)>,
    }

    impl<T> From<SourceUpdate<T>> for TrackerEvent<T> {
        fn from(v: SourceUpdate<T>) -> TrackerEvent<T> { TrackerEvent::SourceUpdate(v) }
    }

    impl<T> From<TargetUpdate<T>> for TrackerEvent<T> {
        fn from(v: TargetUpdate<T>) -> TrackerEvent<T> { TrackerEvent::TargetUpdate(v) }
    }
}

// The Drop implementation for `Tracker` makes sure that reachability logging is correct for
// prematurely dropped dataflows. At the moment, this is only possible through `drop_dataflow`,
// because in all other cases the tracker stays alive while it has outstanding work, leaving no
// remaining work for this Drop implementation.
// [port, D2] The destructor logs the final state (G7: logging is outside the proof).
#[verifier::external]
impl<T: Timestamp> Drop for Tracker<T> {
    fn drop(&mut self) {
        let logger = if let Some(logger) = &mut self.logger {
            logger
        } else {
            // No cleanup necessary when there is no logger.
            return;
        };

        // Retract pending data that `propagate_all` would normally log.
        for (index, per_operator) in self.per_operator.iter_mut().enumerate() {
            let target_changes = per_operator.targets
                .iter_mut()
                .enumerate()
                .flat_map(|(port, target)| {
                    target.pointstamps
                        .updates()
                        .map(move |(time, diff)| (index, port, time, -diff))
                });

            logger.log_target_updates(target_changes);

            let source_changes = per_operator.sources
                .iter_mut()
                .enumerate()
                .flat_map(|(port, source)| {
                    source.pointstamps
                        .updates()
                        .map(move |(time, diff)| (index, port, time, -diff))
                });

            logger.log_source_updates(source_changes);
        }
    }
}
