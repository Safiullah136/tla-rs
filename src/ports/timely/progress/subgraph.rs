//! Port of timely-dataflow `timely/src/progress/subgraph.rs` (pinned: third_party/timely.lock).
//! Seeded verbatim by scripts/port_seed_timely.py (import re-anchoring and
//! dropping external derive macros only); every further edit is logged in
//! docs/ghost-log/timely/port-audit.md. Measure against the original with
//! scripts/port_diff_timely.sh.

//! A dataflow subgraph
//!
//! Timely dataflow graphs can be nested hierarchically, where some region of
//! graph is grouped, and presents upwards as an operator. This grouping needs
//! some care, to make sure that the presented operator reflects the behavior
//! of the grouped operators.

use std::rc::Rc;
use std::cell::RefCell;
// [port, D2, T12] std's heap and `Reverse`, as the shim's (the active-children queue is a verified-code value).
use crate::ports::timely::shims::collections::{BinaryHeap, Reverse};

use crate::ports::timely::shims::logging::TimelyLogger as Logger;
use crate::ports::timely::shims::logging::TimelySummaryLogger as SummaryLogger;

use crate::ports::timely::shims::scheduling::Schedule;
use crate::ports::timely::shims::scheduling::{ActivationsCell, PathRc};
use crate::ports::timely::shims::sharing::{SharedProgressCell, SharedBatchCell};

use crate::ports::timely::progress::frontier::{MutableAntichain, MutableAntichainFilter};
use crate::ports::timely::progress::{Timestamp, Operate, operate::SharedProgress};
use crate::ports::timely::progress::{Location, Port, Source, Target};
use crate::ports::timely::progress::operate::{FrontierInterest, Connectivity, PortConnectivity, PortConnectivityBuilder};
use crate::ports::timely::progress::ChangeBatch;
use crate::ports::timely::progress::broadcast::Progcaster;
use crate::ports::timely::progress::reachability;
use crate::ports::timely::progress::reachability::Tracker;
use crate::ports::timely::progress::timestamp::Refines;

use crate::ports::timely::shims::worker::ProgressMode;
use vstd::prelude::*;
use vstd::std_specs::iter::IteratorSpec;

// [port, D2] The scope is inside `verus!`: `Subgraph`, its step (`schedule`, as `step`) and the
// five actions it is made of are verified under `Subgraph::wf`; the construction (`SubgraphBuilder`,
// `build`, `initialize`, `PerOperatorState::new` / `empty`) and the child calls (`PerOperatorState::
// schedule` / `shut_down`, the debug validator, logging) are the trusted child interface (T13; the
// operator contract G5 is D3's). Ledger: docs/ghost-log/timely/port-audit.md §4.3.

// IMPORTANT : by convention, a child identifier of zero is used to indicate inputs and outputs of
// the Subgraph itself. An identifier greater than zero corresponds to an actual child, which can
// be found at position (id - 1) in the `children` field of the Subgraph.

/// A builder for interactively initializing a `Subgraph`.
///
/// This collects all the information necessary to get a `Subgraph` up and
/// running, and is important largely through its `build` method which
/// actually creates a `Subgraph`.
pub struct SubgraphBuilder<TInner>
where
    TInner: Timestamp,
{
    /// The name of this subgraph.
    pub name: String,

    /// A sequence of integers uniquely identifying the subgraph.
    pub path: Rc<[usize]>,

    /// The index assigned to the subgraph by its parent.
    index: usize,

    /// A global identifier for this subgraph.
    identifier: usize,

    // Deferred children: (operator, index, identifier). Built into PerOperatorState at build time.
    children: Vec<(Box<dyn Operate<TInner>>, usize, usize)>,
    child_count: usize,

    edge_stash: Vec<(Source, Target)>,

    // shared state written to by the datapath, counting records entering this subgraph instance.
    input_messages: Vec<Rc<RefCell<ChangeBatch<TInner>>>>,

    // expressed capabilities, used to filter changes against.
    outputs: usize,

}

impl<TInner> SubgraphBuilder<TInner>
where
    TInner: Timestamp,
{
    /// Allocates a new input to the subgraph and returns the target to that input in the outer graph.
    pub fn new_input(&mut self, shared_counts: Rc<RefCell<ChangeBatch<TInner>>>) -> Target {
        self.input_messages.push(shared_counts);
        Target::new(self.index, self.input_messages.len() - 1)
    }

    /// Allocates a new output from the subgraph and returns the source of that output in the outer graph.
    pub fn new_output(&mut self) -> Source {
        self.outputs += 1;
        Source::new(self.index, self.outputs - 1)
    }

    /// Introduces a dependence from the source to the target.
    ///
    /// This method does not effect data movement, but rather reveals to the progress tracking infrastructure
    /// that messages produced by `source` should be expected to be consumed at `target`.
    pub fn connect(&mut self, source: Source, target: Target) {
        self.edge_stash.push((source, target));
    }

    /// Creates a `SubgraphBuilder` from a path of indexes from the dataflow root to the subgraph,
    /// terminating with the local index of the new subgraph itself.
    pub fn new_from(
        path: Rc<[usize]>,
        identifier: usize,
        name: &str,
    )
        -> SubgraphBuilder<TInner>
    {
        let index = path[path.len() - 1];

        SubgraphBuilder {
            name: name.to_owned(),
            path,
            index,
            identifier,
            children: Vec::new(),
            child_count: 1,
            edge_stash: Vec::new(),
            input_messages: Vec::new(),
            outputs: 0,
        }
    }

    /// Allocates a new child identifier, for later use.
    pub fn allocate_child_id(&mut self) -> usize {
        self.child_count += 1;
        self.child_count - 1
    }

    /// Adds a new child to the subgraph.
    ///
    /// The child will be initialized and logged when [`build`] is called.
    pub fn add_child(&mut self, child: Box<dyn Operate<TInner>>, index: usize, identifier: usize) {
        self.children.push((child, index, identifier));
    }

    /// Now that initialization is complete, actually build a subgraph.
    // [port, D2, T13] Construction is plain Rust (iterator chains, `format!`, the worker); the
    // scope is assembled by the trusted `Subgraph::assemble`, whose postcondition is `wf`.
    pub fn build<TOuter: Timestamp>(mut self, worker: &crate::ports::timely::shims::worker::Worker) -> Subgraph<TOuter, TInner> {
        // at this point, the subgraph is frozen. we should initialize any internal state which
        // may have been determined after construction (e.g. the numbers of inputs and outputs).
        // we also need to determine what to return as a summary and initial capabilities, which
        // will depend on child summaries and capabilities, as well as edges in the subgraph.

        let inputs = self.input_messages.len();
        let outputs = self.outputs;

        let type_name = std::any::type_name::<TInner>();
        let mut logging = worker.logging();
        let mut summary_logging = worker.logger_for(&format!("timely/summary/{type_name}"));

        // Sort stashed children by index, and preface with a child zero mirroring the subgraph shape.
        self.children.sort_unstable_by_key(|&(_, index, _)| index);
        let mut children: Vec<_> = [PerOperatorState::empty(outputs, inputs)]
            .into_iter()
            .chain(self.children.into_iter().map(|(operator, index, identifier)| {
                let child = PerOperatorState::new(operator, index, identifier, logging.clone(), &mut summary_logging);
                if let Some(l) = &mut logging {
                    let mut child_path = Vec::with_capacity(self.path.len() + 1);
                    child_path.extend_from_slice(&self.path[..]);
                    child_path.push(index);
                    l.log(crate::ports::timely::shims::logging::OperatesEvent {
                        id: identifier,
                        addr: child_path,
                        name: child.name.to_owned(),
                    });
                }
                child
            }))
            .collect();
        assert!(children.iter().enumerate().all(|(i,x)| i == x.index));

        let mut builder = reachability::Builder::new();

        // Child 0 has `inputs` outputs and `outputs` inputs, not yet connected.
        let summary = (0..outputs).map(|_| PortConnectivity::default()).collect();
        builder.add_node(0, outputs, inputs, summary);
        for (index, child) in children.iter_mut().enumerate().skip(1) {
            let summary = std::mem::take(&mut child.internal_summary);
            builder.add_node(index, child.inputs, child.outputs, summary);
        }

        for (source, target) in self.edge_stash {
            children[source.node].edges[source.port].push(target);
            builder.add_edge(source, target);
        }

        let reachability_logging =
        worker.logger_for(&format!("timely/reachability/{type_name}"))
              .map(|logger| reachability::logging::TrackerLogger::new(self.identifier, logger));
        let progress_logging = worker.logger_for(&format!("timely/progress/{type_name}"));
        let (tracker, scope_summary) = builder.build(reachability_logging);

        let progcaster = Progcaster::new(worker, Rc::clone(&self.path), self.identifier, logging, progress_logging);

        let mut incomplete = vec![true; children.len()];
        incomplete[0] = false;
        let incomplete_count = incomplete.len() - 1;

        let activations = worker.activations();

        activations.borrow_mut().activate(&self.path[..]);

        // The subgraph's per-input interest is conservatively the max across all children's inputs.
        let max_interest = children.iter()
            .flat_map(|c| c.notify.iter().copied())
            .max()
            .unwrap_or(FrontierInterest::Never);
        let notify_me: Vec<FrontierInterest> = vec![max_interest; inputs];

        Subgraph::assemble(
            self.name,
            PathRc::new(self.path),
            inputs,
            outputs,
            incomplete,
            incomplete_count,
            ActivationsCell::new(activations),
            BinaryHeap::new(),
            Vec::new(),
            children,
            self.input_messages.into_iter().map(SharedBatchCell::from_rc).collect(),
            vec![MutableAntichain::new(); self.outputs],
            ChangeBatch::new(),
            ChangeBatch::new(),
            progcaster,
            tracker,
            SharedProgressCell::from_rc(Rc::new(RefCell::new(SharedProgress::new(inputs, outputs)))),
            scope_summary,
            worker.config().progress_mode,
            notify_me,
        )
    }
}

verus! {

/// A dataflow subgraph.
///
/// The subgraph type contains the infrastructure required to describe the topology of and track
/// progress within a dataflow subgraph.
// [port, D2] The type parameters sit under opaque cells (non-positive positions for Verus).
#[verifier::reject_recursive_types(TOuter)]
#[verifier::reject_recursive_types(TInner)]
pub struct Subgraph<TOuter, TInner>
where
    TOuter: Timestamp,
    TInner: Timestamp,
{
    name: String,           // an informative name.
    /// Path of identifiers from the root. [port, D2, T13] `Rc<[usize]>`, opaque.
    pub path: PathRc,
    inputs: usize,          // number of inputs.
    outputs: usize,         // number of outputs.

    // handles to the children of the scope. index i corresponds to entry i-1, unless things change.
    children: Vec<PerOperatorState<TInner>>,

    incomplete: Vec<bool>,   // the incompletion status of each child.
    incomplete_count: usize, // the number of incomplete children.

    // shared activations (including children). [port, D2, T13] `Rc<RefCell<Activations>>`, opaque.
    activations: ActivationsCell,
    temp_active: BinaryHeap<Reverse<usize>>,
    maybe_shutdown: Vec<usize>,

    // shared state written to by the datapath, counting records entering this subgraph instance.
    // [port, D2, T13] `Vec<Rc<RefCell<ChangeBatch<TInner>>>>`, as opaque cells.
    input_messages: Vec<SharedBatchCell<TInner>>,

    // expressed capabilities, used to filter changes against.
    output_capabilities: Vec<MutableAntichain<TOuter>>,

    // pointstamp messages to exchange. ultimately destined for `messages` or `internal`.
    local_pointstamp: ChangeBatch<(Location, TInner)>,
    final_pointstamp: ChangeBatch<(Location, TInner)>,

    // Graph structure and pointstamp tracker.
    // pointstamp_builder: reachability::Builder<TInner>,
    pointstamp_tracker: reachability::Tracker<TInner>,

    // channel / whatever used to communicate pointstamp updates to peers.
    progcaster: Progcaster<TInner>,

    // [port, D2, T13] `Rc<RefCell<SharedProgress<TOuter>>>`, as an opaque cell.
    shared_progress: SharedProgressCell<TOuter>,
    scope_summary: Connectivity<TInner::Summary>,

    progress_mode: ProgressMode,

    notify_me: Vec<FrontierInterest>,
}

/// [D2] The number of `true` flags (the meaning of `incomplete_count`).
pub open spec fn count_true(s: Seq<bool>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { count_true(s.drop_last()) + if s.last() { 1int } else { 0int } }
}

pub proof fn lemma_count_true_bounds(s: Seq<bool>)
    ensures 0 <= count_true(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_count_true_bounds(s.drop_last());
    }
}

pub proof fn lemma_count_true_update(s: Seq<bool>, i: int, b: bool)
    requires 0 <= i < s.len(), s[i] != b,
    ensures count_true(s.update(i, b)) == count_true(s) + if b { 1int } else { -1int },
    decreases s.len(),
{
    if i == s.len() - 1 {
        assert(s.update(i, b).drop_last() =~= s.drop_last());
    } else {
        assert(s.update(i, b).drop_last() =~= s.drop_last().update(i, b));
        lemma_count_true_update(s.drop_last(), i, b);
    }
}

impl<TOuter, TInner> Subgraph<TOuter, TInner>
where
    TOuter: Timestamp,
    TInner: Timestamp,
{
    /// [D2] Well-formed: the tracker is, and describes exactly the children (node 0 mirrors the
    /// scope: as many "inputs" as the scope has outputs and vice versa); every child's state agrees
    /// with its tracker row (§ `PerOperatorState::wf_at`); the vectors indexed by input / output /
    /// child have those lengths; `incomplete_count` counts the flags; every pending pointstamp,
    /// queued child and shutdown candidate names a location or child of this scope; the channel and
    /// the activations handle are this scope's.
    pub closed spec fn wf(&self) -> bool {
        let shape = self.pointstamp_tracker.shape();
        &&& self.pointstamp_tracker.wf()
        &&& shape.len() == self.children@.len()
        &&& self.children@.len() >= 1
        &&& shape[0] == (self.outputs as int, self.inputs as int)
        &&& self.pointstamp_tracker.spec_outputs() == self.outputs
        &&& forall|n: int| 0 <= n < self.children@.len() ==> (#[trigger] self.children@[n]).wf_at(n, shape)
        &&& self.incomplete@.len() == self.children@.len()
        &&& self.incomplete_count == count_true(self.incomplete@)
        &&& self.input_messages@.len() == self.inputs
        &&& self.output_capabilities@.len() == self.outputs
        &&& forall|i: int| 0 <= i < self.output_capabilities@.len() ==> (#[trigger] self.output_capabilities@[i]).wf()
        &&& forall|i: int| 0 <= i < self.output_capabilities@.len() ==> (#[trigger] self.output_capabilities@[i]).wf_ord()
        &&& forall|i: int| 0 <= i < self.output_capabilities@.len() ==> (#[trigger] self.output_capabilities@[i]).tracks()
        &&& self.notify_me@.len() == self.inputs
        &&& self.shared_progress.inputs() == self.inputs
        &&& self.shared_progress.outputs() == self.outputs
        &&& self.local_pointstamp.wf() && self.local_pointstamp.wf_ord()
        &&& forall|i: int| 0 <= i < self.local_pointstamp@.len() ==> Tracker::<TInner>::loc_ok(shape, (#[trigger] self.local_pointstamp@[i]).0.0)
        &&& self.final_pointstamp.wf() && self.final_pointstamp.wf_ord()
        &&& forall|i: int| 0 <= i < self.final_pointstamp@.len() ==> Tracker::<TInner>::loc_ok(shape, (#[trigger] self.final_pointstamp@[i]).0.0)
        &&& self.progcaster.shape() == shape
        &&& self.activations.bound() == self.children@.len()
        &&& forall|i: int| 0 <= i < self.temp_active@.len() ==> ((#[trigger] self.temp_active@[i]).0 as int) < self.children@.len()
        &&& forall|i: int| 0 <= i < self.maybe_shutdown@.len() ==> ((#[trigger] self.maybe_shutdown@[i]) as int) < self.children@.len()
    }

    /// [port, D2, T13] The constructor's last step: the fields `build` computed, as one scope.
    /// Trusted at D2 (construction is plain Rust); the postcondition is the scope's
    /// well-formedness, which `build` establishes by how it wires the tracker, the children and
    /// the cells.
    #[verifier::external_body]
    fn assemble(
        name: String,
        path: PathRc,
        inputs: usize,
        outputs: usize,
        incomplete: Vec<bool>,
        incomplete_count: usize,
        activations: ActivationsCell,
        temp_active: BinaryHeap<Reverse<usize>>,
        maybe_shutdown: Vec<usize>,
        children: Vec<PerOperatorState<TInner>>,
        input_messages: Vec<SharedBatchCell<TInner>>,
        output_capabilities: Vec<MutableAntichain<TOuter>>,
        local_pointstamp: ChangeBatch<(Location, TInner)>,
        final_pointstamp: ChangeBatch<(Location, TInner)>,
        progcaster: Progcaster<TInner>,
        pointstamp_tracker: reachability::Tracker<TInner>,
        shared_progress: SharedProgressCell<TOuter>,
        scope_summary: Connectivity<TInner::Summary>,
        progress_mode: ProgressMode,
        notify_me: Vec<FrontierInterest>,
    ) -> (r: Self)
        ensures r.wf(),
    {
        Subgraph {
            name,
            path,
            inputs,
            outputs,
            incomplete,
            incomplete_count,
            activations,
            temp_active,
            maybe_shutdown,
            children,
            input_messages,
            output_capabilities,
            local_pointstamp,
            final_pointstamp,
            progcaster,
            pointstamp_tracker,
            shared_progress,
            scope_summary,
            progress_mode,
            notify_me,
        }
    }
}

impl<TOuter, TInner> Schedule for Subgraph<TOuter, TInner>
where
    TOuter: Timestamp,
    TInner: Timestamp+Refines<TOuter>,
{
    // [port, D2, T13] `&self.name` / `&self.path[..]`: through the opaque types, trusted.
    #[verifier::external_body]
    fn name(&self) -> &str { &self.name }

    #[verifier::external_body]
    fn path(&self) -> &[usize] { self.path.as_slice() }

    // [port, D2, T13] The trait method is the host's entry point: a trait method cannot carry a
    // precondition in Verus, so it is the trusted shell around `step`, which requires and
    // ensures `wf` (the host schedules only scopes it built: the host contract).
    #[verifier::external_body]
    fn schedule(&mut self) -> bool {
        self.step()
    }
}

impl<TOuter, TInner> Subgraph<TOuter, TInner>
where
    TOuter: Timestamp,
    TInner: Timestamp+Refines<TOuter>,
{
    /// The body of `Schedule::schedule`, verified.
    // [port, D2] No measure for the active-children loop: an activation can enqueue further
    // children (`extract_progress`); it terminates because the processed indices strictly
    // increase and are bounded by the children count, a liveness fact outside D2.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn step(&mut self) -> bool
        requires old(self).wf(),
        ensures self.wf(),
    {

        // This method performs several actions related to progress tracking
        // and child operator scheduling. The actions have been broken apart
        // into atomic actions that should be able to be safely executed in
        // isolation, by a potentially clueless user (yours truly).

        self.accept_frontier();         // Accept supplied frontier changes.
        self.harvest_inputs();          // Count records entering the scope.

        // Receive post-exchange progress updates.
        let ghost before_recv = self.final_pointstamp@;
        self.progcaster.recv(&mut self.final_pointstamp);
        proof { self.lemma_recv_keeps_wf(before_recv); }

        // Commit and propagate final pointstamps.
        self.propagate_pointstamps();

        {   // Enqueue active children; scoped to let borrow drop.
            // [port, D2, T13] `for_extensions(path, |index| temp_active.push(Reverse(index)))`,
            // through the activations handle.
            self.activations.for_extensions_into(self.path.as_slice(), &mut self.temp_active);
        }

        // Schedule child operators.
        //
        // We should be able to schedule arbitrary subsets of children, as
        // long as we eventually schedule all children that need to do work.
        let mut previous = 0;
        while let Some(Reverse(index)) = self.temp_active.pop()
            invariant self.wf(),
        {
            // De-duplicate, and don't revisit.
            if index > previous {
                // TODO: This is a moment where a scheduling decision happens.
                self.activate_child(index);
                previous = index;
            }
        }

        // Transmit produced progress updates.
        self.send_progress();

        // If child scopes surface more final pointstamp updates we must re-execute.
        if !self.final_pointstamp.is_empty() {
            self.activations.activate(self.path.as_slice());
        }

        // A subgraph is incomplete if any child is incomplete, or there are outstanding messages.
        let incomplete = self.incomplete_count > 0;
        let tracking = self.pointstamp_tracker.tracking_anything();

        incomplete || tracking
    }

    /// [D2] After `recv`: the received keys are locations of this dataflow (the channel's shape is
    /// the tracker's), so the pending final pointstamps stay in range.
    proof fn lemma_recv_keeps_wf(&self, before: Seq<((Location, TInner), i64)>)
        requires
            self.pointstamp_tracker.wf(),
            self.progcaster.shape() == self.pointstamp_tracker.shape(),
            forall|i: int| 0 <= i < before.len() ==> Tracker::<TInner>::loc_ok(self.pointstamp_tracker.shape(), (#[trigger] before[i]).0.0),
            forall|i: int| 0 <= i < self.final_pointstamp@.len() ==>
                ChangeBatch::<(Location, TInner)>::key_in(before, (#[trigger] self.final_pointstamp@[i]).0)
                || Tracker::<TInner>::loc_ok(self.progcaster.shape(), self.final_pointstamp@[i].0.0),
        ensures
            forall|i: int| 0 <= i < self.final_pointstamp@.len() ==> Tracker::<TInner>::loc_ok(self.pointstamp_tracker.shape(), (#[trigger] self.final_pointstamp@[i]).0.0),
    {
        let shape = self.pointstamp_tracker.shape();
        assert forall|i: int| 0 <= i < self.final_pointstamp@.len() implies Tracker::<TInner>::loc_ok(shape, (#[trigger] self.final_pointstamp@[i]).0.0) by {
            let k = self.final_pointstamp@[i].0;
            if ChangeBatch::<(Location, TInner)>::key_in(before, k) {
                let j = choose|j: int| 0 <= j < before.len() && (#[trigger] before[j]).0 == k;
                assert(Tracker::<TInner>::loc_ok(shape, before[j].0.0));
            }
        }
    }

    /// Schedules a child operator and collects progress statements.
    ///
    /// The return value indicates that the child task cannot yet shut down.
    fn activate_child(&mut self, child_index: usize) -> bool
        requires old(self).wf(), child_index < old(self).children@.len(),
        ensures self.wf(),
    {
        let ghost shape = self.pointstamp_tracker.shape();
        proof { self.pointstamp_tracker.lemma_shape_len(); }

        // [port, D2, T3] the child is re-borrowed after the flag update (which is its own
        // function here); the original holds one borrow across both.
        let incomplete = {
            let child = &mut self.children[child_index];
            child.schedule()
        };

        self.note_incomplete(child_index, incomplete);

        let child = &mut self.children[child_index];

        if !incomplete {
            // Consider shutting down the child, if neither capabilities nor input frontier.
            let child_state = self.pointstamp_tracker.node_state(child_index);
            let frontiers_empty = child_state.targets.iter().all(|x| x.implications.is_empty());
            let no_capabilities = child_state.sources.iter().all(|x| x.pointstamps.is_empty());
            if frontiers_empty && no_capabilities {
                child.shut_down();
            }
        }
        else {
            // In debug mode, check that the progress statements do not violate invariants.
            // [port, D2, T3] `#[cfg(debug_assertions)] { .. }` as `if cfg!(debug_assertions)`.
            if cfg!(debug_assertions) {
                child.validate_progress(self.pointstamp_tracker.node_state(child_index));
            }
        }

        // Extract progress statements into either pre- or post-exchange buffers.
        if child.local {
            let ghost before = self.local_pointstamp@;
            let ghost queued = self.temp_active@;
            child.extract_progress(&mut self.local_pointstamp, &mut self.temp_active);
            proof { Self::lemma_extract_keeps_range(*child, child_index as int, shape, before, self.local_pointstamp@, queued, self.temp_active@); }
        }
        else {
            let ghost before = self.final_pointstamp@;
            let ghost queued = self.temp_active@;
            child.extract_progress(&mut self.final_pointstamp, &mut self.temp_active);
            proof { Self::lemma_extract_keeps_range(*child, child_index as int, shape, before, self.final_pointstamp@, queued, self.temp_active@); }
        }

        incomplete
    }

    /// [D2] The flag update of `activate_child` (its own function: the count lemmas and the
    /// scope's invariant together are heavy for the solver).
    fn note_incomplete(&mut self, child_index: usize, incomplete: bool)
        requires old(self).wf(), child_index < old(self).children@.len(),
        ensures self.wf(), *self == (Self { incomplete: self.incomplete, incomplete_count: self.incomplete_count, ..*old(self) }),
    {
        if incomplete != self.incomplete[child_index] {
            proof {
                vstd::std_specs::vec::axiom_spec_len(&self.incomplete);
                lemma_count_true_bounds(self.incomplete@);
                lemma_count_true_update(self.incomplete@, child_index as int, incomplete);
                lemma_count_true_bounds(self.incomplete@.update(child_index as int, incomplete));
            }
            if incomplete { self.incomplete_count += 1; }
            else          { self.incomplete_count -= 1; }
            self.incomplete[child_index] = incomplete;
        }
    }

    /// [D2] What a child emits (§ `PerOperatorState::emits_ok`) is a location of this dataflow,
    /// and the children it activates are children of this scope.
    proof fn lemma_extract_keeps_range(
        child: PerOperatorState<TInner>, n: int, shape: Seq<(int, int)>,
        before: Seq<((Location, TInner), i64)>, after: Seq<((Location, TInner), i64)>,
        queued: Seq<Reverse<usize>>, queued_after: Seq<Reverse<usize>>,
    )
        requires
            child.wf_at(n, shape),
            forall|i: int| 0 <= i < before.len() ==> Tracker::<TInner>::loc_ok(shape, (#[trigger] before[i]).0.0),
            forall|i: int| 0 <= i < after.len() ==>
                ChangeBatch::<(Location, TInner)>::key_in(before, (#[trigger] after[i]).0) || child.emits_ok(after[i].0.0),
            forall|i: int| 0 <= i < queued.len() ==> ((#[trigger] queued[i]).0 as int) < shape.len(),
            forall|i: int| 0 <= i < queued_after.len() ==> queued.contains(#[trigger] queued_after[i]) || child.activates(queued_after[i].0),
        ensures
            forall|i: int| 0 <= i < after.len() ==> Tracker::<TInner>::loc_ok(shape, (#[trigger] after[i]).0.0),
            forall|i: int| 0 <= i < queued_after.len() ==> ((#[trigger] queued_after[i]).0 as int) < shape.len(),
    {
        assert forall|i: int| 0 <= i < after.len() implies Tracker::<TInner>::loc_ok(shape, (#[trigger] after[i]).0.0) by {
            let k = after[i].0;
            if ChangeBatch::<(Location, TInner)>::key_in(before, k) {
                let j = choose|j: int| 0 <= j < before.len() && (#[trigger] before[j]).0 == k;
                assert(Tracker::<TInner>::loc_ok(shape, before[j].0.0));
            } else {
                child.lemma_emits_ok_loc_ok(n, shape, k.0);
            }
        }
        assert forall|i: int| 0 <= i < queued_after.len() implies ((#[trigger] queued_after[i]).0 as int) < shape.len() by {
            if queued.contains(queued_after[i]) {
                let j = choose|j: int| 0 <= j < queued.len() && queued[j] == queued_after[i];
            } else {
                child.lemma_activates_in_range(n, shape, queued_after[i].0);
            }
        }
    }

    /// Move frontier changes from parent into progress statements.
    fn accept_frontier(&mut self)
        requires old(self).wf(),
        ensures self.wf(),
    {
        // [port, D2, T3 / T13] `for (port, changes) in self.shared_progress.borrow_mut().frontiers.iter_mut().enumerate()`
        // as an index loop over the cell's guard.
        let mut shared = self.shared_progress.borrow_mut();
        let n = shared.frontiers.len();
        for port in 0..n
            invariant self.wf(), n == self.inputs, shared.inputs() == self.inputs, shared.outputs() == self.outputs,
        {
            let source = Source::new(0, port);
            for (time, value) in shared.frontiers[port].drain()
                invariant self.wf(), source.node == 0, source.port == port, port < self.inputs,
            {
                self.pointstamp_tracker.update_source(
                    source,
                    TInner::to_inner(time),
                    value
                );
            }
        }
    }

    /// Collects counts of records entering the scope.
    ///
    /// This method moves message counts from the output of child zero to the inputs to
    /// attached operators. This is a bit of a hack, because normally one finds capabilities
    /// at an operator output, rather than message counts. These counts are used only at
    /// mark [XXX] where they are reported upwards to the parent scope.
    fn harvest_inputs(&mut self)
        requires old(self).wf(),
        ensures self.wf(),
    {
        let ghost shape = self.pointstamp_tracker.shape();
        for input in 0 .. self.inputs
            invariant self.wf(), shape == self.pointstamp_tracker.shape(),
        {
            let source = Location::new_source(0, input);
            let mut borrowed = self.input_messages[input].borrow_mut();
            for (time, delta) in borrowed.drain()
                invariant self.wf(), shape == self.pointstamp_tracker.shape(), input < self.inputs,
                    source == (Location { node: 0, port: Port::Source(input) }),
            {
                // [port, D2, T3] `for target in &self.children[0].edges[input]` as an index loop.
                let edges = &self.children[0].edges[input];
                for k in 0..edges.len()
                    invariant self.wf(), shape == self.pointstamp_tracker.shape(), input < self.inputs,
                        edges@ == self.children@[0].edges@[input as int]@,
                {
                    let target = edges[k];
                    self.local_pointstamp.update((Location::from(target), time.clone()), delta);
                }
                // [port, D2, T8] `-delta` wraps as the original's does in release (finding D2-1).
                self.local_pointstamp.update((source, time), crate::ports::timely::shims::num::wrapping_neg_i64(delta));
            }
        }
    }

    /// Commits pointstamps in `self.final_pointstamp`.
    ///
    /// This method performs several steps that for reasons of correctness must
    /// be performed atomically, before control is returned. These are:
    ///
    /// 1. Changes to child zero's outputs are reported as consumed messages.
    /// 2. Changes to child zero's inputs are reported as produced messages.
    /// 3. Frontiers for child inputs are determined and communicated.
    ///
    /// The main risk is that a child's frontier is determined without accounting
    /// for the message changes, which is why we keep this method together.
    fn propagate_pointstamps(&mut self)
        requires old(self).wf(),
        ensures self.wf(),
    {
        let ghost shape = self.pointstamp_tracker.shape();
        proof { self.pointstamp_tracker.lemma_shape_len(); }

        // Process each final pointstamp change.
        // [port, D2, T14] `for ((location, timestamp), delta) in self.final_pointstamp.drain()`: the
        // entries read in place from the compacted batch, then cleared (what `drain` does).
        self.final_pointstamp.compact();
        {
            let items = self.final_pointstamp.unstable_internal_updates();
            for k in 0..items.len()
                invariant self.wf(), shape == self.pointstamp_tracker.shape(), items@ == self.final_pointstamp@,
            {
                let location = items[k].0.0;
                let timestamp = items[k].0.1.clone();
                let delta = items[k].1;

                // Child zero corresponds to the parent scope and has special handling.
                if location.node == 0 {
                    match location.port {
                        // [XXX] Report child 0's capabilities as consumed messages.
                        //       Note the re-negation of delta, to make counts positive.
                        Port::Source(scope_input) => {
                            // [port, D2, T8] `-delta` wraps as the original's does in release.
                            self.shared_progress
                                .borrow_mut()
                                .consumeds[scope_input]
                                .update(timestamp.to_outer(), crate::ports::timely::shims::num::wrapping_neg_i64(delta));
                        },
                        // [YYY] Report child 0's input messages as produced messages.
                        //       Do not negate delta, to make counts positive.
                        Port::Target(scope_output) => {
                            self.shared_progress
                                .borrow_mut()
                                .produceds[scope_output]
                                .update(timestamp.to_outer(), delta);
                        },
                    }
                }
                else {
                    self.pointstamp_tracker.update(location, timestamp, delta);
                }
            }
        }
        self.final_pointstamp.clear();

        // Propagate implications of outstanding work.
        self.pointstamp_tracker.propagate_all();

        // Drain propagated information into shared progress structure.
        // [port, D2, T3] `let (pushed, operators) = self.pointstamp_tracker.pushed(); for (..) in pushed.drain()`:
        // the pushed changes read in place through the tracker's accessors (the operator states are
        // read at the same time), then cleared.
        self.pointstamp_tracker.pushed_compact();
        {
            let pushed = self.pointstamp_tracker.pushed_entries();
            for k in 0..pushed.len()
                invariant self.wf(), shape == self.pointstamp_tracker.shape(), pushed@ == self.pointstamp_tracker.spec_pushed(),
                    forall|i: int| 0 <= i < pushed@.len() ==> Tracker::<TInner>::loc_ok(shape, (#[trigger] pushed@[i]).0.0),
            {
                let location = pushed[k].0.0;
                let time = pushed[k].0.1.clone();
                let diff = pushed[k].1;

                // Targets are actionable, sources are not.
                self.maybe_shutdown.push(location.node);
                if let Port::Target(port) = location.port {
                    let activate = match self.children[location.node].notify[port] {
                        FrontierInterest::Always => true,
                        FrontierInterest::IfCapability => { self.pointstamp_tracker.node_state(location.node).cap_counts > 0 }
                        FrontierInterest::Never => false,
                    };
                    if activate { self.temp_active.push(Reverse(location.node)); }
                    // Update the per-child frontier for the operator to consult.
                    self.children[location.node]
                        .shared_progress
                        .borrow_mut()
                        .frontiers[port]
                        .update(time, diff);
                }
            }
        }
        self.pointstamp_tracker.pushed_clear();

        // Consider scheduling each recipient of a frontier update, if now shutdown-able.
        // [port, D2, T3 / T6] `sort_unstable()` + `dedup()` as the shim's; `drain(..)` as a swap and an index loop.
        crate::ports::timely::shims::collections::sort_unstable_dedup(&mut self.maybe_shutdown);
        let mut maybe_shutdown: Vec<usize> = Vec::new();
        core::mem::swap(&mut self.maybe_shutdown, &mut maybe_shutdown);
        for k in 0..maybe_shutdown.len()
            invariant self.wf(), shape == self.pointstamp_tracker.shape(),
                forall|i: int| 0 <= i < maybe_shutdown@.len() ==> ((#[trigger] maybe_shutdown@[i]) as int) < self.children@.len(),
        {
            let child_index = maybe_shutdown[k];
            let child_state = self.pointstamp_tracker.node_state(child_index);
            let frontiers_empty = child_state.targets.iter().all(|x| x.implications.is_empty());
            let no_capabilities = child_state.cap_counts == 0;
            if frontiers_empty && no_capabilities {
                self.temp_active.push(Reverse(child_index));
            }
        }

        // Extract child zero frontier changes and report as internal capability changes.
        // [port, D2, T3] the iterator chain (`drain().map(..).filter_through(..).for_each(..)`) as a loop
        // over the cell's guard, with `ToOuter` standing for the `map` closure.
        let mut shared = self.shared_progress.borrow_mut();
        let n = shared.internals.len();
        for output in 0..n
            invariant self.wf(), shape == self.pointstamp_tracker.shape(), n == self.outputs,
                shared.inputs() == self.inputs, shared.outputs() == self.outputs,
        {
            let outer = ToOuter::<TInner, TOuter> { inner: self.pointstamp_tracker.drain_output_at(output), _outer: core::marker::PhantomData };
            let changes = outer.filter_through(&mut self.output_capabilities[output]);
            for (time, diff) in changes
                invariant shared.inputs() == self.inputs, shared.outputs() == self.outputs, output < self.outputs,
            {
                shared.internals[output].update(time, diff);
            }
        }
    }

    /// Sends local progress updates to all workers.
    ///
    /// This method does not guarantee that all of `self.local_pointstamps` are
    /// sent, but that no blocking pointstamps remain
    fn send_progress(&mut self)
        requires old(self).wf(),
        ensures self.wf(),
    {

        // If we are requested to eagerly send progress updates, or if there are
        // updates visible in the scope-wide frontiers, we must send all updates.
        let must_send = self.progress_mode == ProgressMode::Eager || {
            // [port, D2, T3] `let tracker = &mut self.pointstamp_tracker; self.local_pointstamp.iter().any(|((location, time), diff)| ..)`
            // as a loop over the compacted batch (`iter()` compacts), calling the tracker directly:
            // `is_global` has a precondition the closure's body could not carry.
            self.local_pointstamp.compact();
            let items = self.local_pointstamp.unstable_internal_updates();
            let mut any = false;
            for k in 0..items.len()
                invariant self.wf(), items@ == self.local_pointstamp@,
            {
                let e = &items[k];
                assert(*e == self.local_pointstamp@[k as int]);
                assert(Tracker::<TInner>::loc_ok(self.pointstamp_tracker.shape(), self.local_pointstamp@[k as int].0.0));
                if self.pointstamp_tracker.is_global(e.0.0, &e.0.1) && e.1 < 0 || e.0.0.node == 0 {
                    any = true;
                    break;
                }
            }
            any
        };

        if must_send {
            self.progcaster.send(&mut self.local_pointstamp);
        }
    }
}

/// [port, D2, T3] The `map(|(time, diff)| (time.to_outer(), diff))` of `propagate_pointstamps`,
/// as an iterator over a drain of inner-timestamp changes.
#[verifier::reject_recursive_types(TInner)]
#[verifier::reject_recursive_types(TOuter)]
pub struct ToOuter<'a, TInner: Timestamp, TOuter: Timestamp> {
    inner: crate::ports::timely::shims::smallvec::Drain<'a, [(TInner, i64); 2]>,
    _outer: core::marker::PhantomData<TOuter>,
}

impl<'a, TInner: Timestamp + Refines<TOuter>, TOuter: Timestamp> vstd::std_specs::iter::IteratorSpecImpl for ToOuter<'a, TInner, TOuter> {
    open spec fn obeys_prophetic_iter_laws(&self) -> bool { false }
    uninterp spec fn remaining(&self) -> Seq<Self::Item>;
    uninterp spec fn will_return_none(&self) -> bool;
    open spec fn decrease(&self) -> Option<nat> { None }
    open spec fn peek(&self, index: int) -> Option<Self::Item> { None }
}

impl<'a, TInner: Timestamp + Refines<TOuter>, TOuter: Timestamp> Iterator for ToOuter<'a, TInner, TOuter> {
    type Item = (TOuter, i64);
    fn next(&mut self) -> (r: Option<(TOuter, i64)>) {
        match self.inner.next() {
            Some((time, diff)) => Some((time.to_outer(), diff)),
            None => None,
        }
    }
}

} // verus!



// [port, D2, T13] The `Operate` impl stays outside `verus!` (`Box<Self>`, `Box<dyn Schedule>`,
// `Rc<RefCell<_>>` in its signature): it is the parent-facing construction interface.
impl<TOuter, TInner> Operate<TOuter> for Subgraph<TOuter, TInner>
where
    TOuter: Timestamp,
    TInner: Timestamp+Refines<TOuter>,
{
    fn local(&self) -> bool { false }
    fn inputs(&self)  -> usize { self.inputs }
    fn outputs(&self) -> usize { self.outputs }

    // produces connectivity summaries from inputs to outputs, and reports initial internal
    // capabilities on each of the outputs (projecting capabilities from contained scopes).
    fn initialize(mut self: Box<Self>) -> (Connectivity<TOuter::Summary>, Rc<RefCell<SharedProgress<TOuter>>>, Box<dyn Schedule>) {

        // double-check that child 0 (the outside world) is correctly shaped.
        assert_eq!(self.children[0].outputs, self.inputs());
        assert_eq!(self.children[0].inputs, self.outputs());

        // Note that we need to have `self.inputs()` elements in the summary
        // with each element containing `self.outputs()` antichains regardless
        // of how long `self.scope_summary` is
        let mut internal_summary = vec![PortConnectivityBuilder::default(); self.inputs()];
        for (input_idx, input) in std::mem::take(&mut self.scope_summary).into_iter().enumerate() {
            for (output_idx, output) in input {
                for outer in output.into_iter().map(TInner::summarize) {
                    internal_summary[input_idx].insert(output_idx, outer);
                }
            }
        }
        let internal_summary: Connectivity<_> = internal_summary.into_iter().map(|b| b.freeze()).collect();

        debug_assert_eq!(
            internal_summary.len(),
            self.inputs(),
            "the internal summary should have as many elements as there are inputs",
        );
        debug_assert!(
            internal_summary.iter().all(|os| os.iter_ports().all(|(o,_)| o < self.outputs())),
            "each element of the internal summary should only reference valid outputs",
        );

        // Each child has expressed initial capabilities (their `shared_progress.internals`).
        // We introduce these into the progress tracker to determine the scope's initial
        // internal capabilities.
        for child in self.children.iter_mut() {
            child.extract_progress(&mut self.final_pointstamp, &mut self.temp_active);
        }

        self.propagate_pointstamps();  // Propagate expressed capabilities to output frontiers.

        // Return summaries and shared progress information.
        (internal_summary, self.shared_progress.rc(), self) // [port, D2, T13] the cell's `Rc`
    }

    fn notify_me(&self) -> &[FrontierInterest] { &self.notify_me }
}

verus! {

/// [port, D2, G7] A child's optional logger, opaque to the verifier (used inside the trusted
/// `schedule` / `shut_down` only).
#[verifier::external_body]
pub struct ChildLogger {
    inner: Option<Logger>,
}

#[verifier::reject_recursive_types(T)]
struct PerOperatorState<T: Timestamp> {

    name: String,       // name of the operator
    index: usize,       // index of the operator within its parent scope
    id: usize,          // worker-unique identifier

    local: bool,        // indicates whether the operator will exchange data or not
    notify: Vec<FrontierInterest>,
    inputs: usize,      // number of inputs to the operator
    outputs: usize,     // number of outputs from the operator

    operator: Option<Box<dyn Schedule>>,

    edges: Vec<Vec<Target>>,    // edges from the outputs of the operator

    // [port, D2, T13] `Rc<RefCell<SharedProgress<T>>>`, as an opaque cell.
    shared_progress: SharedProgressCell<T>,

    internal_summary: Connectivity<T::Summary>,   // from initialize; moved into the reachability builder.

    logging: ChildLogger,
}

impl<T: Timestamp> PerOperatorState<T> {
    /// [D2] The child at position `n` of a scope whose tracker has `shape`: its row of the shape
    /// is its port counts, its per-input interests and per-output edge lists have those lengths,
    /// every edge target is a location of the dataflow, and its shared cell has its port counts.
    spec fn wf_at(&self, n: int, shape: Seq<(int, int)>) -> bool {
        &&& self.index == n
        &&& 0 <= n < shape.len()
        &&& shape[n] == (self.inputs as int, self.outputs as int)
        &&& self.notify@.len() == self.inputs
        &&& self.edges@.len() == self.outputs
        &&& forall|o: int, j: int| 0 <= o < self.edges@.len() && 0 <= j < self.edges@[o]@.len()
            ==> Tracker::<T>::target_ok(shape, (#[trigger] self.edges@[o]@[j]))
        &&& self.shared_progress.inputs() == self.inputs
        &&& self.shared_progress.outputs() == self.outputs
    }

    /// [D2] A location `extract_progress` may add a pointstamp at: one of this operator's own
    /// ports, or the target of one of its edges.
    spec fn emits_ok(&self, k: Location) -> bool {
        ||| (k.node == self.index && match k.port {
                Port::Target(p) => p < self.shared_progress.inputs(),
                Port::Source(p) => p < self.shared_progress.outputs(),
            })
        ||| exists|o: int, j: int| 0 <= o < self.edges@.len() && 0 <= j < self.edges@[o]@.len()
            && k == (Location { node: (#[trigger] self.edges@[o]@[j]).node, port: Port::Target(self.edges@[o]@[j].port) })
    }

    /// [D2] A child `extract_progress` may activate: the node of one of its edge targets.
    spec fn activates(&self, c: usize) -> bool {
        exists|o: int, j: int| 0 <= o < self.edges@.len() && 0 <= j < self.edges@[o]@.len()
            && c == (#[trigger] self.edges@[o]@[j]).node
    }

    proof fn lemma_emits_ok_loc_ok(&self, n: int, shape: Seq<(int, int)>, k: Location)
        requires self.wf_at(n, shape), self.emits_ok(k),
        ensures Tracker::<T>::loc_ok(shape, k),
    {
        if !(k.node == self.index && match k.port {
                Port::Target(p) => p < self.shared_progress.inputs(),
                Port::Source(p) => p < self.shared_progress.outputs(),
            }) {
            let (o, j) = choose|o: int, j: int| 0 <= o < self.edges@.len() && 0 <= j < self.edges@[o]@.len()
                && k == (Location { node: (#[trigger] self.edges@[o]@[j]).node, port: Port::Target(self.edges@[o]@[j].port) });
            assert(Tracker::<T>::target_ok(shape, self.edges@[o]@[j]));
        }
    }

    proof fn lemma_activates_in_range(&self, n: int, shape: Seq<(int, int)>, c: usize)
        requires self.wf_at(n, shape), self.activates(c),
        ensures (c as int) < shape.len(),
    {
        let (o, j) = choose|o: int, j: int| 0 <= o < self.edges@.len() && 0 <= j < self.edges@[o]@.len()
            && c == (#[trigger] self.edges@[o]@[j]).node;
        assert(Tracker::<T>::target_ok(shape, self.edges@[o]@[j]));
    }

    /// [D2] The fields the verified scope relies on, unchanged by a child call.
    spec fn same_shape(&self, other: &Self) -> bool {
        &&& self.index == other.index
        &&& self.inputs == other.inputs
        &&& self.outputs == other.outputs
        &&& self.local == other.local
        &&& self.notify == other.notify
        &&& self.edges == other.edges
        &&& self.shared_progress.inputs() == other.shared_progress.inputs()
        &&& self.shared_progress.outputs() == other.shared_progress.outputs()
    }

    // [port, D2, T13] The child call: `operator.schedule()` runs the operator's own code, with
    // the logging around it and the premature-shutdown check (its `panic!` is the one assertion
    // of this module not turned into an obligation: the condition is a progress invariant, D3).
    // Trusted; the child's structural fields are unchanged.
    #[verifier::external_body]
    fn schedule(&mut self) -> bool
        ensures self.same_shape(old(self)), self.operator is Some <==> old(self).operator is Some,
    {
        if let Some(ref mut operator) = self.operator {

            if let Some(l) = self.logging.inner.as_mut() {
                let cell = self.shared_progress.rc();
                let frontiers = &mut cell.borrow_mut().frontiers[..];
                if frontiers.iter_mut().any(|buffer| !buffer.is_empty()) {
                    l.log(crate::ports::timely::shims::logging::PushProgressEvent { op_id: self.id })
                }
                l.log(crate::ports::timely::shims::logging::ScheduleEvent::start(self.id));
            }

            let incomplete = operator.schedule();

            if let Some(l) = self.logging.inner.as_mut() {
                l.log(crate::ports::timely::shims::logging::ScheduleEvent::stop(self.id));
            }

            incomplete
        }
        else {

            // If the operator is closed and we are reporting progress at it, something has surely gone wrong.
            let cell = self.shared_progress.rc();
            if cell.borrow_mut().frontiers.iter_mut().any(|x| !x.is_empty()) {
                println!("Operator prematurely shut down: {}", self.name);
                println!("  {:?}", self.notify);
                println!("  {:?}", cell.borrow_mut().frontiers);
                std::panic!();
            }

            // A closed operator shouldn't keep anything open.
            false
        }
    }

    // [port, D2, T13] Trusted (logging); the child's structural fields are unchanged.
    #[verifier::external_body]
    fn shut_down(&mut self)
        ensures self.same_shape(old(self)), self.operator is None,
    {
        if self.operator.is_some() {
            if let Some(l) = self.logging.inner.as_mut() {
                l.log(crate::ports::timely::shims::logging::ShutdownEvent{ id: self.id });
            }
            self.operator = None;
        }
    }

    /// Extracts shared progress information and converts to pointstamp changes.
    fn extract_progress(&self, pointstamps: &mut ChangeBatch<(Location, T)>, temp_active: &mut BinaryHeap<Reverse<usize>>)
        requires old(pointstamps).wf() && old(pointstamps).wf_ord(), self.edges@.len() == self.shared_progress.outputs(),
        ensures pointstamps.wf() && pointstamps.wf_ord(),
            forall|i: int| 0 <= i < pointstamps@.len() ==>
                ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
            forall|i: int| 0 <= i < temp_active@.len() ==> old(temp_active)@.contains(#[trigger] temp_active@[i]) || self.activates(temp_active@[i].0),
    {
        // [port, D2, T3 / T13] `&mut *self.shared_progress.borrow_mut()`, then `iter_mut().enumerate()`
        // over each of the three batch lists, as the cell's guard and index loops.
        let mut shared_progress = self.shared_progress.borrow_mut();

        // Record consumed messages.
        let n_in = shared_progress.consumeds.len();
        for input in 0..n_in
            invariant pointstamps.wf() && pointstamps.wf_ord(), n_in == self.shared_progress.inputs(),
                shared_progress.inputs() == self.shared_progress.inputs(), shared_progress.outputs() == self.shared_progress.outputs(),
                forall|i: int| 0 <= i < pointstamps@.len() ==>
                    ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
                temp_active@ == old(temp_active)@,
        {
            let target = Location::new_target(self.index, input);
            for (time, delta) in shared_progress.consumeds[input].drain()
                invariant pointstamps.wf() && pointstamps.wf_ord(), input < self.shared_progress.inputs(),
                    target == (Location { node: self.index, port: Port::Target(input) }),
                    forall|i: int| 0 <= i < pointstamps@.len() ==>
                        ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
            {
                // [port, D2, T8] `-delta` wraps as the original's does in release (finding D2-1).
                pointstamps.update((target, time), crate::ports::timely::shims::num::wrapping_neg_i64(delta));
            }
        }

        // Record internal capability changes.
        let n_out = shared_progress.internals.len();
        for output in 0..n_out
            invariant pointstamps.wf() && pointstamps.wf_ord(), n_out == self.shared_progress.outputs(),
                shared_progress.inputs() == self.shared_progress.inputs(), shared_progress.outputs() == self.shared_progress.outputs(),
                forall|i: int| 0 <= i < pointstamps@.len() ==>
                    ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
                temp_active@ == old(temp_active)@,
        {
            let source = Location::new_source(self.index, output);
            for (time, delta) in shared_progress.internals[output].drain()
                invariant pointstamps.wf() && pointstamps.wf_ord(), output < self.shared_progress.outputs(),
                    source == (Location { node: self.index, port: Port::Source(output) }),
                    forall|i: int| 0 <= i < pointstamps@.len() ==>
                        ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
            {
                pointstamps.update((source, time), delta);
            }
        }

        // Translate output produced reports into message updates.
        for output in 0..n_out
            invariant pointstamps.wf() && pointstamps.wf_ord(), n_out == self.shared_progress.outputs(), n_out == self.edges@.len(),
                shared_progress.inputs() == self.shared_progress.inputs(), shared_progress.outputs() == self.shared_progress.outputs(),
                forall|i: int| 0 <= i < pointstamps@.len() ==>
                    ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
                forall|i: int| 0 <= i < temp_active@.len() ==> old(temp_active)@.contains(#[trigger] temp_active@[i]) || self.activates(temp_active@[i].0),
        {
            for (time, delta) in shared_progress.produceds[output].drain()
                invariant pointstamps.wf() && pointstamps.wf_ord(), output < self.edges@.len(),
                    forall|i: int| 0 <= i < pointstamps@.len() ==>
                        ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
                    forall|i: int| 0 <= i < temp_active@.len() ==> old(temp_active)@.contains(#[trigger] temp_active@[i]) || self.activates(temp_active@[i].0),
            {
                // Each produced message is a pointstamp at every edge target; the last target
                // takes the time by value.
                if let Some((last, rest)) = self.edges[output].split_last() {
                    let ghost all = self.edges@[output as int]@;
                    assert(rest@ == all.take(all.len() - 1));
                    assert(*last == all[all.len() - 1]);
                    // [port, D2, T3] `for target in rest` as an index loop.
                    for k in 0..rest.len()
                        invariant pointstamps.wf() && pointstamps.wf_ord(), output < self.edges@.len(),
                            all == self.edges@[output as int]@, all.len() >= 1, rest@ == all.take(all.len() - 1),
                            forall|i: int| 0 <= i < pointstamps@.len() ==>
                                ChangeBatch::<(Location, T)>::key_in(old(pointstamps)@, (#[trigger] pointstamps@[i]).0) || self.emits_ok(pointstamps@[i].0.0),
                            forall|i: int| 0 <= i < temp_active@.len() ==> old(temp_active)@.contains(#[trigger] temp_active@[i]) || self.activates(temp_active@[i].0),
                    {
                        let target = rest[k];
                        assert(target == all.take(all.len() - 1)[k as int]);
                        assert(target == self.edges@[output as int]@[k as int]);
                        pointstamps.update((Location::from(target), time.clone()), delta);
                        temp_active.push(Reverse(target.node));
                    }
                    pointstamps.update((Location::from(*last), time), delta);
                    temp_active.push(Reverse(last.node));
                }
            }
        }
    }

    // [port, D2, G7] The debug validator (D8 replays #654 through it); trusted, outside the proof.
    #[allow(dead_code)]
    #[verifier::external_body]
    fn validate_progress(&self, child_state: &reachability::PerOperator<T>) {
        let cell = self.shared_progress.rc();
        let shared_progress = &mut *cell.borrow_mut();

        // Increments to internal capabilities require a consumed input message, a
        for (output, internal) in shared_progress.internals.iter_mut().enumerate() {
            for (time, diff) in internal.iter() {
                if *diff > 0 {
                    let consumed = shared_progress.consumeds.iter_mut().any(|x| x.iter().any(|(t,d)| *d > 0 && t.less_equal(time)));
                    let internal = child_state.sources[output].implications.less_equal(time);
                    if !consumed && !internal {
                        println!("Increment at {:?}, not supported by\n\tconsumed: {:?}\n\tinternal: {:?}", time, shared_progress.consumeds, child_state.sources[output].implications);
                        std::panic!("Progress error; internal {:?}", self.name);
                    }
                }
            }
        }
        for (output, produced) in shared_progress.produceds.iter_mut().enumerate() {
            for (time, diff) in produced.iter() {
                if *diff > 0 {
                    let consumed = shared_progress.consumeds.iter_mut().any(|x| x.iter().any(|(t,d)| *d > 0 && t.less_equal(time)));
                    let internal = child_state.sources[output].implications.less_equal(time);
                    if !consumed && !internal {
                        println!("Increment at {:?}, not supported by\n\tconsumed: {:?}\n\tinternal: {:?}", time, shared_progress.consumeds, child_state.sources[output].implications);
                        std::panic!("Progress error; produced {:?}", self.name);
                    }
                }
            }
        }
    }
}

} // verus!

impl ChildLogger {
    pub fn new(inner: Option<Logger>) -> Self {
        ChildLogger { inner }
    }
}

// [port, D2, T13] The constructors are plain Rust (they take the `Box<dyn Operate>` and the
// `Rc<RefCell<_>>` cell the child hands back).
impl<T: Timestamp> PerOperatorState<T> {

    fn empty(inputs: usize, outputs: usize) -> PerOperatorState<T> {
        PerOperatorState {
            name:       "External".to_owned(),
            operator:   None,
            index:      0,
            id:         usize::MAX,
            local:      false,
            notify:     vec![FrontierInterest::IfCapability; inputs],
            inputs,
            outputs,

            edges: vec![Vec::new(); outputs],

            logging: ChildLogger::new(None),

            shared_progress: SharedProgressCell::from_rc(Rc::new(RefCell::new(SharedProgress::new(inputs,outputs)))),
            internal_summary: Vec::new(),
        }
    }

    pub fn new(
        scope: Box<dyn Operate<T>>,
        index: usize,
        identifier: usize,
        logging: Option<Logger>,
        summary_logging: &mut Option<SummaryLogger<T::Summary>>,
    ) -> PerOperatorState<T>
    {
        let local = scope.local();
        let inputs = scope.inputs();
        let outputs = scope.outputs();
        let notify = scope.notify_me().to_vec();

        let (internal_summary, shared_progress, operator) = scope.initialize();

        if let Some(l) = summary_logging {
            l.log(crate::ports::timely::shims::logging::OperatesSummaryEvent {
                id: identifier,
                summary: internal_summary.clone(),
            })
        }

        assert_eq!(
            internal_summary.len(),
            inputs,
            "operator summary has {} inputs when {} were expected",
            internal_summary.len(),
            inputs,
        );
        assert!(
            internal_summary.iter().all(|os| os.iter_ports().all(|(o,_)| o < outputs)),
            "operator summary references invalid output port",
        );

        PerOperatorState {
            name:               operator.name().to_owned(),
            operator:           Some(operator),
            index,
            id:                 identifier,
            local,
            notify,
            inputs,
            outputs,
            edges:              vec![vec![]; outputs],

            logging: ChildLogger::new(logging),

            shared_progress: SharedProgressCell::from_rc(shared_progress),
            internal_summary,
        }
    }
}

// Explicitly shut down the operator to get logged information.
#[verifier::external]
impl<T: Timestamp> Drop for PerOperatorState<T> {
    fn drop(&mut self) {
        self.shut_down();
    }
}
