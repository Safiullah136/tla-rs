//! [QD5a] lib/storage/src/content_manager/consensus_manager/state_machine.rs at the pin: the driver of the consensus
//! state machine. Port changes are marked `[port, QT-Hn]` (port-audit.md, QD5a). Not in QD5a (host.md §2): the
//! configuration changes (`plan_operations`, `apply_conf_change_with_state_machine`, `apply_conf_change_actions`,
//! `apply_raft_conf_change`), `notify_operation`, and the tests module.
#![allow(unused_imports, unused_variables)]
use vstd::prelude::*;

use super::*;
use super::validation;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::csm::{Action, ClusterState, ConsensusStateMachine, NodeContext, Plan};
use crate::ports::qdrant::deps::*;
use crate::ports::qdrant::log;
use crate::ports::qdrant::ops::ConsensusOperations;
use crate::protocol::Qdrant::actions as qa;
use crate::protocol::Qdrant::model as qm;
use crate::protocol::Qdrant::safety as qs;
use crate::ports::qdrant::replay as rp;
use crate::ports::qdrant::agree;

verus! {

impl<C: CollectionContainer> ConsensusManager<C> {
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn apply_with_state_machine( // [port, QT-H5] `pub(super)`
        &mut self, // [port, QT-H1] `&self`
        operation: &ConsensusOperations,
    ) -> (r: StorageResult<bool>)
        ensures
            final(self).toc.spec_node_context() == old(self).toc.spec_node_context(),
            final(self).responses == old(self).responses, // [QD5b]
            final(self).log == old(self).log, // [QD5c]
            final(self).wal == old(self).wal,
            final(self).persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
            // [QD5b] an error that is not a service error is the plan's rejection: nothing was executed
            r is Err && !(r->Err_0 is ServiceError) ==> final(self).storage() == old(self).storage()
                && (old(self).host_inv() ==> final(self).host_inv()),
            applied_one(*old(self), *final(self), *operation, r), // [QD5a-1]
            retried_one(*old(self), *final(self), *operation, r), // [QD5a-2]
            stuttered_one(*old(self), *final(self), *operation, r), // [QD5a-3]
            p3_one(*old(self), *final(self), *operation, r), // [QD5c-3]
    {
        let ghost s0 = self.storage();
        let ghost ctx = self.toc.spec_node_context();
        let ghost op = op_view(s0, *operation);
        let ghost pre = self.host_inv() && qs::inv(view(s0)) && op is Some && premises(s0, op.unwrap());
        let ghost pre2 = self.host_inv() && rp::p1_scope(s0, ctx, *operation);
        let ghost pre3 = self.host_inv() && local_op(*operation);

        let plan = self.plan_operation(operation)?;

        let ghost cache = self.cache();
        let ghost sm = self.state_machine;
        proof {
            if pre {
                lemma_same_hview(cache, s0, *operation, op.unwrap(), plan.actions@);
            }
            if pre3 {
                lemma_all_local(view(s0), plan.actions@, 0);
            }
        }
        // [port, QT16] `for action in &plan.actions`: by index
        let mut i: usize = 0;
        while i < plan.actions.len()
            invariant
                0 <= i <= plan.actions.len(),
                s0 == old(self).storage(),
                ctx == old(self).toc.spec_node_context(),
                op == op_view(s0, *operation),
                pre == (old(self).host_inv() && qs::inv(view(s0)) && op is Some && premises(s0, op.unwrap())),
                pre2 == (old(self).host_inv() && rp::p1_scope(s0, ctx, *operation)),
                pre3 == (old(self).host_inv() && local_op(*operation)),
                pre3 ==> all_local(plan.actions@),
                pre2 || pre3 ==> hsteps(hview(s0), plan.actions@) == agree::p3_next(s0, ctx, *operation), // [QD5c-3]
                self.state_machine == sm,
                self.responses == old(self).responses,
                self.log == old(self).log,
                self.wal == old(self).wal,
                self.persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
                !sm.needs_reload,
                self.toc.spec_node_context() == ctx,
                pre ==> refines(s0, op.unwrap(), plan.actions@),
                pre2 ==> rp::p1_accepts(s0, ctx, *operation) && in_slice(plan.actions@)
                    && rp::strip(acts_view(plan.actions@)) == rp::p1_acts(s0, *operation)
                    && rp::p1_keeps(*operation, plan.actions@),
                pre || pre2 || pre3 ==> in_slice(plan.actions@) && coupled(cache, s0) && sm.machine.spec_state() == cache
                    && sm.machine.spec_context() == ctx
                    && on_trajectory(s0, plan.actions@, i as int, self.storage()),
            decreases plan.actions.len() - i,
        {
            let action = &plan.actions[i];
            let ghost before = self.storage();
            proof {
                if pre || pre2 || pre3 {
                    assert(act_view(plan.actions@[i as int]) is Some);
                    lemma_hsteps_take(hview(s0), plan.actions@, i as int);
                }
            }
            if let Err(error) = self.apply_action(action.clone()) {
                // An action may have persisted only part of its work. Retry from applied state.
                self.invalidate_state_machine();
                proof {
                    if pre || pre2 || pre3 {
                        let s1 = self.storage();
                        let k = if hview(s1) == hview(before) { i as int } else { i as int + 1 };
                        assert(on_trajectory(s0, plan.actions@, k, s1));
                        if pre2 {
                            rp::lemma_crash_point(s0, s1, plan.actions@, k, *operation);
                        }
                        if pre3 { // [QD5a-3] local actions: the view stays
                            lemma_all_local(view(s0), plan.actions@, k);
                            lemma_hsteps_view(hview(s0), plan.actions@.take(k));
                        }
                    }
                }
                return Err(error);
            }
            i += 1;
        }

        proof {
            if pre || pre2 || pre3 {
                assert(plans_in_slice(seq![plan])) by { assert(seq![plan][0] == plan); }
            }
        }
        self.finish_state_machine(std::slice::from_ref(operation), std::slice::from_ref(&plan));
        proof {
            if pre || pre2 || pre3 {
                let acts = plan.actions@;
                assert(acts.take(acts.len() as int) =~= acts);
                assert(seq![plan].drop_last() =~= Seq::<Plan>::empty());
                assert(seq![plan].last() == plan);
                assert(hsteps_plans(hview(cache), Seq::<Plan>::empty()) == hview(cache));
                assert(hsteps_plans(hview(cache), seq![plan]) == hsteps(hview(cache), acts));
                lemma_hsteps_view(hview(s0), acts);
                if pre2 {
                    rp::lemma_crash_point(s0, self.storage(), acts, acts.len() as int, *operation);
                }
                if pre3 {
                    lemma_all_local(view(s0), acts, acts.len() as int);
                }
                assert(hview(self.storage()) == hsteps(hview(s0), acts)); // [QD5c-3]
            }
        }
        Ok(plan.result)
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn plan_operation(&mut self, operation: &ConsensusOperations) -> (r: StorageResult<Plan>) // [port, QT-H1] `&self`
        ensures
            final(self).responses == old(self).responses, // [QD5b]
            final(self).log == old(self).log, // [QD5c]
            final(self).wal == old(self).wal,
            final(self).persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
            final(self).toc == old(self).toc,
            final(self).persistent == old(self).persistent,
            !final(self).state_machine.needs_reload,
            old(self).host_inv() ==> final(self).host_inv(),
            // [QD5a] the machine's refinement (QD3-3), on the cache it planned on
            r is Ok && gate(final(self).cache()) && qs::inv(view(final(self).cache()))
                && op_view(final(self).cache(), *operation) is Some
                && premises(final(self).cache(), op_view(final(self).cache(), *operation).unwrap())
                ==> refines(final(self).cache(), op_view(final(self).cache(), *operation).unwrap(), r.unwrap().actions@),
            // [QD5a-2] P1 (`ConsensusStateMachine::plan`), carried from the cache to storage
            old(self).host_inv() && rp::p1_scope(old(self).storage(), old(self).toc.spec_node_context(), *operation) ==> {
                &&& r is Ok <==> rp::p1_accepts(old(self).storage(), old(self).toc.spec_node_context(), *operation)
                &&& r is Ok ==> in_slice(r.unwrap().actions@)
                    && rp::strip(acts_view(r.unwrap().actions@)) == rp::p1_acts(old(self).storage(), *operation)
                    && rp::p1_keeps(*operation, r.unwrap().actions@)
            },
            local_op(*operation) && r is Ok ==> all_local(r.unwrap().actions@), // [QD5a-3]
            // [QD5c-3] P3's determinism (`ConsensusStateMachine::plan`), carried from the cache to storage
            old(self).host_inv() && agree::p3_scope(old(self).storage(), old(self).toc.spec_node_context(), *operation) ==> {
                &&& r is Ok ==> in_slice(r.unwrap().actions@) && hsteps(hview(old(self).storage()), r.unwrap().actions@)
                    == agree::p3_next(old(self).storage(), old(self).toc.spec_node_context(), *operation)
                &&& r is Err ==> agree::p3_next(old(self).storage(), old(self).toc.spec_node_context(), *operation)
                    == hview(old(self).storage())
            },
    {
        let plan = self.prepare_state_machine().machine.plan(operation);
        proof { // [QD5a-2]
            if old(self).host_inv() {
                rp::lemma_p1_same_hview(self.cache(), self.storage(), self.toc.spec_node_context(), *operation);
                agree::lemma_p3_same_hview(self.cache(), self.storage(), self.toc.spec_node_context(), *operation); // [QD5c-3]
            }
        }
        log::debug!("Consensus state machine operation {operation:?}: {plan:?}");
        plan
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn prepare_state_machine(&mut self) -> (r: &CachedStateMachine) // [port, QT-H1] `&self`, a `MutexGuard`
        ensures
            final(self).responses == old(self).responses, // [QD5b]
            final(self).log == old(self).log, // [QD5c]
            final(self).wal == old(self).wal,
            final(self).persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
            *r == final(self).state_machine,
            final(self).toc == old(self).toc,
            final(self).persistent == old(self).persistent,
            !final(self).state_machine.needs_reload,
            !old(self).state_machine.needs_reload ==> final(self).state_machine == old(self).state_machine,
            old(self).state_machine.needs_reload ==> final(self).cache() == old(self).storage()
                && final(self).state_machine.machine.spec_context() == old(self).toc.spec_node_context(),
    {
        // Discovery holds the persistent lock through invalidation. Read it before the cache
        // so planning cannot miss an address update, and never execute storage actions here.
        // [port, QT-H1] the guards `persistent` and `cached` as the fields they guard
        let dirty = self.toc.take_dirty_collections();

        if self.state_machine.needs_reload {
            self.state_machine = CachedStateMachine::new(&self.toc, &self.persistent);
        } else {
            resync_collections(&mut self.state_machine.machine, &self.toc, dirty);
        }

        &self.state_machine
    }

    /// Advance after successful execution and refresh external changes independently of validation
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    fn finish_state_machine(&mut self, operations: &[ConsensusOperations], plans: &[Plan]) // [port, QT-H1] `&self`
        ensures
            final(self).responses == old(self).responses, // [QD5b]
            final(self).log == old(self).log, // [QD5c]
            final(self).wal == old(self).wal,
            final(self).persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
            final(self).toc == old(self).toc,
            final(self).persistent == old(self).persistent,
            old(self).state_machine.needs_reload ==> final(self).state_machine == old(self).state_machine,
            // [QD5a] a cache still trusted moves by the plans' actions
            !old(self).state_machine.needs_reload && !final(self).state_machine.needs_reload ==>
                final(self).state_machine.machine.spec_context() == old(self).state_machine.machine.spec_context()
                && (gate(old(self).cache()) && plans_in_slice(plans@) ==> gate(final(self).cache())
                    && hview(final(self).cache()) == hsteps_plans(hview(old(self).cache()), plans@)),
    {
        let report = {
            // [port, QT-H1] the guards `persistent` and `cached` as the fields they guard
            if self.state_machine.needs_reload {
                return;
            }

            // [port, QT16] `for plan in plans`: by index
            let mut i: usize = 0;
            while i < plans.len()
                invariant
                    0 <= i <= plans.len(),
                    self.toc == old(self).toc,
                    self.persistent == old(self).persistent,
                    !self.state_machine.needs_reload,
                    self.state_machine.machine.spec_context() == old(self).state_machine.machine.spec_context(),
                    gate(old(self).cache()) && plans_in_slice(plans@) ==> gate(self.cache())
                        && hview(self.cache()) == hsteps_plans(hview(old(self).cache()), plans@.take(i as int)),
                decreases plans.len() - i,
            {
                let plan = &plans[i];
                proof {
                    assert(plans@.take(i as int + 1).drop_last() =~= plans@.take(i as int));
                }
                self.state_machine.machine.apply_actions(&plan.actions);
                i += 1;
            }
            proof { assert(plans@.take(plans@.len() as int) =~= plans@); }

            // Partial snapshot recovery may have changed collection state during execution.
            resync_collections(
                &mut self.state_machine.machine,
                &self.toc,
                self.toc.take_dirty_collections(),
            );

            if Self::should_check_state_machine() {
                let report = validation::compare(
                    self.state_machine.machine.state(),
                    &self.toc,
                    &self.persistent,
                    operations,
                );
                if report.is_some() {
                    self.state_machine.needs_reload = true;
                }
                report
            } else {
                None
            }
        };

        if let Some(report) = report {
            if cfg!(any(test, debug_assertions)) {
                diverged_panic(&report, operations); // [port, QT17] `panic!` with a formatted message
            }

            log::error!(
                "Consensus state machine diverged from applied state: {report}; \
                 operations={operations:?}",
            );
        }
    }

    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn invalidate_state_machine(&mut self) // [port, QT-H1] `&self`; [port, QT-H5] `pub(super)`
        ensures
            final(self).responses == old(self).responses, // [QD5b]
            final(self).log == old(self).log, // [QD5c]
            final(self).wal == old(self).wal,
            final(self).persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
            final(self).toc == old(self).toc,
            final(self).persistent == old(self).persistent,
            final(self).state_machine.machine == old(self).state_machine.machine,
            final(self).state_machine.needs_reload,
    {
        // [port, QT-H1] the guard `cached` as the field it guards
        if !self.state_machine.needs_reload {
            log::debug!("Consensus state machine invalidated");
        }
        self.state_machine.needs_reload = true;
    }

    /// [QD5b] Hand the result to the operation's waiting clients. [port, QT-H9] trusted: the notifier (a map of
    /// broadcast senders behind a lock, `on_consensus_op_apply`) stays with the host. The result it is handed is
    /// recorded in `responses`.
    #[verifier::external_body]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn notify_operation( // [port, QT-H5] `pub(super)`
        &mut self, // [port, QT-H1] `&self`
        operation: &ConsensusOperations,
        result: StorageResult<bool>,
    )
        ensures
            final(self).responses@ == old(self).responses@.push((*operation, result)),
            final(self).log == old(self).log, // [QD5c]
            final(self).wal == old(self).wal,
            final(self).persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
            final(self).toc == old(self).toc,
            final(self).persistent == old(self).persistent,
            final(self).state_machine == old(self).state_machine,
    {
        unimplemented!("the notifier stays with the host")
    }

    #[verifier::external_body]
    fn should_check_state_machine() -> bool {
        // Check every entry in debug builds so tests catch divergences deterministically.
        // Collection reads are expensive, so release builds check a 1% sample.
        cfg!(any(test, debug_assertions)) // [port, QT-H6] `|| rand::random_ratio(1, 100)`: no `rand`; the result is unconstrained
    }
}

/// [port, QT17] the debug-build `panic!` of `finish_state_machine`, with its formatted message (the operations by their
/// count: the port's operation types derive no `Debug`)
#[verifier::external_body]
fn diverged_panic(report: &String, operations: &[ConsensusOperations]) {
    panic!(
        "Consensus state machine diverged from applied state: {report}; \
         operations={}",
        operations.len(),
    );
}

/// Cached applied state. Reload only when the next operation can safely read collections.
pub struct CachedStateMachine { // [port, QT-H5] `pub(super)`, the fields public
    pub machine: ConsensusStateMachine,
    // Discovery runs in async code and cannot synchronously read collections through ToC.
    pub needs_reload: bool,
}

impl CachedStateMachine {
    pub fn new(toc: &impl CollectionContainer, persistent: &Persistent) -> (r: Self) // [port, QT-H5] `pub(super)`
        ensures
            r.machine.spec_state() == applied(*toc, persistent.rest),
            r.machine.spec_context() == toc.spec_node_context(),
            !r.needs_reload,
    {
        let state = read_cluster_state(toc, persistent);
        let context = toc.node_context();
        log::info!(
            "Consensus state machine initialized: peer_id={}, collections={}, peers={}",
            context.peer_id,
            state.collections.len(),
            state.peer_address_by_id.len(),
        );
        let machine = ConsensusStateMachine::new(state, context);

        Self {
            machine,
            needs_reload: false,
        }
    }
}

/// Read complete applied state to initialize the cached consensus state machine
///
/// [QD5a] C1: storage's applied state. [port, QT-H3] the body reads the ToC's collections, aliases and quota and the
/// persistent peers and metadata, which the port keeps opaque; it stays with the host.
#[verifier::external_body]
pub fn read_cluster_state(toc: &impl CollectionContainer, persistent: &Persistent) -> (r: ClusterState)
    ensures r == applied(*toc, persistent.rest),
{
    unimplemented!("the storage read stays with the host (C1)")
}

#[verifier::deprecated_postcondition_mut_ref_style(false)]
fn resync_collections(
    machine: &mut ConsensusStateMachine,
    toc: &impl CollectionContainer,
    collections: Vec<CollectionId>, // [port, QT-H4] `impl IntoIterator<Item = CollectionId>`
)
    ensures collections@.len() == 0 ==> *final(machine) == *old(machine), // [QD5a] nothing dirty, nothing changes
{
    // [port, QT16] `for collection in collections`: by index
    let mut i: usize = 0;
    while i < collections.len()
        invariant
            0 <= i <= collections.len(),
            collections@.len() == 0 ==> *machine == *old(machine),
        decreases collections.len() - i,
    {
        let collection = &collections[i];
        let state = toc.collection_state(collection);
        log::debug!(
            "Consensus state machine resynchronizing collection {collection:?}: present={}",
            state.is_some(),
        );
        machine.resync_collection(collection, state);
        i += 1;
    }
}

} // verus!
