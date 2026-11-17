//! [QD5a] lib/storage/src/content_manager/consensus_manager/action_applier.rs at the pin: storage executes a planned
//! action. Trusted: contract C1 (host.md §2, category 1b, the collection and persistent-state code).
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use crate::ports::qdrant::csm::Action;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::deps::*;

verus! {

impl<C: CollectionContainer> ConsensusManager<C> {
    /// Apply one planned action, returning runtime failures as service errors for replay
    ///
    /// [QD5a] C1. An action of the first slice that succeeds changes storage as `ClusterState::apply_action` changes a
    /// cluster state; one that fails was applied whole or not at all (`Collection::new` saves the configuration last,
    /// port-audit.md §1). The cache and the node's context are not touched. [port, QT-H3] the body (`apply_action_impl`,
    /// the ToC's and the persistent state's code) stays with the host.
    #[verifier::external_body]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub fn apply_action(&mut self, action: Action) -> (r: StorageResult<()>) // [port, QT-H1] `&self`
        ensures
            final(self).state_machine == old(self).state_machine,
            final(self).responses == old(self).responses,
            final(self).log == old(self).log, // [QD5c]
            final(self).agree == old(self).agree, // [QD9]
            final(self).events == old(self).events, // [QD5d]
            final(self).wal == old(self).wal,
            final(self).persistent.apply_progress_queue == old(self).persistent.apply_progress_queue,
            final(self).toc.spec_node_context() == old(self).toc.spec_node_context(),
            r is Err ==> r->Err_0 is ServiceError, // [QD5b] the applier reports every failure as a service error
            gate(old(self).storage()) && act_view(action) is Some ==> gate(final(self).storage()),
            r is Ok && gate(old(self).storage()) && act_view(action) is Some ==>
                hview(final(self).storage()) == hstep(hview(old(self).storage()), action),
            r is Err && gate(old(self).storage()) && act_view(action) is Some ==>
                hview(final(self).storage()) == hview(old(self).storage())
                || hview(final(self).storage()) == hstep(hview(old(self).storage()), action),
    {
        unimplemented!("the storage executor stays with the host (C1)")
    }
}

} // verus!
