//! [QD5a-2] The retry, verified (host.md §2). Qdrant applies a committed entry again after a failure: a service error
//! stops consensus, and after a restart the entry is applied again from a cache rebuilt from storage. Here the cache
//! the failure invalidated is reloaded at the next attempt, which is the same rebuild. Any number of attempts that
//! crash, followed by one that succeeds or whose plan is rejected, end where one successful attempt from the first
//! state ends. This is Qdrant's `replay_after_crash_converges` lifted through the driver, with repeated crashes.
//! Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::ops::ConsensusOperations;
use crate::ports::qdrant::replay as rp;
use crate::protocol::Qdrant::actions as qa;

verus! {

/// Apply `operation` up to `attempts` times, until an attempt succeeds or its plan is rejected (`Some`), or every
/// attempt crashed (`None`).
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn apply_until_done<C: CollectionContainer>(
    manager: &mut ConsensusManager<C>,
    operation: &ConsensusOperations,
    attempts: usize,
) -> (r: Option<StorageResult<bool>>)
    requires
        old(manager).host_inv(),
        rp::p1_scope(old(manager).storage(), old(manager).toc_s().spec_node_context(), *operation),
        rp::p1_premises(old(manager).storage(), *operation),
    ensures
        final(manager).host_inv(),
        // done: storage is where one successful attempt from the first state leads
        r is Some ==> view(final(manager).storage())
            == rp::p1_goal(old(manager).storage(), old(manager).toc_s().spec_node_context(), *operation),
        // every attempt crashed: storage is on the first plan's trajectory
        r is None ==> rp::traj_point(view(old(manager).storage()), rp::p1_acts(old(manager).storage(), *operation),
            view(final(manager).storage())),
{
    let ghost s0 = manager.storage();
    let ghost ctx = manager.toc.spec_node_context();
    let ghost a0 = rp::p1_acts(s0, *operation);
    let ghost mut started = false;
    let mut n: usize = 0;
    while n < attempts
        invariant
            s0 == old(manager).storage(),
            ctx == old(manager).toc.spec_node_context(),
            a0 == rp::p1_acts(s0, *operation),
            rp::p1_scope(s0, ctx, *operation),
            rp::p1_premises(s0, *operation),
            manager.host_inv(),
            manager.toc.spec_node_context() == ctx,
            !started ==> manager.storage() == s0,
            started ==> rp::p1_accepts(s0, ctx, *operation) && rp::traj_point(view(s0), a0, view(manager.storage()))
                && rp::p1_kept(s0, manager.storage(), *operation),
        decreases attempts - n,
    {
        let ghost before = manager.storage();
        let ghost j: int = 0;
        proof {
            if started {
                j = choose|j: int| 0 <= j <= a0.len() && #[trigger] qa::apply_all(view(s0), a0.take(j)) == view(before);
                rp::lemma_p1_retry(s0, before, ctx, *operation, j);
            }
        }
        let result = manager.apply_with_state_machine(operation);
        let done = result.is_ok() || !manager.state_machine.needs_reload;
        if done {
            return Some(result);
        }
        proof {
            // a crash: storage is still on the first plan's trajectory
            let s1 = manager.storage();
            if started {
                let k = choose|k: int| 0 <= k <= rp::p1_acts(before, *operation).len()
                    && #[trigger] qa::apply_all(view(before), rp::p1_acts(before, *operation).take(k)) == view(s1);
                rp::lemma_shaped_prefix(view(s0), a0, j, rp::p1_acts(before, *operation), k);
            }
            started = true;
        }
        n += 1;
    }
    proof {
        if !started {
            rp::lemma_traj_ends(view(s0), a0);
        }
    }
    None
}

} // verus!
