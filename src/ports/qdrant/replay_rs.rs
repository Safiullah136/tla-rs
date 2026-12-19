//! [QD17] P1, replay safety, for the resharding operations (roadmap.md §17). The same test as `replay.rs` verifies
//! for the first slice (Qdrant's `replay_after_crash_converges`): plan an operation, execute its actions up to a
//! crash, plan it again on the state the crash left, execute the replay. The proof is by the trajectory: each plan
//! states what it does at any state (`reshard::rs_does`: the states a crash leaves are no states of the invariant)
//! and that each of its crash points is a state from which the replay is fine (`reshard::rs_traj`). Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::protocol::Qdrant::types as m;
use crate::protocol::Qdrant::actions as qa;
use crate::protocol::Qdrant::model as qm;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::reshard::*;
use crate::ports::qdrant::replay::keeps_aliases_and_peers;
use crate::ports::qdrant::ops::{SetShardReplicaState, UpdateCollectionOperation};
use crate::ports::qdrant::replay::remove_accepts_w;
use crate::ports::qdrant::csm::action::update_is_empty;
use crate::ports::qdrant::csm::action::Action;
use crate::ports::qdrant::csm::state::ClusterState;
use crate::ports::qdrant::csm::NodeContext;
use crate::ports::qdrant::ops::{ReshardingOperation, ShardTransferOperations};

verus! {

/// Apply the first `n` actions, with moves in the scope (`replay::apply_prefix` in the wide scope).
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub fn apply_prefix_w(state: &mut ClusterState, actions: &Vec<Action>, n: usize)
    requires n <= actions.len(),
    ensures
        gate_w(*old(state)) && in_slice_w(actions@) ==> gate_w(*final(state))
            && view(*final(state)) == qa::apply_all(view(*old(state)), acts_view_w(actions@.take(n as int))),
        keeps_aliases_and_peers(actions@) ==> final(state).aliases == old(state).aliases
            && final(state).peer_address_by_id == old(state).peer_address_by_id
            && final(state).peer_metadata_by_id == old(state).peer_metadata_by_id,
        n == 0 ==> *final(state) == *old(state),
{
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n <= actions.len(),
            i == 0 ==> *state == *old(state),
            gate_w(*old(state)) && in_slice_w(actions@) ==> gate_w(*state)
                && view(*state) == qa::apply_all(view(*old(state)), acts_view_w(actions@.take(i as int))),
            keeps_aliases_and_peers(actions@) ==> state.aliases == old(state).aliases
                && state.peer_address_by_id == old(state).peer_address_by_id
                && state.peer_metadata_by_id == old(state).peer_metadata_by_id,
        decreases n - i,
    {
        proof {
            if gate_w(*old(state)) && in_slice_w(actions@) {
                assert(act_view_w(actions@[i as int]) is Some);
                lemma_acts_take_w(view(*old(state)), actions@, i as int);
            }
        }
        state.apply_action(&actions[i]);
        i += 1;
    }
}

/// `replay_after_crash_converges` for the five resharding operations (the start, the two commits, the finish, the
/// abort): every crash point, every state in the scope (ordinary transfers and moves; no invariant is asked: the
/// states a crash leaves satisfy none). States are compared through the view.
pub fn replay_resharding(state: &ClusterState, context: &NodeContext, name: &str, operation: &ReshardingOperation, crash_after: usize)
    requires
        gate_w(*state),
        rs_p1_op(rs_op_view(resolve(*state, name@)@, *operation)),
        // the abort's premise: the resharding's key fits the sharding method (a clause of P2)
        state.collections@.contains_key(resolve(*state, name@)) ==>
            rs_pre(coll_view(state.collections@[resolve(*state, name@)]), rs_op_view(resolve(*state, name@)@, *operation)),
{
    let ghost cs = resolve(*state, name@);
    let ghost c = cs@;
    let ghost o = rs_op_view(c, *operation);
    let ghost s0 = view(*state);
    let Ok(actions) = state.plan_resharding(context, name, operation) else {
        return;
    };
    let ghost goalc = rs_eff(coll_view(state.collections@[cs]), o);
    let mut goal = state.clone();
    apply_prefix_w(&mut goal, &actions, actions.len());
    if crash_after > actions.len() {
        return;
    }
    let mut crashed = state.clone();
    apply_prefix_w(&mut crashed, &actions, crash_after);
    let ghost at_crash = view(crashed);
    let ghost x = at_crash.collections[c];
    proof {
        assert(actions@.take(actions@.len() as int) =~= actions@);
        assert(view(goal) == qa::on_coll(s0, c, goalc));
        assert(rs_point(s0, c, o, goalc, actions@, crash_after as int)); // the crash point is on the trajectory
        assert(at_crash == qa::on_coll(s0, c, x) && rs_replay_ok(x, o, goalc) && rs_pre(x, o));
        assert(resolve(crashed, name@) == cs);
        lemma_on_coll_twice(s0, c, x, goalc);
    }
    match crashed.plan_resharding(context, name, operation) {
        Ok(again) => {
            proof { lemma_view_coll(crashed, cs); }
            apply_prefix_w(&mut crashed, &again, again.len());
            proof {
                assert(again@.take(again@.len() as int) =~= again@);
            }
            assert(view(crashed) == view(goal));
        },
        Err(_) => {
            assert(at_crash == view(goal));
        },
    }
}

/// [QD17-3] `replay_after_crash_converges` for the operations on a move whose plans carry the trajectory (the start,
/// the finish, the abort): every crash point, every state in the scope, under the premise `reshard::mv_pre` (a shard under one
/// key; for a start, the destination replica in no other transfer's state; for an abort, the key of the resharding
/// in progress fitting the sharding method). No invariant is asked.
pub fn replay_move(state: &ClusterState, context: &NodeContext, name: &str, operation: &ShardTransferOperations, crash_after: usize)
    requires
        gate_w(*state),
        move_op_view(*state, name@, *operation) is Some,
        mv_p1_op(move_op_view(*state, name@, *operation).unwrap()),
        state.collections@.contains_key(resolve(*state, name@)) ==>
            mv_pre(coll_view(state.collections@[resolve(*state, name@)]), move_op_view(*state, name@, *operation).unwrap()),
{
    let ghost cs = resolve(*state, name@);
    let ghost c = cs@;
    let ghost o = move_op_view(*state, name@, *operation).unwrap();
    let ghost s0 = view(*state);
    let ghost peers = state.peer_address_by_id@.dom();
    let Ok(actions) = state.plan_transfer(context, name, operation) else {
        return;
    };
    let ghost goalc = mv_eff(coll_view(state.collections@[cs]), o);
    let mut goal = state.clone();
    apply_prefix_w(&mut goal, &actions, actions.len());
    if crash_after > actions.len() {
        return;
    }
    let mut crashed = state.clone();
    apply_prefix_w(&mut crashed, &actions, crash_after);
    let ghost at_crash = view(crashed);
    let ghost x = at_crash.collections[c];
    proof {
        assert(actions@.take(actions@.len() as int) =~= actions@);
        assert(view(goal) == qa::on_coll(s0, c, goalc));
        assert(pt(s0, c, actions@, crash_after as int, mv_good(peers, o, goalc))); // the crash point is on the trajectory
        assert(at_crash == qa::on_coll(s0, c, x) && mv_replay_ok(x, peers, o, goalc) && mv_pre(x, o));
        assert(resolve(crashed, name@) == cs);
        assert(move_op_view(crashed, name@, *operation) == Some(o));
        lemma_on_coll_twice(s0, c, x, goalc);
        lemma_collections_view(crashed.collections@, cs);
    }
    match crashed.plan_transfer(context, name, operation) {
        Ok(again) => {
            proof { lemma_view_coll(crashed, cs); }
            apply_prefix_w(&mut crashed, &again, again.len());
            proof {
                assert(again@.take(again@.len() as int) =~= again@);
            }
            assert(view(crashed) == view(goal));
        },
        Err(_) => {
            assert(at_crash == view(goal));
        },
    }
}

/// [QD17-4] `replay_after_crash_converges` for a replica-state change with moves registered, under the premise
/// `reshard::set_pre`: no ordinary transfer in the collection; and a deactivation aborts nothing (the replica takes
/// part in no move) or aborts the resharding in progress first (the replica is in a resharding state and its moves
/// are the resharding's, or its shard is missing and the resharding names it). Every crash point, every state in
/// the scope.
pub fn replay_set(state: &ClusterState, context: &NodeContext, op: &SetShardReplicaState, crash_after: usize)
    requires
        gate_w(*state),
        state.collections@.contains_key(resolve(*state, op.collection_name@)) ==>
            set_pre(coll_view(state.collections@[resolve(*state, op.collection_name@)]), op.shard_id, op.peer_id, rstate_view(op.state))
            // [QD17-4c] the cancellation fix on every peer, where a move names the deactivated replica
            && (set_needs_fix(coll_view(state.collections@[resolve(*state, op.collection_name@)]), op.shard_id, op.peer_id, rstate_view(op.state))
                ==> cancellation_fixed(*state)),
{
    let ghost cs = resolve(*state, op.collection_name@);
    let ghost c = cs@;
    let ghost s0 = view(*state);
    let ghost st = rstate_view(op.state);
    let ghost from = opt_rstate_view(op.from_state);
    proof { lemma_collections_view(state.collections@, cs); }
    let Ok(actions) = state.plan_set_shard_replica_state(context, op) else {
        return;
    };
    proof { assert(state.collections@.contains_key(cs)); }
    let ghost goalc = set_eff(coll_view(state.collections@[cs]), op.shard_id, op.peer_id, st);
    let mut goal = state.clone();
    apply_prefix_w(&mut goal, &actions, actions.len());
    if crash_after > actions.len() {
        return;
    }
    let mut crashed = state.clone();
    apply_prefix_w(&mut crashed, &actions, crash_after);
    let ghost at_crash = view(crashed);
    let ghost x = at_crash.collections[c];
    proof {
        assert(actions@.take(actions@.len() as int) =~= actions@);
        assert(view(goal) == qa::on_coll(s0, c, goalc));
        assert(pt(s0, c, actions@, crash_after as int, set_good(s0, c, op.shard_id, op.peer_id, st, from, cancellation_fixed(*state), goalc)));
        assert(cancellation_fixed(crashed) == cancellation_fixed(*state)); // the plan's actions leave the peers
        assert(at_crash == qa::on_coll(s0, c, x) && set_pre(x, op.shard_id, op.peer_id, st)
            && set_eff(x, op.shard_id, op.peer_id, st) == goalc);
        assert(x == goalc || set_sure(at_crash, c, op.shard_id, op.peer_id, st, from));
        assert(resolve(crashed, op.collection_name@) == cs);
        lemma_on_coll_twice(s0, c, x, goalc);
        lemma_collections_view(crashed.collections@, cs);
        lemma_view_coll(crashed, cs);
    }
    match crashed.plan_set_shard_replica_state(context, op) {
        Ok(again) => {
            apply_prefix_w(&mut crashed, &again, again.len());
            proof {
                assert(again@.take(again@.len() as int) =~= again@);
            }
            assert(view(crashed) == view(goal));
        },
        Err(_) => {
            assert(at_crash == view(goal));
        },
    }
}

/// [QD17-4d] `replay_after_crash_converges` for one replica removal (no configuration change) with moves registered,
/// with the cancellation fix on every peer, under the premise `reshard::rm_pre`: no ordinary transfer in the
/// collection; the replica takes part in no move, or in one, and then its shard is not the one a scale-up fills.
/// Every crash point, every state in the scope.
pub fn replay_remove(state: &ClusterState, context: &NodeContext, op: &UpdateCollectionOperation, crash_after: usize)
    requires
        gate_w(*state), cancellation_fixed(*state),
        update_is_empty(op.update_collection), update_op_view(*state, *op) is Some,
        state.collections@.contains_key(resolve(*state, op.collection_name@)) ==>
            rm_pre(coll_view(state.collections@[resolve(*state, op.collection_name@)]),
                change_shard(op.shard_replica_changes.unwrap()@[0]), change_peer(op.shard_replica_changes.unwrap()@[0])),
{
    let ghost cs = resolve(*state, op.collection_name@);
    let ghost c = cs@;
    let ghost s0 = view(*state);
    let ghost shard = change_shard(op.shard_replica_changes.unwrap()@[0]);
    let ghost peer = change_peer(op.shard_replica_changes.unwrap()@[0]);
    proof { lemma_collections_view(state.collections@, cs); }
    let Ok(actions) = state.plan_update_collection(context, op) else {
        return;
    };
    proof { assert(state.collections@.contains_key(cs)); }
    let ghost goalc = rm_eff(coll_view(state.collections@[cs]), shard, peer);
    let mut goal = state.clone();
    apply_prefix_w(&mut goal, &actions, actions.len());
    if crash_after > actions.len() {
        return;
    }
    let mut crashed = state.clone();
    apply_prefix_w(&mut crashed, &actions, crash_after);
    let ghost at_crash = view(crashed);
    let ghost x = at_crash.collections[c];
    proof {
        assert(actions@.take(actions@.len() as int) =~= actions@);
        assert(view(goal) == qa::on_coll(s0, c, goalc));
        assert(pt(s0, c, actions@, crash_after as int, rm_good(s0, c, shard, peer, goalc)));
        assert(at_crash == qa::on_coll(s0, c, x) && rm_pre(x, shard, peer));
        assert(x == goalc || (rm_eff(x, shard, peer) == goalc && remove_accepts_w(at_crash, c, shard, peer)));
        assert(cancellation_fixed(crashed)); // the plan's actions leave the peers
        assert(resolve(crashed, op.collection_name@) == cs);
        assert(update_op_view(crashed, *op) is Some);
        lemma_on_coll_twice(s0, c, x, goalc);
        lemma_collections_view(crashed.collections@, cs);
        lemma_view_coll(crashed, cs);
        // at the goal the replica is gone: the replay is rejected
        assert(!remove_accepts_w(qa::on_coll(s0, c, goalc), c, shard, peer)) by {
            assert(qa::on_coll(s0, c, goalc).collections[c] == goalc);
        }
    }
    match crashed.plan_update_collection(context, op) {
        Ok(again) => {
            apply_prefix_w(&mut crashed, &again, again.len());
            proof {
                assert(again@.take(again@.len() as int) =~= again@);
            }
            assert(view(crashed) == view(goal));
        },
        Err(_) => {
            assert(at_crash == view(goal));
        },
    }
}

} // verus!
