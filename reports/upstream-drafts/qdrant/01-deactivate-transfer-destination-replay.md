# Consensus: deactivating a transfer's destination is not replay-safe; a crash after the abort leaves the transfer registered

When a replica that is the destination of a running transfer is set `Dead`, the plan aborts the transfer first. The
abort's first state change discards that same replica: it is marked `Dead` for a replication, or removed for a move.
Only after that is the transfer unregistered, and only then does the operation's own `SetReplicaState(Dead)` run. If
the node crashes after the discard, the entry is applied again from the start, as the consensus state machine's
replay rules require. The replay checks `from_state` against a replica that is no longer `Partial`, and rejects the
operation. The transfer stays registered, and its driver has already been stopped.

This is the ordinary path for a failing destination: its peer proposes `SetShardReplicaState(dest, Dead, from
Partial)` when it cannot apply updates.

**How this was found.** This was found by formal verification, not by an LLM scan. We are verifying the consensus
state machine (`content_manager/consensus_state_machine`) with [Verus](https://github.com/verus-lang/verus), against a
model of the cluster metadata. One of the properties is the module's replay rule. We ported your
`replay_after_crash_converges` test into a verified function: plan, apply up to any crash point, plan again on the
crashed state, apply. For `SetShardReplicaState`, the verifier could not prove that the replay after the abort's
first action is accepted. The test below reproduces this on `dev`.
**LLM disclosure:** LLM tools helped us write the proof annotations, the test and this text. The finding itself
comes from the verifier.

**Where.** `dev` 2cf6695c5 (2026-11-09); the code is the same at 0dc965afc (2026-11-03).

`lib/storage/src/content_manager/consensus_state_machine/state/plan.rs`, `plan_set_shard_replica_state` (line 1639):

```rust
for key in transfers {
    let abort = planned.plan_abort_transfer(context, collection.clone(), key)?;
    apply_actions(&mut planned, &abort);
    actions.extend(abort);
}
```

`plan_abort_transfer` uses the default scope, so `plan_abort_transfer_record` discards the destination unless the
caller skips it. Replica removal skips it since #10887 (`AbortTransferScope::skip_replica`, the fix for #10885, the
same mechanism). The resharding abort above it skips the replica too, and its comment says why ("the abort must leave
this replica untouched ... so this ordering converges on replay"). The ordinary transfer abort does not. The
collection's own handler has the same order (`lib/collection/src/collection/mod.rs`, `set_shard_replica_state`,
line 563, `abort_shard_transfer_and_resharding` with the default scope).

**Reproduction.** Shard 0 is Active on 42 and being transferred to 43 (43 `Partial`). The operation is
`SetShardReplicaState(43, Dead, from Partial)`, crashed after each action and replayed:

```
sync=true: replay after 0 of 5 actions: ok=true, reached_goal=false
sync=true: replay after 1 of 5 actions: ok=true, reached_goal=false
sync=true: replay after 2 of 5 actions: ok=false, reached_goal=false
replay rejected before the goal: Some(BadInput { description: "Replica 43 of shard 0 has state Some(Dead), but expected Some(Partial)" })
```

To run: append the test to `lib/storage/src/content_manager/consensus_state_machine/tests/ops/transfer.rs` (it uses
that module's helpers) and run `cargo test -p storage --lib deactivating_transfer_destination_is_replay_safe --
--nocapture`. It fails on `dev` and passes with the patch below.

<details><summary>Test</summary>

```rust
// Replay safety of `SetShardReplicaState(Dead)` for a transfer's destination: shard 0 is Active on 42 and is being
// transferred to 43 (Partial). Deactivating 43 (from Partial), as its peer does when it fails to apply updates,
// aborts the transfer first. After a crash at any point of the plan, replaying the operation must either be accepted
// (and reach the uncrashed result) or find that result already reached. Fails on dev: after the abort has discarded
// 43, the replay is rejected on `from_state`, and the transfer stays registered.
#[test]
fn deactivating_transfer_destination_is_replay_safe() {
    for sync in [true, false] {
        let mut setup = state_machine(transfer_state());
        setup
            .apply(&collection_meta_op(CollectionMetaOperations::TransferShard(
                COLLECTION.into(),
                ShardTransferOperations::Start(shard_transfer(PEER_ID, OTHER_PEER_ID, sync, ShardTransferMethod::StreamRecords)),
            )))
            .expect("start");
        let state = setup.state().clone();
        let operation = set_replica_state_op(0, OTHER_PEER_ID, ReplicaState::Dead, Some(ReplicaState::Partial));
        let mut uncrashed = state_machine(state.clone());
        let Plan { actions, .. } = uncrashed.apply(&operation).expect("deactivation accepted");
        let goal = uncrashed.state().clone();
        for crash_after in 0..=actions.len() {
            let mut crashed = state.clone();
            for action in &actions[..crash_after] {
                crashed.apply_action(action);
            }
            let reached_goal = crashed == goal;
            let replay = state_machine(crashed).apply(&operation);
            println!(
                "sync={sync}: replay after {crash_after} of {} actions: ok={}, reached_goal={reached_goal}",
                actions.len(),
                replay.is_ok(),
            );
            assert!(replay.is_ok() || reached_goal, "replay rejected before the goal: {:?}", replay.err());
        }
    }
}
```
</details>

**Patch.** Skip the deactivated replica in the abort, as removal does. The replica ends `Dead` either way, because the
operation sets it last. With the patch, the test passes, and so do the consensus state machine's tests (123,
including the property tests).

<details><summary>Patch (both the consensus state machine and the collection's handler)</summary>

```diff
diff --git a/lib/collection/src/collection/mod.rs b/lib/collection/src/collection/mod.rs
index 81ab2325f..6d87d9ad4 100644
--- a/lib/collection/src/collection/mod.rs
+++ b/lib/collection/src/collection/mod.rs
@@ -36,6 +36,7 @@ use tokio::sync::{Mutex, RwLock};
 pub use self::resharding::AbortReshardingScope;
 pub use crate::collection::collection_ops::ABORT_TRANSFERS_ON_SHARD_DROP_FIX_FROM_VERSION;
 use crate::collection::payload_index_schema::PayloadIndexSchema;
+use crate::collection::shard_transfer::AbortShardTransferScope;
 use crate::collection_state::{ShardInfo, State};
 use crate::common::adaptive_handle::AdaptiveSearchHandle;
 use crate::common::collection_size_stats::{
@@ -558,10 +559,18 @@ impl Collection {
                 })
             };
 
-            // Terminate transfer if source or target replicas are now dead
+            // Terminate transfer if source or target replicas are now dead.
+            //
+            // The abort must leave this replica untouched: it is set `Dead` below, after the
+            // transfer is unregistered, so a replay after a crash converges.
             for transfer in related_transfers {
-                self.abort_shard_transfer_and_resharding(transfer.key())
-                    .await?;
+                self.abort_shard_transfer_and_resharding_scoped(
+                    transfer.key(),
+                    AbortShardTransferScope {
+                        skip_replica: Some((shard_id, peer_id)),
+                    },
+                )
+                .await?;
             }
         }
 
diff --git a/lib/storage/src/content_manager/consensus_state_machine/state/plan.rs b/lib/storage/src/content_manager/consensus_state_machine/state/plan.rs
index eb224521e..e8afdd955 100644
--- a/lib/storage/src/content_manager/consensus_state_machine/state/plan.rs
+++ b/lib/storage/src/content_manager/consensus_state_machine/state/plan.rs
@@ -1636,7 +1636,17 @@ impl ClusterState {
             transfers.sort_by_key(|&key| transfer_sort_key(key));
 
             for key in transfers {
-                let abort = planned.plan_abort_transfer(context, collection.clone(), key)?;
+                // Leave this replica to the `SetReplicaState` below, as replica removal does:
+                // aborting a transfer to this replica must not change it before the transfer is
+                // unregistered, or a replay after a crash fails the `from_state` check
+                let abort = planned.plan_abort_transfer_scoped(
+                    context,
+                    collection.clone(),
+                    key,
+                    AbortTransferScope {
+                        skip_replica: Some((shard_id, peer_id)),
+                    },
+                )?;
                 apply_actions(&mut planned, &abort);
                 actions.extend(abort);
             }
```
</details>
