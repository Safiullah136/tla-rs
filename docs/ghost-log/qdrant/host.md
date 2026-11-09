# Qdrant CSM: the host (QD5)

The host is Qdrant's consensus thread and what it calls: the Raft loop (`src/consensus.rs`), the raft-rs `Storage`
(`consensus_manager.rs`), and the driver of the consensus state machine (`consensus_manager/state_machine.rs`). QD5
proves that the cluster metadata Qdrant keeps on disk follows the model's run of the committed operations.

## 1. The split (2026-11-09)

- **The raft side** waits: the Ready loop against raft-rs's host contracts (C2), the snapshot clause (L1), and P3
  through the raft-rs theorem. The raft-rs B45 line (branch `raftrs-b45`, at M4) lifts the gate Qdrant's leader
  breaks: it sends before it persists. R1 lifts the static universe. Both change the shared raft-rs port.
- **QD5a, the driver of the state machine,** comes first. It needs from the raft side only that committed entries
  arrive in log order. That is the raft-rs theorem's output, taken here as the interface.

## 2. QD5a: the driver

`apply_with_state_machine(op)` is one committed operation:
1. Plan on the cached state (`prepare_state_machine`: reload the cache if it was invalidated; resynchronise the
   collections marked dirty).
2. Execute the plan's actions in storage, one by one (`apply_action`, the collection and persistent-state code).
3. On an action's failure, invalidate the cache and return the error. The entry is not applied: consensus stops on a
   service error, and the entry is applied again after a restart (L6).
4. Otherwise advance the cache by the actions (`finish_state_machine`) and return the plan's result.

**What is modelled.** Storage is a ghost `ClusterState`, the state `read_cluster_state` would return. The executor
contract C1 (category 1b, the collection and persistent-state code):
- an action that succeeds changes storage as `ClusterState::apply_action` does;
- an action that fails leaves storage where the actions before it left it (actions are atomic in storage:
  `Collection::new` saves the configuration last, `port-audit.md` §1);
- `read_cluster_state` returns storage.

The dirty collections are D1's (a partial snapshot recovery); the working assumption leaves them out of scope, so
`take_dirty_collections` returns none. The debug-build comparison (`validation::compare`) reads storage and changes
nothing the theorem needs.

**The theorem.**
- *Success.* With the cache equal to storage, in the first slice, under the premises: an operation applied with
  success advances storage and the cache by the model's step (QD3-3), and keeps them equal.
- *Failure and retry.* An action's failure leaves storage at a point of the plan's trajectory and the cache
  invalidated. The next attempt reloads the cache from storage and plans again. P1 (QD4-2) makes it reach the state
  the uncrashed plan reaches, or reject only there.
- *Repeated failures.* A retry can fail too. For this, P1 is restated on the trajectory: every prefix of a replay's
  plan lands on a point of the original plan's trajectory. The replay lemmas already have this shape: a prefix that
  changes nothing at the crash point, then the rest of the original plan.

**The lock.** The cache sits behind a mutex because discovery, in async code, can invalidate it. The consensus thread
is its only other user, and an invalidation only forces a reload from storage, which the theorem allows at any point.
The port models the lock as the consensus thread's exclusive access, with invalidations as an environment step that
sets `needs_reload` (a T-ledger entry).

**Not in QD5a.** Configuration changes (`apply_conf_change_with_state_machine`, R1), the responses to clients
(`notify_operation`, P4 and L6), and the snapshot (L1, `apply_snapshot`).
