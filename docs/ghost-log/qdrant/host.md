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

**QD5a-1 (2026-11-09): done.** `src/ports/qdrant/host/` (port-audit.md, QD5a-1). What changed from the design above:

- *What is compared.* The cache's actions are proved against the model only through the view, so the cache and
  storage are compared on the part the theorem needs (`couple.rs`, `hview`). That part is the model's view, the
  aliases (an operation names its collection through them) and the peers with their metadata (the premise on the
  cancellation fix reads them). On that part, one action of the first slice is a function (`hstep`). Storage in C1 and
  the cache in `ClusterState::apply_action` both follow it, so the two agree after the same actions.
- *The failed action.* C1 says it took effect whole or not at all. Upstream's comment says an action "may have
  persisted only part of its work"; on what `read_cluster_state` returns, the contract claims that the part is the
  whole action or none of it. This is the trust C1 adds over `ClusterState::apply_action`.
- *The theorem* is the driver's postcondition, `applied_one` (`host/mod.rs`). Take an operation of the first slice, a
  state where the driver's invariant holds (`host_inv`: storage is in the slice; a cache not marked for reloading
  agrees with it and carries the node's context), storage satisfying P2's invariant, and the premises holding. Then
  the invariant holds again, and:
  - on success, storage took the model's step;
  - on failure, either the plan was rejected and storage is unchanged, or an action failed: the cache is marked for
    reloading, and storage stopped after some prefix of a plan that refines the step (`crashed`).
- *Contracts* (category): C1 (1b); the node's context is fixed (1b); D1, no dirty collection (3a).

Verified with the CSM and the replay test (Qdrant's 20 modules): Verus 0.2026.10.18, default rlimit, 197 verified
(184 before), 0 errors, 0 trigger notes. The port still builds as a plain crate (`make_portcheck.sh`).

**Next, QD5a-2: the retry.** `crashed` names some plan that refines the step. The replay lemmas need the plan the code
makes: its accepted-iff condition and its state-changing actions (`replay.rs`, `*_accepts`, `*_acts`). Step 1 lifts
these from the slice's plan functions to `ConsensusStateMachine::plan`. Step 2 restates P1 on the trajectory: a replay
planned at a crash point is again a plan whose every prefix lands on the original plan's trajectory. Then any number
of failed attempts followed by a successful one ends where one successful attempt ends.

**Not in QD5a.** Configuration changes (`apply_conf_change_with_state_machine`, R1), the responses to clients
(`notify_operation`, P4 and L6), and the snapshot (L1, `apply_snapshot`).
