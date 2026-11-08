# Qdrant CSM: findings

Bugs and leads of the Qdrant case (`roadmap.md` §5), with their witnesses. A witness is a test appended to a CSM test
module of an experiment tree at the pin (`scripts/bench/qdrant/witness/run.sh`); its output is in
`evidence/qd1-runs.txt`. None is reported upstream.

| Id | Property | Affected | Status | Kind |
|---|---|---|---|---|
| E1 | P1 (a partially applied operation is never rejected) | the pin | #10894 open (flaky proptest); the authors' own test asserts the rejection | known |
| K1 | P2 (every shard keeps an Active replica) | the pin | no report found (2026-11-08 searches) | lead, witnessed at the CSM level (W1); host-level witness pending |
| L5 | P3 (agreement) | the pin | by design (`NodeContext` doc) | premise to state |
| L6 | P4 (responses) | the pin | — | lead, read only |

## E1: a replay after a crash rejects a partially applied replica removal (#10894)

`plan_replica_changes` (`state/plan.rs:201-290`) validates each replica removal against the collection's state
when the operation is planned. The plan then aborts the transfers that involve the removed replica, and the abort
marks the transfer's destination `Dead` (a sync transfer) or removes it (a move). After a crash past the abort and
before the removal, the replay validates again. The destination no longer counts as Active, so the removed replica is
now "the last source of truth", and the replay is rejected. This breaks the module's first rule.

**What the authors know.** `tests/replay.rs` exempts this case (`replica_removal_guard_may_reject`, "until
validation is fixed in both implementations"). `ops/update_collection.rs`'s
`update_collection_replica_change_guard_rejects_partial_replay_case` asserts exactly three partial rejections on the
state below.

**Run.** With the exemption off, 20,000 proptest cases pass (`e1/run.sh guard 20000`). The case needs a transfer
whose destination is Active, which the generator rarely builds, so random search does not find it. The authors'
deterministic test covers it.

## K1: removing the source replica during a transfer to an Active destination leaves no Active replica

**The input.** The suite's own two-peer state (`transfer_state`: shard 0 Active on peer 42, peers 42 and 43 at
1.18.0) and three committed operations:
1. A transfer of shard 0 from 42 to 43 starts; 43 becomes `Partial`.
2. `SetShardReplicaState(43, Active, from Partial)` is accepted. `plan_set_shard_replica_state`
   (`state/plan.rs:1524-1653`) does not look at registered transfers.
3. `UpdateCollection` removes 42's replica. The guard sees two Active replicas and accepts.

**What happens.** The plan of step 3 aborts the transfer, which marks 43 `Dead` (sync) or removes it (move). Then it
removes 42. Shard 0 ends with no Active replica: `{43: Dead}`, or no replica at all.

**Witness W1** (`witness/w1_remove_source_during_transfer.rs`), on the pin:

```
W1 sync=true:  ... before remove: replicas={43: Active, 42: Active}, transfers=1 | remove ok=true | after: replicas=Some({43: Dead}), transfers=0, active replicas=0
W1 sync=false: ... before remove: replicas={43: Active, 42: Active}, transfers=1 | remove ok=true | after: replicas=Some({}), transfers=0, active replicas=0
```

This is the state of the authors' E1 test, reached by operations. The authors' test runs it with crashes and
asserts that the uncrashed plan "should be accepted". With no crash, the result breaks P2.

**Reachability outside the CSM (read, not run).** Step 2 has a real proposer. After a shard snapshot recovery on a
peer, `activate_shard` (`content_manager/snapshots/recover.rs:28-55`) proposes this peer's replica `Active` with
`from_state: None`. It is reached from the public shard-snapshot recovery API (`src/common/snapshots.rs:389-399`),
always for a partial recovery. So the sequence is:
1. replicate or move a shard from A to B;
2. recover a shard snapshot on B while the transfer runs;
3. remove A's replica.

All three steps are operator actions. A host-level witness on a 3-node cluster is QD6 work.

**Upstream (2026-11-08).** No issue or PR found: searches for "remove replica transfer active", "last active
replica", "no active replica", "drop replica during transfer" and "is_last_source_of_truth". Related: #10885 (closed;
a replay-safety failure of replica removal during a transfer abort), and the TODO at `state/plan.rs:209-212` (a batch
of removals is each checked against the initial set). K1 is a single removal.

## L5: plans read node-local configuration

`NodeContext` (`consensus_state_machine/mod.rs`) says: "These come from this node's config, not from consensus, so
two peers can read different values for the same operation". Plans read:
- `max_collections`, which can reject `CreateCollection` on one peer only;
- the collection defaults and the WAL, optimizer and HNSW defaults, which go into the new collection's configuration;
- the default transfer method, which goes into the registered transfer;
- `is_distributed`;
- `peer_id`.

P3 therefore needs a premise: every peer has the same `NodeContext` except `peer_id`. It also needs a lemma: `peer_id`
only selects actions that do not change `ClusterState` (the drivers, proxies and local shards: `state/apply.rs:128,
225, 270-275`).

## L6: a service error is reported to the client before the entry is retried

`apply_normal_entry` (`consensus_manager.rs:603-618`) notifies the waiting client with the result, error included.
On a service error, `apply_entries_impl` then stops consensus (`:438-442`). The entry stays unapplied, and is applied
again after a restart. A client can be told that an operation failed when it is applied later. This is to check
against P4.
