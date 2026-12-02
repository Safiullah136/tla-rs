# TiKV transaction layer: the distributed specification

> Written 2026-12-02. The TiKV case has a per-node specification between the code and the global transaction
> model, as the Raft-family cases do. Until now it was spread over `ghost_log.rs` and `compose.rs` under
> other names (projection, local certificate, admission). This file presents it as one specification, and
> `src/protocol/TiKV/dist_spec.rs` states it and proves that it refines the transaction model. No existing
> definition or proof changed.

## 1. The three layers

```text
the code (src/ports/tikv)
    |  each node's ghost log: every closed segment is one node action       (the port's verification)
    v
the distributed spec (dist_spec.rs): n stores + one environment node
    |  theorem_dist_refines                                                 (compose.rs's lemma, per action)
    v
the transaction model (model.rs): one global state                         (safety proved in safety.rs)
```

| Layer | What it is | Where |
|---|---|---|
| Transaction model | One global `State` (locks, commits, tickets, snapshots, ...) and about thirty atomic actions (`Prewrite`, `CommitPrimary`, `ReadKey`, ...). No nodes, no messages. Safety: atomic commitment and the snapshot-read rule (`inv`, `theorem_safety`) | `src/protocol/TiKV/model.rs`, `safety.rs` |
| Distributed spec | Nodes, each with its own state and its own actions; one node moves per step | `src/protocol/TiKV/dist_spec.rs` (names), `ghost_log.rs` and `compose.rs` (definitions) |
| Code | The port. Each node's verification shows that its log is a sequence of node actions | `src/ports/tikv`, [coupling](coupling.md) |

The code is verified against the middle layer, not against the transaction model directly. The step from
the middle layer to the model is a proof about specifications alone.

## 2. Nodes and their state

There are `cfg.n` stores, numbered `0..cfg.n`, and one **environment node**, numbered `cfg.n`, which
stands for the TSO, PD and all the clients together. `cfg.home` says which store hosts each key; a
transaction's *primary store* is the home of its primary key.

Every node has a state of the same type, `NodeState` (`Proj` in `ghost_log.rs`), and starts empty
(`node_init`). A node uses only its own group of fields; the others stay empty (`store_ok`, `env_ok`).

| Group | Held by | Fields |
|---|---|---|
| Per key | the store hosting the key | `locks`, `lock_min`, `mins`, `pess`, `cp`, `installed`, `rollback`, `fence`, `reads` |
| Per transaction | the transaction's primary store | `commits`, `aborted`, `decided`, `pushed`, `commit_auth`, `abort_auth`, `gave_up` |
| Environment | the environment node | `clock`, `snapshots`, `tickets`, `cancelled`, `bypass`, `initial_floor`, `safe_point` |

The system's state is `DistState`: one `NodeState` per store and the environment node's.

## 3. A node's actions

`node_action(cfg, i, s, s', a, ev)` says that node `i` takes action `a` from `s` to `s'`, given the
evidence `ev` (§4). It has two parts (`local_guard`, `local_apply`):

- the **guard** reads the node's own state `s`, the configuration and `ev`, and nothing else;
- the **effect** writes the node's own state alone.

`runs(cfg, a)` is the node an action belongs to, and no other node can take it
(`lemma_action_at_its_node`). `node_next` is the node's next-state relation, and it is exactly what a
node's ghost log is certified against (`lemma_node_next_is_log_next`).

**The environment node's actions**

| Action | Guard on its own state | Evidence it claims | Effect |
|---|---|---|---|
| `Begin{t}` | `t` above the clock | none | clock to `t`; `t` begun with its initial floor; snapshot at `t` |
| `Snapshot{ts}` | `ts` above the clock and the safe point | none | clock to `ts`; snapshot at `ts` |
| `IssueCommit{t, ts}` | `ts` above the clock; `t` not cancelled | `t` pending; all its keys locked; `ts` at or above its floor and its recorded minima; no live ticket; (pessimistic) `ts` above its conflict points | clock to `ts`; ticket `t ↦ ts` |
| `Cancel{t}` | `t` has no ticket | `t` pending; no minimum recorded for it | `t` cancelled |
| `AdvanceSafePoint{sp}` | `sp` not below the safe point | no lock at or below `sp` stands | safe point to `sp` |

**A store's actions on a key it hosts**

| Action | Guard on its own state | Evidence from the request | Effect |
|---|---|---|---|
| `Prewrite{t, k}` | `k` unlocked; no record of `t` on `k`; no newer installed version | `t` begun, above the safe point; (to write over a rollback) `t` decided against | lock `k` for `t` |
| `PrewriteAsync{t, k, min}` | as `Prewrite`; `min` above the start and above every read served at `k` | as `Prewrite`; or `t` fell back | lock with the minimum; on the primary the floor is raised |
| `ResolveCommit{t, k}` | `k` locked by `t` | the primary committed `t` at `c` | lock removed; `(t, k)` installed at `c` |
| `ResolveAbort{t, k}` | on the primary: `t` aborted here | `t` decided against | lock removed if `t`'s; rollback record |
| `FenceSecondary{t, k}` | `k` a secondary, not locked by `t`, no record of `t` | `t` begun, above the safe point | fence on `(t, k)` |
| `ReadKey{r}` | the value is readable and the latest visible at `r.ts` (own records) | `r.ts` is a snapshot, above the safe point | the read recorded |
| `Collapse{t, k}` | a rollback record of `t` on `k` | none | record removed |
| `GcVersion`, `GcDelete`, `GcNeutral`, `GcFence` | the record is held here, at or below the safe point, and collectable (own records) | the safe point's value | record removed |
| `AcquirePessimistic{t, k, fut}` | `k` unlocked, or locked pessimistically by `t`; no newer installed version | `t` begun, above the safe point | pessimistic lock at `fut` |
| `PrewritePessimistic{t, k}` | `k` locked pessimistically by `t` | none | the lock becomes a prewrite lock |
| `PrewritePessimisticAsync{t, k, min}` | as above; `min` above the conflict point and the reads served | or `t` fell back | the same, with the minimum |
| `PessimisticRollback{t, k}` | `k` locked pessimistically by `t` | none | lock removed |

**A store's actions on a transaction whose primary it hosts**

| Action | Guard on its own state | Evidence from the request | Effect |
|---|---|---|---|
| `CommitPrimary{t}` | `t` not committed, not aborted; primary locked by `t`; the ticket at or above the lock's minimum | `t` begun; the ticket `ts` | lock removed; `t` committed at `ts`; primary installed |
| `AbortPrimary{t}` | `t` not committed | `t` begun, above the safe point; (async-locked primary) `t` fell back or is fenced | `t` aborted; rollback record; lock removed if `t`'s |
| `PushMin{t, lower}` | `t` not committed; primary locked by `t`; `lower` at or above the lock's minimum | `t` begun | floor raised to `lower` |
| `DecideAsync{t, ts}` | `t` not committed, not aborted | `t` begun, not cancelled; all keys locked with minima; `ts` their maximum, at or above the floor | `t` committed at `ts` |
| `ObserveStatus{t}` | none | `t` begun | the status it holds becomes one it has told others (`commit_auth` / `abort_auth`) |

The exact clauses are `local_guard` and `local_apply` in `ghost_log.rs`; each guard mirrors the model's
`enabled` clause by clause, with every clause either local or evidence. Which code path is which action is
in [coupling](coupling.md) §3.

## 4. The system's step, and evidence in place of messages

`dist_step(cfg, ds, ds', l)`, for a label `l = (node, action, ev)`:

1. node `l.node` takes `node_action` on its own state;
2. no other node's state changes;
3. the evidence is true of the system before the step: `ev_ok(cfg, global(cfg, ds), ..)`.

Clause 3 is where this specification differs from a message-passing one, and it is the only place where a
step reads more than the acting node's state.

A store's action is the handling of a request. The request tells the store facts about the rest of the
system that the store cannot see: that the transaction was begun, that the TSO issued this commit
timestamp, that the primary has committed. Those facts are the evidence `Ev`. A message-passing
specification would keep a set of sent messages, let a store act on one of them, and prove that what a sent
message says is true when it is used. This specification has no message set; it states the conclusion of
that argument as the premise of the step. Stores never message each other in Percolator: they coordinate
through what the primary's records say, which other parties read and carry.

| Evidence | True of the system when | Carried in practice by |
|---|---|---|
| `begun` | the environment node has begun `t` | a request's `start_ts` (issued by the TSO) |
| `ticket = ts` | the environment node issued `t ↦ ts` | a commit request's `commit_ts` |
| `commit = c` | the primary store has told `t` committed at `c` | a secondary's commit request: the client holds the primary's reply |
| `decided_against` | `t` is aborted or cancelled | a resolver's or the client's knowledge of the primary's status |
| `snapshot` | the environment node issued the read timestamp | a read's `read_ts` |
| `above_sp`, `safe_point` | the timestamp is above, or the value is, the environment node's safe point | the clients' promise; the GC worker's safe point |
| `fallen_back`, `not_all_mins`, `all_mins`, `max_min`, `fenced` | the stores' recorded minima and fences say so | the client's aggregate of the prewrite replies; a resolver's check of the secondaries |
| `pending`, `all_locked`, `lower_ok`, `ticket_ok`, `mins_ok`, `cp_ok`, `no_mins`, `locks_above`, `not_cancelled` | the stores' state says so | the environment node's own claims when it issues a commit timestamp, cancels, or advances the safe point |

Every evidence field is an implication in `ev_ok`: a label that does not claim a fact owes nothing for it.

## 5. What is proved, and what is assumed

**Proved, for every action** (`dist_spec.rs`, `compose.rs`):

| Theorem | Statement |
|---|---|
| `theorem_dist_step` | a `dist_step` is the same action of the transaction model on the mapped states (`abs = global`: the nodes' states glued together), and the invariant `dist_inv` is kept |
| `theorem_dist_refines` | every behaviour of the distributed spec maps, state by state and action by action, to a behaviour of the transaction model; the model's safety invariant holds at every state |
| `theorem_logs_dist_behavior` | certified node logs, interleaved by a schedule that admits each segment's evidence, are a behaviour of the distributed spec: one closed segment is one `dist_step` |

`dist_inv` is the partition (`partition_ok`: each node holds only its own fields, and five facts across
nodes, such as "an installed record's commit timestamp is the primary's commit") together with the
model's invariant.

**Proved for the classic commit path, assumed elsewhere: clause 3.** That a request's evidence is true
when the store acts on it has to come from the run. `run.rs` and `surface/run_model.rs` prove it for
`Prewrite`, `CommitPrimary`, `ResolveCommit`, `ObserveStatus` and `ReadKey`: every fact such a segment
claims was made by a segment stamped earlier, so it holds when the segment is scheduled
(`theorem_stamp_causal`). The proof rests on one trusted premise about the clients and the network,
`req_ok`: a request carries only facts that existed before it arrived (the TSO issued the timestamp first;
a secondary's commit was sent after the primary's reply left). For the other actions (rollback and
resolve, async commit, pessimistic locks, GC) clause 3 is a premise of the drivers that run them.

**Assumed: the environment node.** Its log is written by a trusted hook and its claims
(`pending`, `all_locked`, ...) are an environment contract (`env_admitted`, [host contract](host-contract.md)
§4). The [client model](client-model.md) is the line that replaces part of that contract with a verified
client.

## 6. How this differs from a message-passing specification

| | A message-passing distributed spec (Raft) | This one |
|---|---|---|
| Node state | per node | per node |
| Node action | guard over own state and a received message | guard over own state and the request's evidence |
| Network | a set of sent messages; delivery is a step | none; a request's content appears as evidence |
| Cross-node fact used by a guard | proved from "the message was sent" by an invariant | premise of the step (`ev_ok`), discharged by the run theorem on the classic path |
| Client | usually a node | folded into the environment node |
| The log's records | `Recv`, `Set`, `Send`, `Close` | `Tick`, `Set`, `Close`; requests and replies are on I/O records beside the log |

Turning evidence into messages would add a set of sent requests and replies to the system's state, replace
`ev_ok` by "the request was sent", and add one invariant: every fact a sent message claims holds and keeps
holding. The run theorem already has that argument for five facts (`Fact`, `lemma_step_keeps_fact`); the
work would be to extend it to every evidence field and to carry requests in the node logs as `Recv`
records. It is not done; nothing in the present theorems depends on it.
