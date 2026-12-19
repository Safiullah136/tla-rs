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
| `Cancel{t}` | `t` has no ticket | `t` begun and not committed (an aborted transaction may be cancelled, §7.9); no minimum recorded for it | `t` cancelled |
| `AdvanceSafePoint{sp}` | `sp` not below the safe point | no lock at or below `sp` stands | safe point to `sp` |

**A store's actions on a key it hosts**

| Action | Guard on its own state | Evidence from the request | Effect |
|---|---|---|---|
| `Prewrite{t, k}` | `k` unlocked; no record of `t` on `k`; no newer installed version | `t` begun, above the safe point; (to write over a rollback) `t` decided against | lock `k` for `t` |
| `PrewriteAsync{t, k, min}` | as `Prewrite`; `min` above the start and above every read served at `k` | as `Prewrite`; or `t` fell back | lock with the minimum; on the primary the floor is raised |
| `ResolveCommit{t, k}` | `k` locked by `t` | the primary committed `t` at `c` | lock removed; `(t, k)` installed at `c` |
| `ResolveAbort{t, k}` | on the primary: `t` aborted here | `t` decided against: aborted, cancelled, fenced, or uncommitted below the safe point (§7.12) | lock removed if `t`'s; rollback record |
| `FenceSecondary{t, k}` | `k` a secondary, not locked by `t`, no record of `t` | `t` begun, above the safe point | fence on `(t, k)` |
| `ReadKey{r}` | the value is readable and the latest visible at `r.ts` (own records) | `r.ts` is a snapshot, above the safe point | the read recorded |
| `Collapse{t, k}` | a rollback record of `t` on `k` | none | record removed |
| `GcVersion`, `GcDelete`, `GcNeutral`, `GcFence` | the record is held here, at or below the safe point, and collectable (own records) | a reading of the safe point: a value it has reached (§7.14) | record removed |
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
| `decided_against` | `t` is aborted, cancelled or fenced (for `ResolveAbort` also: uncommitted below the safe point) | a resolver's or the client's knowledge of the primary's status; a fence's reply; for a prewrite, the store's own rollback record (§7.12) |
| `snapshot` | the environment node issued the read timestamp | a read's `read_ts` |
| `above_sp`, `safe_point` | the timestamp is above the environment node's safe point; the value is one the safe point has reached (§7.14) | the clients' promise; the GC worker's safe point |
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
| The log's records | `Recv`, `Set`, `Send`, `Close` | `Recv` of the request (since M6b, for the actions whose evidence messages carry; `Tick` for the others), `Set`, `Close`; replies are marks, and what really crossed is on I/O records beside the log |

Turning evidence into messages is the M line, §7.

## 7. The specification with messages (M line, started 2026-12-02)

`src/protocol/TiKV/msg_spec.rs`. The system's state gains a network: the requests the clients have sent
and the replies the stores have sent (`MsgState`; messages are never removed, so delay, duplication and
loss are all allowed). A store acts on a request, and the evidence of its action is what the request
carries. `ev_ok` is then no premise of the step: it is proved.

### 7.1 Steps

| Step | Who | What it reads beyond the acting node |
|---|---|---|
| `Send(m)` | a client | the environment node's state (the client's timestamps), the replies sent |
| `Handle{node, req, action, ev}` | a store, on a request in the network | the request; the safe point, when the action needs one above it (`sp_promise`) |
| `Local{node, action}` | a store, on its own (an action without evidence) | nothing |
| `Env{action, ev}` | the environment node: the TSO, PD, a client's decision | its claims about the stores (`ev_ok`): the environment contract of §5 |

Until M4 there was a fifth step, `Assumed(l)`: a store acting on evidence no message carried yet, with
`ev_ok` as its premise. It is gone (§7.14): a store acts on a request or on its own state alone.

The argument has two halves, both stated in the specification:

1. **A client sends only what it has** (`can_send`). A prewrite or a status request needs the transaction
   begun; a commit request needs the TSO's ticket for that timestamp, and for a secondary also the primary's
   `Committed` reply in the network; a read needs its snapshot issued.
2. **What a sent message says stays true** (`good`, `lemma_good_stable`, proved for every action of the
   transaction model). A begun transaction, an issued snapshot and a told commit hold for ever. A commit
   timestamp can be replaced, but only after the transaction's floor has passed it, so a commit request
   says "this is `t`'s ticket, or it is below `t`'s floor". The primary store finds the timestamp at or
   above the floor its lock carries, so it is the ticket (`lemma_handle_ev_ok`). This is the stale-request
   case the run theorem of §5 excluded by a run condition; here it is part of the proof.

### 7.2 Theorems

| Theorem | Statement |
|---|---|
| `lemma_handle_ev_ok` | a store acting on a request, with evidence the request carries, acts on evidence that is true of the system |
| `theorem_msg_step` | a `Send` moves no node; every other step is a `dist_step` of §4 (so a step of the transaction model); the invariant `msg_inv` (every sent message says what is true) is kept |
| `theorem_msg_refines` | every behaviour of the specification with messages is a behaviour of the transaction model (a send is a stutter); the safety invariant holds at every state |

### 7.3 Scope, and what is left

Five facts are carried by messages (`MFact`): begun, snapshot issued, commit timestamp issued, commit told
by the primary (M1); decided against, by the primary's `Aborted` reply or the client's cancellation (M2).

| Store action | By message |
|---|---|
| `Prewrite`, `PrewriteAsync` | yes, also over a rollback record and after a fallback (§7.12) |
| `CommitPrimary`, `ResolveCommit`, `ObserveStatus`, `ReadKey`, `PushMin`, `FenceSecondary` | yes |
| `AbortPrimary` | the plain case; of an async-locked primary under a fence (§7.11) or after a fallback (§7.12) |
| `ResolveAbort` | on the primary's abort reply, the client's cancellation or a fence's reply (§7.12) |
| `AcquirePessimistic` | yes (a fresh lock is refused over a rollback record: no such evidence arises) |
| `DecideAsync` | yes (§7.10) |
| `GcVersion`, `GcDelete`, `GcNeutral`, `GcFence` | yes: on the GC request, which carries a reading of the safe point (§7.14) |
| `PrewritePessimistic`, `PrewritePessimisticAsync` | yes: on the prewrite request, acknowledged (§7.13) |
| `Collapse`, `PessimisticRollback` | `Local`: no evidence |

**The evidence fields fall into three kinds**, and only the first is what a message can carry as it stands:

| Kind | Fields | Why | State |
|---|---|---|---|
| A fact that stays true once made | `begun`, `snapshot`, `ticket` (in the form "the ticket, or below the floor"), `commit`, `decided_against` | made by one node, monotone | by message: M1, M2 |
| The GC safe point | `above_sp`; `safe_point` (a value `v`) | `above_sp` can be undone by a later advance: it is the clients' timing promise P-GC1 / P-GC2, kept as the guard `sp_promise`. The value is monotone, but `ev_ok` asked for the current value, and a `GcDelete` found under an older safe point was no `GcDelete` of the model under the new one | M4 done (§7.14): `ev_ok` asks for "at least `v`", and the model's `GcDelete` guard no longer reads the safe point for the other versions |
| A claim about several stores at once | `pending`, `all_locked`, `all_mins`, `max_min`, `fallen_back`, `not_all_mins`, `no_mins`, `fenced`, `locks_above`, `cp_ok`, ... | true at the moment the client or the resolver collected the replies, not stable afterwards (a lock can be resolved away). As first written here this called for a scheduling argument. It does not: each claim has a form that stays true ("..., or the transaction is settled"), the replies say it together as an invariant, and the acting node refutes the escapes on its own state (§7.8–§7.11) | M5, M3: done |

Two reads of the system's state therefore remain in the message steps by design:

- **`sp_promise`** in `Handle` (above);
- **`Env`**: the environment node's own claims when it issues a commit timestamp, cancels or advances the
  safe point. They are of the third kind.

### 7.4 Plan

| Step | Content | State |
|---|---|---|
| M1 | the network, `Send` / `Handle`, four facts, the refinement | done 2026-12-02 |
| M2 | a decision against a transaction by message: the primary's `Aborted` reply and the client's cancellation; `ResolveAbort`; the pessimistic lock request | done 2026-12-02 |
| M3 | the async-commit claims (third kind): prewrite replies carrying minima, the fallback, the fence; `DecideAsync`, `AbortPrimary` of an async-locked primary | M3-a done 2026-12-03: the minima in the replies and the decision by message (§7.10); M3-b done 2026-12-03: the commit timestamp after a fallback, the fence and the rollback of an async-locked primary under it (§7.11). No scheduling argument was needed. M3-c, M3-d, M3-e done 2026-12-03 (§7.12): a secondary's rollback on a fence alone, a prewrite over a rollback record or after a fallback, the primary's rollback after a fallback. M3-f done 2026-12-03 (§7.13): the prewrites of a pessimistic lock on request and acknowledged |
| M4 | the GC safe point's value by message; the four collections | done 2026-12-03 (§7.14); with it the `Assumed` step is removed |
| M5 | the environment node's claims from replies (third kind): `IssueCommit` and `Cancel` from the prewrite replies | M5-a done 2026-12-03: the client's commit timestamp, classic prewrites (§7.8); M5-b done 2026-12-03: `Cancel` as the client's own step (§7.9); the mixed cases with M3 (§7.11 the fallback, §7.13 pessimistic) |
| M6a | the code side, the run theorem: `req_ok` derived from the network's premise and the client's send guard `can_send_at` (§7.5) | done 2026-12-02 |
| M6b | the code side, the logs: a store's segment opens with the `Recv` of its request, and the log's certificate binds the label to it; every such `Recv` is a request the client node sent (§7.6) | done 2026-12-02 |
| M6c | the run as a behaviour of `msg_spec.rs`; the client's sends and the stores' replies as `Send` records, so that TiKV instantiates the library's network run theorem as the Raft-family cases do | first half done 2026-12-03 (§7.15): the run of either host is a behaviour of `msg_spec.rs`. Second half not pursued (decided 2026-12-03, §7.15) |

### 7.5 The run theorem on the specification's messages (M6a)

`src/ports/tikv/surface/msg_run.rs`. The run theorem of §5 (`theorem_exec_tikv`) rests on one trusted
premise for the client and the network together, `req_ok`: a request handed to a store carries only facts
that existed before it arrived. That is a statement about the whole system's history. It is now derived
(`lemma_req_ok`) from two premises that each speak of one party:

| Premise | Says | Reads |
|---|---|---|
| `net_req`, `net_rep` (the network) | a request handed to a store was handed out by the client node in a call that began earlier; a reply handed to the client node was handed out by a store in a call that began earlier | the I/O records of the two ends |
| `client_ok` (the client) | the client hands out a commit or a prewrite only when `can_send_at` holds of every request the command stands for (`cmd_reqs`), at its own state after some closed segment of its log and with the status replies it has received; the transaction timestamp is positive | the client node's own log and receive record |

`can_send_at` is the send guard of `msg_spec.rs` (`can_send` is it at the system's state). So the client's
obligation in the run theorem and the client's step in the specification are one definition.
`theorem_exec_tikv_msg` is the run theorem on these premises; its conclusion is unchanged.

The client is still not verified. What changed is what is asked of it and of the network: the network's
premise is the one every message-passing case has (a delivered message was sent), and the client's is a
guard over its own state, with no reference to a store's state or to time.

Scope: the first slice, as the run theorem (`Prewrite` and `Commit` commands).

### 7.6 The request in the log (M6b)

Until M6b a store's segment was `Tick`, the writes, `Close(label)`: the log said which action ran and with
what evidence, and nothing about a request. Now:

- `msgs::req_of(label)` is the request a label answers: the request that says exactly what the label
  claims (a `Prewrite` label answers `Req::Prewrite`, a `CommitPrimary` with ticket `ts` answers
  `Req::Commit{t, ts}`, a `ResolveCommit` answers `Req::CommitKey`, the status, push, rollback and fence at
  the primary answer `Req::Status`, and so on). It is defined for the labels whose evidence messages carry
  (`msg_label`, §7.3) and is `None` for the others and for the environment node's actions.
- A segment for a label with a request opens with `Recv(client, req_of(label))`; any other opens with a
  `Tick` (`ghost_log::opener`, used by `action_seg`, the one constructor of segments in the port).
- The log's certificate says so: `TikvP::label_compatible`, which was `true`, now holds a label to its
  opener in both directions. So in a certified log, a label whose evidence messages carry never stands on
  a `Tick`, and what it claims is what its `Recv` says (`msgs::lemma_req_of`).

The port's code did not change: the opener is chosen inside `action_seg`. Two definitions are opaque
(`opener`, `req_of`) so that the proofs that unfold `action_seg` see one more uninterpreted record and no
more; one assertion in `surface/onepc.rs` got a local proof block (ghost only).

`theorem_recv_sent` (`surface/msg_run.rs`) is the receive half in the form the message-passing cases have:
for a store's segment of the classic path whose label has a request `m`, the segment opens with `Recv(_, m)`,
and the client node handed out, in a call that began before the call that recorded the segment, a command
that carries everything `m` says (`covers`). It uses the log's certificate, the store's receive record
(`rx_seg`) and the network's premise (`net_req`).

What M6b does not do: the relation between the `Recv` and the command is at the level of facts (`covers`:
the command carries what the request says), not of the command's kind, because that is what the store's
receive record states (`rx_seg`); replies are still marks, not `Send` records; and the run is not yet
exhibited as a behaviour of `msg_spec.rs` (M6c).

### 7.7 The concurrent hosts (CIO-2)

M6a and M6b were stated for runs given as `TRun`s with the store-side premises (`run_shape`, `rx_seg`,
`tx_ok`), which the sequential host's run theorem supplies. The concurrent host supplies the same
(`theorem_chost_run`, from the run its atomic invariant holds), and its history is built by the same
`action_seg`, so its segments open with `Recv(req_of(label))` too. Two statements in
`storage/txn/sched_store.rs` say it:

- `theorem_chosts_tikv_msg`: the run theorem for `n` concurrent stores and the environment's run, with
  `net_req`, `net_rep` and the client's send guard `client_ok` in place of `req_ok`.
- `theorem_chost_recv_sent`: `theorem_recv_sent` for a concurrent store. The stamp is the instant of the
  atomic step that recorded the segment.

Both are one call into `msg_run.rs` after `lemma_chosts_runs`. The same change set gives the concurrent
host IOMatch at an atomic step in the library's forms (`coupling.md` §4.51).

### 7.8 The client's commit timestamp from the prewrite replies (M5-a)

§7.3 put `IssueCommit`'s claims in the third kind and said they need a scheduling argument. They do not. Two
observations replace it.

**What the replies say together is an invariant.** The model's guard reads "every key of `t` is locked by
`t`" at the moment the timestamp is issued. No one reply says that, and a lock that stood when its store
replied can be gone later. But a lock of `t` goes only in four ways: `t` is committed, `t` is aborted, its
client cancelled it, or a fence stands on a key of `t` — and a fence is written only on a key `t` does not
hold, and a prewrite never writes over one. So (`msg_locks::acks_kept`, called `locks_kept` until M3-b merged it with the async one, §7.10), for the keys whose classic prewrite
a reply acknowledged (`Rep::Prewritten`):

> all of them are still held as acknowledged, or `t` is settled (aborted, committed, cancelled, below the
> safe point), or a key *not* acknowledged carries a fence.

Every action of the model keeps it (`lemma_acks_kept_stable`), and a new acknowledgement joins it
(`lemma_acks_kept_reply`). With every key acknowledged the third case is empty.

**The model's action is not always enabled, and need not be.** A client that holds every acknowledgement
still cannot know that `t` is pending: a resolver may have rolled its primary back a moment ago. In TiKV the
client asks the TSO anyway, and the timestamp it gets is useless. So the client's step is one guard
(`issue_guard`: the environment node's own state, the client's own record `issued`, the replies) and two
outcomes that are not the client's to choose (`lemma_issue_always`):

| Step | When | The model's action |
|---|---|---|
| `Issue{t, ts}` | the model's guard holds of the system | `IssueCommit{t, ts}` |
| `IssueVoid{t, ts}` | it does not | a stutter: the client has `ts`, no ticket was issued |

Either way the client may send `Commit{t, ts}`. What the request says of the timestamp is now
`msg_locks::ticket_good`: it is `t`'s ticket, or it can never commit `t` — it is below `t`'s floor, or `t` is
aborted, committed, or below the safe point. Each of those four is refuted by the primary store on its own
state before it commits (the status is its own; its lock carries the floor and stands above the safe point):
`lemma_handle_ev_ok`. And `lemma_issue_void` is the content: a client that holds every acknowledgement and
asks once *either* meets the model's guard *or* holds a timestamp of that useless kind. There is no third
case — a transaction that could still commit has all its locks.

So for a transaction prewritten classically, the commit path needs no claim of the environment about the
stores: `Send(Prewrite)`, `Handle` (acknowledged), `Issue` / `IssueVoid`, `Send(Commit)`, `Handle`.

**Scope.** As first done (M5-a) the acknowledgement was of the classic `Prewrite` action only; the fallback is
§7.11 and the prewrite of a pessimistic lock §7.13. `Env{IssueCommit}` stays as the environment's own step and
adds its pair to `issued` too. A client asks once: a second timestamp after the
primary reported the first one below the floor (`CommitTsExpired`) needs that report as a reply, not done.
`Cancel` is §7.9.

### 7.9 The client's cancellation (M5-b)

`Cancel{t}` claims two things of the stores: `t` is not decided, and no store recorded a minimum for `t`. The
client can know neither from a reply, and needs neither.

**No minimum: by the client's own discipline.** A store records a minimum for `t` only in an async prewrite,
and it prewrites only on a request. So the request is split: `Req::Prewrite` asks for the classic action only,
`Req::PrewriteAsync` for the async one, and the client's rule is two-sided — it does not send `PrewriteAsync`
for a transaction it cancelled (`can_send_at`), and it does not cancel a transaction it sent one for
(`abandon_guard`). The invariant that carries it is `async_ok`: nothing async is recorded for `t`
(`msg_locks::async_free`) unless a `PrewriteAsync` of `t` was sent (as first done, with an exception for pessimistic transactions, whose
locks a store prewrote on its own; §7.13 removed it). An
`Assumed` prewrite needed its request too (`assumed_req`, until `Assumed` was removed in §7.14), or the invariant would have had a hole there.

**Not decided: the model's guard was stronger than any theorem needs.** The model asked that `t` be pending. A
client cannot know that a resolver has not rolled its primary back a moment ago, and a cancellation of an
aborted transaction changes nothing that can still commit. So the model's `Cancel` now asks that `t` is begun
and not committed (`model.rs`; the safety proof is unchanged but for one assertion). That `t` is not committed
is the client's own: a commit needs a ticket or an async decision, the client was issued no timestamp for `t`
(`tickets_issued`), and nothing async of `t` exists.

So `Abandon{t}` is a step of the client alone: its guard reads the environment node's own state, its own
record `issued` and the requests it sent, and the model's `Cancel` is enabled whenever it holds
(`lemma_abandon_enabled`). Unlike `Issue` there is one outcome.

**Scope.** A transaction the client was issued a timestamp for, or sent an async prewrite for, is not
cancelled by `Abandon`; in TiKV those end by a commit, or by the primary's rollback through `Status` (the
async case is M3).

### 7.10 The async decision by message (M3-a)

`DecideAsync{t, ts}` claims that every key of `t` is locked by `t` with a minimum, that `ts` is the largest of
them, that `t` is not cancelled and that `ts` is at or above `t`'s floor. The same two observations as §7.8
carry it, and the decision needs no step of the environment at all: the client computes `ts` from the replies.

**The replies.** A store acknowledges an async prewrite with the minimum it recorded
(`Rep::PrewrittenAsync{t, k, min}`). Together the acknowledgements say (`msg_locks::acks_kept`): the acknowledged
locks all stand with the minima acknowledged, or `t` is settled, or a key *not* acknowledged carries a fence.
Kept by every action (`lemma_acks_kept_stable`); a new acknowledgement joins (`lemma_acks_kept_reply_async`).

**The request.** A client that holds an acknowledgement for every key, `ts` the largest minimum among them
(`decide_guard`: the replies, and its own sends), sends `Decide{t, ts}`. What the request says is
`msg_locks::async_ready`:

> every key of `t` is locked by `t` with a minimum and `ts` is their maximum, or `t` is settled (aborted,
> committed, cancelled, below the safe point).

It holds when sent (`lemma_decide_ready`: with every key acknowledged the fence case is empty) and stays true
(`lemma_async_ready_stable`: a lock of `t` goes only by one of the four).

**The primary store** refutes the four on its way to the decision (`lemma_handle_ev_ok`):

| Escape | Refuted by |
|---|---|
| aborted, committed | the store's own status of `t` (the action's guard) |
| below the safe point | the store's own lock of `t` on the primary: a standing lock is above the safe point |
| cancelled | the client's discipline (§7.9), as two invariants: a cancelled transaction has no async prewrite request; a decision request is of a transaction with one |

The floor is the store's own too: its primary lock carries it, and the store checks the decision against the
lock's minimum (`handle_local`, TiKV's `commit_ts >= lock.min_commit_ts`). `handle_local` is the one thing
`Handle` reads beyond the action's guard, and it is of the acting store's own state.

For the third row the environment's `Env{Cancel}` got the guard `Abandon` already had: no cancellation of a
transaction an async prewrite was requested for.

So an async commit is by message end to end: `Send(PrewriteAsync)`, `Handle` (acknowledged with the
minimum), `Send(Decide)`, `Handle` (`DecideAsync` at the primary), then the status and the commits of the
keys as for any transaction (`Status`, `Committed`, `CommitKey`).

**One invariant for both kinds of acknowledgement** (M3-b). A transaction can have keys of both kinds (the
fallback), and two separate invariants, each with its own fence case, say nothing then: a fence on a key
acknowledged the other way satisfies both. So `msg_locks::acks_kept` is one statement: every acknowledged lock
stands as acknowledged — a classic one without a minimum, an async one with the minimum acknowledged — or the
transaction is settled, or a key acknowledged *neither* way carries a fence.

**Scope.** As first done the acknowledgement was of the `PrewriteAsync` action only; the async prewrite of a
pessimistic lock is acknowledged the same way since §7.13. On the code side (§7.6) the decision's segment opens with the `Recv` of its
`Decide` since `req_of` names it (§7.12, last paragraph).

### 7.11 The fallback's commit timestamp, and the fence (M3-b)

**The commit timestamp after a fallback.** `issue_guard` (§7.8) now takes either acknowledgement for a key: a
classic one, or an async one whose minimum the timestamp covers; and asks that one key at least was
acknowledged classically (with all of them async the client decides from the minima and asks the TSO for
nothing: §7.10). `lemma_issue_void` is the same statement over `acks_kept`: the model's `IssueCommit` is
enabled — the classic key gives `not_all_mins`, the covered minima `mins_ok` — or the timestamp can never
commit the transaction.

**The fence.** A store that writes a fence on a secondary (`FenceSecondary`, on a `Status` request) tells it
(`Rep::Fenced{t}`). What the reply says in the form that stays true is `msg_locks::fence_told`: a secondary of
`t` carries a fence, or `t` is below the safe point (a fence goes only by its collection there). A resolver
that holds the reply sends `RollbackFenced{t}` to the primary; the primary store, asked above the safe point
(`sp_promise`, as for every rollback), has the fence, and rolls back its async-locked primary
(`AbortPrimary` with the evidence `fenced`). From there the rollback is M2's: the primary tells `Aborted`,
and the secondaries are rolled back on that reply.

A secondary's rollback on the fence alone and the
primary's rollback after a fallback are §7.12.

### 7.12 The rest of the rollbacks and prewrites (M3-c, M3-d, M3-e)

Three cases were left under `Assumed` by §7.11. Each closes with one of two moves: the store has the ground
on its own state, or the model's guard was narrower than any theorem needs.

**A secondary's rollback on a fence alone (M3-c).** The fence's reply stays true as "a fence stands, or `t`
is below the safe point" (§7.11), and a secondary that holds no lock of `t` cannot refute the second case.
It need not: an uncommitted transaction below the safe point has no lock and can get none, so it can never
commit, and a rollback record of it changes nothing. The model's `ResolveAbort` now takes that ground too
(`model.rs`; one line of the safety proof). `fence_told` says in addition that `t` is not committed — true
under a fence, and kept below the safe point — and `Rollback{t, k}` may be sent on a `Fenced` reply.

**A prewrite over a rollback record, and after a fallback (M3-d).** Neither is a claim of the request.

- The rollback record is the store's own, and every rollback record has a ground (`wf`): its transaction is
  aborted, cancelled, fenced, or below the safe point — and a prewrite is above the safe point. The model
  allowed the prewrite over a record of an aborted or cancelled transaction only; a fenced one never commits
  either, so the guard (`prewrite_ok`, `acquire_ok`, and the invariant on a lock over a record) now names
  the three. The store then needs nothing from outside: `handle_local` asks that the record is there.
- The fallback (an async prewrite whose minimum need not clear the reads) is known from a classic lock of
  the same transaction at the same store — the batch's own. `handle_local` asks for that lock.

**The primary's rollback after a fallback (M3-e).** A client that holds a classic acknowledgement of `t`
sends `RollbackSync{t}` (`sync_guard`). What the acknowledgement says of the async commit, in the form that
stays true, is `msg_locks::fell_back_told`: a key of `t` is held classically, or a fence stands on one, or
`t` is settled. The first two rule out "every key has a minimum" (`lemma_fell_back_no_mins`), which is the
evidence `not_all_mins` of `AbortPrimary`. The primary store refutes the settled cases: committed and
aborted on its own status (`handle_local` asks that it has not aborted `t` already), below the safe point
by the promise; and a cancelled transaction has nothing async at all (§7.9: for an optimistic transaction,
which is why `sync_guard` asks for one), so the claim holds of it outright.

**In the hosts' logs.** `req_of` (§7.6) names the request of every label of these steps: `Decide` for
`DecideAsync`; for `AbortPrimary`, `RollbackFenced` under a fence, `RollbackSync` after a fallback, `Status`
otherwise; `Prewrite` / `PrewriteAsync` also over a rollback record and after a fallback. A host's segment is
built from `req_of` (`ghost_log::opener`), so the stores' logs open these segments with the `Recv` of the
request with no change to the port or its proofs. The run theorem's "every `Recv` was sent" (§7.6) is stated
for the classic slice the run model covers, as before.

### 7.13 Pessimistic transactions (M3-f)

A pessimistic lock becomes a prewrite lock by the transaction's prewrite request, classic
(`PrewritePessimistic`) or async (`PrewritePessimisticAsync`). The specification let a store take that step
on its own (`Local`), so it was not acknowledged, and a pessimistic transaction's commit timestamp, decision
and cancellation stayed the environment's. Now:

- **The step is on a request.** `Prewrite{t, k}` asks for `Prewrite` or `PrewritePessimistic`,
  `PrewriteAsync{t, k}` for `PrewriteAsync` or `PrewritePessimisticAsync`; `Local` no longer takes the two
  conversions, and `Assumed` asks for the request. So `async_ok` (§7.9) holds without its exception, and
  `Abandon` and `RollbackSync` are for every transaction.
- **The async one is acknowledged as any async prewrite** (`PrewrittenAsync` with its minimum). A commit
  timestamp must be above the lock's conflict point, and the minimum already is (`pess_wf`), so nothing more
  is carried.
- **The classic one is acknowledged with the conflict point** (`Rep::PrewrittenAt{t, k, cp}`: the lock's
  `for_update_ts`, raised under fair locking, which the model does not bound by the clock). `acks_kept` has
  its clause (`held_at`), and `issue_guard` takes such an acknowledgement when the timestamp is above the
  conflict point: that is the evidence `cp_ok` of `IssueCommit`.
- The fallback claim of the async conversion is the store's own, as for `PrewriteAsync` (§7.12).

**What is left under `Assumed`** after M3: the collections (M4).

### 7.14 The GC safe point's value (M4), and the end of `Assumed`

A store collects under the safe point its GC request carries. That is a reading of PD's safe point, and
PD may have advanced it since. `ev_ok` asked for the current value, which no message can promise. Two
changes make an old reading enough:

- **`ev_ok` for the four collections asks `g.safe_point >= v`.** For `GcVersion`, `GcNeutral` and `GcFence`
  the model's guard is monotone in the safe point (a record at or below `v` is at or below any later safe
  point), so the composition lemmas go through as they were.
- **The model's `GcDelete` guard is widened.** It asked that every other installed data version of the
  key be above the safe point. Under an old reading the store knows only that they are above `v`, and a
  version committed between `v` and the current safe point would make the step a different one. The guard
  now asks that they be above the collected `Delete` itself: the `Delete` is the oldest installed data
  version. That is what `gc_sound` needs of a collected `Delete` (no installed data version at or below
  it), it is implied by what the store finds, and it does not read the safe point. `step_gc` is proved for
  it; no theorem needed the stronger guard.

On the message side: `MFact::SafePoint(v)` ("the safe point is at least `v`", which stays true because the
safe point never comes back), `Req::Gc{sp}` (sent when the environment node's safe point is at least `sp`),
and the four collections answer it (`req_of`), claiming the fact when they read a safe point.

**`Assumed` is removed.** Every store action is now either on a request (`Handle`: `msg_label` holds of
all of them, and `lemma_handle_ev_ok` proves their evidence) or without evidence (`Local`: `Collapse`,
`PessimisticRollback`). The step that took a store's evidence as its premise had no use left, and
`msg_spec.rs` no longer has it. What the specification with messages still takes as given is stated in
two places only: `sp_promise` in `Handle` (the clients' timing promise P-GC1 / P-GC2) and the
environment node's claims in `Env` (the TSO's and PD's own actions; the client's `Issue`, `IssueVoid` and
`Abandon` are its own steps and read replies only).

### 7.15 The run as a behaviour of the specification with messages (M6c)

`src/protocol/TiKV/msg_logs.rs`. `theorem_logs_dist_behavior` (§5) reads certified logs under an admitted
schedule as a behaviour of the distributed specification. `theorem_logs_msg_behavior` reads the same logs
and the same schedule as a behaviour of `msg_spec.rs` (`mrun`):

| Scheduled segment | Steps of `msg_spec.rs` |
|---|---|
| the environment node's | `Env{action, ev}` |
| a store's, label `l` | `Send(req_of(l))`, then `Handle{node, req_of(l), action, ev}` |

The nodes' states along it are the schedule's (`mpos`: the state after the first `j` segments is
`ds_at(j)`). What had to be proved is `can_send` where the segment falls, from the evidence the schedule
admits: a begun transaction and an issued snapshot are the environment node's state; a ticket is among the
commit timestamps issued (`tickets_issued`, part of `msg_inv`); and a commit the primary told was told in a
reply, because in the slice only the status reply tells one (`slice_inv`, kept along the behaviour).

The `Send` is placed right before its `Handle`. The client's real send was earlier
(`theorem_recv_sent`, §7.6), under the same guard at the client's own state (`client_ok`); the guard is of
facts that stay true, so it also holds where the segment falls, and that is the form proved.

For the hosts: `theorem_exec_tikv_msg_behavior` (`surface/msg_run.rs`, the sequential host's runs) and
`theorem_chosts_tikv_msg_behavior` (`storage/txn/sched_store.rs`, the concurrent host's), each under the
premises of the run theorem on messages (§7.5, §7.7). Scope: the first slice, as those theorems.

**The second half of M6c is not pursued** (decided 2026-12-03: it would buy uniformity only). To instantiate the library's network run theorem
(`ghost_log_run::theorem_run`) as the Raft-family cases do, three things would have to change:

1. the composed state needs a network (the library's `in_net` must be kept by every step without reading
   the invariant), so the instance is a new one over `MsgState`, not `TikvP`'s;
2. the logs must carry the packets: the client's sends and the stores' replies as `Send` records. Replies
   are marks today (`TMark::Replied`), so every reply site of both hosts and the log's certificate change;
3. the environment node's segments are admitted by its contract (`env_admitted`), not by a packet, and
   the client's `Issue` reads several replies where the library's segment consumes one packet.

Items 1 and 2 are a change of the hosts' log format; item 3 is outside what the library's theorem states.
What it would buy is uniformity (one run theorem for all cases); the statement about TiKV's runs is
already the one above.

### 7.16 The run theorem past the first slice (W line, started 2026-12-03)

The run theorems (§5, §7.5, §7.15) are for the first slice: `Prewrite` and `Commit` commands on the classic
path. The specification with messages covers every store action since M4. This line brings the run side
up to it.

**Why the slice's method does not extend.** `run.rs` proves a store segment's evidence true where it falls
because every claimed fact was made by one earlier segment and stays true (`Fact`, `made`, `holds`). The
other actions claim things about several stores at once (every key locked with a minimum, a fallback, a
fence). `msg_spec.rs` proves those from the requests and the replies together (`msg_inv`). So the
induction along the stamps' schedule has to carry `msg_inv`, and the run has to say which requests were
sent and which replies the stores sent.

**W1, the core (done).** `src/protocol/TiKV/msg_stamp.rs`, `theorem_stamp_msg`: the nodes' logs, ordered
by the stamps of the calls that recorded them, form a composed run of the specification (the conclusion of
`theorem_stamp_causal`), for every store action, and `msg_inv` holds along it. A store's segment whose
label answers a request is a `Handle` step, one without evidence a `Local` step, the environment node's
an `Env` step. Before the segment at stamp `sigma` runs, every request sent before `sigma` is in the
network (they are added together, `lemma_bulk`: a behaviour of `msg_spec.rs` up to the order of sends
between two segments). The premises, each of one party:

| Premise | Party | Says |
|---|---|---|
| `rx_sent` | the stores and the network | the request a segment answers (`req_of`) was sent before the segment's stamp |
| `nodes_wide` | each store, on its own log | the store's own check (`handle_local`) holds before a segment with a request; a segment without a request has no evidence |
| `sends_ok` | the clients | a request is sent only on what the client has by then (`send_ok`, which is `can_send` read at the time of the send): the environment node's state after one of its segments stamped no later; replies that stores' segments stamped earlier sent (`told`); its own earlier sends; and a transaction with an async prewrite request is never cancelled |
| `sp_admitted` | the clients | P-GC1 / P-GC2 on the run: a timestamp claimed above the safe point is above it where the segment falls |
| `env_admitted` | the environment node | its segments' claims hold where they fall (as in §5) |

Against the first slice's premises: `evidence_earlier` is replaced by `rx_sent` and `sends_ok`; `slice_run`
is gone (no restriction on the labels, the safe point may advance, async decisions are store segments on
`Req::Decide`); `sp_admitted` is new as a stated premise (the slice had the safe point at its start).

**What the hosts give today** (survey 2026-12-03, of `src/ports/tikv` at `c6641b57`):

| Piece | State in the hosts |
|---|---|
| Commands run | `Host` admits no prewrite (`cmd_ready`): its runs are commits, rollbacks, status checks, resolves, pessimistic locks. `CHost` adds the prewrites (classic, async, one-phase, pessimistic) |
| Labels | built with their evidence fields for all of these (`commit_label`, `prewrite_async_label`, `abort_label`, `fence_label`, `push_label`, `decide_label`, ...); no host path records a GC collection |
| Where non-slice evidence comes from | readiness premises at arrival (`cmd_ready`, `cmd_stable`), which read a ghost copy of the other stores' logs: a premise of the host's caller, not derived from a message |
| The receive record | a segment is tied to the request that it serves only for slice effects (`slice_eff`, `slice_updates`, `seg_served`) |
| Replies | only the commit status and the point read are recorded (`Reply::{Status, Read}`, `reply_matched`, `tx_ok`). A prewrite's answer (with `min_commit_ts`), `CheckTxnStatus`'s, `CheckSecondaryLocks`'s and the pessimistic lock's go out unrecorded |
| The async decision | recorded through a trusted engine hook (`Engine::decide_async`, premise `decide_fresh`), not as a store's step on a request |
| The environment node | hooks for begin, snapshot, issue; none for cancel, the safe point's advance or GC |
| The client model | `client/lock_resolver.rs`, `client/gc_safe_point.rs` are verified on their own premises and not connected to a run theorem |

**Plan.** Each step is one of the premises of W1 discharged by the hosts, for one family of commands.

| Step | Content | State |
|---|---|---|
| W1 | the core, `theorem_stamp_msg` | done 2026-12-03 |
| W2 | W1 on the run records (`surface/wide_run.rs`, `theorem_exec_tikv_wide`): the sends read off the run, `rx_sent` and `sends_ok` from the stores' records, the network and the client's send guard (below) | done 2026-12-03 |
| W3 | the receive record for every segment with a request (`seg_served` without `slice_eff`), so `rx_sent` holds for the rollback, status, resolve, fence, push and pessimistic-lock commands | done 2026-12-03 (below); the concurrent host's two updates that name no hand-in are left to W7 and the reads |
| W4 | `nodes_wide` from the hosts' certificates (the local guard gives `handle_local`, or the label builder does) | done 2026-12-03 (below): the log's certificate holds the store's own check, so the premise is gone from W1 and W2 |
| W5 | reply records for the prewrite answers: `Prewritten`, `PrewrittenAsync{min}`, `PrewrittenAt{cp}`, and a fence's `Fenced` | done 2026-12-03 (below): one record, `Reply::Told`, in both hosts |
| W6 | reply records for `Aborted` (`CheckTxnStatus`) and `Fenced` (`CheckSecondaryLocks`) | done 2026-12-03 (below): `Fenced` by W5's record; `Aborted` by a status segment the hosts record after a status check |
| W7 | the async decision as a store's step on `Req::Decide` in `CHost` (today a trusted hook) | done 2026-12-03 (below): the decision arrives with the commit command that carries it |
| W8 | the assembled run theorems for both hosts; the readiness premises that W3–W7 make redundant removed from the hosts' callers | first half done 2026-12-03 (below): `theorem_hosts_tikv_wide`, `theorem_chosts_tikv_wide`; second half not done, the reason and what it takes are below |
| W9 | the two points found while stating W2: a store's send to itself on its own state (a one-phase commit, a decided primary's commits), and point reads | done 2026-12-03 (below): `own_send` in the specification with messages; a read's request counts as sent when its snapshot was issued |

Not in this line: GC in the hosts (no host path collects), the environment node's cancel and safe-point
hooks, and the client itself (its send guard stays a premise, now `send_ok`).

**W2, on the run records (done).** `src/ports/tikv/surface/wide_run.rs`, `theorem_exec_tikv_wide`: W1's
conclusion for the nodes' runs (`run_model::TRun`: each node's log, what it was handed and what it handed
out at every call boundary), with W1's `rx_sent` and `sends_ok` derived. The send of the request that a
segment answers is placed at the start of the client call that handed the command out. The premises:

| Premise | Party | Says |
|---|---|---|
| `rx_req` | each store | a segment that answers a request was recorded for a command handed in at an earlier call, and the request is one the command asks for (`cmd_asks`) |
| `tx_wide` | each store | a reply handed out says only what a segment of the store's log by then tells (`msg_spec::reps_after`; `out_says` reads a reply record as the specification's replies) |
| `seg_wide` | each store | W1's `nodes_wide`, unchanged (W4) |
| `net_req`, `net_rep` | the network | what is handed in was handed out, in a call that began earlier (as in §7.5) |
| `client_all` | the clients | a command is handed out only when every request it asks for may be sent (`may_send`): `can_send_at` on the client node's own state and the replies it was handed before; for the async decision and the rollback after a fallback, the prewrite acknowledgements it holds (`req_sendable`); and it never cancels a transaction it asks an async prewrite for |
| `env_admitted`, `sp_admitted` | the environment node, the clients | W1's, unchanged |

`cmd_asks` maps a command to the requests of the specification that its segments answer: a prewrite to
`Prewrite` (and `PrewriteAsync`, `Status` for the push of a fallback, when the command allows an async
commit); a commit to `Commit`, `CommitKey` and the `Status` the primary tells after it; a rollback, a
cleanup, a status check and a secondary-lock check to `Status`, `RollbackFenced` and `Rollback`; a resolve
to one or the other by each lock's status; a pessimistic lock to `Lock`.

Two points of the statement that the survey did not foresee:

* **The joint premise.** `client_all` asks for every request a command may stand for. Some commands stand
  for different requests at different store states: a rollback of a primary claims a fence when the
  primary's lock is async, and nothing but the transaction's start when it is classic. A client that holds
  no fence reply cannot promise the first, and need not: the store claims it only in the first state. So
  the theorem is stated on the weaker `backed`: for each segment that answers a request, some command
  handed in earlier asks for it, the client node handed that command out before, and could send that one
  request then. `lemma_backed` derives `backed` from `rx_req`, `net_req` and `client_all`; a run whose
  client is not that strong keeps `backed` as one premise of the store's record, the network and the
  client together (the form `req_ok` had in §5, now in the specification's send guards).
* **A reply the client relies on is read from the record, not from the result.** `has_before` reads the
  reply records (`Out::rep`) the client node was handed. W5 and W6 add the records for the prewrite
  acknowledgements, the abort and the fence; until then `out_says` knows the commit status only, and a
  run in which a client sends on one of the others does not satisfy the client's premise.

**W3, the receive record per request (done).** `rx_req` is now what the hosts record, for every command
and with no premise on what a store is handed.

* `src/ports/tikv/surface/asks.rs`: `cmd_asks` (moved from `wide_run.rs`), `segs_ask(cfg, l0, l1, cmd)`
  (every segment `l1` has past those of `l0` that answers a request answers one `cmd` asks for), and one
  lemma per log builder of the port (27: the commit, rollback, cleanup, status-check, secondary-lock,
  resolve, prewrite, async, fallback, one-phase, pessimistic and resumed builders). A builder appends
  segments by label; `lemma_labels_asked` gives the request of each label function once, and
  `lemma_cmd_covers` what each command asks for.
* `effects.rs::effect_ok` (the contract of a command's effect, both hosts) states `segs_ask` beside the
  first slice's `segs_claim`, unguarded. The four certificate lemmas and the resumed, pessimistic-async
  and one-phase pessimistic ones prove it from the builder lemmas.
* The sequential host: `host_call` names, for a call that changed the history, a command handed in whose
  requests the new segments answer; `lemma_host_rx_req` gives `rx_req` for a run from a fresh store
  (`theorem_host_run` states it too). The lemma that finds the call and the hand-in of a segment
  (`lemma_seg_who`) is now shared by the fact-level and the request-level record.
* The concurrent host: `recv_ok` (a step of the run the atomic invariant holds) has the clause for every
  step that names the hand-in it served; `ghost_ctx_effect` and `ghost_store_decide_for` require it.
  `lemma_chost_rx_req` gives `rx_req` for a run whose updates all name a hand-in (`named_updates`).

The status segment a commit records at its transaction's primary is covered as the `Status` request the
commit asks for. Labels with no request (the pessimistic rollback, the collapse) need nothing.

What W3 does not cover, by construction: the concurrent host has two updates that name no hand-in, a
read's segment and the async decision recorded by the engine's hook. `named_updates` excludes them; they
are point 2 below and W7. (W7 has since given the decision its hand-in. W9 has removed `named_updates`:
an update that names no hand-in is recorded as adding reads' segments alone, and `rx_req` asks nothing
for a read.)

**W4, the store's own check in the certificate (done).** W1 asked each store, as a premise, that before
a segment with a request its own check holds (`msg_spec::handle_local`: the rollback record a prewrite
goes over, a classic lock of the transaction when an async prewrite claims a fallback, the primary lock's
minimum under an async decision), and that a segment with no request carries no evidence. The local guard
does not give these: it mirrors the model's guard, where the fallback and the floor are evidence checked
on the composed state. They are facts of the store's own state all the same, and the port has them where
it certifies the segment. So the certificate holds them:

* `ghost_log.rs`: `own_ok(cfg, i, s, label)` (`handle_local`, and `no_req_ok`: a collapse and a
  pessimistic rollback carry no evidence, a primary's rollback not both grounds, a pessimistic lock no
  decision against). The log protocol's `action_holds` is `local_cert && own_ok`; `local_cert`, the
  local guard and the node's step of §3 are unchanged, so nothing proved about the specification moves.
  `lemma_action_seg` (a certified segment appended) requires `own_ok` at the projection the log has
  reached.
* The port: of the calls of `lemma_action_seg`, all but seven discharge the new premise by the label
  alone. The seven are the ones the check is about: an async prewrite after a fallback, optimistic
  (`segments.rs`, the fallback step's classic lock; the one-phase fallback, `onepc_fb.rs`, the primary's)
  and pessimistic (`pess_async.rs`, `onepc_pfb.rs`: `pa_fb_held`), each from the witness its proof
  already carried; and the async decision (`lemma_decide_composed` already asked for the primary lock's
  minimum). Two client contracts are now stated where they were only used above: an async or a one-phase
  optimistic prewrite is of a transaction that is not pessimistic (`!cfg.pessimistic.contains(t)`; the
  composition lemmas had it).
* `other_step_ok` (another store's step, as this store's host relays it) asks `own_ok` of that step, as
  it asks the local guard.
* `msg_stamp.rs`: `lemma_seg_wide` reads `seg_wide` off `certs_ok`; `wide_premises` and
  `wide_run_premises` no longer have the clause.

**W5, the reply record of a command that told something (done).** The hosts recorded a reply for two
answers only, the primary's commit status and a point read. A prewrite's result is one value for many
keys, and it does not spell what the specification's replies carry: a fallback answers with a minimum
commit timestamp of zero, the conflict point of a pessimistic lock is not in it. So the record does not
restate the result. It says which replies of the specification the step told:

* `surface/store.rs`: `Reply::Told { reps, at }`, a set of the specification's replies and the length of
  the history when the result left. `seg_tells(log, e, p)` (segment `e` of the log tells `p`, by
  `msg_spec::reps_after` on its label and the projection after it; moved here from `wide_run.rs`),
  `told_since(h, log)` (what the segments of `log` past those of `h` tell). `reply_matched` for the new
  record: every reply in `reps` is told by a segment that closed by `at`. `lemma_told_since_matched`: a
  step from `h` to `log` may record `told_since(h, log)`; `lemma_seg_tells_extends` keeps the record
  across later steps. `reply_says` asks nothing more of the value (the reply interface already asks that
  the result is the command's success), and a getter may not hand out such a record (`out_fits`).
* Both hosts: a command that recorded no status reply hands out, with its result, the told record of
  the step (`Host::effect`; `CHost::on_write_finished`, through `ghost_store_reply` as the status reply
  goes). No executable line changed.
* `surface/wide_run.rs`: `out_says` reads the record: the reply says every member of `reps`. With it
  the client's send guard (`may_send`, `has_before`) sees the acknowledgements of a prewrite, async and
  pessimistic, and a fence.

What the record does not cover is W6's `Aborted`: no segment of a rollback tells it (`reps_after` tells
it at an `ObserveStatus` segment of a rolled-back transaction), so the hosts have to record that segment
first.

**W6, `Aborted` and `Fenced` (done).** A fence is told by the `FenceSecondary` segment itself, so W5's
record carries `Fenced`. A rollback is different. In the specification the primary's store tells
`Aborted` when it answers a status request for a rolled-back transaction: the `ObserveStatus` segment
puts the transaction into the store's abort authority (`abort_auth`), and `reps_after` tells the reply
there. The hosts recorded that segment after a commit only. So:

* Both hosts record the status segment after a `CheckTxnStatus` as well (the command of the resolver
  that rolls an expired primary back), under the same lock as the command's effect. Its premises are
  the command's own (`check_ready_log`: the transaction is known, the key is its primary, it began). No
  executable line changed beyond the match that names the transaction.
* `replies.rs`: `lemma_status_observe`, the status segment of any begun transaction at its primary
  (committed, rolled back or neither): the projection moves in the two authorities alone and both only
  grow. `lemma_status_tells_aborted`: when the store then holds the abort authority and no commit for
  the transaction, the segment tells `Aborted`, and it is in the told record of the step that appended
  it.
* The frame under which the other commands stay ready said "the abort authority is as it was". It now
  says "only grows" (`lemma_prim_evidence_kept`, `lemma_stable_decide`, `lemma_store_ok_decide`,
  `ghost_store_decide`, `ghost_store_decide_for`, `lemma_ready_observe`): readiness reads the authority
  positively only.

With this the port's own premise for a secondary's rollback by a resolver (`prim_abort_auth`: the
primary's store holds the abort authority) can be met by a host run. Before, no host step added to
`abort_auth`.

**W7, the async decision on a request (done).** `CHost` recorded an async decision through a hook that
named no hand-in (and that nothing in the port called). TiKV has no decision message: the client of an
async commit takes the maximum of the minima the prewrites told it and sends the commit at that
timestamp, and a resolver does the same with a resolve. That command is what carries the decision to the
primary's store. So:

* `asks.rs`: a commit asks for `Req::Decide{t, cts}` beside its `Commit`, `CommitKey` and `Status`
  (`asks_commit`; a resolve at a commit timestamp reads the same definition).
* `CHost::env_arrive_decided` replaces the hook. Under the engine's lock the commit command crosses the
  receive record (`ghost_store_cross`: its ticket out, no arrival token yet), the decision's segment is
  recorded as served by it (`ghost_store_decide_for`: the segment answers `Req::Decide`, which the
  command asks for), and the command is then admitted on the evidence the decision made
  (`ghost_store_admit`, the stable readiness at the history with the decision). A transaction already
  decided at that timestamp records nothing, as before. The decision's own premises (`decide_fresh`) are
  unchanged; the store's own part of them is in the certificate since W4.
* `named_updates` now excludes one kind of update only, a read's segment. (Removed in W9.)

**W8, the assembled theorems (first half done).**

* `wide_run.rs`: `lemma_matched_tells` (a reply whose record is matched in a log says only what a segment
  of that log tells: a commit status by the `ObserveStatus` segment that closes where the record says, a
  told record by definition). `client_backs`, the client's premise per answered request: a request that a
  store's segment answers could be sent when the client handed out a command that asks for it and that
  reached the store before the segment. It replaces `client_all` in the assembled theorems
  (`lemma_client_all_backs`); `client_all` asks for every request a command may cause, answered or not,
  which no client of a classic commit meets once a commit asks for a decision. `lemma_backed_req`,
  `theorem_exec_tikv_records`: `theorem_exec_tikv_wide` with the joint premise taken apart into the
  stores' `rx_req` and `tx_wide`, the network's `net_req` and the client's `client_backs`.
* `sched_store.rs`: `lemma_chost_tx_wide` (`tx_wide` from the run the atomic invariant holds),
  `cstore_wide_ok` (`cstore_ok` with `named_updates` for `slice_updates`), `theorem_chost_run_wide`,
  and `theorem_chosts_tikv_wide`: `n` concurrent stores and the environment node's run form a composed
  run of the specification with `msg_inv` along it.
* `scheduler.rs`: `theorem_host_run_wide` (no `slice_reqs`), `theorem_hosts_tikv_wide`, the same for
  the sequential hosts.

The premises left in the two theorems are of the other parties: the network (`net_req`, `net_rep`), the
client (`client_backs`), the environment node (`env_admitted`, its certificate) and the safe point's
promise (`sp_admitted`). For the concurrent host there is one scope premise, `named_updates` (no read).
(W9 removed that scope premise and added the client's premise for reads, `client_reads`.)

**W8, second half (not done).** The plan said the readiness premises that W3–W7 make redundant would be
removed from the hosts' callers. They are still there: a command is admitted on `cmd_ready` /
`cmd_stable`, which read a ghost copy of the other stores' logs (`others`) and the environment's. The
wide theorems do not use them. They conclude from the certificates and the records alone, and the
truth of every claimed fact comes from `msg_inv` along the run. But a host run exists only if its caller
met them, because the hosts' own proofs do: every builder lemma certifies its segment through the
composed state (`store_composed`, `run_wf`), and takes the cross-store evidence from the readiness
premise. Removing the premises means proving each segment's local certificate (`local_cert`, `own_ok`)
without the composed state, across `surface/` (the `lemma_*_composed` family and their callers), and
dropping `others` from the engine interface. That is a rewrite of the port's proof layer, not a step of
this line. Until then the two layers stand side by side: the readiness premises are what the host's
caller owes, and the wide theorem shows that a run in which the network and the client keep their
premises is a run of the specification with messages.

**W9, own-state sends and reads (done).** The two points found while stating W2 (kept below as they
were stated) are closed.

*A store's send to itself.* `msg_spec.rs`: `can_send` has one more case, `own_send(cfg, s, m)` at some
store's state `s`. It admits two requests, each on that store's state alone:

| Request | The store's own state | Where the hosts do it |
|---|---|---|
| `Decide{t, ts}` | every key of `t` is locked by `t` at this store with an async minimum at most `ts`, one of them equal to `ts` | a one-phase commit: the async prewrites, the decision and the commits are one call's |
| `CommitKey{t, ts, k}` | the store holds `t`'s commit authority at `ts` (`commit_auth`) | the commits of a one-phase commit; a commit command at a decided transaction's primary, which commits the keys it holds under the store's own decision |

`Send` never said who sends, so nothing else of the specification changes. What had to be proved is
that such a request says what is true (`lemma_own_send`, used by `lemma_send_good` and by the `Send`
case of `theorem_msg_step`): the store's async locks are the system's (each key's home is this store),
so the decision is `async_ready`; an async lock exists only if an async prewrite was requested
(`async_ok`), which gives the transaction begun and not cancelled, and keeps the invariant's "a decision
request is of a transaction with an async prewrite request"; the store's commit authority is the
system's. `msg_spec` 12/0, as before plus the lemma.

`msg_stamp.rs` (W1): a segment's request was sent by a client before the segment's stamp, or the store's
own state before the segment lets the store send it (`seg_own`: `own_send` at the segment's pre-state,
read off the log). The network of the state along the schedule holds, beside the clients' sends, the
requests of that kind of the store segments that ran (`step_reqs`). In the induction
(`lemma_msg_entry`) a segment whose request no client sent is preceded by the store's `Send` step.

`wide_run.rs` (W2, W8): the joint premise per segment is `backed` or `seg_own` (or `read_ready`, below);
the clients' sends are built for the backed segments only. `client_backs` asks nothing for a segment
with `seg_own`: no client has to be able to send the decision of a one-phase commit. The link to the
hosts is two lemmas: the decision hook's fresh premise is the own-state condition
(`lemma_decide_fresh_own`: `decide_fresh` gives `own_send` of `Decide` at the history then), and so is
the store's commit authority (`lemma_authorized_own`). They are not a theorem that every such segment
of a host run has `seg_own`; the run theorem does not need one, since `seg_own` is a condition on the
log, and a segment without it falls back on the client's premise.

*Reads.* A point read is not a `Command`; the hosts' receive record holds commands. Of the two ways
out, the premise of its own was taken, and the hosts record what makes it enough:

* What a read's request says is one fact, that its timestamp is a snapshot the TSO issued
  (`req_facts`). `read_ready(cfg, runs, i, k)`: the environment node recorded a segment, stamped before
  the read's segment, after which the timestamp is among the snapshots. The request counts as sent at
  that segment's stamp (`send_of`). `client_reads` is the client's premise in the assembled theorems:
  every read a store answered was at a snapshot issued before.
* `rx_req` asks nothing for a read's segment.
* The concurrent host: `recv_ok` has a clause for a step that names no hand-in: the segments it adds
  answer no request but a read's (`asks::segs_read`). `ghost_store_decide`, the one update that names
  none and changes the history, requires it; `CHost::read_snap` proves it (`lemma_segs_read_push`).
  So a segment that answers another request was recorded by a step that names a command
  (`lemma_chost_seg_asked`), and `named_updates` is gone from `cstore_wide_ok`: a concurrent run with
  reads among its steps is a wide run.
* The sequential host is as it was: a `host_call` step that changes the history names a command, so
  its run model has no read step. Its theorem takes `client_reads` for uniformity; no segment of such
  a run is a read's.

No receive record for reads was added: who asked for a read is not recorded, and nothing in the
specification depends on it.

The premises left in `theorem_chosts_tikv_wide` and `theorem_hosts_tikv_wide`: the network (`net_req`,
`net_rep`), the client (`client_backs`, `client_reads`), the environment node (`env_admitted`, its
certificate) and the safe point's promise (`sp_admitted`). No scope premise.

**Found while stating W2 (both closed by W9):**

1. *Segments that use an authority made in the same call.* A one-phase commit records the async
   prewrites, the decision and the commits of one transaction in one call; a commit command at a decided
   transaction's primary records `ResolveCommit` under the store's own decision. Their requests
   (`Decide`, `CommitKey`) are sent, in the specification, on replies (`PrewrittenAsync`, `Committed`)
   that no earlier call told. The store has the facts itself (its own locks, its own `commit_auth`). The
   specification's `Send` does not say who sends, so a store that sends to itself on its own state is a
   behaviour of it once `can_send` admits it; that is a change to `msg_spec.rs` (an own-state send), not
   to the hosts. (Closed by W9.)
2. *Reads.* A point read is not a `Command`, and the hosts' receive record holds commands only. A
   `ReadKey` segment's request (`Read`) therefore has no hand-in to be backed by. It needs either a
   receive record for reads in the hosts or a premise of its own (the read's timestamp was issued before
   the read). (Closed by W9, by the premise.)

## 8. Records

| Date | What | Check |
|---|---|---|
| 2026-12-02 | `dist_spec.rs`, this file §1–§6 | module 7/0; gate on `e28bcd6d` green, 10,750/0, 0 trigger notes (logs `~/gate-logs/tikv-dist-spec-e28bcd6d`) |
| 2026-12-02 | M1, M2: `msg_spec.rs` | module 10/0 at the default rlimit, 0 trigger notes; gate on `96c111f7` green, 10,760/0, 0 trigger notes (logs `~/gate-logs/tikv-dist-spec-96c111f7`) |
| 2026-12-02 | M6a: `surface/msg_run.rs` (`can_send_at` in `msg_spec.rs`) | the two modules 14/0 at the default rlimit, 0 trigger notes; negative controls 4/4 fail as they must (`scripts/tikv_msg_negative_controls.sh`: the network's reply premise dropped; the ticket dropped from the send guard; the ticket fact without its "below the floor" form; the client's send guard dropped) |
| 2026-12-02 | M6b: `msgs.rs` (the vocabulary, `req_of`), `ghost_log.rs` (`opener`, `label_compatible`), `theorem_recv_sent` | whole crate 10,767/0 at the default rlimit, 0 trigger notes; negative controls 6/6 fail as they must (two new: the certificate not holding a label to its opener; a `Tick` opener whatever the label) |
| 2026-12-02 | gate on `c95bba3e` (M6a, M6b) | green, 10,769/0, 0 trigger notes (logs `~/gate-logs/tikv-dist-spec-c95bba3e`) |
| 2026-12-02 | CIO-1, CIO-2: the concurrent host — IOMatch at an atomic step (`theorem_chost_step_sent`, `theorem_chost_step`; `coupling.md` §4.51), `theorem_chosts_tikv_msg`, `theorem_chost_recv_sent` | `sched_store` 29/0, `sched_ghost` 40/0, `scheduler` 133/0 at the default rlimit, 0 trigger notes; negative controls 5/5 fail as they must (`scripts/tikv/negative_controls.py cio-*`) |
| 2026-12-03 | gate on `4c416509` (CIO-1, CIO-2) | green, six jobs, 10,774/0, 0 trigger notes (logs `~/gate-logs/tikv-dist-spec-4c416509`) |
| 2026-12-03 | M5-a: `msg_locks.rs` (`locks_kept`, `ticket_good`, `lemma_issue_void`), `Issue` / `IssueVoid` and `Rep::Prewritten` in `msg_spec.rs` | `msg_locks` 6/0, `msg_spec` 11/0, `msg_run` unchanged, at the default rlimit, 0 trigger notes; negative controls 7/7 fail as they must (`scripts/tikv_msg_negative_controls.sh nc2 nc3 m5-partial m5-twice m5-aborted m5-fence m5-escape`: a timestamp issued without every acknowledgement; a second timestamp; the ticket claimed whatever became of the transaction; the locks claimed whatever fence stands; an escape the primary cannot refute) |
| 2026-12-03 | M5-b: `Abandon` (the client's `Cancel`), `Req::PrewriteAsync` apart from `Req::Prewrite`, `async_ok`; the model's `Cancel` guard widened to "begun and not committed" | `msg_locks` 8/0, `msg_spec` 11/0, `safety` 37/0; whole crate 10,783/0 at the default rlimit, 0 trigger notes; audit surface unchanged; negative controls 3/3 fail as they must (`m5b-async`, `m5b-issued`, `m5b-origin`: cancelling after an async prewrite request; cancelling after a timestamp was issued; an async prewrite with no request) |
| 2026-12-03 | M3-a: `Rep::PrewrittenAsync`, `mins_kept`, `Req::Decide` / `async_ready`, `handle_local`, the guard on `Env{Cancel}` | `msg_locks` 14/0, `msg_spec` 11/0 at the default rlimit, 0 trigger notes; negative controls 6/6 fail as they must (`m3-partial`, `m3-max`, `m3-fence`, `m3-cancel`, `m3-floor`, `m3-origin`: a decision without every acknowledgement; a timestamp that is none of the minima; the acknowledgements claimed whatever fence stands; a cancellation after an async prewrite request; no check against the primary lock; a decision by a client that asked for no async prewrite); whole crate 10,789/0, 0 trigger notes |
| 2026-12-03 | M3-b: `acks_kept` (one invariant for both kinds of acknowledgement), `issue_guard` after a fallback, `Rep::Fenced` / `fence_told` / `Req::RollbackFenced` (`AbortPrimary` under a fence) | `msg_locks` 16/0, `msg_spec` 11/0; whole crate 10,791/0 at the default rlimit, 0 trigger notes; audit surface unchanged; negative controls 8/8 fail as they must (`m5-partial`, `m5-fence`, `m3-partial`, `m3-max` on the merged invariant; `m3b-mins`, `m3b-allasync`, `m3b-fence-sp`, `m3b-fence-origin`: a timestamp that does not cover an acknowledged minimum; a TSO timestamp for an all-async transaction; a fence claimed to outlive its collection; a rollback under a fence with no fence reply) |
| 2026-12-03 | gate on `e44194a4` (M5-a, M5-b, M3-a, M3-b) | green, six jobs, 10,791/0, 0 trigger notes (logs `~/gate-logs/tikv-dist-spec-e44194a4`) |
| 2026-12-03 | M3-c, M3-d, M3-e (§7.12): `Rollback` on a `Fenced` reply; prewrites over a rollback record and after a fallback by `handle_local`; `Req::RollbackSync` / `fell_back_told`. Model: `ResolveAbort` also of an uncommitted transaction below the safe point; a prewrite over a rollback record also of a fenced transaction | `safety` and `compose` 81/0, `msg_locks` 19/0, `msg_spec` 11/0; whole crate 10,794/0 at the default rlimit, 0 trigger notes; audit surface unchanged; negative controls 7/7 fail as they must (`m3b-fence-sp`, `m3c-commit`, `m3d-record`, `m3d-fallback`, `m3e-ack`, `m3e-aborted`, `m3e-pess`) |
| 2026-12-03 | `req_of` names the request of the M3 labels (`Decide`, `RollbackFenced`, `RollbackSync`, the prewrites over a rollback record / after a fallback): the hosts' segments open with its `Recv` | whole crate 10,794/0 at the default rlimit, 0 trigger notes; no change to the port |
| 2026-12-03 | M3-f (§7.13): the prewrites of a pessimistic lock on request (`Local` no longer takes them), acknowledged (`PrewrittenAsync`; `Rep::PrewrittenAt` with the conflict point, `held_at`); `async_ok`, `Abandon`, `RollbackSync` without the pessimistic exception | `msg_locks` 20/0, `msg_spec` 11/0; whole crate 10,795/0 at the default rlimit, 0 trigger notes; audit surface unchanged; negative controls 8/8 fail as they must (six re-run on the changed definitions; `m3f-cp`, `m3f-local`: a timestamp not above an acknowledged conflict point; a pessimistic lock prewritten with no request) |
| 2026-12-03 | M4 (§7.14): `ev_ok` of the four collections for a reading of the safe point; the model's `GcDelete` guard widened (the other installed data versions above the `Delete`, not above the safe point); `MFact::SafePoint`, `Req::Gc`; the `Assumed` step removed from `msg_spec.rs` | `model`, `safety`, `compose`, `gc_instance` 106/0 (one composition lemma, `lemma_compose_decide_async`, got its own prover: its minima equality became brittle when `ev_ok` changed); negative controls 3/3 fail as they must (`m4-sp`: a GC request with a safe point not reached; `m4-stale`: the model's old `GcDelete` guard under an old reading; `m5b-origin`, restated: a store handles a request nobody sent) |
| 2026-12-03 | M6c, first half (§7.15): `msg_logs.rs` (`theorem_logs_msg_behavior`), `theorem_exec_tikv_msg_behavior`, `theorem_chosts_tikv_msg_behavior` | `msg_logs` 6/0; whole crate 10,803/0 at the default rlimit, 0 trigger notes; audit surface unchanged; negative control `m6c-told` fails as it must (a told commit not known to be in a reply: the secondary's commit request cannot be sent) |
| 2026-12-03 | gate on `168aeb2f` (M3-c to M3-f, the `req_of` binding, M4, M6c first half) | green, 10,803/0, 0 trigger notes (logs `~/gate-logs/tikv-dist-spec-168aeb2f`) |
| 2026-12-03 | merge gate on `0ccbf295` (`origin/main` merged in: the Qdrant QD16/QD17 line) | green, 10,862/0, 0 trigger notes (logs `~/gate-logs/tikv-dist-spec-merge-0ccbf295`); merged into `main` |
| 2026-12-03 | W1 (§7.16): `msg_stamp.rs`, `theorem_stamp_msg` (the run theorem's core on the specification with messages, every store action); the survey of the hosts and the plan W2–W8 | `msg_stamp` 17/0 at the default rlimit; negative controls 6/6 fail as they must (`w1-rx`, `w1-cancel`, `w1-told`, `w1-sp`, `w1-local`, `w1-late`: a segment whose request nobody sent; an async prewrite of a cancelled transaction; a decision without every acknowledgement; the safe-point promise dropped; the store's own check dropped; a reply from a segment stamped after the send) |
| 2026-12-03 | W2 (§7.16): `surface/wide_run.rs`, `theorem_exec_tikv_wide` (W1 on the run records: `cmd_asks`, `rx_req`, `tx_wide`, `may_send`, the joint premise `backed` and `lemma_backed`) | `wide_run` 15/0 at the default rlimit; negative controls 6/6 fail as they must (`w2-early`, `w2-net`, `w2-client`, `w2-tx`, `w2-cancel`, `w2-got`: the command handed in after the segment's call; handed out after it was handed in; the client's send guard dropped; the store's send record dropped; an async prewrite of a transaction the client cancels; a reply handed to the client after its send) |
| 2026-12-03 | W3 (§7.16): `surface/asks.rs` (`segs_ask`, one lemma per log builder), `effect_ok` per request, `host_call` / `recv_ok` per request, `lemma_host_rx_req`, `lemma_chost_rx_req` (`rx_req` from both hosts' runs, every command) | `asks`, `effects`, `resumed`, `pess_async`, `onepc_pess_host` 86/0; `scheduler`, `sched_ghost`, `sched_store`, `replies`, `wide_run` 226/0, at the default rlimit; negative controls 6/6 fail as they must (`w3-cmd`, `w3-push`, `w3-effect`, `w3-recv`, `w3-named`, `w3-call`: a commit that does not ask for its keys' commits; a segment appended whatever its label; the concurrent effect step without the clause; the concurrent run's step record without it; a run with updates that name no hand-in; the sequential call contract without it) |
| 2026-12-03 | W4 (§7.16): `ghost_log.rs` `own_ok` in the log protocol's `action_holds` (the store's own check and no evidence without a request), `lemma_action_seg` requires it; the seven port sites that needed proof; `msg_stamp::lemma_seg_wide`; the store premise removed from `wide_premises` and `wide_run_premises` | `ghost_log`, `t0_instance`, `dist_spec`, `run`, `msg_logs`, `compose` 100/0 and `msg_stamp` 17/0; the port modules that certify segments or use the changed premises (`segments`, `onepc`, `onepc_fb`, `onepc_pfb`, `onepc_pess`, `pess_async`, `mem_table`, `resumed`, `abort`, `replies`, `store`, `drivers`, `effects`, `compose_bridge`, `wide_run`) 0 errors, at the default rlimit; negative controls 5/5 fail as they must (`w4-cert`, `w4-noreq`, `w4-witness`, `w4-decide`, and `w1-local` again: the certificate without the own check; a collapse or pessimistic rollback with evidence; a fallback claimed with no classic lock at the store; a decision whatever the primary lock's minimum; `seg_wide` without the own check) |
| 2026-12-03 | W5 (§7.16): `Reply::Told` (the replies a step's segments told, `told_since`, matched by `lemma_told_since_matched`), recorded by both hosts for every command that recorded no status reply; `out_says` reads it | `store`, `wide_run`, `run_model`, `replies`, `msg_run` 60/0; `scheduler`, `sched_ghost`, `sched_store` 208/0, at the default rlimit; negative controls 3/3 fail as they must (`w5-told`, `w5-ext`, `w5-host`: a record that lists every reply as told; a record kept across later steps with no argument; the concurrent host handing out a record it did not match) |
| 2026-12-03 | gate on `2427bf44` (W1 to W4) | 10,933/0; two findings, both fixed in the W6 commit: one trigger note (`msg_stamp.rs`, `lemma_env_mono`, now annotated) and the TiKV audit index not regenerated for `own_ok`, `no_req_ok` (instance) and `handle_local` (spec); the other five jobs pass (logs `~/gate-logs/tikv-run-wide-2427bf44`) |
| 2026-12-03 | W6 (§7.16): the status segment after a `CheckTxnStatus` in both hosts (`lemma_status_observe`, `lemma_status_tells_aborted`); the abort authority's frame from "as it was" to "only grows"; TiKV audit index regenerated | `replies`, `compose_bridge`, `ready`, `sched_store`, `sched_ghost` 158/0; `scheduler` 136/0; `replies` with `msg_stamp` 23/0, at the default rlimit; negative controls 3/3 fail as they must (`w6-begun`, `w6-aborted`, `w6-host`: the status segment of a transaction that never began; a status segment said to tell a rollback beside a commit authority; the hosts recording the segment with no certificate) |
| 2026-12-03 | W7 (§7.16): a commit asks for the decision (`asks_commit`); `CHost::env_arrive_decided` in place of the decision hook (`ghost_store_cross`, `ghost_store_decide_for`, `ghost_store_admit`) | `asks`, `wide_run`, `sched_store`, `sched_ghost` 123/0; `scheduler` 136/0, at the default rlimit; negative controls 3/3 fail as they must (`w7-ask`, `w7-admit`, `w7-cross`: a commit that does not ask for the decision; a crossed request admitted with no readiness; a ticket that names another place of the receive record) |
| 2026-12-03 | W8 first half (§7.16): `lemma_matched_tells`, `client_backs`, `theorem_exec_tikv_records`; `theorem_chosts_tikv_wide` (`lemma_chost_tx_wide`, `cstore_wide_ok`), `theorem_hosts_tikv_wide` (`theorem_host_run_wide`) | `wide_run` and `sched_store` 0 errors (`sched_store` 37/0 after one proof fix), `scheduler` 0 errors, at the default rlimit; negative controls 4/4 fail as they must (`w8-match`, `w8-client`, `w8-named`, `w8-fresh`: a reply with no record in the log; the client's premise dropped; a concurrent run with an unnamed update; a sequential run not from a fresh store). Second half (the readiness premises removed from the hosts' callers) not done, see §7.16 |
| 2026-12-03 | gate on `33e19690` (W1 to W8 first half) | 10,950/0, 0 trigger notes, audit index matches; one failure, the regression harness's recorded trace lacked the status segment W6 adds after a status check (re-recorded in `c5d21c74`); an earlier run on `ae7a30ba` failed the I/O boundary lint (`ghost_store_cross` not registered; fixed in `c3c59787`) (logs `~/gate-logs/tikv-run-wide-33e19690`) |
| 2026-12-03 | gate on `c5d21c74` | green, 10,950/0, 0 trigger notes (logs `~/gate-logs/tikv-run-wide-c5d21c74`) |
| 2026-12-03 | W9 (§7.16): `msg_spec::own_send` (a store's send to itself: the decision over its own async locks, a key's commit under its own commit authority; `lemma_own_send`); `msg_stamp` `seg_own`, `step_reqs`; `wide_run` `read_ready`, `client_reads`, `rx_req` without reads, `lemma_decide_fresh_own`, `lemma_authorized_own`; the concurrent host's record for an update that names no command (`asks::segs_read`, `recv_ok`), `named_updates` removed | `msg_spec` 12/0; `msg_stamp`, `msg_logs` 24/0; `scheduler`, `wide_run` 159/0; `asks`, `sched_ghost` 0 errors; `sched_store` 37/0 after `theorem_chost_recv_sent` got `rlimit(40)` (it ran out at the default in the module run, passed alone); 0 trigger notes; audit index matches; negative controls 10/10 fail as they must (eight new `w9-*`, `w3-recv`, `w8-client`; `w3-named` and `w8-named` removed with the premise) |
| 2026-12-04 | gate on `c4a93729` (W9) | green, six jobs, 10,955/0, 0 trigger notes (logs `~/gate-logs/tikv-run-wide-c4a93729`) |
