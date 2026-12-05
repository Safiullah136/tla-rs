# TiKV (the transaction layer): what the theorems rest on

The trusted computing base and the external contracts of the TiKV case, in one place, with sizes. The other
documents hold the detail and stay the authority for it: [`audit-surface.md`](audit-surface.md) (generated: every
definition, with its lines), [`host-contract.md`](host-contract.md) (what the port takes from its host, by
component), [`gate.md`](gate.md) (the scope, one row per clause), [`dist-spec.md`](dist-spec.md) (the
specification per node and with messages), and the manifest `src/ports/tikv/surface/trusted.txt` (every item the
verifier takes on faith, checked both ways by the lint job).

Counts are from the tree at `c6641b57` (2026-12-05). Items are manifest items unless a count is written
items / lines, which is from the VIR dump. The list of external contracts comes from reading. §5 says which is
which.

## 1. The claim and the three things under it

TiKV has two hosts around the same verified commands: the sequential `Host` and the concurrent `CHost` (latches,
the scheduler's slots and pool behind locks, worker threads). Each has a theorem for one store and a theorem for a
run of several stores.

| Theorem | Runs it covers | Conclusion |
|---|---|---|
| `theorem_host` with `theorem_run` (`scheduler.rs`, `surface/drivers.rs`) | one store under the sequential host, every command of the gate, any schedule of the host's steps | the store's history, composed with the environment's log and the other stores' logs it was told, is a behaviour of the transaction model, and the model's safety invariant holds at every state |
| the atomic invariant of `CHost` (`st_run_ok`, `storage/txn/sched_store.rs`) with `theorem_run` | the same, under the concurrent host, at every instant | as above |
| `theorem_host_run` (`scheduler.rs`) with `theorem_exec_tikv_msg_behavior` (`surface/msg_run.rs`) | `n` stores under the sequential host and the client node, from fresh stores, with the requests and replies that really crossed; the first slice | the stores' and the client node's logs have a schedule along which they are a behaviour of the specification with messages (`msg_spec.rs`): every store step the `Send` of a request and its `Handle` |
| `theorem_chosts_tikv_msg_behavior` (`sched_store.rs`) | the same, under the concurrent host | as above |

For the sequential host the last step is in two statements: `theorem_host_run` gives what a store's run records
from the host's step contracts, and `theorem_exec_tikv_msg_behavior` takes that as its premise. They are not joined
in one theorem (`theorem_hosts_tikv` joins them for the form without messages).

The claim is refinement: every run of the stores has a legal run of the specification, the one the ghost
histories replay, and the model's safety invariant holds at every state of that run. The invariant is a statement
about the specification's run, not about the bytes in the engine. Safety only: nothing here says a request is
answered.

The two families differ in what stands for the rest of the system:

- **One store.** The TSO, the client's decisions and the other stores' steps reach the store as ghost events,
  each with a premise (§3, D4 to D11). The claim covers every command of the gate.
- **A run of stores.** The requests are the ones the client node handed out and the replies the ones the stores
  handed out; what a request claims is derived from the run, not assumed per request. Proved for the first
  slice only: classic prewrites, commits, the primary's status reply and point reads (`slice_run`). The other
  commands have the one-store theorem only. A wider slice exists on branch `tikv-run-wide`, not in this tree.

What the specification observes of a store is two kinds of reply: the primary's commit status and a point read's
value (`Reply`, `surface/store.rs`). Every other answer (a prewrite's, an error) is compared with nothing.

What "safety" means is the model's invariant `inv` (`src/protocol/TiKV/safety.rs`, `theorem_safety`,
`theorem_no_reversal`). That definition is the statement of the claim and is to be read as such. The rest of the
specification is not trusted: its safety is proved, the specification per node and the one with messages are
proved to refine it (`theorem_dist_refines`, `theorem_msg_refines`), and the code is proved to follow it.

The claim is about the port: the code in `src/ports/tikv/`. That the port behaves as upstream TiKV is not part of
the claim and nothing here trusts it; the evidence is separate (`port-audit.md`, the harness, the end-to-end
runs of `perf.md`).

| | What it is | Who answers for it | If it is wrong |
|---|---|---|---|
| **Trusted computing base** (§2) | statements nobody checks mechanically: the tools, the library, how requests and replies are read, the contracts written for unverified code, facts assumed inside verified code | us | the theorem may be false of the running code, and nothing reports it |
| **External contracts** (§3) | premises about components outside the verified code: the client, PD, the engine, the network | whoever owns the component | the theorem does not apply to that deployment; the verified code is not at fault |
| **Scope** (§4) | executions the theorems do not speak about | nobody: it is a limit, not an assumption | nothing is claimed there |

## 2. Trusted computing base

| # | Item | Size | How it is checked |
|---|---|---|---|
| T1 | The tools: Verus, Z3, rustc, and the axioms of Verus's standard library | not ours | not by us |
| T2 | The common library's visible definitions (contracts, log rules, the composition and run statements) | 102 / 483 (the count of the raft-rs index) | read once, shared by the cases |
| T3 | The readings of requests and replies: what a request claims, and which replies the specification observes | 30 / 190 | read per case; this is the bridge from real I/O to the model |
| T4 | Platform contracts: the codec, the engine's key order, the key hash, std operations Verus has no contract for | 82 items | each states library behaviour; listed in the manifest |
| T5 | Functions of TiKV whose body is not verified | 92 items | listed in the manifest; by group below |
| T6 | Facts assumed inside verified code | 5 | read; each is named below with what it rests on |

T4 and T5 together are 174 of the manifest's 337 items. The rest of the manifest: 30 items are the engine's
cursor and snapshot contracts (an external contract, D3); 1 is the client's premise of D9; 59 mark features
excluded at the signature level (scope, §4); 68 carry no claim (type shells, labels, metrics, clocks read either
way, arms proved unreachable); and 5 are T6's (two of its facts are contracts of the `Engine` trait as well). In the VIR dump the functions with an `external_body` are 213 / 508 over all of
these groups.

**T3.** The run theorems compare what really crossed with the specification's messages. Only the definitions
that comparison goes through are trusted:

| Part | Definitions / lines | What is in it |
|---|---|---|
| requests | 5 / 48 | `cmd_facts` (the facts a commit or a prewrite carries: begun, ticket, the primary's commit), `cmd_reqs`, `cmd_ts_pos`, `slice_eff`, `ticketed` |
| the request a store's step answers | 1 / 30 | `req_of` (`protocol/TiKV/msgs.rs`): a label's request, which the history's `Recv` record must hold |
| replies | 24 / 112 | `Reply`'s reading: `reply_matched` (a status reply has its `ObserveStatus` record, a read reply its `ReadKey` record), `reply_says` and `out_fits` (the result handed to the client is the one recorded), `read_out` and `read_value_ok` (the value is the newest version's at or below the timestamp), with the view accessors they use |

Five codec functions these go through (`kid`, `dec_key`, `lock_of`, `write_of`, `with_ts`) are counted in T4.

Not in the TCB: the invariant that ties a store's history to the engine's content (`store_inv`, the Couple,
`view_ok`; the index's `coupling`, 70 / 323). The claim is about the specification's run and reads the real
system through requests and replies only. A wrong tie makes the proof fail, or leaves a proof whose conclusion
still holds. What the engine's content is taken to be is part of the engine's contract (D3).

**T4 by group.**

| Group | Items | What it says |
|---|---|---|
| the codec (C1) | 50 | the key encoding is injective and order-preserving; the timestamp suffix's append, decode and truncate invert each other; `Lock` and `Write` parse back what `to_bytes` wrote, within the stated byte lengths |
| the engine's key order | 4 | `least_ge`, `least_gt` and their axioms |
| the key hash of the latches | 2 | farmhash, used for equality of equal keys only |
| std and vstd gaps | 26 | `cmp::max`, `mem::take`, `to_vec`, `clone`, sort and dedup helpers, `TimeStamp` as a hash-table key (an `assume` vstd asks for) |

**T5 by group.**

| Group | Items | What it is |
|---|---|---|
| the concurrency manager (`shims/concurrency_manager.rs`) | 16 | the key and slot locks, `max_ts` read under the slot, a memory lock published, a read's check, the `update_max_ts_*` bumps, and the fence argument `lemma_fence` |
| error kinds | 31 | the blanket `From` conversions and the error builders: each yields one fixed kind, never `NotInShrinkMode` or `CommitTsTooLarge` |
| the scheduler's, pool's and latches' shims | 21 | the constructor's fields, the callbacks, the pool's futures, the task dispatch, the slots' mutex, the status cache's insert |
| MVCC helpers | 19 | the snapshot reader's value readers and cursor builders, `has_data_in_range`, `put_pessimistic_lock`'s append, the sort by key |
| `Send` / `Sync` claims | 5 | two of the port, three upstream's own |

**T6, one by one.** Each is a statement the verified code uses and no proof here establishes.

| Fact | Where | What it rests on |
|---|---|---|
| The manager's fence over reads: an async prewrite's minimum is above every read recorded at its keys | `Engine::fenced` | the concurrency manager's argument (T5's `lemma_fence`): a read pushes `max_ts` before its snapshot, a lock's minimum is above the `max_ts` it read |
| The manager's fence over protected rollbacks: no protected rollback at or above an async record's minimum | `Engine::rb_fenced`, `premise_pess_async_rb`, `premise_pess_1pc_rb` | the same argument for `Cleanup`, `CheckTxnStatus`, `CheckSecondaryLocks`, which push `max_ts` before writing. A ghost `max_ts` through the three commands would prove it; left as a contract by decision (2026-10-31) |
| No rollback record at a one-phase commit's timestamp on a converted key | `premise_pess_1pc_fresh` | TiKV's own comment ("transactions committed with 1PC should be impossible to overwrite rollback records"). The pessimistic prewrite skips the check that would secure it: finding T-6 |
| No unprotected rollback record at a commit's timestamp where the commit writes, for a commit at an async decision and a resolver's commit | the third conjunct of `view_premise`, assumed in `CHost::run_next`; part of `Host::run_next`'s precondition | TiKV overwrites such a record. Harmless under D9, but outside the specification as it stands (`host-contract.md` §3.w) |
| The cid allocator does not reach `u64::MAX` | `gen_id` (an `assume`) | 2^64 commands; upstream wraps silently |

The first three are about TiKV's own unverified code (the concurrency manager), which is why they are here and
not in §3. If one fails, the fault is in TiKV or in our model of it, not in a client.

## 3. External contracts

An external contract is something the verified store cannot check and somebody else must keep: the client
(TiDB, client-go), PD, the storage engine with raftstore under it, the network. There are twelve.

| # | Duty | Owed by | Formal statement |
|---|---|---|---|
| D1 | Build the host over a store that meets the invariant and change it only through the host's steps | TiKV's server layer | `run_ok(&e)`, `onepc_prims_ok` on `Host::new` and `CHost::new`; `host_run`, `host_fresh`, `timing_ok` (P1); `crun_ok` for the concurrent host |
| D2 | One cluster: every key of every transaction is hosted by one store, each store knows its index, and a request reaches the store that hosts its keys | deployment; PD and raftstore (routing) | `tcfg_ok`; `mine`, `keys_hosted`, `muts_hosted` in the requests' static premises |
| D3 | The engine: a snapshot reads the applied state, a write applies its batch atomically or is refused with nothing written, the cursor seeks in key order | the storage engine, raftstore | the `Engine` and `Snapshot` traits (`surface/store.rs`, `storage/kv/mod.rs`); the cursor's contract (`storage/kv/cursor.rs`) |
| D4 | Timestamps: positive, strictly increasing; a read's timestamp is one the TSO issued | PD (the TSO) | `env_begin`, `env_snapshot_ts`, `env_issue_commit` (`ts > clock`); `snapshotted` on `read_snap` |
| D5 | The GC safe point stays below the start timestamp of every transaction still acting and below every read still served | the client and its GC worker (TiDB) | `t > safe_point` on `env_begin` and `env_snapshot_ts`; in the specification the guards of the actions (`t > safe_point`), `sp_promise`, and `AdvanceSafePoint`'s guard |
| D6 | The shape of a request: keys encoded and pairwise distinct, a TTL below 2^63, the request names its transaction's primary, its kind matches the transaction's, its floor is the transaction's | the client | the `*_static` premises of `cmd_stable` (`surface/ready.rs`) |
| D7 | The commit side: a commit timestamp is asked for only once every key of the transaction is locked; a secondary is committed only after the primary's reply; an async decision is the maximum of the prewrite replies | the client | `issue_premises`, `pess_issue_ok`; `commit_evidence`, `prim_authorized`; `decide_fresh` |
| D8 | The abort side: a rollback follows a decision against the transaction or its cancellation; a resolver carries the status it read at the primary, or a fence; the client's own `Cleanup` and `Rollback` act on classic locks | the client, the resolvers | `abort_evidence`, `abort_evidence_keys`, `resolver_abort_evidence_keys`, `resolve_evidence`; `cmd_classic` |
| D9 | The client does not commit a transaction it rolled back, and does not give up a one-phase transaction whose request may still run | the client | `premise_not_given_up`; `!cancelled` in `cmd_stable`, and no cancel event in the hosts |
| D10 | A resumed pessimistic acquire holds one woken waiter's own request per key | TiKV's lock-wait queues | `res_static`, `res_begun` (`surface/resumed.rs`) |
| D11 | Arithmetic room: a batch fits the byte counter, timestamps stay below `u64::MAX` | the client (request sizes) | `cmd_view_bounds`; `ts < u64::MAX` on `read_snap`; `id_alloc + 2 < u64::MAX` on `Host::arrive` |
| D12 | Messages: a request handed to a store was handed out by the client before, a reply handed to the client was handed out by a store before; another store's step is told as that store recorded it | the network; raftstore (the relay) | `net_req`, `net_rep` (the run theorems); `other_step_ok` (the one-store theorems) |

The list was made on 2026-12-05 by reading four sources: the `requires` of the hosts' public steps (`Host`: `new`,
`arrive`, `run_next`, `effect`, `deadline`; `CHost`: `new`, `env_arrive`, `env_begin`, `env_snapshot_ts`,
`env_issue_commit`, `env_decide_async`, `env_other_step`, `read_snap`, `read_get`, `arrive`, `run_next`, `effect`,
`deadline`), the contracts of the `Engine` and `Snapshot` traits, the premises of the run theorems and their
unfoldings, and `host-contract.md` §1 to §4. Every clause falls under one row, with these exceptions, which are
not contracts:

- **`host_inv` and `wf`**, required by every step, are the hosts' own invariants: the constructor establishes
  them and every step restores them. They hold as long as D1 does.
- **The facts of T6**, which are about TiKV's own code.
- **Two restrictions of the sequential host alone**: two live commands act for different transactions
  (`txns_disjoint`), and a commit carries the TSO's ticket, not an async decision (`cmd_ticketed`). They narrow
  what `Host` covers; `CHost` has neither.
- **`slice_run` and `slice_reqs`** say which runs the run theorems cover (§4).
- **`extra_op == Noop`** on `effect` and the feature switch (`!features_enabled()`) are configuration inside
  the scope (§4).

Which theorem needs which. The one-store theorems take D4 to D9 as a premise at each event: the client's and
the TSO's actions are ghost events of the environment's log, and each request's evidence is asked when it
arrives. In the run theorems, for the first slice, the same duties are stated once about the client node's own
run (`client_ok`: it hands out a request only when the specification with messages lets it be sent;
`env_admitted` and the certificate of its log: its own claims hold where they fall), and that a request's
evidence is true when the store acts on it is then proved (`lemma_req_ok`, `theorem_stamp_causal`). D10 matters
only to hosts that wake lock waiters. D12's first half is for the run theorems, its second half for the
one-store theorems.

**Where the specification and the hosts state a duty differently.** A duty can be stated at three levels: the
transaction model's guards, the specification with messages, and the hosts' premises. They do not always
coincide; checked duty by duty on 2026-12-05:

| Duty | The specification | The hosts |
|---|---|---|
| D5 | the full promise: the actions' guards, `AdvanceSafePoint`'s guard, `sp_promise` | only where a transaction begins and a read starts: no host event advances the safe point |
| D7, the commit timestamp | with messages it is derived, not assumed: the client issues once every prewrite is acknowledged (`Issue`), and "every key still locked, or the transaction is settled" is an invariant of the replies (`acks_kept`); the same for an async decision (`Decide`) | a premise: `issue_premises`, `decide_fresh`; in the run theorems `env_admitted` |
| D7, a replaced ticket | `IssueCommit` may replace a ticket that fell below the transaction's floor | not covered: a ticket is issued once (`!tickets.contains(t)`) |
| D8, the resolver | derived in the client model (`theorem_resolver_evidence`) | a premise at arrival |
| D8, D9, the cancellation | `Cancel` is an action; with messages the client's rule is two-sided (no async prewrite after a cancellation, no cancellation after one: `abandon_guard`) | no host event cancels. `abort_evidence` reads the cancelled set, which no step of a host extends |
| D3, reads past a lock | `AuthorizeBypass`, `ReadThrough` | not covered (§4) |

For the other duties (D1, D2, D4, D6, D10, D11, D12) the hosts' premise is the only statement, or the same as
the specification's guard. In the rows above where the hosts state less, the proof about the code covers less
than the specification's proof; where the specification derives what the hosts assume, the premise could be
discharged and is not yet.

The rest of this section says, for each duty, what it asks and where the code states it.

**D1. Drive a store only through the host's steps.** The host is built over an engine whose history, view and
composed run already meet the invariant (`run_ok(&e)`; `onepc_prims_ok`: no one-phase transaction holds its
primary with a minimum); the run theorems ask for a fresh store (`host_fresh`, `hist[0].log == 0`). After that
every change is one step of the host. For the sequential host the calls of one store do not overlap
(`timing_ok`, P1). The concurrent host needs no such premise of its callers: its steps are atomic sections under
the engine's lock, and the run theorem asks only that the instants of those sections are ordered as they
happened (`timing_ok` on the run the atomic invariant holds). The environment's events of `CHost` (`env_*`) are
called with the engine's cell in hand; who may call them is not enforced by the types.

**D2. One cluster.** Every key a transaction may write or lock is hosted by exactly one store of the
configuration (`tcfg_ok`), every store is built at its index, and a request arrives at the store that hosts its
keys (`mine`, `keys_hosted`, `muts_hosted`). The configuration, with the map from keys to stores and each
transaction's key set, is ghost state: no run-time check sees it. Region splits, merges and leader changes are
outside (§4).

**D3. The engine.** The `Engine` trait (30 methods) and the `Snapshot` trait (9) are implemented by the host;
their `ensures` are assumed of every implementation. What they promise:

| Methods | Promise |
|---|---|
| `snapshot`, `read_snapshot`; `Snapshot::get`, `get_cf`, `get_cf_opt` | a snapshot reads the engine's current view (`mvcc_view`: the three column families as maps); the in-memory lock table it carries holds pessimistic locks only (`mem_ok`) |
| `write`, `write_held`, `try_write_in_memory` | the view after is the view before with the batch applied (`view_after`), atomically; the history handed in with the batch becomes the store's |
| `proposal_refused` | a refused proposal reports a determined error and changes nothing |
| `lose_mem_locks`, `mem_seq`, `table_facts` | the in-memory lock table can be lost as a whole; its keys are distinct, hosted here and hold pessimistic locks |
| `fresh_tokens`, `agree`, `toks_id` | the latches' ownership tokens read the engine's current slices |
| `begin`, `snapshot_ts`, `issue_commit`, `decide_async`, `observe`, `other_step`, `complete`, `applied` | the ghost bookkeeping: the environment's log and the other stores' logs gain exactly the event told |
| `fenced`, `rb_fenced` | T6, not the engine's own promise |
| the cursor (`storage/kv/cursor.rs`, 29 manifest items) and `snapshot_clone` | a seek lands on the least key at or above the target, `next` on the least key above; a snapshot's clone reads the same state |

The engine holds the store's ghost history and returns it as given: the trait is where the history lives.
Durability across a restart is outside (§4).

Two clauses of this contract are known not to hold of TiKV as it is (`host-contract.md` §1, rows PL-8a and
PL-8b, kept as stated by decision on 2026-11-02): the in-memory lock table holds a key only where CF_LOCK has
no lock (TiKV puts a re-lock in the table over the transaction's own older lock), and a write through Raft that
touches CF_LOCK at a key drops the key's table entry (TiKV does so for `Put` and `Delete` only: finding T-5).
A deployment with in-memory pessimistic locks on, which is TiKV's default, does not meet D3 on these paths.

**D4. Timestamps.** The TSO's timestamps are positive and strictly increasing (`ts > clock` on `env_begin`,
`env_snapshot_ts`, `env_issue_commit`), so a commit timestamp is never a begun transaction's start. A read's
timestamp is one the TSO issued (`snapshotted`).

**D5. The GC safe point stays below what is live.** No transaction at or below the safe point prewrites, decides
an abort or fences, and no read at or below it is served (P-GC1, P-GC2 of `gc.md` §4); the safe point never
decreases and passes no standing lock (P-GC3, P-GC4: the GC worker resolves before it publishes). The
specification states all four: the actions' guards read `t > safe_point`, `AdvanceSafePoint` asks that every
lock is above the new value, and in the specification with messages the timing half is the guard `sp_promise`
(the safe point can advance after a request was sent, so no message can carry it). The hosts state less,
because no event of theirs advances the safe point (§4): a transaction begins and a read takes its snapshot
above it (`env_begin`, `env_snapshot_ts`), and it stays where it was. TiDB's lease lapse violates P-GC1
(finding T-1).

**D6. The shape of a request.** Keys are encoded and pairwise distinct; mutations are plain; a lock's TTL is
below 2^63; `for_update_ts >= start_ts`; `lock_ts < commit_ts`. A prewrite's and an acquire's `primary` is the
transaction's primary, as is the key of a check or a cleanup. A request's kind matches its transaction
(optimistic, pessimistic, async, one-phase); a one-phase request carries the whole transaction. A prewrite's
`min_commit_ts` is the transaction's floor and an acquire's is at most that. All static: the `*_static`
premises under `cmd_stable`, checked at arrival against the ghost configuration.

**D7. The commit side.** The client asks the TSO for a commit timestamp only when every key of the transaction
is locked by it and none of its locks is an async one (`issue_premises`; for a pessimistic transaction also no
pessimistic lock left and the timestamp above the conflict points, `pess_issue_ok`). It commits a secondary only
after the primary's reply (`commit_evidence`, `prim_authorized`). An async commit is decided at the maximum of
the minima the prewrite replies reported, for a transaction neither committed nor cancelled (`decide_fresh`).

**D8. The abort side.** A client's rollback of a key follows a decision against the transaction (the primary's
abort, observed) or the client's own cancellation (`abort_evidence`, `abort_evidence_keys`). A resolver rolls
back with the abort authority or a fence, and commits only with the commit status it read at the primary
(`resolver_abort_evidence_keys`, `resolve_evidence`, `lite_static`, `resolve_static`). The resolver's half is a
theorem of the client model (`client/lock_resolver.rs`, `theorem_resolver_evidence`); the port still takes it as
a premise. The client's own `Cleanup` and `Rollback` act on classic locks, and `force_sync_commit` is set only
after the client's own fallback (`cmd_classic`).

**D9. No commit after giving up.** The client does not commit a transaction after its own rollback of it, and a
resolver commits only on a commit status (`premise_not_given_up`, read at the effect of a commit, a resolver's
commit and a one-phase write). TiKV states it of `BatchRollback`, whose record is unprotected for that reason.
And a client does not give up a one-phase transaction whose request may still execute: the hosts have no cancel
event, and a one-phase request's readiness reads `!cancelled`. client-go violated the second (finding T-2,
fixed upstream).

**D10. Resumed acquires.** When the lock-wait queues wake waiters into an `AcquirePessimisticLockResumed`, each
item is one woken waiter's own request, the items' keys are distinct, and each item's transaction began
(`res_static`, `res_begun`). Who waits and when a waiter is woken is liveness and is not claimed. TiKV breaks
the distinct-keys half for shared-lock waiters in force-lock mode (finding T-7); shared locks are outside the
scope.

**D11. Arithmetic room.** A command's batch fits the byte counter at the view it snapshots (`cmd_view_bounds`:
a status check's pushed record, a rollback's mark; the commit's and prewrite's key costs are in D6's static
premises); a read's timestamp is below `u64::MAX`; the sequential host's cid allocator has room. `Host` states
the view bound as `run_next`'s precondition; `CHost` cannot ask its callers about a view other threads change,
and assumes it where the view is read (the first conjunct of `view_premise`).

**D12. Messages.** For the run theorems: every request handed to a store was handed out by the client node in
a call that began before (`net_req`), and every reply handed to the client node was handed out by a store in a
call that began before (`net_rep`). Loss, duplication and reordering are allowed. For the one-store theorems:
a step of another store told to this one is a supported action that store took, with its guard and evidence at
the composed run (`other_step_ok`); each store's own proof establishes that of its steps, the relay is trusted.

## 4. Scope

Not assumptions: places the theorems do not reach. [`gate.md`](gate.md) has one row per clause and
`host-contract.md` the rows by component; the index's `scope` category is 52 / 237, and 59 manifest items mark
excluded features at the signature level. In short:

- The run theorems cover the first slice only (classic prewrite and commit, the status reply, point reads); the
  one-store theorems cover the gate's commands, with the rest of the system as premises.
- Features off: shared locks, pipelined DML, last-change hints (the feature switch), data assertions, old
  values (`extra_op`), read-committed and stale reads, bypass and access locks.
- Lock waiting and wake-up beyond D10; the pipelined-locking path; the read phase of a multi-phase resolve.
- Garbage collection in the hosts: the specification has the safe point's advance and the four collections,
  proved safe; neither host has an event that advances the safe point or collects, so D5 is asked of a run
  only where a transaction begins and a read starts.
- The client's cancellation as a host event, and a commit timestamp issued a second time.
- Leader changes, region splits and merges, restarts, undetermined write results.
- A step-down that drops the in-memory lock table is modelled between steps of the sequential host only.
- No liveness.

## 5. Where the numbers come from

Generated:

- The index's categories quoted here (`coupling` 70 / 323, `scope` 52 / 237, the 213 / 508 `external_body`
  functions): `docs/ghost-log/tikv/audit-surface.md`. Its roots are the one-store theorems and the certificates;
  the run theorems are not among them yet.
- D3's method counts: the index's "Host contracts" table.

Computed for this document, not part of a checked-in tool on this branch:

- T4, T5 and the split of the manifest's 337 items: `scripts/locality/trust_tikv.py` of branch `paper-numbers`
  (the classification of 2026-11-01), run on this tree's manifest. It groups by file, name and stated reason;
  items added since November fall where its rules put them and were not re-read one by one.
- T3: the definitions reachable in the VIR dump from `cmd_facts`, `cmd_reqs`, `cmd_ts_pos`, `slice_eff` and
  from `reply_matched`, `reply_says`, `out_fits`, `out_rec`, `io_out`, `read_out`, `status_out`, `is_status`,
  `status_is`, `read_admitted`, inside `src/ports/tikv/`, with `req_of` added by hand.
- T2 is the raft-rs index's count of the library; the TiKV index, rooted at the one-store theorems, sees 41 / 200
  of it.

From reading, not from a tool: the twelve duties of §3 and the check against the four sources, and T6.

Not covered here: functions outside the `verus!` blocks do not appear in the VIR dump or in the manifest; the
port's files were not swept for them. The manifest's `external_type` (49), `assume_specification` (44) and
`unsafe impl` (5) entries have no line counts in the VIR dump.
