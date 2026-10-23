# The TiKV transaction-layer line: Percolator 2PC and its concurrency control, refined through a ghost log

> Opened 2026-10-20 on branch `tikv-txn` (one working branch for the line; the earlier `work/tikv-2pc`
> stays as the source of the spec and the boundary study and is not developed further). Target: TiKV
> `v8.5.8`, `a1fdd6a59bb9c8a282c15677e1894501a52425cf`, the pin of `work/tikv-2pc`
> (`third_party/tikv.lock`, `scripts/fetch_tikv.sh`, to be brought over in T0). Revised three times the same day
> after outside reviews of the drafts (§9).

This is the fifth case and the first whose verified region will contain shared mutable state: TiKV's
transaction layer is a per-key-latched scheduler running a synchronous decision core on worker threads.
The line is written against the proof framework as it stands after the concurrency extension
(`../theory/contract-framework.md` §§1–5, §9, §12; the overview `../theory/framework-overview-zh.md`),
and it reuses the shape the four refactored cases converged on in A16/A17 (`../raftrs/roadmap.md` §3):
a `surface/` directory, a trusted manifest, the gate and the views as schemas, and a generated index
that is the reviewer's entry point.

## 0. Claims, and the shape of the artifacts

**What TiKV's transaction layer is.** Percolator over Raft: the decision core (`src/storage/txn/actions`,
`txn/commands`, `mvcc`) is a set of synchronous functions that take a snapshot and produce a write batch;
the scheduler (`txn/scheduler.rs`, async) runs them on a worker pool behind per-key latches
(`txn/latch.rs`) and hands the batch to raftstore, which applies it to the engine and calls back; the
concurrency manager (`components/concurrency_manager`) holds an atomic `max_ts` and an in-memory lock
table that the async-commit and 1PC paths publish to and that reads consult. The commit protocol and the
concurrency control are one protocol: a Percolator lock is at once the 2PC prepare record and the CC
mutex, so the spec states both atomicity (a transaction's primary is decided once, every participant
follows) and snapshot isolation (a read sees the latest commit at or below its snapshot; concurrent
writers of a key cannot both commit).

**The claim (T1 + T2, one result):**

```
Ⓣ:      the verbatim port of TiKV's classic-2PC decision core, run by the verbatim port of its latch
        layer, refines the Percolator spec of work/tikv-2pc: under the store contract (the engine's
        write-effect event, snapshots, the apply receipt), the scheduler's skeleton contract and the
        client/TSO contract, every execution of a store's gated commands and point reads, interleaved
        across worker threads, is a prefix of a legal spec behaviour; hence the spec's safety
        (one primary decision per transaction; snapshot isolation) holds of it
bridge: port fidelity (diff-1 ledger + differential testing against the pinned original, including
        interleaved multi-threaded histories)
```

T1 (the decision core, single-threaded) and T2 (the latch layer as the framework's access window) are
the two halves of this one claim and are built as one chain (§5). **T3**, widening the gate to async
commit and bringing the concurrency manager into the verified region, is a separate project with its own
spec work (§5, last row); it is described so the T1+T2 artifacts leave room for it, and is not scheduled.

**Decisions already taken** (2026-10-20, the user's):

| Decision | Choice | Why |
|---|---|---|
| Port or rewrite | **Verbatim port** under the port discipline (`../raftrs/port-audit.md` §1: no logic change, only Verus-rejected syntax, every change in the T ledger) | `work/tikv-2pc`'s core is a rewrite (about 3 % verbatim); its fidelity rests on differential tests alone, which the other four cases do not accept |
| The codec | **Trusted, with a stated contract**: `Key` encoding, `Lock::to_bytes/parse`, `Write::to_bytes/parse` are `external_body`; the contract is (i) the encoded `(key, ts)` order is the byte order (ts descending), (ii) `parse(to_bytes(x)) == Some(x)` and `to_bytes` is injective; what `parse` returns for legacy encodings is stated too | protocol-independent, byte-level; the same choice kad made for protobuf; both properties are load-bearing (version seek, lock inspection) and are listed in `trusted.txt` |
| The spec | **Reused from `work/tikv-2pc`** (`src/protocol/TiKV/{model,safety}.rs`, 798 lines, verified) | it already states both halves (atomicity and the SI visibility rule) for the classic gate; PingCAP's `DistributedTransaction.tla` has no async commit, so T3's spec would be ours alone |
| Order | a thin end-to-end slice first, then widen (§5) | the review of §9: the chain "a command certifies its changes on a snapshot → the changes take effect → the execution is still legal" is the line's actual content and has to close before anything is ported in bulk |

**What is not claimed.** Liveness (the latch spin, deadlock freedom), the async scheduler's own code, the
Raft replication and RocksDB durability under it (raftstore is the host; `../raftrs/roadmap.md` §4.1 is the
separate TiKV integration; the state the proof talks about is the *applied, visible* state, never
"persisted"), the byte codec, TiDB's transaction-level isolation (TiKV's interface is an MVCC key-value
store; the spec's SI is the MVCC-level rule), serializability.

## 1. What exists, and what is reused

| From `work/tikv-2pc` (Shuai Mu, 2026-10-05 → 2026-10-07; reviewed in `review-2026-10-07.md` there) | Reused? |
|---|---|
| `src/protocol/TiKV/{model,safety}.rs`: the Percolator spec (14 actions: Begin, Snapshot, Prewrite, IssueCommit, CommitPrimary, AbortPrimary, Cancel, ResolveCommit, ResolveAbort, PushMin, ObserveStatus, AuthorizeBypass, ReadKey, ReadThrough) with `theorem_safety`, `write_conflict_free`, `read_correspondence`, `repeatable_snapshot`, `theorem_no_reversal`, `lower_bound_excludes` | **yes**, moved as is in T0 |
| `docs/ghost-log/tikv-2pc/boundary-study.md`: the reachable boundary (two lock tables, `update_max_ts`'s real promise, SI's bypass/access lists, command preparation vs durable commit, region/persistence, client gates) | **yes**, as the source of the gate and rely rows (§4); copied into this directory as `boundary-study.md` with its date kept |
| `docs/ghost-log/tikv-2pc/model-plan.md` §7–8: the fidelity ledger of the rewrite, the GC/reply adversarial proofs | as a checklist of which decisions a port must preserve; not as code |
| `src/ports/tikv/*` (11.5k lines, the decoded rewrite) | **no** |
| `third_party/tikv.lock`, `scripts/fetch_tikv.sh` | yes |
| The GC finding (pingcap/tidb#69833, a client-side GC contract gap) | recorded in `findings.md` when the line has findings of its own |

Everything else is new: the port under `src/ports/tikv/` (replacing the rewrite's path), the coupling, the
surface, the latch instance, the store and scheduler contracts.

## 2. The gate

Requests carry the protocol variant (`use_async_commit`, `try_one_pc`, `for_update_ts`); one TiKV serves
every variant at once, through the same scheduler, latches and concurrency manager. The gate is the set of
executions the theorem covers.

| | Inside the gate | Outside, as a rely | Shared state inside the verified region |
|---|---|---|---|
| T1+T2 | classic optimistic requests: `for_update_ts = 0`, `use_async_commit = false`, `try_one_pc = false`; finite-timestamp SI point reads on the leader | the concurrency manager's lock table and the peer's in-memory pessimistic-lock table are **empty** for the modeled keyspace (no async/1PC/pessimistic producer, old locks drained; a configuration bit does not establish this: `boundary-study.md` §1); `max_ts` is bumped (`fetch_max`) and never read for a decision | the latches (the queue protocol of §3.5), `txn_status_cache` (a cache of stable facts), the two empty tables |
| T3 (if taken) | plus `use_async_commit = true` (and `try_one_pc` if the spec extension covers it) | pessimistic requests | plus the concurrency manager: `max_ts` read for `min_commit_ts`, the lock table published to by prewrite and consulted by reads |

The rely is of the kind A17 taught us to state explicitly (`../libp2p/roadmap.md` §12.1): a hypothesis
about what the environment produces, written as a `requires` of the entry points, never as an axiom over
every value.

## 3. The proof structure (the framework instantiated)

Following `../theory/contract-framework.md`; the names are the library's (`src/protocol/ghost_log_*`).
Each subsection names the obligation the review of §9 attached to it.

**3.1 Local log, environment actions, and how a store's log reaches the global spec.** The spec's state is
global: every transaction's status and participants, a `clock` that `Begin{t}` and `Snapshot{ts}` must
exceed. A store knows none of that from its own storage, and requests reach it in an order unrelated to
their timestamps (a request with `start_ts = 20` may arrive before one with `start_ts = 10`), so a store
cannot record `Begin` at arrival. Therefore:

- **Environment actions** (`Begin`, `Snapshot`, `IssueCommit`, `Cancel`, `AuthorizeBypass`: the TSO's
  issue of a timestamp, the client's decisions) are not in any store's log. **The order in which they
  happen is the TSO's issue order; the order in which a store learns of them is its request arrival
  order, and the two differ.** So the environment has a history of its own, and the composition must
  schedule it as a sequence of steps independent of any store's log order. The chosen form (T0 decides
  between the two; the first is preferred): (i) **the environment as a node** of the plain
  `ComposeProtocol`: a TSO/client node whose log is written by a trusted hook in issue order, whose node
  component is the environment projection, and whose entries the stores' actions refer to; the causal
  schedule (`causal`) requires the referenced environment entry to precede the store action, exactly as a
  message's `Send` precedes its `Recv` in Raft's instance. (ii) An extension of `ComposeProtocolEnv`
  that schedules an environment sequence not carried in any node's log. What is **not** done: scheduling
  `Begin{t}` at the first `Evidence(Begin t)` mark in some store's log (the second draft): with
  `Begin 20` evidenced before `Begin 10` on one store, `Begin{10}` would be scheduled after `clock = 20`
  and fail `t > clock`.
- **A request carries evidence** of the environment actions it depends on: its `start_ts` is evidence of
  `Begin{start_ts}`, a commit request's `commit_ts` of `IssueCommit`, a read's `read_ts` of `Snapshot`. The
  store's actions `requires` that evidence (the client/TSO contract, §3.6 (d)); they never take the
  environment action themselves.
- **A store's log** (`Entry<TikvP>`) records the store's own actions on the keys it hosts: `Prewrite`,
  `CommitPrimary` / `ResolveCommit`, `AbortPrimary` / `ResolveAbort`, `PushMin`, `ObserveStatus`,
  `ReadKey` / `ReadThrough`; `Set` on the spec fields partitioned by key (`Lock(k)`, `Installed(t, k)`,
  `Rollback(t, k)`, `Read(r)`, `CommitAuth(t)`; and, on the primary's store only, `Lower(t)`,
  `Commit(t)`, `Aborted(t)`: **per-key fields, never a whole map**, §3.4), `Close(label)` per action,
  `Mark` for the store events (a snapshot taken, a batch's effect, a reply) **and for the evidence a
  request brings** (`Evidence(Begin t)`, `Evidence(Snapshot ts)`, `Evidence(IssueCommit t ts)`, ...: a
  `Mark` changes no store field, as `ComposeProtocolEnv` requires of environment marks).
- **The spec's state, split into projections, with `lower` decomposed.** Store projection: `locks`,
  `installed`, `rollback`, `reads`, `commit_auth` / `abort_auth` (by key, each key on one store).
  Primary-store projection: `commits[t]`, `aborted`, and `pushed[t]` (the minimum `PushMin` has raised
  `t` to; absent until the first push), written only by actions of the store hosting `t`'s primary.
  Environment projection: `clock`, `snapshots`, `tickets`, `cancelled`, `bypass`, and
  `initial_floor[t]`, written by `Begin{t}`. The old spec's `lower[t]` is **not a field of any
  projection**: it is derived, `lower[t] = max(initial_floor[t], pushed[t])` (`initial_floor[t]` alone
  before any push). This is forced: the old `Begin` initializes `lower[t]` and `PushMin` raises it, so the
  field has two writers in two components, which `ComposeProtocol`'s disjoint components forbid. The
  decomposition carries a **view lemma**, proved in `compose.rs`: the composed state, with `lower`
  re-derived, is a state of the old spec, and every old action is the old `step` on it (`Begin` sets only
  `initial_floor` and `clock`, `PushMin` only `pushed`; the old guards and updates on `lower` hold of the
  derived value). The old safety theorem is used through this lemma and is not re-proved. A store's
  `replay` yields its own two projections and nothing else.
- **The global behaviour** is the causal fold of the stores' logs and the environment node's log (form
  (i)): components are disjoint by construction (each key's fields on one store, `pushed`/`commits`/
  `aborted` on the primary's store, the environment projection on the environment node), the schedule
  orders every store action after the environment entries and the primary-store entries it refers to,
  and the view lemma turns each composed step into an old-spec step. The evidence marks in the stores'
  logs are passive (`is_env` false): they name the environment entries a request depends on, for the
  causal schedule to check, and never position an environment action. This is
  `src/protocol/TiKV/compose.rs`, an instance of `ghost_log_compose` as Kademlia's and Raft's are, with
  one extra node kind; the spec's safety theorem is inherited on the composed state, not re-proved.

**3.2 Couple, and the candidate changes outside the log.** `Couple(c, H)`: the store's *applied, visible*
MVCC state (CF_LOCK, CF_WRITE, CF_DEFAULT, as a `Snapshot` reads it) is a representation of
`replay(s0, H)` restricted to the store's keys: a persisted lock on `k` is `Lock(k)`, a write record
`(k, commit_ts) → start_ts` is `Installed`, a rollback record is `Rollback`. In T2 `Couple` is split by
ownership (framework §3, §12): a command holding the latches of key set `K` is responsible for
`view(c[K]) = replay(s0, H)|K`; keys outside `K` are other holders' or free.

A running command's write buffer (`MvccTxn`'s `Vec<Modify>`) is **not** in `H`: it is a *candidate*
change `Δ`, a ghost sequence of closed segments with a certificate (§3.4) that lives in the command's
proof state until the store's write-effect event appends it to `H` (§3.3), or is dropped with the buffer
on failure. A `Set` enters `H` only when it has taken effect; the open segment of the framework is not
used as a "not yet effective" marker (it cannot be: a `Set` in `H` replays). The candidate is not a second
business state: it is the proof of a change the store has not made yet.

**3.3 The write-effect event, and the receipt.** Raftstore applies a batch by writing it to the engine
(`apply.rs`'s `write_to_db`) and only afterwards reports `ApplyRes` to the peer, which invokes the
scheduler's callback; ordinary reads take snapshots from the engine without latches. So the moment the
batch becomes visible to readers is the engine write, not the callback, and the two can be far apart
(`apply.rs:465`: an `ApplyRes` may even be created before its data is flushed). The contract is therefore
split:

- **Effect**: `Engine::async_write`'s contract says the batch takes effect in one atomic engine event, under
  the region epoch it was prepared for, at most once; **the same event appends `Δ` to `H`** (a trusted
  hook of the store contract, the `Mark(Applied)` beside it). This is the store's promise and stays
  assumed; what the proof removes is any application-level append logic.
- **Receipt**: the `Finished(OnApplied)` callback is evidence that the effect event has happened; the
  scheduler uses it to reply and to release the latches, nothing else.

With this, every snapshot is a certified prefix: `snapshot.view() == replay(s0, H_snap)|store` for the `H`
at the engine event that produced it (the `Snapshot` contract, §3.6 (c)), including snapshots taken
between a batch's effect and its callback.

**3.4 The certificate of a command: local, then composed; and its stability under interference.** The
decision core never sees the log: it sees a snapshot and returns a `WriteResult`. Its contract is a
**local certificate**, stated over the store's own projections and the evidence the request carries:

```
process_write(snapshot, cmd) -> (res)
  requires  snapshot.view() == replay(s0, H_snap)|store          // a certified prefix (3.3)
            gate(cmd), rely(H_snap), evidence(cmd)                 // §2, §3.1
  ensures   res.write_data == writes(Δ)                            // what the batch writes is what Δ sets
            local_cert(Δ, replay(s0, H_snap), evidence(cmd))       // each action's local guard holds, in order
            reply_ok(res.pr, Δ, replay(s0, H_snap))                // the reply reads Δ and the snapshot's facts
```

`local_cert` has three parts, mirroring the spec's own `step = enabled ∧ n == apply` (model.rs:218):

```
local_cert(Δ, x, ev) ≜  guard_local(a, x, ev)                 for each action a of Δ, in order:
                      ∧ x'|store == apply(a, x)|store              the action's local guard, with the
                      ∧ x'|(store ∖ touched(a)) == x|(store ∖ touched(a))   parts outside the store's projections
                                                                replaced by the request's evidence;
                                                                Δ's Sets produce exactly the action's local
                                                                post-state; nothing else local changes
```

A guard alone proves a command was allowed, not that it did the right thing: `Prewrite(t, k)` enabled
does not make an arbitrary write to `k` correct, the `Set(Lock(k), t)` does. The evidence substitution:
for `Prewrite(t, k)`, "`lower[t]` exists" (established by `Begin{t}`, which no store replays) becomes
"the request carries `Evidence(Begin t)`" and the guard's use of `lower[t]` reads the derived value from
`initial_floor` (evidence) and `pushed` (local, if the primary is here; else evidence from the primary's
store); "no commit on `k` above `t`" is local (`Installed` by key); for `ResolveCommit(t, k)` the commit of
`t` is evidence from the primary's store (`commit_auth`, the resolver's observation). The **composition
lemma** then lifts it:

```
local_cert(Δ, replay(H_i), ev) ∧ ev ⊆ global_state ∧ global_state|store_i == replay(H_i)
    ⇒ spec.step(global_state, Δ.actions)
```

proved once per action in `src/protocol/TiKV/compose.rs`, where `global_state` is the composed state of
§3.1 and `ev ⊆ global_state` is what the causal schedule gives (the evidence's environment action, or the
primary store's action, was scheduled earlier). The spec's safety theorem applies to the composed
behaviour; nothing local is re-proved. `action_holds` of the `LogProtocol` instance is therefore
`local_cert`'s per-action form, not the spec's `step` (§4 corrected accordingly).

Between `H_snap` and the effect event `H_eff`, other commands on other keys append. The local certificate
is used at `H_eff`, so the architecture's first lemma, **certificate stability**, is:

```
local_cert(Δ, replay(H_snap), ev) ∧ owned(K, H_snap..H_eff) ∧ frame(Δ, K, facts) ∧ stable(facts, H_snap..H_eff)
    ⇒ local_cert(Δ, replay(H_eff), ev)
```

`owned` says no entry appended between the two sets a field of `K` (the latch tokens, §3.5). `frame`
says every guard and `Set` of `Δ`'s actions touches only fields of `K` plus a listed set of **facts**, and
`stable` says each listed fact survives any interference the rely allows. The facts are specific
propositions, not fields, because fields that grow have stable and unstable readings:

| Fact used by an action | Stable? | Why (the §9.4 rule used) |
|---|---|---|
| "`t` committed at `c`" (`Commit(t) = c`) | yes | `theorem_no_reversal`: `commits` is a submap of every later state |
| "`t` not committed", "`t` not aborted" | **no** | can change under interference; must be re-read under a latch on `t`'s primary key or be the command's own primary decision |
| "`lower[t] ≥ m`" | yes | `PushMin` only raises it |
| "`lower[t] = m`" | not across windows | same reason; it cannot be carried unconditionally from one window to the next, but it may be used inside a window that holds the permission excluding `PushMin` (the primary's latch) |
| "`Installed(u, k)`", "`Rollback(u, k)`" | yes, and in `K` | append-only sets, and `k ∈ K` |
| "`k` unlocked" | in `K` only | a field of `K`; outside `K` not stable |
| environment evidence (`Begin t`, `Snapshot ts`, `IssueCommit`) | yes | environment actions are never undone |

Two consequences the review made explicit: fields are per key, so a stale certificate cannot overwrite
another command's `Lock(b)` with a whole-map `Set(locks, ·)`; and the frame table is filled **action by
action** in the slice (T-slice, §5) before any bulk port, naming for each action its `K`-fields, its
facts and each fact's stability argument: `check_txn_status` reads the primary's lock (in `K`) and
decides on TTL (a clock fact, trusted); `commit` reads the lock it replaces (in `K`) and, on a duplicate,
the existing `Installed(t, k)` (stable); `resolve_lock` touches the keys of its batch (latched per batch)
and the status of `t` (evidence from the primary's store). An action whose guard reads an unstable fact
outside `K` breaks the chain and must be found here. **It is not fixed by latching more keys** (the port
changes no logic, `../raftrs/port-audit.md` §1): the options are an existing re-check in the original
code, evidence the request already carries, a weaker contract, or a narrower gate.

**3.5 The window of T2: the latch queue is the ownership.** TiKV's latch is not a Rust guard held across
the command: each key hash has a FIFO of command ids under a slot mutex that is held only while the queue
is edited; a command owns a key while its id is at the front of that key's queue, from `acquire` (possibly
after waits and wake-ups, with partial acquisition) through `release`, which pops it and wakes the next.
So the window contract of framework §12 is not given by a lock type; **it is the thing T2 proves of the
verbatim `latch.rs`**:

```
queue invariant: for every key hash, the ids in its queue are distinct; a command is "owner of k" iff its
                 id is at the front of k's queue; acquire returns true only when the command is owner of
                 every key of its Lock; release pops the owner and transfers ownership to the next id
⇒ the ownership token of k (the ghost key permission of §12) is held by exactly the owner, moves at
   release, and the "A ahead of B on one shared latch ⇒ ahead on all" invariant of latch.rs gives the
   absence of deadlock-by-ordering (not proved: liveness)
```

With the tokens, a write command's window is:

```
acquire(latches of K)   ->  tokens of K  +  Prefix(H_acq)                                  [window opens]
snapshot                ->  Mark(Snapshot), H_snap ⪰ H_acq, snapshot.view() == replay(H_snap)|store
process_write           ->  the candidate Δ with its certificate (3.4)                      [pure]
async_write → effect    ->  H_eff = H_commit ++ Δ at the engine event; certificate stability (3.4)
                            discharges the segments from replay(H_commit); the tokens of K updated
callback (receipt)      ->  reply; release(latches of K): tokens handed on, Prefix(H_eff) kept  [closes]
```

Other commands' windows on disjoint keys overlap this one and append between `H_acq` and `H_eff`
(`operation(H_acq, H_receipt, Δ, any_event)` of framework §11–12).

**The second branch: completion without a write.** When `process_write` returns an empty `WriteData`
(a duplicate `commit` that finds `Installed(t, k)` already; a `check_txn_status` that only observes; a
refused prewrite whose errors are the reply), the scheduler completes the command without the engine
(`scheduler.rs:1585-1601` of the pin): no effect event, no receipt. The window then is:

```
acquire(latches of K) -> snapshot -> process_write (Δ with writes(Δ) = ∅, or Δ = [])
reply                  ->  Δ appended at the reply, under the latches, as one atomic ghost step: it sets
                            only evidence fields (CommitAuth(t), Read(r)) or nothing; stability is trivial
release(latches of K)
```

`reply_ok(res.pr, Δ, replay(H_snap))` carries the snapshot's facts for this reason: a duplicate commit's
"success" is justified by the existing `Installed(t, k)` in `H_snap`, not by anything `Δ` adds. The slice
covers this branch with the duplicate commit (interleaving (iv), §5).

A **read** takes no latch: its window is the one atomic engine event that produced its snapshot;
`ReadKey` is closed from `replay(s0, H_snap)` in two steps, the snapshot fixing the prefix and `read_ts`
selecting the version within it; `read_correspondence` is the segment proof and the returned value is
bound to it (`reply_ok`). The `txn_status_cache` is read as a stable fact (a committed status never
reverts). The two empty lock tables are the rely of §2.

**3.6 The host contracts** (written, not proved; `host-contract.md`, as Mako's), each row with its owner:

- (a) **Scheduler skeleton**: the latches of every key of a command are acquired before its snapshot and
  released only after one of three ends: the receipt of its effect, its completion without a write (the
  reply sent, §3.5's second branch), or a definite pre-submission discard; an undetermined outcome
  releases nothing (`boundary-study.md` §4.7); the callback fires at most once; wake-ups re-enter
  `acquire`.
- (b) **Store (Engine)**: the effect event of §3.3: atomic, once, under the prepared epoch, appending `Δ`;
  `Snapshot::get/get_cf/seek/iter` read the applied state at one effect boundary (§3.3). `Snapshot` and
  `Engine` are host traits in the index's sense (as raft-rs's `Storage`): declarations rooted, contracts
  assumed.
- (c) **Codec**: the two properties of §0.
- (d) **Client / TSO**: `boundary-study.md` §6 (fresh finite timestamps in issue order, fixed primary and
  mutations per start timestamp, all participants prepared before a commit timestamp is issued, commit
  timestamp preserved across retries), restated as the evidence each request carries (§3.1).
- (e) **GC**: for T1+T2, **no GC runs on the modeled keyspace** (a rely row in `gate.md`). A GC contract
  that keeps the proof valid needs the retirement rules of `boundary-study.md` §6 (old snapshots, delayed
  RPCs after a rollback's collapse) and a representation argument for the collapsed storage; neither is
  in scope here, and the finding pingcap/tidb#69833 stays recorded as the gap it is.

## 4. The audit surface: where a human starts

Built from the first commit in the shape of the refactored cases, so that nothing has to be moved later
(`../raftrs/roadmap.md` §3 A16 and the A17 revisions; `../libp2p/roadmap.md` §12; `../mako/roadmap.md` §7).

| Artifact | Path | Holds | Checked by |
|---|---|---|---|
| Views | `src/ports/tikv/surface/views.rs`, `view_schema.json` → `views_gen.rs`, [views.md](views.md) | the applied MVCC state as the spec's per-key fields (CF_LOCK → `Lock(k)`, CF_WRITE → `Installed`/`Rollback`/`Commit`), a `Lock`/`Write` record as the spec's, a request as an action's parameters plus the evidence it carries | `views_gen.py --check` in the lint job |
| Scope | `surface/scope.rs`, `gate_schema.json` → `scope_gen.rs`, [gate.md](gate.md) | the gate (the request flags), the rely rows (the two empty tables, `max_ts` not read), the evidence premises of §3.1, each with the `boundary-study.md` row that explains it | `gate_gen.py --check` |
| Coupling | `surface/couple.rs` | `inv` in the framework's shape: `Couple ∧ log_inv ∧ bindings ∧ wf`, the ownership split `couple_k`, the latch queue invariant of §3.5 | the index |
| Bindings | `surface/bindings.rs` | the certificate shape of §3.4 (`write_data == writes(Δ)`, `reply_ok`), certificate stability's `frame`, `read_correspondence` as the read binding, the window contract (`operation`, the effect mark) | the index |
| Trusted | `surface/trusted.txt` | every `external_body` / `external_type` / `assume_spec` / `uninterp` / `admit` / `assume` with its reason: the codec (two contracts), the `Snapshot`/`Engine` shims with the effect-event append, the clock | `trusted_manifest_lint.py` in the lint job |
| Index | [audit-surface.md](audit-surface.md) | every definition the theorem's statement depends on, by category; the entry points with their `requires`/`ensures` names; the host traits' method declarations; the protocol instance (`TikvP`) | `audit_surface.py --check` in the rolling job (set-based, tables included) |
| Host contract | [host-contract.md](host-contract.md) | §3.6, row by row, with who owns each | by hand |
| Ledger | [port-audit.md](port-audit.md) | the diff-1 ledger (transformations, each with its reason), the file disposition (ported / shim / excluded), the differential tests | `port_diff2_lint.py` once the port has a baseline |

**Entry points** (the index's roots besides the theorem and `inv`): the `WriteCommand::process_write` of
the gated commands and `ReadCommand::process_read` of the point read, `PointGetter::get`,
`Latches::acquire` / `release`, the effect hook. **Host traits**: `Snapshot`, `Engine::async_write`.
**The instance**: `src/protocol/TiKV/ghost_log.rs`, `impl LogProtocol for TikvP` (`action_holds` = the
per-action `local_cert` of §3.4, over the store's projections and evidence), and `compose.rs` (§3.1, §3.4:
the environment scheduling and the composition lemma per action), indexed under `instance`.

The reviewer reads, in order: `gate.md` (which executions, what evidence requests carry), `views.md`
(what the data means), `host-contract.md` (what is assumed of the scheduler, the store and the client),
`trusted.txt`, then the index for anything else named in an entry point's contract. The proofs are the
machine's.

## 5. The steps: a thin slice first, then widen

| Step | Content | Acceptance |
|---|---|---|
| **T0** | Bring over the spec, the pin, `fetch_tikv.sh`, the boundary study; `src/protocol/TiKV/ghost_log.rs` (the `LogProtocol` instance with per-key fields and `local_cert` as `action_holds`, §3.1, §3.4) and `compose.rs` (the environment node, the projections with `lower` derived, the view lemma, the per-action composition lemma); **a pure-spec composition instance**: two `Begin`s issued 10 then 20, evidenced at one store in the order 20 then 10, and one `Prewrite` of transaction 10, composed into a behaviour of the old spec; the `surface/` skeleton with empty schemas and manifest; this roadmap in the README map | the spec re-verifies on `main`'s Verus; **the pure-spec instance verifies**: the out-of-order evidence is scheduled correctly, the view lemma re-derives `lower`, the full `local_cert` (guard, effect, frame) of the `Prewrite` lifts to the old `step`; the new case runs in the lint and rolling jobs (index `--check` on an empty surface). No TiKV code is ported before this passes |
| | **Done 2026-10-20.** `src/protocol/TiKV/{model,safety}.rs` moved as is (26 verified with `ghost_log.rs`; 25 quantifiers annotated for the rolling gate's zero-note rule); `ghost_log.rs`: `Proj` (the three projections in one struct), per-key `Field`s with `Option<int>` values, `Ev`/`TLabel`, `supported` (Begin, Snapshot, Prewrite at T0), `local_guard`/`local_apply`/`local_cert`, `TikvP: LogProtocol + LocalInv`, `action_seg`/`lemma_action_seg`/`lemma_mark`; `compose.rs`: `DState { stores, env }`, `global` with the per-key fields as the union over stores (`gmap`/`gset`) and `lower` derived (`gpushed`, `lower_of`), `store_ok`/`env_ok`/`partition_ok` (with the two cross-node facts), `lemma_global_chars` (the view lemma), `ev_ok`, `impl ComposeProtocol for TikvP` (the environment as node `n`), `lemma_compose_action` (the lift, per supported action), `theorem_compose_tikv` (a composed behaviour is a `model.rs` behaviour, `inv` at every state by the old `theorem_safety`); `t0_instance.rs`: `theorem_t0` on the instance of this row (27 verified for the two modules, 0 trigger notes), ending with 10's lock on `a` and `lower = {10 ↦ 11, 20 ↦ 21}`. Chosen form for the environment: (i), the environment as a node of the plain `ComposeProtocol` (§3.1). The port module `src/ports/tikv` opened with `surface/` and an empty `trusted.txt`; the manifest lint and the index (`audit-surface.md`, case `tikv` of `audit_surface.py`) wired into `ci_local.sh`, `ci.yml` and `audit_surface_check.sh`. |
| **T1a** | Port `txn_types` (types, `check_ts_conflict`; the codec as shims with the two contracts), `mvcc/txn.rs` (the write buffer), `mvcc/reader/{reader,point_getter}.rs`; the `Snapshot` host trait | compiles in-crate; pre-port probe and T ledger as `../libp2p/port-audit.md` §2 |
| | **Done 2026-10-20.** `src/ports/tikv/{txn_types,storage/mvcc}` seeded from the pin by `scripts/port_seed_tikv.py` (29 files, 18,692 upstream lines, **98.0 % verbatim**, `scripts/port_diff_tikv.sh`); the whole crate builds, 0 errors. The seed's only edits: import re-anchoring, the `thiserror` derives *expanded* (the `Display` / `Error` / `From` impls generated from the dropped attributes and appended to each file, so that `?` conversions and messages are the original's), unported module declarations dropped, `cfg(test)` on TiKV's exported test modules. The two codecs (`tikv_util::codec`, tidb's `codec`) and `farmhash` are carried verbatim as shims rather than stubbed (the trusted codec is the real codec); 17 hand-written shims (1,134 lines with `storage/kv/{mod,stats}.rs`) stand in for `kvproto`, `engine_traits`, `raftstore`, `concurrency_manager`, …; `storage/kv/mod.rs` is the `Snapshot` / `Iterator` / `Modify` / `WriteData` subset of `tikv_kv`, item by item. Pre-port probe (3,897 non-test lines of the decision core): 38 iterator chains, 39 closures, 90 `unwrap`/`panic`/`assert`, 0 `unsafe`. Ledger: [port-audit.md](port-audit.md). |
| **T-slice** | **The minimal end-to-end chain** on the verbatim code: multi-key `prewrite`, `commit` (including the duplicate), one point read; the local certificates of §3.4 for these and the composition lemma lifting them to the spec's `step` on the composed state (§3.1's projections and evidence scheduling instantiated in `compose.rs`); certificate stability with the frame table filled for them; `latch.rs` ported verbatim with the queue invariant of §3.5 and the tokens it yields; the three paths of §3.5 with complete contracts (effect + receipt; completion without a write; snapshot read); the four interleavings as verified drivers and as differential tests: (i) another key commits between a command's snapshot and its effect; (ii) a read whose snapshot falls between a batch's effect and its callback; (iii) a multi-key latch acquired partially, the command parked, woken, completed; (iv) a duplicate commit completing without a write while another key's command is in flight | **Three acceptance points**: (1) the local certificates reach the old spec through the composition lemma (a verified behaviour of the composed state for a run of the slice); (2) the three paths each have a complete contract and a verified instance; (3) the four interleavings pass as regressions, while arbitrary allowed interleavings are covered by the invariants and lemmas, not by enumeration. Plus: rolling green at rlimit 10; the frame table; `gate.md` / `views.md` / `trusted.txt` / `audit-surface.md` in place. **This is the line's go / no-go point**: if the chain does not close here, the contracts of §3 are wrong and are fixed before anything else is ported |
| **T1b** | Widen the port to the remaining gated commands (`rollback`, `cleanup`, `check_txn_status`, `resolve_lock`, `resolve_lock_lite`) and `actions/{cleanup,check_txn_status,common}.rs`, the excluded branches left in place behind the gate; `frame` checked for each action | compiles; differential tests on recorded histories (the rewrite's eight to start) |
| | **Port step done 2026-10-21** (the proof work follows): the six commands and two actions seeded verbatim (3,531 upstream lines; 95.4 % verbatim over 35,997), the frozen module files wired by hand, two shim items added; compiles, 0 errors ([port-audit.md](port-audit.md) §4.9). |
| **T1c** | Certificates for all gated commands; the `txn_status_cache` as stable facts; the full index, tables, manifest; `host-contract.md` complete | rolling green; `audit-surface.md` with the honest own figure; every `gate.md` row traced to a boundary-study row. **Status 2026-10-21**: the write commands of the gate are all certified end to end (`Prewrite`, `Commit`, `Cleanup`, `CheckTxnStatus`, `Rollback`, `ResolveLockLite`, `ResolveLock`); the status cache's entries are stable facts in each `cert`; the index (593 items, 18 roots, 46 entry points), the manifest (201 items) and [host-contract.md](host-contract.md) are in place; the frame table ([coupling.md](coupling.md) §5) covers the T1c actions. **Open**: the read phase's scan (a trusted `ReadCommand`); the latch-based window contract for the T1c commands (T2 covers the slice's); tracing each `gate.md` row to a boundary-study row. |
| | **T1c spec side, 2026-10-21**: `AbortPrimary`, `ResolveAbort`, `PushMin` supported by the node log (`ghost_log.rs`: guards, effects, the per-field records) and lifted by the composition (`compose.rs`: three lifts, `lemma_unlock_rollback_chars` shared by the two aborts; `ev_ok` rows); 95 spec items verified. The certificates of `cleanup` / `check_txn_status` / `rollback` / `resolve_lock` come next ([coupling.md](coupling.md) §1.3). **Then (the user's decision, 2026-10-21): the spec widened by `Collapse{t,k}`** for TiKV's collapse of unprotected rollback records (`model.rs`, `safety.rs` re-verified; `wf` and `step_monotone` weakened on the rollback record only); the Couple's abort clause one-way plus a cover and (corrected 2026-10-21, with the exec step) the port invariant "the lock on a transaction's primary is not an aborted transaction's" (the `view_ok` version-bound clause of the first form was false of TiKV and withdrawn); `Prewrite`'s guard on the primary with `!aborted` ([coupling.md](coupling.md) §1.3, §2). |
| | **T1c exec, step 1 (2026-10-21)**: the rollback of one key under contract: `actions/cleanup.rs` and `actions/check_txn_status.rs` in `verus!` (`cleanup`, `rollback_lock`, `check_txn_status_missing_lock`, `collapse_prev_rollback`, `make_rollback`, `check_determined_txn_status`), the outcomes in `surface/abort.rs` ([coupling.md](coupling.md) §3); `mark_rollback_on_mismatching_lock` verified a no-op under the gate; the reader's commit-record contract names the overlapped write; `view_ok` with the TTL bound ([gate.md](gate.md) G7); the `panic!` arm and the overlapped-rollback arm shown dead from the store's facts (`lock_consistent`, `slot_free`). The certificates `lemma_abort_cert` / `lemma_collapse_cert` (`surface/abort.rs`; two segments for a collapsing rollback, abort then collapse). **The bridge and the driver (2026-10-21)**: `lemma_cleanup_segments` / `lemma_cleanup_batch_view` (`surface/abort.rs`), `lemma_cleanup_log_composed` / `lemma_ev_abort` (`surface/compose_bridge.rs`), `commands/cleanup.rs` in `verus!` (`cleanup_gate`, [gate.md](gate.md) G8), `drive_cleanup` (`surface/drivers.rs`): the `Cleanup` command is a verified run on the store, end to end. **Step 2 (2026-10-21)**: `check_txn_status_lock_exists` under contract (`lock_exists_outcome`: the TTL rollback or the push), `lemma_push_cert`, the rollback shape generalised (`rollback_shape_outcome`, `rb_*`: the cleanup collapses iff unprotected, the check collapses on the lock path only), `lemma_check_segments` / `lemma_check_log_composed`, `commands/check_txn_status.rs` in `verus!` (`check_gate`, [gate.md](gate.md) G9), `drive_check`: the `CheckTxnStatus` command end to end. **Step 3 (2026-10-21)**: the `Rollback` command end to end: `rollback_chain` over the keys (each the unprotected cleanup), `lemma_rollback_chain_segments` at the running view (`lemma_cleanup_outcome_stable`, `lemma_cleanup_keeps_untouched`), `lemma_rollback_chain_composed` (`abort_evidence_keys`), `commands/rollback.rs` in `verus!` (`rollback_gate`, [gate.md](gate.md) G10), `drive_rollback`. **Step 4a (2026-10-21)**: `ResolveLockLite` end to end (`lite_gate`, [gate.md](gate.md) G11: the commit chain or the rollback chain by the resolver's status; `drive_resolve_lite`). **Step 4b (2026-10-21)**: `ResolveLock` end to end (`resolve_gate`, [gate.md](gate.md) G12; the heterogeneous chain `resolve_chain` over a prefix of the scanned locks, each lock's own transaction committed at its status or rolled back; `lemma_resolve_chain_segments` / `lemma_resolve_chain_composed`; `drive_resolve`). `ResolveLockReadPhase` stays a trusted scan (a `ReadCommand`, outside `verus!`: `MvccReader::scan_locks_from_storage` is a range scan with a filter closure, `external`; what the write phase needs of its result is the write phase's gate, G12 — a verified scan is a reader proof of its own, listed under the open items). **`Cancel` supported (2026-10-21)**: the node log records the client's cancellation at the environment node (`ghost_log.rs`: guard `pending` as the client's claim, no ticket; effect `cancelled ∋ t`), lifted by the composition (`compose.rs`: `lemma_compose_cancel`, `ev_ok` row `pending`), appended to a run by `lemma_env_cancel` (`compose_bridge.rs`): a secondary's rollback now has the client's cancellation as evidence (`abort_evidence_keys`). Harness scenario F exercises cleanup / observe / resolve-lite, the status check (push, TTL, missing), the multi-key rollback with a collapse, and the resolve over two transactions. Next: the T1c index / tables / `host-contract.md`; the open items (the read phase's scan). |
| **T2** | The scheduler's latch-related synchronous parts (`acquire_lock_on_wakeup`, `release_latches`, the task slot) ported verbatim and tied to the queue invariant; the full window contract for every command; multi-threaded differential histories aligned by the engine-order mapping of §6 | rolling green; the T1+T2 claim of §0 as a theorem over interleaved executions; `port_diff2_lint` baseline |
| | **Plan (2026-10-21), four steps, in order.** **T2-1 Tokens from the queue** (`txn/latch.rs`): every slot carries, as ghost state, the ownership tokens of its hashes that no command holds (`GhostSubmap<u64, HashSlice>`, vstd's authoritative-map resource) and the set of hashes whose front command holds the token; `acquire` hands the caller the tokens of the hashes it comes to own, `release` takes them back and leaves a kept hash's token for the next command; `Latches::new` deposits the whole token map, minted by the store (the token's value is the hash's slice of the applied view, `surface/views.rs::slice_of`). Exclusivity is the resource's: two token maps of one store are disjoint, so two commands holding their latches hold disjoint keys (`lemma_tokens_disjoint`, replacing the queue argument of `lemma_latched_disjoint`). **T2-2 The store agrees with the tokens** (`surface/store.rs`): `Engine` names the token map's location; `snapshot` taken with tokens in hand says every held token's value is the snapshot's slice; `write` requires the tokens of every key of its batch and updates them to the new view's slices; the stability lemmas take "the same slice on my keys" in place of "the batch does not concern my keys" (`lemma_slice_frame`); the harness's `MemEngine` holds the authority. **T2-3 The scheduler's synchronous parts** (`txn/scheduler.rs`, seeded verbatim: `TaskContext`, the task slots, `acquire_lock_on_wakeup`, `release_latches`, `schedule_command`, `try_to_wake_up`, `finish_with_err`, `on_read_finished`, `on_write_finished`; the worker pool, `execute`, `process`, `handle_async_write` as the host's steps, `host-contract.md` §3), `TaskContext` carrying the tokens beside its `Lock`; **the theorem over interleaved executions**: `drive_any` runs any number of gated commands under any schedule of their atomic steps (schedule, wake-up, snapshot, process, effect or completion, release) and keeps `run_ok` at every step, the invariant carried by the tokens (an in-flight command's snapshot agrees with the view on its hashes). **T2-4 The mutexes real**: the slots as vstd's `RwLock<Latch, SlotInv>` with the original `&self` signatures, the latch protocol run by real threads (`vstd::thread::spawn`) with the engine as the atomic-step host; the multi-threaded differential harness aligned by the engine order (§6); the `port_diff2_lint` baseline. |
| | **T2-1 done 2026-10-21** (`coupling.md` §4.7, `port-audit.md` §4.18): `latch.rs` carries the tokens as vstd's infinite-map resource per slot; `acquire` collects, `release` returns; `lemma_tokens_disjoint`; driver (iii) threads them. **T2-2 done 2026-10-21** (`coupling.md` §4.8): `Engine::{toks_id, fresh_tokens, agree, write_held}`, the token-free `write` closes the epoch; `key_same` / `lemma_slice_frame`; `lemma_commit_chain_stable_same`, `lemma_commit_chain_held`; `drive_commit_commit_latched` (interleaving (i) with the frame read from the tokens alone); harness scenario G. |
| | **T2-3a (the port step) done 2026-10-21** ([port-audit.md](port-audit.md) §4.19): `txn/scheduler.rs` and `txn/task.rs` seeded as **item subsets** (the seed's new mechanism: the items named kept verbatim, the rest dropped and counted, one member stubbed): the task slots, `TaskContext`, `acquire_lock_on_wakeup`, `release_latches`, `schedule_command`, `try_to_wake_up`, `finish_with_err`, `on_read_finished`, `on_write_finished` (883 of 2,990 lines; 34 items of the host's steps dropped); the worker pool as a queue the driver drains (`execute` → `SchedPool::enqueue`), the latches behind one mutex until T2-4; shims for the imports. Compiles, harness unchanged. **T2-3b (i)–(ii) done 2026-10-21** ([port-audit.md](port-audit.md) §4.20): interior mutability made explicit (`&mut self`, plain slots / counters / latches; the task context carries the tokens; the pre-check and the deadline as host hooks), and the sync parts in `verus!` with `external_body` bodies (18 external types, 10 command-accessor specs; trusted 269). Next: (iii) the bodies verified one by one with the scheduler invariant (`sched_inv`: every context's lock is `lock_ready` or `lock_waiting` and holds its tokens; the queues name only slotted cids); T2-3c, `drive_any`. **T2-3b (iii) done 2026-10-21** ([port-audit.md](port-audit.md) §4.21, [coupling.md](coupling.md) §4.9): every sync part verified under `sched_inv` — the recursive group `release_latches` → `try_to_wake_up` → `finish_with_err` (measure `(ctx_count, phase)`; the wake-up list as `wake_seq`, distinct and each entry at the front of its pending hash), `schedule_command` under `inv_mod` (the admitted entries of the command being finished: a chained command is scheduled before its predecessor's release), `on_read_finished`, `on_write_finished`, `check_task_deadline_exceeded`, `host_deadline_exceeded`, the pool hooks; 333/0, no trigger note; trusted 273 items (the eleven bodies' lines gone, six stubs / helpers / `assume_specification`s added). The host contract's rows for the handlers in [host-contract.md](host-contract.md) §3. **T2-3c done 2026-10-22** ([port-audit.md](port-audit.md) §4.22, [coupling.md](coupling.md) §4.10): the host's four steps over the verified scheduler and the store (`Host::{arrive, run_next, effect, deadline}` in `scheduler.rs`), each requiring and ensuring `host_inv` (`run_ok` ∧ `sched_inv` ∧ the in-flight facts: the executing context owned with its tokens reading its snapshot's slices, its lock covering its keys; every live command ready with its evidence at the current store; distinct commit timestamps) — any schedule keeps it (`theorem_host`); the `drive_any` loop of the plan is this conjunction (a loop over a step list cannot state the arriving requests' readiness statically). Commit commands only in this cut (the readiness frame of `lemma_commit_segments` is what a commit's effect leaves to the others: every other commit timestamp's freshness, the evidence fields); the other kinds need their frames in `segments.rs` / `abort.rs`. Harness scenario H. 390/0, notes 0; trusted 274. **T2-3d done 2026-10-22 for six kinds** ([port-audit.md](port-audit.md) §4.23, [coupling.md](coupling.md) §4.10): `Commit`, `Cleanup`, `Rollback`, `CheckTxnStatus`, `ResolveLockLite`, `ResolveLock` (within the write-size bound) through the host's steps under one invariant (every live command ready at the current store, the live commands' transactions distinct); `ready.rs` (readiness and its frames), `effects.rs` (the effect at a later view); `Prewrite` (the transaction's status as readiness, framed per transaction) is the follow-up. The plan, as written then: **T2-3d, every gated command kind into the host** (before T2-4). (1) A readiness dispatch over `Command` (`cmd_ready(cfg, log, v, env, cmd)`: the kind's `*_ready` and its evidence; reads only the keys' freshness facts of `replay(log)`, the evidence fields and, for a check, the lock at its key). (2) Per-kind stability from the tokens' agreement: `lemma_*_stable_same(v, v2, …)` for cleanup / rollback / check / resolve (the delta-based `lemma_*_stable` of `abort.rs` recast on `key_same`, as `lemma_commit_chain_stable_same`). (3) The frame of every effect on every other live command's readiness: an effect installs `(t, k) ↦ cts` at its keys (a commit, a resolve-commit) or adds `(t, k)` to `rollback` (cleanup, rollback, check, resolve-rollback) and touches nothing else of `installed` / `rollback`; a live command's freshness (`fresh_at(k, cts_X)`, `fresh_start(k, t_X)`, `rl_fresh`) survives unless the effect's timestamp is the live command's — excluded by the spec's `wf` at the run's state (`theorem_run`'s `inv`: tickets injective, a ticket never a begun transaction's timestamp, `commits[t] == tickets[t]`), read back through `lemma_run_state`; the evidence fields (`commit_auth`, `abort_auth`, `cancelled`, `begun`, `ticketed`) only grow. The per-kind segment lemmas get the missing frame clauses (`rollback` changed only at `(start_ts, keys)` for a rollback / check / cleanup; `installed` only at `(t, keys)` for a resolve-commit). Then `host_inv`'s live clause is `cmd_ready` for every kind, the distinct-commit-timestamp clause becomes "distinct transactions per kind as `wf` needs" (a duplicate commit in flight stays out), and `effect` dispatches on the kind with the driver bodies of `drivers.rs` as its arms. **T2-4 assessed:** the plan's "mutexes real" (`RwLock<Latch, Inv>` with the original `&self` signatures, real threads) replaces the value-level latch state the whole T2 proof reads (`Latches::owner / queued / collected` as functions of the `Latches` value; `sched_inv` over it) with lock invariants and ghost shadows of the queues — a redesign of T2-1..T2-3's statements, not an increment; what the atomic-step model already gives is the interleaving theorem over the sync parts, and the multi-threaded differential harness can be run against the host's steps as the atomic units. **Decided 2026-10-22 (the user): the multi-threaded part is to be proved.** The plan, as a refinement of the coarse model rather than a rewrite of its statements. **T2-4a done 2026-10-22** ([port-audit.md](port-audit.md) §4.24, [coupling.md](coupling.md) §4.11): the latches' abstract value `LView` (the slots as a sequence; `Latches@`, the sequential specification moved onto it, forwarders inlined); `clatch.rs`: `CLatches` with every slot behind vstd's `RwLock<SlotCell, SlotPred>` and the upstream `&self` signatures (`new`, `acquire`, `collect_pending`, `release`), the slot's cell carrying half of a ghost variable reading the latch, the other halves the client's (`LatchClient`: `observe` supplies a step's facts of the slot's content, `step` moves the authority), every critical section one `SlotStep` (`Own` / `Wake` / `Park` / `Release` / `Collect`, `valid_step`); `lemma_step_slot_wf`, `lemma_step_view` (the other hashes untouched, the step's hash as its kind says), `lemma_step_keeps_others` (another command's step keeps `lock_ok` and `lock_ready ∨ lock_waiting`); 15 items, no trusted item, nothing calls it yet. **T2-4b (revised)** — no Lipton reordering: the coarse `sched_inv` / `host_inv` hold of every instant of the fine model (`ctx_ok`'s `lock_ready ∨ lock_waiting` is the sequential `acquire`'s loop invariant, so mid-acquire contexts satisfy it; the specification's only cross-thread point is the engine's write). The fine model's state is the authorities' value, not a `TxnSchedulerInner` (a `Vec` has no ghost constructor): **(b1)** `CtxView` (what `ctx_ok` / `host_inv` read of a `TaskContext`: lock, tokens' map, task, owned, callback present), `SchedView { slots: Seq<Map<u64, CtxView>>, id_alloc, lat: LView, pool }`, `fine_inv(SchedView)` = `sched_inv`'s text over it (with `TxnSchedulerInner@: SchedView` and the equivalence `sched_inv(self) <==> fine_inv(self@)` as the bridge to T2-3's statements), and the per-step preservation lemmas: a latch step by one context (`lemma_step_view` + `lemma_step_keeps_others` lifted: the stepping context's lock advances with the step, the others keep `ctx_ok`), a context inserted / removed / changed under its slot, a pool push / pop; **(b1) done 2026-10-22** ([coupling.md](coupling.md) §4.12, [port-audit.md](port-audit.md) §4.25): `txn/sched_view.rs`, `SchedView` with the releasing set (several commands may be releasing at once) and the woken set (a wake-up in flight keeps its command ready), `inv`, the pre-fact lemmas and the per-step preservation lemmas (acquire step, context insert / update / remove, release step / done, pool push / pop, allocator); 13 items; the equivalence with `sched_inv` is left for when the host moves over. **(b2) first cut done 2026-10-22** ([coupling.md](coupling.md) §4.13, [port-audit.md](port-audit.md) §4.26): `txn/sched_ghost.rs` — `SchedGhost` (the authorities: ghost variables per latch and task slot, the allocator's and the pool's, authoritative maps of the releasing and the woken commands whose fragments are the threads' tokens) in `SchedInv` (`AtomicInvariant`, predicate `inv` of the authorities' value); `AcqClient` (the acquire / collect client: holds the task-slot half and the woken token, opens the invariant per step); the client trait carries the call's position; the context's parked flag. **(b2) done 2026-10-22**: `RelClient` (the releasing token in, the woken tokens out, `finish`), the clients' constructors, the issued cids and the taken tasks (pooled flag) as token-carried facts, the ghost steps of the other critical sections (`ghost_gen_id`, `ghost_ctx_insert` / `_update` / `_remove`, `ghost_pool_push` / `_pop`); 29 items with (b1), no trusted item. **(b2)** as planned: the scheduler as the `LatchClient`: `SchedGhost` (the latch authorities, the task-slot authorities over `Map<u64, CtxView>`, the allocator's and the pool's) in `AtomicInvariant<_, SchedGhost, FineInvPred>` whose predicate is `fine_inv` of the authorities' value; the client struct carries the invariant's reference, the thread's own task-slot half and the context it acts for; `observe` reads the facts off `fine_inv`, `step` opens the invariant, moves the latch and task-slot authorities together and closes it with (b1)'s lemma; **(b3)** the concurrent scheduler: the task slots as `RwLock<HashMap<u64, TaskContext>, TaskSlotPred>` (the cell carrying the slot's half), `id_alloc` as vstd's `AtomicU64` with the allocator's ghost, the pool behind a lock, `&self` on `schedule_command` / `acquire_lock_on_wakeup` / `release_latches` / `try_to_wake_up` / `finish_with_err` / `on_read_finished` / `on_write_finished` (the port's exec text unchanged; the proofs the per-step ones), `latches: CLatches`; the sequential `Latches` / `&mut self` scheduler stays as the coarse model until the host runs on the concurrent one. **(b3) design notes (2026-10-22, before the code):** (1) it lives in `scheduler.rs` — a probe confirmed the verifier panics on any struct or signature naming `TaskContext` outside its module; (2) the cells: `TaskSlotCell { map, half: GhostVar<Map<u64, CtxView>> }` with a *closed* predicate (`ctx_view` projects crate-visible fields) and an unfolding lemma, `PoolCell { pool, half: GhostVar<Seq<Task>>, toks: Map<u64, GhostIPointsTo<u64, (Task, bool)>> }` holding the pooled tasks' tokens, the allocator an `AtomicU64<Loc, GhostVar<u64>, AllocPred>` whose `fetch_add` block calls `ghost_gen_id` (so `SchedInv` takes namespace 1, the atomics' is 0, and the ghost steps declare `opens_invariants [ inv.namespace() ]`); (3) the view's context runs ahead of the exec lock within an acquire, so the exec `TaskContext::parked` is set to `!acquired` after the call and the tokens' equality needs the latch calls' promise that a collected token reads the slot's value (`toks_of_steps`, added); (4) the issued token flows `gen_id` → `schedule_command` (the `or_insert_with` branch is the only one: an issued cid is unslotted, a lemma over the half), the taken token `on_schedule` → the pool cell → `next_ready` → the executing thread → the dequeue (`ghost_ctx_remove`), the releasing token the dequeue → `RelClient` → `finish`, the woken tokens `RelClient::finish` → `try_to_wake_up` → `AcqClient::new`. **(b3) step 1 done 2026-10-22** ([port-audit.md](port-audit.md) §4.27): the cells and their predicates, `AllocAtomic` (namespace 2), `CParts` with `wf`, the verified constructor `cnew_parts` (the fine invariant proved of the initial value), `CParts::gen_id` with the issued token (the no-wrap assumption, `host-contract.md` §3.x). **(b3) step 2 done 2026-10-22** ([port-audit.md](port-audit.md) §4.28): `CTxnSchedulerInner` and `schedule_command` / `execute` / `gen_id` / `new_task_context` / `fail_fast_or_check_deadline` with `&self`, verified (the client trait's frozen identity; `lemma_acq_ctx_exec`). **Step 2b done 2026-10-22** ([port-audit.md](port-audit.md) §4.29): one state token per command (`CmdState`: issued / acquiring / parked — deposited in the invariant — / woken / taken / finishing / releasing) in place of the four sets; `sched_view.rs` and `sched_ghost.rs` rewritten, step 2's code follows; 112 items. **Step 3 done 2026-10-23** ([port-audit.md](port-audit.md) §4.30): the wake-up / release group `&self` — `dequeue_task_context`, `acquire_lock_on_wakeup` (collect → `Finishing`, or acquire), `release_latches` (`RelClient`; the woken tokens to `try_to_wake_up`), `try_to_wake_up`, `finish_with_err`; the recursive trio marked `exec_allows_no_decreases_clause` (a listed limitation: termination of a wake-up chain is bounded by the arrivals). **Step 4 done 2026-10-23** ([port-audit.md](port-audit.md) §4.31): `next_ready` (the pool's pop with the task's token), `on_read_finished` / `on_write_finished` `&self` under the executing thread's `Taken` token; the executor's ownership as the token's third flag (`ghost_ctx_own`), the host's deadline event as its own ghost step (`ghost_ctx_deadline`); 128 items, notes 0. **Step 5, part 1 done 2026-10-23** ([port-audit.md](port-audit.md) §4.32): `cnew_for_port` (the concurrent parts from `cnew_parts`, verified; the shims' fields from one `external_body` constructor, `cmisc_fields`, which nothing the proofs read comes from), `try_own_c` (the executing thread's ownership with its token: the flag set in the token, `ghost_ctx_own`), `host_deadline_exceeded` `&self` (`ghost_ctx_deadline`; the race with `try_own_c` is the slot's lock). **(c) step 1 done 2026-10-23** ([port-audit.md](port-audit.md) §4.33, [coupling.md](coupling.md) §4.14): the store layer in the atomic invariant (`sched_store.rs`), the ghost steps keeping it, the effect / arrival / gc / environment steps; `Done(task)` as the state after the effect; 146/0, notes 0. **(c) step 2 done 2026-10-23** ([port-audit.md](port-audit.md) §4.34): `ECell` / `EPred` and `CHost` with `&self` steps (in `scheduler.rs`: a module of its own panics the verifier on `InFlight`), the environment's events as lock-holding calls, the executing thread's `try_own_agree` / `agree_c` / `effect_c`; the one listed premise `cmd_view_ok` at the snapshot ([host-contract.md](host-contract.md) §3.y); 162/0, notes 0. **(c) step 3 done 2026-10-23** ([port-audit.md](port-audit.md) §4.35): `work_once` / `worker` / `spawn_worker` over `Arc<CHost>` through `vstd::thread::spawn` (the closure's precondition the host's `wf`); `E: Sync`; two `unsafe impl Sync` markers for the write-only lock cells (listed); 107/0, notes 0. **(d) done 2026-10-23** ([port-audit.md](port-audit.md) §4.36): scenario M — four worker threads over a shared `CHost` with twelve contending commits, interleaving-free summary lines recorded (`expected.txt` 190 lines), runs identical. **T2-4 complete**: the concurrent scheduler, latches, store layer and host are verified, threads run them. Next: the two fidelity items — (i) the disjoint-transactions premise of the arrival event replaced by a current check at the effect (framework §9.4; the case real TiKV allows: a client's Commit and a resolver's command on the same transaction in flight together). **Plan (2026-10-23):** `cmd_ready` splits into the *stable* part — the kind's static premises (keys hosted, transaction known, costs) and its evidence (`begun`, `ticketed`, `authorized`, `cancelled`: fields that only grow) — and the *freshness* part (`fresh_at`, `fresh_start`, `rl_fresh`: "no record of this transaction at this key yet"), which is exactly what another command of the same transaction can spend. Only the stable part travels from the arrival (the arrival token, the store layer's live clause); the freshness is derived at the effect from the view the code checked, through the coupling: a key the certificate commits has the transaction's lock (`commit_outcome Some`: `lock.ts == start_ts`) ⇒ `replay(log).locks[k] == t` ⇒ `t` installed nothing at `k`, and no other `u` installed at `k` with `cts` because tickets are injective (`run_wf`) and `ticketed(env, t, cts)`; a key the certificate skips (`None`: `installs(v, k, t, c)`) needs no freshness because the chain appends no segment for it — `lemma_commit_segments`' uniform `fresh_at` premise is weakened to the committed keys. Likewise `fresh_start` for cleanup / rollback / check (the lock is `t`'s, or the code's write-record check says rolled back / committed and the outcome is a collapse or an error) and `rl_fresh` per lock for the resolves. With freshness derived, `lemma_ready_kept` and the pairwise-disjointness clauses leave `store_ok`, the `in_use` set and `ghost_store_gc` go, and the arrival event's premise is the stable part alone — which no later effect can break, so the duplicate-in-flight case is admitted and the executable harness can deliver it. Per kind: a lemma `lemma_<kind>_fresh_from_view` (coupling + the outcomes' view facts + evidence + `run_wf` ⇒ the freshness the segment lemma needs), the segment lemma's premise weakened, `run_effect`'s `cmd_ready` premise replaced by the stable part; the sequential drivers keep their contracts (the stable part implies what they required at a fresh store). **Step 1 done 2026-10-23** ([port-audit.md](port-audit.md) §4.37): `cmd_stable`, the commit's view-derived freshness, the abort kinds' evidence-derived freshness, `run_effect` on the stable part; 117/0. **Step 2 done 2026-10-23** ([port-audit.md](port-audit.md) §4.38): the resolves on `rl_fresh_of`, `cmd_stable` complete for the six kinds; 273/0. **Step 3 done 2026-10-23** ([port-audit.md](port-audit.md) §4.39): the store layer on `cmd_stable`, the disjointness clauses, the set in use and its refresh gone, the arrival event's premise the stable part; harness scenario M2 (three commands of one transaction in flight); 145/0. **Fidelity item (i) done.** **(ii) done 2026-10-23** ([port-audit.md](port-audit.md) §4.40): `run_effect_exec` off the lock, `lemma_effect_certify` at the write, `CHost::effect` holding the engine's lock for the write alone; 111/0. **Prewrite into the concurrent host done 2026-10-23** ([port-audit.md](port-audit.md) §4.41: `prewrite_static` + `begun`; the chain's stability and held lemmas; the certificate names its reply; the finish path's `new_acquired_locks` premise gone; harness M3). **Fidelity baseline taken 2026-10-23** ([port-audit.md](port-audit.md) §4.42: diff-1 94.9 %, diff-2 figures against the three seeds; the lint parameterised for other ports). Next: the T3 estimate; the open items (the read phase's scan; the sequential `Host` on `cmd_stable`; the lint's classifier for proof-mode bodies). (ii) the certificate re-based at the write with the decision core computed off the engine lock (framework §9.6 Exchange: TiKV's `process_write` runs on the snapshot without the engine, raftstore serialises the writes); then Prewrite into the host (T2-3d's follow-up), the `port_diff2_lint` baseline, and the T3 estimate. **(c) as planned (2026-10-23), the store in the invariant and the host's steps as threads:** (1) the engine behind `RwLock<ECell<E>, EPred>` with `ECell { e, half: GhostVar<StoreSt> }`, `StoreSt` the engine's specification state (cfg, id, log, view, env, sched, toks_id) and the predicate `half@ == st_of(e)`; the authority `store: GhostVarAuth<StoreSt>` joins `SchedGhost`, and `inv` gains a store layer `store_ok(v, st)`: `run_ok` of `st`, `st.toks_id == k.tok_id`, every live command (`live_cmd(v, c)`: the context's task while acquiring / parked / woken, the token's task when taken) ready at `st` (`cmd_ready`), the live commands' transactions pairwise disjoint, and an owned token's recorded token map equal to its context's (`Taken(task, false, true)` grows a `toks` component recorded by `try_own_c`, so the executing thread reads its context's tokens back at the effect). (2) The premises become resources, since a premise about the shared state cannot be a precondition of a call that does not hold it: the environment's events (`begin`, `issue_commit`, `snapshot_ts`, and a new `arrive`) are called by the environment's driver under the engine's lock with their premises as ordinary preconditions on the locked engine; `arrive` mints an *arrival token* (one per request, `GhostIMapAuth` in the invariant) whose authority says the request is ready at the current store and acts for transactions no arrived-or-live command acts for — readiness is then preserved by every effect through the T2-3d frame lemmas (the reason to keep it in the invariant from the arrival rather than assume it at the effect), and `CHost::arrive(&self, c, cb, Tracked(arrival))` consumes the token at `ghost_ctx_insert`. The sequential host's "no live command shares the request's transactions" precondition is thus the arrival event's precondition (its driver proves it in the verified scenario; the executable harness can only respect it). (3) `CHost { e: RwLock<ECell<E>, EPred>, sched: CTxnSchedulerInner<L>, inv }` with `&self` steps: `arrive`, `run_next` (the pool's pop with the token; the snapshot under the engine's read lock with `agree` — the tokens read the snapshot's slices — and `try_own_c` recording them), `effect` (the engine's write lock: `agree` again — the tokens read the current slices, so the held hashes' slices are the snapshot's — the certificate at the snapshot carried as T2-3c does, `write_held` as the linearization point, `on_write_finished` with the token), `deadline`; the theorem is each step's contract (the invariant is the atomic invariant's predicate, held at every instant), and `theorem_run` of the store's run follows from `run_ok` in it. (4) Threads: `vstd::thread::spawn` over an `Arc<CHost>`, each running steps; the `Send`/`Sync` obligations are the cells' (`RwLock` with tracked ghost inside). The `InFlight` bookkeeping of the sequential host (the snapshots `Vec`) becomes the executing thread's locals. **(d)** the multi-threaded differential harness aligned by the engine order; `port_diff2_lint` baseline. (Was: `acquire_lock_on_wakeup` (the `Woken` token in), the release group (`release_latches` with `RelClient`, `try_to_wake_up`, `finish_with_err`, `dequeue_task_context`), `on_read_finished` / `on_write_finished`, `next_ready`; then the Host over the concurrent scheduler. **T2-4c** the task slots as `RwLock<HashMap<u64, TaskContext>, SlotInv>` with `&self` methods and `id_alloc` atomic, the host's steps as threads (`vstd::thread::spawn`) over a shared `Arc` of the scheduler, the engine's `write_held` as an effect's linearization point (its tokens already make it local); **T2-4d** the multi-threaded differential harness aligned by the engine order; the `port_diff2_lint` baseline. Prewrite into the host (T2-3d's follow-up) comes after. |
| | **Port step done 2026-10-20** (the proof work follows): the slice's files seeded (`txn/{mod,latch,txn_status_cache}.rs`, `commands/{mod,macros,prewrite,commit}.rs`, `actions/{mod,prewrite,commit,common,check_data_constraint}.rs`, `storage/{types,errors}.rs`, `lock_manager/mod.rs`; `deadline`, `lru`, `fxhash` verbatim as shims), the 20 other commands **excluded by the seed** as a parameter (`EXCLUDED_COMMANDS`: declarations, re-exports, variants, conversions, dispatch arms dropped and counted; T1b shortens the list); the whole crate builds, 49 files / 32,466 lines / 96.8 % verbatim ([port-audit.md](port-audit.md) §4.5–4.6). |
| | **Spec side done 2026-10-20**: `ghost_log.rs` supports `IssueCommit`, `CommitPrimary`, `ResolveCommit`, `ObserveStatus`, `ReadKey` (with `Prewrite`, `Begin`, `Snapshot`); the store projection gains `lock_min` (the lock record's minimum commit timestamp); evidence `Ev` gains the ticket, the primary's commit, the snapshot and the TSO node's claims; `compose.rs`: `partition_ok` with `lock_min_ok` (a primary's lock minimum **is** `lower[t]`, a secondary's is at most it), the pushed-transaction and initial-floor facts; `lemma_compose_<action>` per action (eight lifts); 51 items verified, 0 trigger notes. Record: [coupling.md](coupling.md) §1. |
| | **Exec side, the first certificate, 2026-10-20**: the slice's files are in `verus!` ([port-audit.md](port-audit.md) §4.7: 96.0 % verbatim, `trusted.txt` 154 items); the readers (`load_lock`, `seek_write`, `get_write_with_commit_ts`, `get_txn_commit_record`) and the write buffer have contracts over the snapshot's view; the Couple is `surface/couple.rs`; `actions::commit::commit` ensures `commit_outcome`, `lemma_commit_cert` lifts it to `local_cert` for `CommitPrimary` / `ResolveCommit` with the Couple preserved, `Commit::process_write` ensures the chain over its keys through the trait-level `gate`/`cert` of `WriteCommand` ([coupling.md](coupling.md) §2, §3, §5; [gate.md](gate.md) rows G1–G2, RL1–RL3, C1–C2). Next: prewrite (`actions/prewrite.rs`, `commands/prewrite.rs`), the point read, the latch, then the composition's discharge of `store_facts` / `fresh_at` and the store contract. |
| | **Prewrite action, 2026-10-20**: `actions/prewrite.rs` in `verus!` (`prewrite_gate`, `prewrite_outcome`, `lock_batch`/`lock_shape`; `check_for_newer_version` and `write_lock` with contracts; the gated-out arms dead or trusted at the signature), `lemma_prewrite_cert` in `surface/couple.rs` ([coupling.md](coupling.md) §3 Prewrite, §5 rows; [gate.md](gate.md) G3, G4, H1 made precise). Next: `Prewriter::process_write` (the chain over the mutations, `can_skip_constraint_check`, the completion without a write), then the point read. |
| | **Prewrite command, 2026-10-20**: `commands/prewrite.rs` in `verus!` with `prewriter_gate` / `prewriter_cert` (the chain over the mutations in the order processed, or the completion without a write), `PrewriteKind`'s forward scan verified against `has_data_in_range`'s contract (`lemma_range_empty`), the context and the prewrite reply in `verus!` ([coupling.md](coupling.md) §3 Prewrite, the command; [gate.md](gate.md) G5, C3). Both write commands of the slice now carry certificates. Next: the point read (`point_getter.rs` → `ReadKey`), the latch, the composition's discharge. |
| | **Point read, 2026-10-20**: `mvcc/reader/point_getter.rs` in `verus!` (`pg_gate`, `read_lock_ok`, `read_value_ok`; the cursor walk proved through `lemma_seek_found` / `lemma_next_version` / `lemma_next_miss`), `lemma_read_cert` in `surface/couple.rs` (`readable_local` + `latest_local` with `newest_writer`); `view_ok` gains positive timestamps ([coupling.md](coupling.md) §3 point read, §5 row; [gate.md](gate.md) G6, RL2). **All three paths of the slice carry certificates**, and the certificates' spec-side hypotheses (`store_facts`, `fresh_at`, `fresh_start`) are discharged from the composed state's `wf` (`lemma_store_facts` / `lemma_fresh_at` / `lemma_fresh_start`, `surface/couple.rs`): the chain from the verbatim code to the spec's `step` is closed at the level of one command over one snapshot. Next: the latch (T2-fw first), windows / effect / receipt (the store contract that appends the certified batches to `H` and makes the snapshot a certified prefix), the drivers. |
| | **The chain as segments, 2026-10-20**: `surface/segments.rs` folds a command's certified chain into the store's log (`commit_log`, `prewrite_log`; `lemma_commit_segments`, `lemma_prewrite_segments`: one `action_seg` per key written, the Couple threaded through the batch, `store_facts` and the keys' freshness carried across the keys) and proves certificate stability (`lemma_commit_chain_stable`, `lemma_prewrite_chain_stable`, with the frame lemmas `lemma_*_chain_untouched`): the candidate change `Δ` of §3.2 and the stability lemma of §3.4 exist as theorems; interleaving (i) is a composition of them ([coupling.md](coupling.md) §4.1–4.2). Next: the store contract (effect / receipt / certified-prefix snapshot, §3.3), the latch (T2-fw), the drivers. |
| | **The store contract and the drivers, 2026-10-20**: `surface/store.rs` (the `Engine` host trait of §3.3 / §3.5 / §3.6 (b): history + view, `store_inv`, `snapshot` / `read_snapshot` / `write` / `complete` / `applied`, the read's segment appended at its snapshot: `read_log`, `lemma_read_log_inv`) and `surface/drivers.rs` (interleavings (i), (ii), (iv) and the prewrite-then-commit run as verified exec functions over the verbatim `process_write`s; 76 items verified over the five modules touched; `prewriter_cert` now exposes the scan's index permutation). Acceptance point (2) has its three paths' contracts with verified instances; (3) has three of the four interleavings as proofs (the differential tests and (iii) pending). [coupling.md](coupling.md) §4.3–4.4. Next: `latch.rs` (T2-fw), (iii), the in-memory engine and the differential tests, the composition of a driver's history (acceptance point 1 proper). |
| | **The latch, 2026-10-20**: `txn/latch.rs` in `verus!` (the queue's `compact` specification; `owner` / `queued`; `acquire` / `release` with `lock_ready` / `lock_ok` / `lock_waiting` / `released`; the slot mutex sequentialised, T2 puts it back), driver (iii) `drive_latch_parked` (parked, woken by the holder's release, re-acquired, completed; the commit bridge now keeps every key's freshness at another timestamp), `lemma_latched_disjoint` (the latches discharge the drivers' `disjoint_keys`); 7 forwards in the manifest ([coupling.md](coupling.md) §4.5, [port-audit.md](port-audit.md) §4.7). Acceptance point (3): the four interleavings are proofs; the differential tests remain. |
| | **Acceptance point 1 proper, 2026-10-21**: `src/protocol/TiKV/compose_ext.rs` (a complete run extended by one segment: `lemma_extend`, `lemma_final_replay` / `lemma_final_inv`, `lemma_composed_init`), `surface/compose_bridge.rs` (the single-store run's state, the evidence of the slice's labels, the bridges' folded logs composed, the environment's actions), the `Engine` contract with the environment's log and the schedule (`write` / `complete` require the appended history composed; hooks `begin` / `snapshot_ts` / `issue_commit` / `observe`), the drivers carrying `run_ok`, `drive_run` (prewrite → the client's lock check → `issue_commit` → the primary's commit → `observe` → the secondaries' commit) and `theorem_run` (the run is a behaviour of the spec with `inv` at every state). [coupling.md](coupling.md) §4.6, [gate.md](gate.md) C4. **The chain from the verbatim code to the spec is closed end to end**; the differential tests and the in-memory engine remain (acceptance point 3's regressions). |
| | **Acceptance point 3's regressions, 2026-10-21**: `scripts/bench/tikv/` — the verified drivers on an in-memory engine (`harness.rs`: `MemEngine` / `MemSnap` behind the `Snapshot` / `Engine` contracts, a test double declared to the verifier and not verified) over five scenarios (the run of the slice; the four interleavings (i)–(iv)), printing what every step read and wrote; `run.sh` builds it with `verus --compile --no-verify` and compares the trace with the recorded `expected.txt` (55 lines; `--record` re-records). Wired into the rolling job of `ci_local.sh`. What it checks: the drivers run on a real store and do what their contracts say (the primary's record then the secondaries', the duplicate completing without a write, the read below the commit returning nothing, the parked command woken and failing on the key its lock no longer covers); what it does not: the trusted contracts (the cursor, the codec), which only a conformance test against the real engine would. A differential test against the original TiKV needs the original built, out of scope here. Also: `compose.rs`'s `lemma_update_chars` spelled out conjunct by conjunct after it became brittle under the new modules (the rolling job of 0b0d11d1 failed on it; 22/0 after). |
| **T2-fw** (in parallel with T-slice, on `experiments/ghost-log/contract-example`) | three small instances the framework lacks: a queue-based logical lock yielding ownership tokens (not a guard); a commit point separate from the unlock, written by a callback-driven hook; an unlocked read bound to a certified prefix | verified with negatives; `../theory/contract-framework.md` §12 extended |
| **T3** (separate project, not scheduled) | T3a: the spec extension (async commit's `Prewrite` with secondaries and a participant-computed `min_commit_ts`, `max_ts` as state, commit at the maximum of the minima, reads through the lock table; safety re-proved; no TLA+ to lean on). T3b: the async branches of `prewrite.rs`, `check_secondary_locks`, `read_key_check`; the concurrency manager (`max_ts` as the atomic window of framework §9.2; the lock table's `KeyHandle`, nine `unsafe` sites, as trusted shims with per-key ownership contracts); the rely "lock table empty" leaves `gate.md`; #16620 reclassified | **Estimate (2026-10-23, T1+T2 a theorem at 2e987649).** Sizes at the pin: `concurrency_manager` 1,700 lines (`lib.rs` 1,185 with `update_max_ts`'s limit policy, `lock_table.rs` 357, `key_handle.rs` 158, nine `unsafe`); `check_secondary_locks.rs` 495 (a new command); the async branches of `actions/prewrite.rs` (94 mentions) and `commands/prewrite.rs` (110: secondaries, `min_commit_ts`, 1PC fallback, `OnCommitted` reply policy); the read side's `max_ts` pushes live above the ported slice (`storage/mod.rs`'s read entry points), so a slice of them joins. The spec today: `model.rs` 311 + `safety.rs` 489 lines for the classic gate. **T3a** (spec + safety, no TLA+ to lean on): `Prewrite` with the secondaries list and a participant-computed `min_commit_ts`, `max_ts` per store as state pushed by every read, an `AsyncCommit{t, ts}` decided at the maximum of the minima with no TSO ticket, `CheckSecondaryLocks` as the recovery's decision, reads through the lock table (a lock visible before it is persisted); the SI visibility proof re-done around "a computed commit timestamp exceeds every read timestamp a participant served before writing its lock" — the crux; ≈1.5–2 weeks. **T3b** (code): the async branches as the classic ones were (gate + certificate per branch), `check_secondary_locks` end to end, the concurrency manager as trusted shims with contracts (`max_ts` as the atomic window of framework §9.2 — its real promise is `max_ts ≥ argument`, not fail-closed validity, `boundary-study.md` §2; the lock table's `KeyHandle` with per-key ownership), the Couple extended with the lock table for reads; ≈2–3 weeks. **T3c** (host): the `OnCommitted` reply before the apply in the scheduler's finish, the reads' `max_ts` push as a host step, the mixed-history harness (classic and async transactions together, #16620's shape); ≈1 week. **Total ≈5–6 weeks.** Where findings are expected: contract-level (the `update_max_ts` promise under PD unavailability and non-TiDB origins; read paths that reach a snapshot without the push — stale / follower reads), the class of tidb#69833, not crashes in the pin. |
| | **T3a plan, 2026-10-23** (the spec extension, in place in `src/protocol/TiKV/model.rs`; the classic actions keep their shape so the T1/T2 coupling stands). *New state*: `mins: Map<(txn, key), ts>` (the participant minimum a prewrite recorded in its lock — `lock.min_commit_ts`), `async_decided: Set<txn>` (transactions whose commit was decided from the minima), `fence: Set<(txn, key)>` (a protected rollback written by an observer at a secondary it found unlocked — `check_secondary_locks`; never collapsed). *New actions*: `PrewriteAsync{t, k, min}` = `Prewrite`'s guard plus `min > t` and `min` above every read recorded at `k` (no `read_high` state: the `reads` set is the record; the code's store-wide `max_ts`, pushed by `update_max_ts` before each read's lock check, bounds them), records `mins[(t,k)]` (and raises `lower[t]` when `k` is the primary: the primary lock's minimum is the floor); faithful as one action because `async_commit_timestamps` reads `max_ts` and stores the memory lock under the key handle's mutex, which `read_key_check` also takes. `DecideAsync{t, ts}` = the async commit point: pending, not cancelled, every key locked with a minimum, `ts` the maximum of the minima, `ts >= lower[t]`; sets `commits[t] = tickets[t] = ts` with no TSO ticket and no primary install — the primary installs later through `ResolveCommit` like a secondary (the resolver and the client both commit the primary with `ResolveLock`/`Commit` at the computed `ts`). `FenceSecondary{t, k}` = `k` a secondary, `t` neither owning nor installed at `k`: records the fence. *Guards changed*: `Prewrite`'s write-conflict clause `commits[u] < t` → `<= t` (the code's check is `commit_ts > start_ts`; equality is reachable once commit timestamps are not TSO values) and `!fence ∋ (t,k)`; `IssueCommit` adds `ts >= mins[(t,k)]` for every recorded minimum and `some key has no minimum` (the client's rule: TSO only after a fallback; an all-async transaction is decided from the minima, so a resolver computing the same maximum agrees with the client); `AbortPrimary` is disabled when the primary is async-locked unless `t` is fenced or some key has no minimum (`check_txn_status` never rolls back an async lock; the client's `force_sync_commit` only after its fallback); `ResolveAbort` also enabled when `t` is fenced; `Cancel` only for transactions with no minimum (an async abandonment is a fence or the primary's rollback). *Invariants*: `wf`'s ticket uniqueness (`<= clock`, `!= a begun transaction`, injective) restricted to tickets not in `async_decided`; `commits ∋ t ⇒ installed(t, primary) ∨ async_decided ∋ t`; `rollback ∋ (t,k) ⇒ aborted ∨ cancelled ∨ fenced(t)`; `lock_order` and `write_conflict_free` with `<=`; `async_fences` (a pending, uncancelled transaction with a data-key minimum at or below a read's timestamp has `lower[t]` above it), `async_locks` (a pending, uncancelled transaction owns every key it holds a minimum at), `min_sound` (a ticket of an unaborted transaction is at least each of its minima; an async decision equals the maximum), `fence_sound` (a fenced key is never owned or installed by its transaction, which never commits). *Why safety survives*: `read_fences` keeps holding for async tickets (from `async_fences` + the ticket at or above the minima), so `snapshot_safe` at the commit is the classic argument; at `DecideAsync`, every read at or above `ts` on a data key would have found the lock (min ≤ read ts ⇒ `lower > read ts` ⇒ `ts >= lower > read ts`) or was recorded before the minimum was chosen (min > read ts). *What the extension exposes for T3b/T3c* (hazards the coupling must discharge, not spec facts): the client's fallback/TSO rule, the client's cancellation of an async transaction whose late prewrite may still land, the overlapped rollback (`fresh_at` / `fresh_start` weaken: a commit at a begun transaction's timestamp is reachable — #16620's shape), the resolver's commits mapping to `ResolveCommit` under `commit_auth` from its own `DecideAsync` (needs the `AbortPrimary` restriction). Verified baseline before the change: `protocol::TiKV::{model,safety}` 17/0. |
| | **T3a step 1 done, 2026-10-23** (the extension in `model.rs`, the safety re-proof in `safety.rs`; `protocol::TiKV::{model,safety}` 19/0 at the default rlimit). Two departures from the plan row above: no `read_high` state — `PrewriteAsync`'s guard quantifies over the `reads` set directly (`min` above every read recorded at the key), which keeps the classic composition (`compose.rs`'s `global`) untouched but for three empty fields; and `async_fences` / `async_locks` exclude fenced transactions (a fenced transaction's secondaries may be rolled back while it is still "pending"). What the proof needed beyond the plan: `wf` gains "a TSO ticket of an unaborted transaction has a key without a minimum" (so a classic commit never lands on an all-async transaction), `commit_predecessor` now from `all_locked` alone (shared by the classic commit and the decision), `fenced_not_locked`, and the `wf` clauses spelled out one by one in `step_wf` (the postcondition as a whole was brittle). **Mutations** (each the one change, verified, model restored): no read fence in `PrewriteAsync` → `step_async`'s `min > r.ts` fails (2 errors); no `ts >= lower[t]` in `DecideAsync` → `step_wf`'s `commits >= lower` and `step_reads`'s decision case fail (2 errors); `AbortPrimary` unrestricted → 19/0. So the `AbortPrimary` restriction is a protocol rule the coupling will need (a resolver's secondary commit after its all-locked observation), not a safety premise — recorded here so T3b does not mistake it for one. |
| | **T3a step 2 done, 2026-10-23**: the positive witness `src/protocol/TiKV/t3a_instance.rs` (18/0) — one concrete behaviour of sixteen steps through every new action: transaction 1 reads at 2, prewrites both keys asynchronously with minimum 3, is decided at 3 with no TSO ticket, is observed and installs the primary and the secondary through `ResolveCommit`, and a read at 4 sees it; transaction 6 prewrites its primary asynchronously, an observer fences its unlocked secondary, the primary is rolled back under the fence and the secondary resolved. `theorem_t3a_witness`: `behavior` holds, so none of `PrewriteAsync` / `DecideAsync` / `FenceSecondary` (nor `AbortPrimary`'s fence clause, nor `ResolveAbort`'s) is vacuous, and `theorem_safety` gives `inv` at every state. With the three mutations of step 1 this is the spec's control pair: the guards are needed, and they are satisfiable. **T3a is the spec and its proof; what remains of it is reading**: the bug-shape check (does the spec let through #16620's overlapped rollback, the fallback race, the client's cancellation of an async transaction whose late prewrite lands — the plan row lists them as coupling hazards, i.e. the spec rejects them and T3b must show the code does too). T3b (the code: the async branches of `prewrite.rs`, `check_secondary_locks`, the concurrency manager as trusted shims) is next. |

No estimates beyond the slice are given here: the slice's outcome sets them. The slice itself is
expected to take several weeks (types port, three commands, the latch proof, the store contract, three
interleavings).

## 6. Fidelity

As the other ports: the diff-1 ledger (`port-audit.md`), `port_diff2_lint.py` against the baseline once
it exists, and differential testing of the port against the pinned original on recorded command
histories, from T-slice on with interleaved multi-threaded histories. The oracle for interleaved runs is
**the engine's order**, not the latch order: the latch order says nothing about commands on disjoint keys
or about reads, which take no latch. There is no ready-made interface for it: `write_to_db` returns a
`SequenceNumber` only on the `disable_wal` path (`apply.rs:581-615` of the pin) and one engine write may
carry several commands' batches. The harness therefore builds the mapping itself (instrumentation at the
apply path or the engine snapshot's sequence) from each command's effect to its position in the engine
order and from each snapshot to the position it was taken at; with it, each read of one execution is
aligned with the exact set of effects it saw, which is the runtime form of §3.3's "a snapshot is a
certified prefix". The rewrite's eight histories and its native-RocksDB conformance harness
(`model-plan.md` §7 of `work/tikv-2pc`) are the starting corpus.

## 7. Risks

1. **Certificate stability fails for some action** (§3.4): a guard that reads an unstable fact outside
   the latched set. The slice fills the frame table for three actions; T1b for the rest. If one fails, the
   remedies are, in order: an existing re-check in the original code that the contract did not yet use;
   evidence the request already carries; a weaker contract for that command; a narrower gate. Never an
   added latch (the port changes no logic).
2. **The store contract is stronger than raftstore gives.** §3.3 assumes one atomic effect event per batch
   and snapshots at effect boundaries; `apply.rs`'s deferred flush (`:465`) and the multi-batch
   `resolve_lock` (`boundary-study.md` §5) are where to look. Interleaving (ii) is the test.
3. **The latch queue proof** (§3.5) is a new kind of proof for the repository (a protocol over a shared
   queue, not a lock type); partial acquisition and wake-ups are the hard part. T2-fw's first instance
   de-risks it before the verbatim `latch.rs`.
4. **The codec contract is wrong in a corner**: lock-format evolution inside the trusted `parse`.
   Mitigation: the legacy encodings stated explicitly; a differential test on recorded CF_LOCK bytes.
5. **Verus and the port's shape**: `MvccTxn` and the readers are generic over `Snapshot`; iterators
   (`Cursor`) and `Cow` values may need shims (kad's `std_specs` is the precedent). Budgeted in T1a.
6. **rlimit**: long match trees in the commands; module-mode verification at rlimit 10 is the gate
   (`../raftrs/roadmap.md` §3, the A16 lesson). Split proofs by command, not by raising the limit.

## 8. Non-goals

Pessimistic transactions and the lock manager (`server/lock_manager`), flashback and import paths, the
coprocessor and range scans (the scanner), raw KV, follower and stale reads, GC's range enumeration,
TiDB's transaction-level isolation, deadlock freedom and fairness of the latches, the Raft and RocksDB
layers and crash durability (`../raftrs/roadmap.md` §4.1), mixed-version lock formats.

## 9. The review of the first draft (2026-10-20)

An outside review of the draft of the same day accepted the direction (verbatim port; core, concurrency
and protocol extension kept apart; gate, host contracts and trusted base listed up front) and found five
places where §3 could not yet serve as the contract of a proof. All five were confirmed against the pinned
source and the old spec, and this revision is the result:

1. *The callback is not the effect.* Raftstore writes to the engine before `ApplyRes` reaches the peer
   and the callback runs; reads take engine snapshots without latches. The draft appended the log at the
   callback, so a read between effect and callback saw data the log did not have. Now §3.3: the effect
   event (the engine write, part of the store contract) appends `Δ`; the callback is a receipt.
2. *A snapshot certificate is not usable at effect by holding `K` alone.* Guards read transaction state
   beyond `K`; a whole-map `Set` from a stale snapshot overwrites another command's lock. Now §3.4:
   per-key fields, the `frame` condition, and certificate stability as the architecture's first lemma,
   checked action by action in the slice.
3. *The write buffer cannot be the open segment.* A `Set` in `H` replays; the open segment cannot mean
   "not yet effective". Now §3.2: a candidate `Δ` with its certificate, outside `H` until the effect event.
4. *TiKV's latch is a queue protocol, not a guard.* The exclusivity comes from being at the front of each
   key's queue across waits and wake-ups; proving that it yields the framework's ownership tokens is T2's
   core, which the row-lock instances did not cover. Now §3.5 and T2-fw's first instance.
5. *A store's log does not replay the global spec.* `Begin`/`Snapshot` require `t > clock`; requests
   arrive out of timestamp order. Now §3.1: environment actions in their own sequence, requests carrying
   evidence, a store's log holding only the store's per-key actions, the composition folding stores and
   environment.

The review also moved the order: a thin end-to-end slice with three interleavings before any bulk port,
T1+T2 as the one claim, T3 estimated separately. §5 follows that.

**Second round (same day).** The second review accepted the revision as a plan to start T0 and the slice
on, and found one architectural gap left and three contracts to complete; all confirmed and applied:

1. *The formulas had not followed §3.1.* With `Begin` out of the store's log, `replay(H_store)` has no
   `lower[t]`, so "segments hold from `replay(H_snap)`" and "`action_holds` = `step`" were wrong. Now
   §3.4 has two layers, a local certificate over the store's projections and the request's evidence, and
   a composition lemma per action lifting it to the spec's `step` on the composed state; §3.1 names the
   projections and says how the environment sequence is scheduled from evidence marks through
   `ComposeProtocolEnv` (idempotent `eadmits`). The lemma is the slice's first acceptance point.
2. *Stability is of facts, not fields.* `theorem_no_reversal` does not cover `lower`; "not committed" is
   never stable. Now the frame table of §3.4 lists facts with their stability arguments, and risk 1 no
   longer offers "more keys latched", which would violate the port discipline.
3. *Completion without a write.* Empty `WriteData` completes without the engine; a duplicate commit's
   success rests on the snapshot's facts. Now §3.5's second branch, `reply_ok` taking the snapshot's
   state, and interleaving (iv).
4. *GC and the oracle.* GC is excluded on the modeled keyspace for T1+T2 as a rely (§3.6 (e)); the
   differential oracle is the engine's sequence number, not the latch order (§6).

**Third round (same day).** The third review found two conflicts in the new §3.1 and a definition gap in
§3.4, all confirmed against `ghost_log_compose.rs` (environment steps move no node component), the old
spec (`Begin` initializes `lower`; `step = enabled ∧ n == apply`) and `apply.rs` (`write_to_db`'s
sequence number is optional and only set without WAL):

1. *Scheduling an environment action at its first evidence does not survive out-of-order arrival.* The
   environment's history is now its own, in issue order, scheduled independently of any store's log
   (preferred form: the TSO/client as a node of the plain `ComposeProtocol`, its log written by a trusted
   hook); evidence marks are passive references for the causal schedule.
2. *`lower` had two writers in two components.* It is now derived from `initial_floor` (environment) and
   `pushed` (primary store), with a view lemma re-deriving the old spec's state and steps.
3. *`local_cert` proved only the guard.* It now has the guard, the local effect (`apply` restricted to the
   store) and the frame on untouched local state, so the composition lemma reaches the old `step`.

Also applied: the stability table's wording for `lower[t] = m`; the scheduler contract's third way to
release (completion without a write); §6 no longer assumes a ready-made sequence-number interface and the
T2 row no longer names the latch order as an oracle; T0's acceptance is now a pure-spec composition
instance (two out-of-order `Begin`s and one `Prewrite`), to pass before any TiKV code is ported.
