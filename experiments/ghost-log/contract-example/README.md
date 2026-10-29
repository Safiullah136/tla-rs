# An Executable, Verified Example of the Contract Framework

This example implements the two proof obligations of the
[contract framework](../../../docs/ghost-log/theory/contract-framework.md) in Verus. An append service
performs batching, then snapshotting, then crash recovery. Every operation maintains the same `Couple`
and `Inv`, and the same `Segment/Close` interfaces certify closed intervals.

The threaded version places the concrete data and the sole authoritative log in `Arc<RwLock<…>>`.
The original single-writer/query example is retained. [multiwriter.rs](multiwriter.rs) adds two writers,
each appending batches of arbitrary size, with queries and individual Acks interleaved between critical
sections.

A separate [table.rs](table.rs) example verifies fine-grained concurrency: each row has a lock, the whole
table shares one ghost log, and critical sections on different rows can overlap. See §4.6.

The experiment tests whether the framework can organize these proofs in executable code. It does not
compare proof costs with direct refinement, or interleave all three patterns in a single execution.

## 1. Follow the complete execution

The `example()` function in [examples.rs](examples.rs) is an executable, verified call sequence:

```rust
let mut server = Server::new();
let mut batch = Vec::new();
batch.push(10);
batch.push(20);
examples::batch_scenario(&mut server, &batch, 1);
server.compact();
server.install();
server.stage(30);
server.crash();
server.load();
server.crash();   // Crash again during Loading.
server.load();
server.restore();
server.deliver(0);
server.deliver(1);
server.deliver(2);
```

`examples::batch_scenario(server, batch, limit)` is a sequential verification driver. It writes a complete
batch, issues one query, sends each Ack, and closes the log. Its parameters cover every batch size,
including an empty batch. The service's `persist_batch/reply/ack` operations each preserve `Inv` while
the interval is open. Sequential and concurrent clients share these operations and can choose other
orders allowed by their contracts.

The batch `[10,20]` is just one call. Its log is
`Persist(10), Persist(20), SendReply(1,false), SendAck(1), SendAck(2)`. The closing proof constructs the valid
path `Append(10); Append(20); Query(1)` and appends `Close` to the physical log. The function contracts
specify the data, log, and message sequences for an arbitrary batch, with neither a fixed length nor a
requirement that the prior history be empty.

Compaction changes the RAM representation from `(0,0,[10,20])` to `(2,30,[])` while retaining the logical
sequence `[10,20]`. `install` writes the compacted image to the modeled durable store. The private buffer's
`30` has not committed or produced output and can be discarded on a crash. Recovery reconstructs the RAM
representation from the durable image; the query reply and two Acks are then delivered.

The postcondition includes the complete receive sequence `[Reply(1,false), Ack(1), Ack(2)]` and a valid
action sequence from the spec's initial state to the final replay state. Observation preservation is
therefore checked on actual deliveries, not obtained by leaving the receive history empty.

## 2. Implementing the two proof obligations

All relevant implementation functions require and preserve:

```text
Inv(c) = Couple(c, c.log)
       ∧ Valid(init, c.log)
       ∧ LogInv(init, c.log)
```

The original sequential instance has no additional request or storage-version identities, so its
auxiliary history predicate is `I(H)=true`. The concurrent batching instances in §4 reuse that `Inv` and
carry history tokens across lock acquisitions without introducing another source of protocol progress.
The row-level table instance instead defines coupling through row permissions and the shared log.

**First obligation: one `Couple` relation.** `Server::couple` in
[implementation.rs](implementation.rs) relates the concrete data structures to replay of the entire log.
It always requires the durable image to represent the full logical sequence, and the physical send set
and receive sequence to agree with replay. Its mode-specific conditions are:

| Mode | Additional requirement |
|---|---|
| Ready | RAM represents the full logical sequence |
| Down | Private work has been cleared; the durable image still provides the recovery basis |
| Loading | The loaded image equals the durable image and represents the full logical sequence |

[image.rs](image.rs) proves that updates to the actual `Vec`, `base`, and `sum` preserve `ImageRep`.
The compaction sum loop and image-copy loop are verified. Recovery copies data from the actual `disk`
field; ghost history is not used to reconstruct runtime data.

**Second obligation: generic rules and composition.** [framework.rs](framework.rs) mentions none of the
append service's event or storage types:

| Interface | What it establishes here |
|---|---|
| `exchange` / `typed_swap` | Select an exchange rule by event type, prove the exchange valid, and preserve the complete replay state |
| `segment` | Select a rule by label type and return an `Act` or `Tau` segment certified in the current context |
| `close` | Combine a finite exchange plan and any number of segments, preserving `LogInv` after appending `Close` |
| `log_inv_append` | Appending ordinary effects without `Close` leaves boundaries unchanged and preserves previously certified intervals |
| `closed_prefix_refines` | Assemble a valid spec action sequence for the entire closed prefix from `LogInv`'s witnesses for adjacent intervals |

`LogInv` quantifies over closed intervals with `forall` and requires an action-sequence witness with
`exists`, as in the framework document. `boundaries(H)` is derived from `Close` records; the implementation stores no separate boundary
sequence. `close` returns `()` and proves that the entire open tail can be closed. The caller then appends
the marker. Because it leaves replay unchanged, `couple_close` proves that coupling is preserved, as is
`I(H)=true`. A `CertifiedSegment` is certified by the function's postcondition at the specified prefix,
not merely by constructing a value of that struct type.

[rules.rs](rules.rs) supplies reusable service-effect rules: exchange instances, action/stuttering segments,
and the `normalize/close_complete` proofs shared by sequential and concurrent executions. `normalize`
constructs a spec execution for any valid effect sequence. Once every written entry has an Ack, the
witness agrees with physical replay, and `close_complete` passes that evidence to the generic
`close_with_path`. The rules do not depend on batch size, query count, or the number of writers.

The `batch_scenario` driver in [examples.rs](examples.rs) connects operation contracts through loop
invariants. It tracks which entries in this batch have been acknowledged and proves the exact log and
messages appended. Prior closed history establishes that old entries are acknowledged and new indices
are not. The effect contract for `reply` shows that queries preserve entries and Acks. These facts come
from log replay. The driver's loop order and log shape describe this client; neither the service nor the
framework requires every caller to follow that order.

## 3. The work required by each pattern

| Pattern | Main implementation proof | Closure | Shared machinery |
|---|---|---|---|
| Batching | Record batch persistence, replies, and individual Acks faithfully; preserve `Couple` while open | `normalize` constructs an arbitrary-length path; `close_complete` certifies it | Effect rules, Close, and LogInv shared by sequential and concurrent callers |
| Snapshot | The compaction loop preserves `ImageRep` | `CompactLabel` proves the complete spec state unchanged and closes as Tau | The same Close and LogInv |
| Recovery | The disk representation remains valid, loading reads that disk, and recovery establishes the Ready branch | Install/Stage/Crash/Load/Restore each close as Tau | The same Close and LogInv |

Instances still prove their representation, actual effects, and specific rules. One shared proof combines
these facts into a valid execution of the closed prefix. Adding snapshot and recovery does not change
the batching exchange or action-segment instances.

## 4. A minimal concurrency extension

The concurrent instances share `Server` and `reply/ack` from [implementation.rs](implementation.rs), and
`persist_batch` from [batch.rs](batch.rs), with the sequential instance. These operations use ordinary
function contracts:

```text
requires Inv(c,H) ∧ operation preconditions
ensures  Inv(c',H') ∧ H' = H + this operation's events
```

### 4.1 One lock invariant

[concurrent_lock.rs](concurrent_lock.rs) places the original Server in `Arc<RwLock<…>>`. H is the current
`server.log`; L is the full history at the writer's preceding lock release:

```text
LockInv(c,H,L) = Server::Inv(c,H)
               ∧ c.mode = Ready
               ∧ QueryInterference(L,H)
               ∧ the history token belongs to this shared object

QueryInterference(L,H) = L is a prefix of H
                         ∧ H extends L only with queries or certified Close records
```

Ready is a precondition of the original persist/reply/ack operations. This instance does not include
concurrent crash recovery. The lock invariant adds neither a global Ack order nor a closure discipline,
and does not require an immediate Close once all Acks have been sent.

Every thread uses the same release interface:

```text
acquire: obtain the current Server and LockInv
release: restore LockInv and prove acquired_H is a prefix of the current H
```

The acquisition history and underlying lock handle are private fields of the guard. A caller cannot
replace acquired_H with a shorter history to evade the prefix requirement.

### 4.2 Standard history tokens across lock acquisitions

The Session in [concurrent.rs](concurrent.rs) holds Shared and a full history L. Permissions use vstd's
`GhostVarAuth<Seq<Event>>` / `GhostVar<Seq<Event>>` directly. Their values always agree, and an update
requires holding both. Query threads do not hold the Session; they may append query records while
preserving L. Before releasing the lock, the writer updates both paired values to the current H.

**There is no ThreadInv, custom resource algebra, Writer projection, Ack counter, or phase flag.** Session's
automatic type invariant checks only that the token belongs to the shared object; it adds no protocol
correctness condition.

A snapshot does not separately maintain Valid/LogInv. When the writer reacquires the lock, the paired
tokens reestablish QueryInterference(L,H). `query_interference` derives from that history relation that
data, the Ack set, and the receive sequence are unchanged; query replies may have been added. Validity
and the relation between concrete state and the log still come from the lock's Inv.

### 4.3 A common log contract, with effects derived as needed

`persist` and `ack` use the same template:

```text
requires operation preconditions
ensures  service identity is unchanged
         operation(L, L', this operation's events, queries)
         constraints on the return value, if any

operation(L,L',delta,queries)
    = ∃H. QueryInterference(L,H) ∧ L' = H + delta
```

The precondition for persist is sufficient capacity. Its events are PersistEvents(batch), and it returns
the new entries' index range. Ack requires an existing, unacknowledged entry and records [SendAck(index)].
The acquire/release contracts carry the common obligations of the original Inv; the outer functions do
not introduce another invariant.

Data and message effects are derived from this log relation rather than repeated individually in exec
postconditions. Callers can use `persist_effect`, `ack_effect`, or `append_effect` from
[concurrent_rules.rs](concurrent_rules.rs) when they need those consequences:

```text
before = session.history()                    // Ghost history snapshot
session.persist(batch)                        // Establish the log effect
proof persist_effect(before, session.history(), batch)
                                               // Derive changes to entries, Acks, and received
```

`append` combines one persist critical section with one critical section per Ack, using
`operations(L,L',steps,queries)`. This is the sequential composition of `operation`: queries may occur
before each critical section, while that section's own events remain contiguous. `append_steps(batch,start,count)`
computes those event groups from its parameters without adding mutable progress state. `operations_one`
and `operations_push` provide the common single-step and composition proofs.

`query` does not hold the writer's history token. Its concrete effect follows from the original
Server::reply contract under the lock, and it satisfies the same release obligation. `finish` is the
final observation boundary and retains the full guarantees about actual outputs and a valid spec execution.

Read `Session::persist`, `Session::ack`, and `Session::append` in that order, then consult the derived
lemmas they use. They illustrate the single-critical-section template and its composition across sections.

### 4.4 Ack order and Close timing are not lock invariants

`Session::ack(index)` uses the original Ack precondition: index identifies a persisted entry whose Ack
has not yet been sent. Any valid order is allowed. `out_of_order_ack_witness` proves and runs
`Ack(2); Query; Ack(1)`.

`Session::append` uses a conventional loop that sends Acks in order. Its acknowledged-prefix property is
a local client loop invariant, not a condition every shared operation must preserve. `batch_sequence`
processes arbitrarily many batches of different sizes on the same Server.

All ordinary operations may leave the log open, including after the last Ack. Only after all threads have
joined does `Session::finish` call `close_complete` to certify the open tail. It then reuses the original
`deliver` and `certificate` to deliver the actual send queue and construct the spec execution.
`close_complete` still goes through the original `close_with_path`; its inductive proof supports arbitrary
batch lengths and any number and placement of queries.

`run(batch,rounds)` starts one writer and two query threads. The batch is written under one lock
acquisition, and each Ack has its own. Queries can run before or after persistence and between Acks,
but cannot observe half a batch. The returned certificate still covers the complete input data, concrete
images, full receive sequence, and every Ack. No new failure branch is added to ordinary execution.

[concurrent_framework.rs](concurrent_framework.rs) provides generic proofs for prefixes, interference,
effect appends, and finite-schedule composition. Sequential and concurrent instances use the same Inv,
Close, and LogInv. `concurrent_rules.rs` organizes relationships across access windows and reuses the
closure proof from `rules.rs`.

### 4.5 Multiple writers: the same Step, with Resume as needed

[multiwriter.rs](multiwriter.rs) uses the original Server, Inv, and Close proof. Start with `Client::persist`
and `Client::ack_if_needed`, followed by `Client::append`, `finish`, and `run`.

- Each critical section acquires Inv, appends its exact Δ, and restores Inv. Interference in `operation` is no longer query-only; `operations` still combines multiple critical sections.
- `persist` determines the batch's actual index range under the lock. A thread proves the contents and completion of that range without requiring the entire shared sequence or Ack set to remain unchanged.
- [history_resource.rs](history_resource.rs) uses vstd's persistent-set resource to provide duplicable prefix tokens. Upon reacquisition, a token establishes that its old history is a prefix of the current history.
- `stable_batch` in [multiwriter_rules.rs](multiwriter_rules.rs) preserves entry contents and already-sent Acks. For an unstable condition such as “not yet acknowledged,” the code checks the actual send queue under the lock, then uses the generic `resume::<AckRule>` to establish the next operation's precondition. If the Ack was already sent, it skips the operation with the exact effect `Δ=[]`.
- `finish` brings both batches' completion facts forward to the current history. After showing that their ranges cover all entries, it derives global completeness and calls `publish`, reusing the original Close and output proofs.

To prove capacity safety and final coverage, the lock also maintains permission resources tied to the
log. The allocated ranges cover exactly `[0,len(replay(H).entries))`. Each batch holds an exclusive token
for its newly allocated range, establishing that ranges do not overlap. Capacity shares from
[entry_credits.rs](entry_credits.rs) move into the lock at persist; their used count equals the number of
replayed entries. The main thread's unused shares provide the final length bound, which combines with
non-overlap to establish coverage. These are permission tokens, not independent protocol progress,
phase state, or Ack counters. A range token does not restrict who may send its Acks.

`run(left,right,rounds)` starts two writers and one query thread. Its success postcondition allows both
`left ++ right` and `right ++ left`, and includes the concrete images, full receive sequence, every entry's
Ack, and a valid spec execution. Thread-join failure remains the only explicit failure branch.

`contended_ack` separately proves that two threads may race to acknowledge one entry and returns a
certificate for that execution. The runtime check confirms that exactly one sends and one skips.
A positive proof also shows that a caller holding history in which the entry is already acknowledged
must skip a repeated acknowledgment.

The shared prefix resource, lock interface, and service operations do not limit the number of writers.
The current harness and coverage-summary lemma concern two batches. See
[framework §11](../../../docs/ghost-log/theory/contract-framework.md#multiwriter-instance) for the full contracts.

### 4.6 Row locks and one global log

[table.rs](table.rs) implements a fixed-membership table of arbitrary length, with one lock per row and
one authoritative ghost log for the whole table. It has neither a runtime table-wide lock nor a global
log counter. Runtime locks are implemented and verified using vstd's `PCell` and `SeqCst` atomics. They
use vstd's existing trusted base without adding trusted wrappers.

A row lock grants memory permission for that row and an exclusive token for its logical key. A shared
`AtomicInvariant` holds the log authority and a permission map whose values always equal the table
obtained by replay. A lock holder may modify its row locally. At the row's unlock store, it proves the
old value correct, records the exact new value, completes `Close`, and returns the row permission.
Other rows may commit throughout the interval in which that lock is held.

Coupling is therefore maintained one row at a time. At permission handoff, concrete row `k` equals
`rows[k]` in replay of the full log. This operation's `Δ` describes a change from the old row value;
it is neither a second local log nor a complete description of the current row on its own.

At unlock, `Table::release` appends the entire `Δ=[Exchange(key,old,new),Close]`, using the existing
`operation` template. The history observed at acquisition is a prefix of the history before this append,
and the append itself contains only this thread's Δ. The thread receives an authenticated history prefix,
not an exclusive snapshot of global state at function return.

The spec in [table_model.rs](table_model.rs) is a single-row exchange, including the observation of its
returned old value. `read/write` are helpers inside the critical section. Each commit reuses
`framework::close_with_path`; `checkpoint` combines any finite collection of history tokens into one
valid history through the new `HistoryAuth::resume_all`.

**Critical sections may overlap while each Δ remains contiguous in the log.** Intermediate row values
are private to the lock holder, and results are returned after recording, so the effects can be appended
as a group at unlock. Each Δ already forms a complete action; the proof composes them in append order
without swapping. The event name `Exchange` denotes a row update, not the log's exchange rule. Events
for different keys still append to an ordered reply history and cannot be swapped merely because their
keys differ.

[table_examples.rs](table_examples.rs) contains the verification drivers:

- `run` starts two threads that may contend for one key or operate on different keys. It proves that both actual return values belong to one certified history.
- `overlapping` holds two row locks at once. After a local change to the first row, the second row commits and unlocks; the first then commits. This directly checks interference on the global log while a row lock is held.
- The drivers use two operations; the table, row permissions, and log protocol have no such bound.

This is a separate fine-grained concurrency instance; the original batching/snapshot implementation is
retained. It verifies local coupling and grouped appends. It has not yet combined multiple records within
a fine-grained critical section, interleaving between those records, and segmentation by swapping.
Cross-row transactions, shared indexes, and dynamic deletion need additional permission and dependency
proofs. See [framework §12](../../../docs/ghost-log/theory/contract-framework.md#fine-grained-concurrency).

## 5. Running the example and negative tests

```bash
export VERUS_BIN=/path/to/verus
./verify.sh
./run.sh
python3 check_mutations.py
```

The development environment used for these results can set
`VERUS_BIN=/home/users/zihao/.local/verus-shim/verus-1004`. The scripts use `--no-cheating`; the example
contains no `assume`, `admit`, `external_body`, or `unsafe`. Concurrency relies on the Verus/vstd contracts
for threads, Arc, and locks, with no new trusted wrappers. `run.sh` builds and runs in a temporary directory
and removes its artifacts afterward.

Recorded results with Verus `0.2026.10.04.fc7d32e`:

```text
verification results:: 182 verified, 0 errors
recovered image: base=2, sum=30, tail_len=0
received: Reply(1, false)
received: Ack(1)
received: Ack(2)
sequential: 8 arbitrary-size batches passed, including empty batches and recovery between batches
concurrent: 80 runs passed, batch sizes 0/1/2/7/64, up to 256 queries/run
successive batches: 0/1/4/11 batches passed on the same service
unordered Acks and deferred Close passed
open handoff: queries between batch persistence and individual Acks passed
multiwriter: 84 interleaving runs passed; empty, unequal, and equal batches
contended Ack: 64 runs passed, exactly one sender and one skipped duplicate
fine-grained table: 224 threaded runs; overlapping row windows and repeated histories passed
```

The mutation script first verifies the complete program and eleven valid-call controls, then checks
thirty mutations in temporary copies. The original six cover incorrect snapshots, a lost durable image,
wrong query answers, invalid exchanges, and incorrect Close operations. Sequential additions omit the
last Ack or move a query before persistence, violating the effect contract. Concurrent tests cover an
unrecorded query event, a broken representation at unlock, a wrong Ack index, altered batch entries,
premature closure, and a stale equality used across unlock. They also cover an unrecorded receive,
a query appending a write without permission, and history rollback while preserving LockInv. Further
composition controls allow queries before individual Acks but reject inserting a query within one batch
or omitting an Ack from the composed history. Only a genuine proof-condition failure counts as rejection;
syntax errors and verification resource limits do not.

Each of the eleven valid-call controls reported `183 verified, 0 errors`. All thirty mutations were
rejected with semantic verification errors, without syntax failures or resource exhaustion. Multiwriter
positive tests cover prefix duplication, stability of old entries, and checks of current Ack state.
New negative tests omit that Ack check, omit a batch Ack, record the wrong Ack, confuse prefix with
equality, ignore overlapping ranges, or incorrectly preserve the entire sequence across another writer.
A bad summary fails `ImageRep`'s state-consistency condition; the current Query reads the entry count,
not the summary's sum.

Five added row-concurrency mutations check a mismatch between the recorded and actual tuple value,
using one row's guard on another row, assuming a row lock freezes the global history, omitting an update
at unlock, and returning a value inconsistent with the log certificate.

## 6. What this feasibility result covers

The experiment models persistent storage and the external network with explicit in-memory objects.
Writes, image installation, and loads are atomic at method boundaries, and only successful completions
are modeled. One complete image always represents the latest logical data. There is no version selection,
torn write, or real `fsync` contract. Crashes occur at closed boundaries, including Loading, not halfway
through a batch or copy loop.

The observation is the full client receive sequence, and `deliver` is permitted only at closed boundaries.
The implementation enforces that environmental discipline. The result therefore does not directly apply
to a concurrent network that delivers messages while a batch is open; that needs the framework's
open-prefix extension or another boundary proof.

For simplicity, Append/Query inputs are direct call parameters without explicit request identities.
`NextS` is encoded using deterministic action functions and guards. This example's exchange and segment
rules need only replay state, so rule-instance premises receive that state. A real protocol requiring
additional historical provenance must supply the corresponding `I` and rule premises.

The supported conclusion is that **the document's two proof layers, typed rules, and common closure
composition can be implemented in executable code and machine-checked**. The batching instance verifies
arbitrary batch sizes, query interference, successive batches, and a summary after concurrent writers join.
The table instance adds row locks with one shared log, overlapping critical sections, and contention on
one key. Adapting production systems, cross-row transactions, I/O outside locks, weak memory ordering,
and liveness require further work. Crashes in the middle of an open action also remain outside these instances.
