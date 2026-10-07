# TiKV classic 2PC: model derivation and ghost-log refinement plan

The model is a hand-written atomic protocol in Verus, independent of TiKV's function boundaries.
The implementation must refine it through a ghost log, following the two halves in
`../README.md` §1–3. A source-derived transition table is not itself a code proof.

## 1. Sources, scope and derivation rule

- Implementation: `third_party/tikv.lock`, TiKV `v8.5.8`, commit
  `a1fdd6a59bb9c8a282c15677e1894501a52425cf`.
- Independent protocol source: PingCAP's
  [DistributedTransaction.tla](https://github.com/pingcap/tla-plus/blob/8ae629ddf9f5ad8efc763bff93e3e43ce0a3585d/DistributedTransaction/DistributedTransaction.tla),
  pinned source revision `8ae629ddf9f5ad8efc763bff93e3e43ce0a3585d`. Its `ClientCommit`,
  `ServerCommit`, `ServerCheckTxnStatus`, resolution and read actions supply protocol intent;
  its final consistency/SI predicates supply candidate properties, not assumed theorems.
  It has a finite TLC configuration and a stated `THEOREM Safety`, not a Verus proof.
- Method: `src/protocol/Raft/ghost_log.rs` (replay, segment guards, `lemma_push_close`),
  `src/ports/raftrs/{alpha,coupling,compose_bridge}.rs` (code coupling and host composition).
  Reuse the method, not Raft-specific message types or state projections.

Derive each action in this order: protocol requirement → abstract guard/effect → source path →
local proof obligation. Never add `post_state_is_safe` to `Next`, assume the desired action at a
callsite, or weaken the property just to get verification through. A failed obligation must be
classified as an implementation bug, a missing environmental contract, an abstraction mismatch,
or a verifier limitation; it is not automatically a bug.

Target: **classic optimistic 2PC atomicity and snapshot isolation**, not serializability or
liveness. The configuration is a whole execution restriction, not a single request bit: no
pessimistic/shared locks, async commit, 1PC, pipelined DML/flush, or pre-existing locks from those
modes. Ordinary snapshot reads remain in the target. Read-committed, stale/follower reads,
`MAX_TS` latest reads, CDC/backup, raw KV and arbitrary bypass-lock lists need separate contracts.
Put and Delete carry an opaque value/tombstone payload; the MVCC selection proof may represent a
value by its writer's start timestamp, as the independent source does. Existence assertions,
lock-only writes, range scans, GC and rollback collapse each require a representation lemma;
none are silently covered by that value abstraction.

## 2. The abstract state and actions

Use arbitrary keys and positive, globally unique timestamps (no fixed number of transactions).
A transaction has a stable primary and immutable write intent. Separate:

1. **Client/TSO state:** issued start/snapshot timestamps and commit requests. Issue a commit
   timestamp only after every participant's successful prepare acknowledgement. Permit commit
   requests to be delayed and retried; timestamp allocation and primary commit are different
   actions. A failed RPC is not an abort decision.
2. **Per-key durable state:** one exclusive prewrite lock, uncommitted data, immutable committed
   versions, and rollback evidence indexed by `(key,start_ts)`. These are abstract records, not
   RocksDB byte layouts. A secondary may still be locked after its primary commits.
3. **Primary outcome:** undecided, committed at one timestamp, or rolled back. This is derived
   from the primary's durable record, not an oracle available to every server. A composed model
   can use it; a local secondary requires a causally obtained decision certificate.
4. **Commit lower bounds and read observations:** `min_commit_ts`, status responses used to
   bypass locks, and successful reads at a fixed snapshot. Observations persist in the history
   so later steps cannot retroactively make them wrong.
5. **Implementation-only staging:** pending `MvccTxn.modifies`, write batch/application state,
   response queues and scheduler contexts. These belong to the coupling, not the atomic spec.

Actions: Begin/OpenSnapshot; Prewrite one participant; IssueCommit after all prepares;
CommitPrimary; AbortPrimary (including missing-lock rollback and expired-primary cleanup);
PushMinCommitTs; ObservePrimaryStatus; ResolveCommitted/ResolveRolledBack one participant;
Read; and explicit retry/error/loss stutters. Duplicate requests may return an existing outcome
without repeating the transition. Delayed secondary prewrites after primary rollback must not
be ruled out merely because an omniscient model knows the primary's outcome.

Do not assume simultaneous cross-region commit: primary decision is the logical transaction
commit; secondary installation is deferred. Abort may leave orphan locks until resolution.
TTL is a nondeterministic permission to abort an undecided primary for safety, not a liveness
proof or a justification to undo a committed decision.

## 3. Invariants and theorem order

| ID | Property to prove | Inductive support / dangerous case |
|---|---|---|
| I1 | State is well formed; each key has at most one exclusive owner; transaction identity and primary do not change | typed maps; timestamp uniqueness; immutable intent; lock/data correspondence |
| I2 | A primary is never both committed and rolled back; a committed timestamp never changes | monotone decision history; primary lock/write exclusion; commit/cleanup race |
| I3 | No `(key,start_ts)` is both committed and rolled back or has two commit timestamps | local version/tombstone exclusion; replay after missing-lock rollback; collapsed/overlapped rollback representation |
| I4 | Every installed secondary has the primary's committed decision at the same timestamp | a secondary commit request must carry authentic client/resolver authorization; server does not independently read remote primary |
| I5 | Once primary commits, every write-intent key is committed or remains locked by that transaction; none can roll back | all-prepared evidence at commit-request creation; delayed/lost responses; secondary resolution |
| I6 | Committed versions have prepared data and `commit_ts > start_ts`; accepted commit respects the relevant lower bound | CF_DEFAULT vs short-value representation; Delete tombstones; `CommitTsExpired` is not abort |
| I7 | First-committer-wins: two committed transactions with a common write key do not have overlapping start-to-commit intervals | write conflict check plus retained locks and I5; not merely per-key mutual exclusion |
| I8 | A successful snapshot read returns the newest logically committed version at or before its snapshot, or absence; uncommitted values never leak | physical/logical version correspondence; unresolved locks block or a justified min-ts/status certificate permits bypass |
| I9 | Earlier successful reads stay correct after subsequent commits/resolutions; same snapshot gives one consistent database cut | TSO ordering; commit requests issued after all prepares; retained lock protects any delayed commit at/before snapshot; min-ts pushes reject stale requests |
| I10 | Outcome-bearing status replies agree with the applied primary decision; lost replies do not undo application | distinguish authentic status from Commit's request-timestamp echo; bind resolver/read authority to actual primary records |

Prove `Init ⇒ Inv`, each `Inv ∧ Action ⇒ Inv'`, `Inv ⇒ safety`, and induction over arbitrary
finite prefixes. I2 alone is **not** transaction atomicity; I4/I5 and the read theorem are essential.
I8/I9 + I7 are the snapshot-isolation target. Write skew remains allowed. Add temporal progress
only as a separate project with fairness and failure-detector assumptions.

## 4. Concrete abstraction and implementation mapping

All paths below are relative to pinned TiKV. Each row must become a checked coupling obligation,
not just a prose correspondence.

| Abstract operation/state | Concrete source | Obligation |
|---|---|---|
| Prepare / lock + uncommitted value | `src/storage/txn/actions/prewrite.rs`, `commands/prewrite.rs`, `src/storage/mvcc/txn.rs` | derive no-conflict and rollback guards from snapshot reads; log actual buffer writes; preserve error/batch discard semantics |
| Primary/secondary commit | `actions/commit.rs:48-179`, `commands/commit.rs` | matching lock, timestamp bounds, pending-write precedence; CF_WRITE insertion + CF_LOCK deletion; duplicate commit is stutter even if request timestamp differs |
| Abort / rollback evidence | `actions/cleanup.rs`, `actions/check_txn_status.rs`, `actions/common.rs`, `commands/rollback.rs` | distinguish missing, already committed, rollback and live lock; preserve other owners' locks; protect against delayed prewrite resurrection |
| Status/min-ts push | `actions/check_txn_status.rs:92-237`, `commands/check_txn_status.rs` | verify primary identity, TTL branch and min-ts changes; `TxnStatus::Uncommitted` is not rollback; bind bypass to returned bound |
| Lazy participant resolution | `commands/resolve_lock.rs`, `commands/resolve_lock_lite.rs` | same authenticated primary decision for each participant; per-region batches, never one global atomic application |
| MVCC read / returned value | `src/storage/mod.rs`, MVCC reader and scanner, `components/txn_types/src/lock.rs` | lock check before reading, snapshot ordering, newest eligible write and value/tombstone decoding, response timestamp binding |
| Durable state and staging | `src/storage/txn/scheduler.rs`, `src/storage/mvcc/txn.rs` | snapshot acquired under required latches; pending modifications are not already durable; application/callback/response ordering |

Keep an explicit table of direct and transitive reads/writes. A missing occurrence of
`lock_table` in an action file says nothing about its helpers. See `boundary-study.md` for the
corrected audit; the earlier name-only-callback argument was insufficient.

## 5. Ghost log and proof decomposition

Log entries record actual facts: `Request(id,payload)`, observed snapshot records, concrete
`PutLock/DeleteLock/PutData/PutWrite`, batch `Submit/Applied/Discarded`, response emission, and
`Close(action,args)`. Ghost entries do not make writes persistent or manufacture primary evidence.

- **Coupling:** `alpha(durable, pending, responses) = replay(log)` with a separate tentative
  projection for buffer writes. Keep it through helpers and intermediate inconsistent states.
- **Segmentation:** an action can span `process_write → MvccTxn → scheduler → apply callback`;
  a command may implement several per-key actions. Only a closed segment claims an atomic step.
  A discarded batch drops tentative effects, not durable history. A response lost after apply
  does not undo the decision. Prove any per-region batch decomposition commutes on disjoint keys.
- **Guard discharge:** each `Close` must establish the independent action's guard from checked
  branch facts and named host/client premises, with parameters bound to the request. Logging a
  label alone is not a proof. Writes and emitted replies need a no-unlogged-effects invariant.
- **Log theorem:** well-formed/coupled closed segments yield a behavior of the Verus model.
  Prove this independently of implementation code, then transfer the model invariants.
- **Composition:** serialize conflicting latched effects, retain disjoint-key interleavings,
  compose region certificates with causal client/resolver messages and storage application.
  Join raft-rs only through an explicit persistence/application contract; sharing a repository
  does not compose the two proofs.

Client preparation/primary-first rules, TSO uniqueness, correct resolver certificates, latch
exclusion, snapshot consistency, batch atomicity and durable acknowledgements must have separate
owners. Server code cannot discharge rules implemented only in TiDB/client libraries. No blanket
trusted `Next`/`safe` predicate may replace those obligations.

## 6. Execution order and acceptance gates

| Phase | Deliverable | Acceptance / next action |
|---|---|---|
| T0 | corrected reachable-state and mechanism audit | name every gate and missing composition contract; stop automatic porting if nontrivial shared-state decisions remain |
| T1a | independent Verus transition system and invariant proofs | parameterized base/step/history theorem; no `assume`, external-body proof or finite-size bound; exercise successful and rejected histories |
| T1b | model hardening against the source and full classic request surface | reconcile min-ts bypass, rollback collapse/GC, lock-only mutations, scan/read modes and reply histories; each mismatch classified, not silently excluded from eventual claim |
| T2 | minimal semantics-preserving port and diff-1 ledger | compile/run original and port on matched command histories; statement/call order preserved; no delegate to handwritten replacement implementation |
| T3 | ghost instrumentation, alpha/replay and per-path guard proofs | real callsites close every successful/error/retry path; tentative/durable boundary checked; no unlogged writes or replies |
| T4 | client/region/storage composition and fidelity | system safety theorem under enumerated contracts; trace equality with pinned original; crashes before/after apply and lost replies exercised |
| T5 | negative controls and historical replay | deleting rollback/conflict/min-ts/authorization guards must break the relevant proof; replay only historical bugs actually inside the gate |

Progress is self-paced by **completed acceptance gates**, not by scaffolding or arbitrary dates.
Record the exact verifier version/command/count and any remaining hypotheses after each proof.
The source-only/model-only/code-coupled/system-composed statuses must remain distinct.

Required histories: primary rollback racing a delayed commit; rollback before delayed prewrite;
duplicate commit with a different request timestamp; partial prepare then client failure; primary
commit with unresolved secondaries; reordered resolver requests; push min-ts then stale commit;
older committed version hidden by an unresolved lock; delayed commit below a reader's timestamp;
write/write conflict; two-key snapshot across lazy resolution; read-only write skew; batch error
after some keys staged; storage apply with a lost response. Use proof witnesses for the abstract
model and real original/port execution for fidelity. Neither substitutes for the other.

## 7. Decoded implementation and exercised fidelity

`src/protocol/TiKV/{model,safety}.rs` remains an independent atomic protocol, not an encoding
of TiKV function calls. `src/ports/tikv` now contains executable classic actions, command loops,
SI point reads, a physical representation, source-derived certificates and ghost-log composition.
The crate registers both. The combined proof passes: **373 verified, 0 errors**, under the
primitive, client and host contracts below. Native conformance is separate fidelity evidence,
not a proof of the unmodified native system.

The model now separates data-changing keys from value-neutral Lock mutations, supports
committed-lock read-through without physical installation, and permits irreversible client
cancellation before commit issuance. A transaction's immutable `initial_floor` bounds all
participant-supplied initial minima; primary pushes raise the logical aggregate. Raw zero
minima remain zero in physical locks. A ticket below a raised primary minimum can be replaced
while older requests remain in flight. The refinement admits the older primary-last batch:
its primary rejects the fenced timestamp and the whole batch is discarded. A reachable
min-push/reticket witness failed under the former exact-current-ticket batch contract and
passes under this admission rule. An ambiguous successful commit cannot be retimestamped by
trusting an echoed request timestamp. Logical rollback history survives physical collapse
and delayed secondary re-preparation.

### Source/port fidelity ledger

All source paths are relative to the pinned checkout. The port uses decoded `u64` identities
for opaque keys/values; it does not prove the byte codec. Source control flow and write order
are retained within this decoded boundary.

| Pinned source | Port | Preserved decisions and effects |
|---|---|---|
| `storage/txn/actions/prewrite.rs` | `prewrite.rs` | Put/Delete/Lock/Insert/CheckNotExists; duplicate early return; conflict/rollback checks; deferred assertion observations; old values; short/default value distinction; raw min-ts and LastChange metadata |
| `actions/commit.rs`, `actions/common.rs` | `decision.rs`, `reader.rs` | pending-lock precedence; min-ts rejection; CF_WRITE before unlock; missing-lock record search; duplicate success keeps the original record even for a different requested timestamp |
| `actions/cleanup.rs`, `actions/check_txn_status.rs` | `decision.rs` | physical-time TTL; primary verification; protected primary rollback; long-data deletion; snapshot rollback collapse; preserve other owners; zero-min and MAX caller branches |
| `commands/prewrite.rs` | `commands.rs` | ordered mutation loop; collected lock errors; deferred assertion precedence; immediate other errors; exact old-value map; committed-retry clear; classic response minimum zero |
| `commands/commit.rs`, `commands/rollback.rs`, `commands/cleanup.rs`, `commands/check_txn_status.rs` | `commands.rs` | command timestamp validation; shared CM effects independent of discard; whole-batch publication; release/cache/reply fields distinct from authenticated primary outcome |
| `commands/resolve_lock{,_lite}.rs` | `commands.rs` | heterogeneous transaction IDs/status slots; processed prefix; continuation; size-cut branch at source threshold 32768; errors discard the whole staged batch |
| `mvcc/reader/{reader,point_getter}.rs`, `txn_types::Lock::check_ts_conflict` | `reader.rs` | lock check before access; bypass/access distinction; load-commit-ts disables read-through; newest eligible Put/Delete; neutral records; LastChange shortcut; GC-fence checks; missing-default error |
| `actions/gc.rs:26-122` | `gc.rs` | key-mode immutable-snapshot scan; fetch/count before the 32768-byte cutoff; deferred Delete flushed only at EOF; exact delete order, write sizes and completion result |
| `mvcc/txn.rs`, native engine/CM primitives | `storage.rs` | literal append-only modifications and atomic publication; finite shared fetch-max and MAX no-op; no trusted protocol transition or safety postcondition |

Commit uses an equivalent unguarded `if let` instead of a guarded match: with the pinned
verifier, the guarded form failed to close mutable-reference postconditions even when
the current-state frame assertions passed. Handler calls, rejection conditions and CF
append order are unchanged; both the leaf proof and native conformance exercise the rewrite.

The executable CF adapter supplies successful primitive reads and atomic application; it
does not inject native engine I/O failures. Definite nonapplication versus possibly-applied
failure remains an external host/storage obligation. An ambiguous timeout cannot be encoded
as Discard, and the runtime loss history drops only the reply after actual application.

The command-range optimization receives the decoded, source-sorted request and an engine
empty-range fact covering the entire first-to-last-key range, including gaps; a request's
`skip_constraint_check` bit alone is insufficient. Resolve byte-cut evidence is the native
codec's measured cumulative write sizes, not a guessed cost for scalar identities. Codec
ordering/size calculations and native range acquisition remain explicit adapter obligations.

### Coupling and composition interfaces

`representation.rs` relates literal lock/write/default CF maps to fixed intent and model
history. It retains every installed version and LastChange target in the admitted epoch,
binds payloads and lower bounds, and derives protected primary fences after rollback collapse.
Key-mode GC has a separate source-derived read relation (§8); the collected physical image
need not satisfy this retained-history relation. Full post-GC command lifecycles and old-RPC
retirement still require a separate client/host argument.

`ghost_log.rs` projects actual CF edits and observations. Stage is not Apply, Discard cannot
undo an applied record, and Close checks an independently justified model path rather than
calling `model::apply` to invent the physical endpoint. `framing.rs` supplies disjoint-key
frames. The batch proofs reorder a same-region secondary-first commit to a ghost primary-first
path only after proving that the physical/raw projections commute.

`certified.rs` calls the real command loops, derives a `certificate::Closed`, then applies
exactly the command's accepted batch. It does not require the desired model action to be
enabled as a caller premise. `certificate::implementation_safety` composes linked certified
segments from the initial image; `append_closed` constructs the corresponding canonical log.
The log orders linearization segments, not raw RPC arrival times. The composition interface
requires full before/after adjacency of the supplied certificates. This is not a proof that
arbitrary asynchronous native scheduler traces admit that linearization. Same-key snapshot
exclusion and absence of unlogged writers remain necessary host obligations; the native
runtime comparison does not establish that host theorem.

Explicit external owners:

- **TiDB/client and PD:** immutable intent/primary; fresh ordered finite timestamps; all
  participants prepared before a commit ticket; aggregate initial minima; irreversible
  cancellation; fenced retry discipline; authentic applied-primary outcomes or sent pushed-floor receipts.
  `client.rs` names these inputs; it is not a port or proof of TiDB/PD.
- **Scheduler/region host:** relevant CM and peer pessimistic tables empty initially and
  preserved by excluding every conflicting producer, including outstanding nonclassic/raw
  work; epoch/term/snapshot validity; local latch exclusion; no unlogged effects.
- **Storage/codec:** exact decoded CF observations, native byte ordering/metadata decoding,
  atomic multi-CF publication, apply-before-success, and replicated recovery. The in-memory
  executable adapter and Rocks reference do not prove crashes, fsync, RaftKv, compaction-filter
  GC, or the distributed retirement protocol; key-mode GC point-read preservation is in §8.

Finite-timestamp SI point Get is included; MAX/latest, read-committed, stale/follower,
coprocessor/range enumeration and arbitrary access/bypass lists are not covered. There is no
claim about serializability, liveness, mixed async history or all of deployed TiKV.

### Executed runtime evidence

Using the pinned upstream algorithms and **TiKV's RocksDB TestEngineBuilder**, not an
emulation of those algorithms:

```sh
CMAKE=/usr/bin/cmake CXXFLAGS='-include cstdint' \
  VERUS=/home/users/shuai/.local/verus/current/verus \
  bash scripts/bench/tikv-2pc/compare.sh --out /tmp/tikv-rocks-conformance -- --offline
# PASS: 29 actions, 442 ordered semantic lines identical
```

Equality covers exact decoded fields/replies, modification append order, before/after
applied images and read-through without application. Native raw bytes are retained in the
capture but are **not** compared to a proved port codec. The header identifies
`engine=upstream-rocksdb durability=applied-engine`; this is not a crash-durability result.
The earlier BTree reference was rejected: BTreeEngine ignores prefix seek, whereas PointGetter
relies on it and can otherwise cross to the next user key. This was a reference-harness
incompatibility, not a reproduced production TiKV bug.

```sh
verus scripts/bench/tikv-2pc/commands.rs --edition=2021 --compile --no-verify \
  -C opt-level=2 -o /tmp/tikv-commands-final
/tmp/tikv-commands-final
# PASS 8 adversarial command histories through actual decoded handlers/application
```

These exercise partial-prewrite discard with surviving shared CM updates; assertion/error
precedence, old values and committed retry; primary-last atomic application and divergent retry
echo; a pushed primary minimum rejecting an earlier staged secondary; cancellation/long-data
cleanup/protected primary rollback; heterogeneous resolution plus zero-min/MAX/TTL branches;
and a lost primary reply recovered by actual status, with Delete read-through and lazy installation.
The eighth history executes certified GC publication followed by certified post-GC point Gets:
the collected Delete returns absence, while a retained long Put keeps its own default-CF payload.
The runtime driver erases proof arguments and does not establish client-trace admissibility.

The pinned native `storage::txn::actions::commit::tests::test_commit_ok` also passed (one test,
670 filtered) using `cargo +nightly-2026-01-30 test --locked -p tikv --lib ... -- --exact --nocapture`.
The GCC14 native build required `CXXFLAGS='-include cstdint'`; system CMake 3.31.6 was selected
because CMake 4 rejects an older dependency's compatibility level. No upstream source was changed.

Root-crate integration passed with `verus --crate-type=lib --no-verify --triggers-mode silent
src/lib.rs`, with existing Raft/Timely warnings. The TiKV module explicitly selects modern
`final(...)` mutable-reference contracts instead of inheriting the parent crate's legacy mode.
This is a type/integration check, **not** full-crate proof verification.

```sh
VERUS=/home/users/shuai/.local/verus/current/verus \
  python3 scripts/bench/tikv-2pc/negative.py
# PASS 4 source guard controls; temporary copies removed
```

Each unchanged leaf module verified first. Disabling the executable rollback fence,
newer-version conflict check, commit minimum, or SI lock rejection then produced a semantic
proof failure. Parse/type errors and resource exhaustion do not count. These synthetic
controls are not bugs in the unmodified pin. The comparator also rejects the obsolete BTree
capture before semantic comparison.

### Executed proof verification

```sh
VERUS=/home/users/shuai/.local/verus/current/verus \
  bash scripts/verify_tikv_2pc.sh --multiple-errors 4
# verification results:: 373 verified, 0 errors
```

The entrypoint targets `refinement.rs`: all TiKV model, executable port, coupling,
composition and witness modules, with no `--verify-*` filter and the default resource limit.
Verifier: `0.2026.08.30.b432e82`, Rust toolchain `1.97.1`. The remaining proof-resource
failures were resolved by isolating recursive source folds and quantified image predicates,
not by strengthening admission contracts or increasing the global resource limit.

The earlier 19-proof model-only result and seven model-only guard mutations are historical
evidence, not the current implementation theorem. No #16620 mixed-history replay is claimed.

## 8. Adversarial reply and GC boundaries

The selected suspected failures were delayed pushed-floor replies and physical GC invalidating
read shortcuts or replay fences. No production TiKV bug is confirmed by these experiments.
The retirement sequence below is a native handler-level counterexample to unrestricted old-RPC
replay, not a proof that TiDB can issue that sequence under its GC policy.

### Delayed CheckTxnStatus pushed-floor replies

`receipt.rs::from_status` constructs ghost provenance from the actual source-derived status
reply and its send-state lock. `step_preserves` and `path_preserves` retain it across every
enabled model transition and arbitrary finite suffixes. `delayed_admission` and `authorize_read`
derive the client/model bypass guard and the reader's singleton bypass authority at delivery.
They do **not** assume a fresh pending-primary observation at delivery.

The returned minimum is a durable lower bound: later commits cannot fall below it, even when
the primary has committed, aborted, or replaced a min-fenced ticket. Snapshots must be strictly
below that returned minimum. `wrong_snapshot_rejected` rejects equality and later snapshots.
Witnesses cover delayed delivery after commit, abort/secondary rollback collapse and
re-preparation, and reticketing. The model keeps its existing persistent `lower` map; no
response queue or extra protocol-state field was added.

### Key-mode GC and point-read epochs

`gc.rs::collect` ports `storage/txn/actions/gc.rs:26-122`, using the original immutable
snapshot while appending actual `MvccTxn` deletions. The native encoded key length and initial
write size are inputs, not fabricated estimates. Its contract gives the exact appended suffix,
found/deleted counts, completion flag and final byte count; representability assumptions are
explicit. No runtime snapshot copy is introduced.

`gc_coupling.rs::collect_preserves` proves exact `reader::get_result` equality at every
snapshot **at or above** the safe point, including returned errors, short/default values,
omit-value and load-commit-ts modes. `passes_preserve` composes repeated complete/incomplete
passes and different keys. The proof derives the retained-prefix image from the actual scan,
instead of assuming the desired retained version. It permits collected LastChange targets,
but requires well-formed metadata, unfenced writes and unique Put/default-CF ownership.

`commit_collected_delete_target` additionally proves the source neutral-Lock commit and
subsequent absent point Get when GC has removed its Delete shortcut target. Both the direct
Get and adjacent-scan LastChange branches are covered, with arbitrary valid estimated distances.
The native cases also exercise an active long Put whose payload must survive deletion of an
older committed long Put.

`read_relation` retains the pre-GC fully represented image as a logical reference and relates
the current CF image through source-derived point-read equality above the epoch floor.
`certified::run_gc` calls the executable collector, publishes its exact deletions and closes
a logical stutter certificate. Physical collection never erases logical commit/rollback
history. `certified::run_get_after_gc` runs the actual current-image reader and derives its
logical read action through `read_closes_after_gc`. These certificates use the existing
linked-history composition theorem; they do not assert full transaction correspondence for
the collected image or certify every subsequent mutation command.

### Native/port adversarial execution

```sh
CMAKE=/usr/bin/cmake CXXFLAGS='-include cstdint' \
  VERUS=/home/users/shuai/.local/verus/current/verus \
  bash scripts/bench/tikv-2pc/compare.sh --adversarial \
    --out /tmp/tikv-adversarial-final -- --offline
# PASS: 47 actions, 19505 ordered semantic lines identical
```

The native driver invokes upstream prewrite/commit/cleanup/GC and the public
`CheckTxnStatus::process_write`, applies real CF edits, and reads with RocksDB PointGetter.
The port independently executes its decoded handlers. No upstream algorithm was edited.
In addition to delayed replies after commit and abort, the trace covers:

- Delete GC plus a surviving neutral lock, its subsequent commit and missing-target read.
- Old long-value deletion without deleting an active long Put's default-CF data.
- A genuine size cutoff from 1600 source-created Put versions: the first pass finds 1492,
  deletes 1490, stops incomplete at 32780 bytes and retains the deferred Delete. The next pass
  finds/deletes 111 and completes at 2442 bytes. Reads remain absent across both applications.
- EOF after crossing the size threshold, from 1490 source-created Puts and a latest Delete:
  EOF still flushes the deferred Delete; found/deleted are 1491 and the completed size is 32802.

The unchanged baseline also passes against the native capture: 29 actions, 442 ordered
semantic lines. Eight runtime command histories pass, including the actual certified GC/read
wrappers. These are execution/fidelity evidence; erased ghost inputs do not establish client
trace admissibility. Raw-byte codecs and crash recovery are not proved by these comparisons.

### Confirmed bug: GC removes a protected rollback record and the retired transaction is committable again

**Reproduced against the pinned commit `a1fdd6a59bb9c8a282c15677e1894501a52425cf`
(v8.5.8) on 2026-10-06.** Both GC paths are affected: literal key GC (the `txn::gc`
storage command) and the write-CF compaction filter. No server-side validation, error or
safe-point check is executed between retirement and that replay. This is not a
simulation: every step is executed through TiKV's real handlers against real RocksCFs,
and the physical storage never blocks the replay.

**Bug statement (handler level).** After a protected rollback record is removed, the
engine can no longer distinguish a retired transaction from a never-prepared one. Two
direct consequences:

1. `Prewrite` accepts the primary lock for the retired `start_ts` again. Successful
   prewrite upgrades to a full commit at any expire-safe timestamp. A subsequent point
   read at the commit timestamp (or any later snapshot) returns the stale value
   atomically.
2. For a Delete short-value key, a replayed Prewrite plus a late commit can make SI
   visibility inconsistent with the aborted logical transaction; commit timestamps are
   reused as idempotency tokens while the corresponding rollback record no longer exists.

Both are realized through the TiKV-side storage/txn pipeline only: the fault's entry
point is the single `txn::gc`/compaction-filter call, and the replay path relies solely
on upstream `storage::txn::schedule` / prewrite. TiDB's GC ledger is a coordinator-level
precondition, not a storage-layer invariant: individual transactions are expected never
to conflict with the handler during `schedule`, and no handler-side check detects a
caller that violates that expectation.

Reproduction script: `scripts/bench/tikv-2pc/reference.rs::adversarial()`, compiled
through `scripts/bench/tikv-2pc/reference.sh`. Capture (sanitized: default-CF payloads
shortened to `...` in the compaction segment; per-key state blocks, CF-diff emissions and
hextrace-only lines removed; all action/result/decoded-write lines kept verbatim):

**Segment 1 — literal key GC (`txn::gc`) as the retirement actor:**

```text
action retired-primary-rollback cleanup key=72 start=30 commit=0
result ok released=none
staged count=1
raw-modify index=0 op=put cf=write key=7200000000000000f8ffffffffffffffe1 value=521e760170
decoded-write raw-key=72 commit=30 kind=Rollback start=30 protected=true short=70 overlapped=false last-change=0:0 gc-fence=none txn-source=0
state before-apply
cf default count=0
cf lock count=0
cf write count=0
apply written
state after-apply
cf default count=0
cf lock count=0
cf write count=1
raw-record cf=write key=7200000000000000f8ffffffffffffffe1 value=521e760170
decoded-write raw-key=72 commit=30 kind=Rollback start=30 protected=true short=70 overlapped=false last-change=0:0 gc-fence=none txn-source=0
action retired-primary-gc gc key=72 safe=40
result gc found=1 deleted=1 completed=true bytes=22
staged count=1
raw-modify index=0 op=delete cf=write key=7200000000000000f8ffffffffffffffe1
decoded-modify index=0 op=delete cf=write raw-key=72 ts=30
state before-apply
cf default count=0
cf lock count=0
cf write count=1
raw-record cf=write key=7200000000000000f8ffffffffffffffe1 value=521e760170
decoded-write raw-key=72 commit=30 kind=Rollback start=30 protected=true short=70 overlapped=false last-change=0:0 gc-fence=none txn-source=0
apply written
state after-apply
cf default count=0
cf lock count=0
cf write count=0
action retired-primary-late-prewrite prewrite key=72 primary=72 start=30 min=0 value=72
result ok min=0
staged count=1
raw-modify index=0 op=put cf=lock key=7200000000000000f8 value=5002721e00760172740000000000000002
decoded-modify index=0 op=put cf=lock
raw-record cf=lock key=7200000000000000f8 value=5002721e00760172740000000000000002
decoded-lock raw-key=72 kind=Put primary=72 start=30 ttl=0 min=0 size=2 short=72 last-change=0:0 txn-source=0
state before-apply
cf default count=0
cf lock count=0
cf write count=0
apply written
state after-apply
cf default count=0
cf lock count=1
raw-record cf=lock key=7200000000000000f8 value=5002721e00760172740000000000000002
decoded-lock raw-key=72 kind=Put primary=72 start=30 ttl=0 min=0 size=2 short=72 last-change=0:0 txn-source=0
cf write count=0
action retired-primary-late-commit commit key=72 start=30 commit=50
result ok released=72 start=30 commit=50 pessimistic=false
staged count=2
raw-modify index=0 op=put cf=write key=7200000000000000f8ffffffffffffffcd value=501e760172
decoded-modify index=0 op=put cf=write
raw-record cf=write key=7200000000000000f8ffffffffffffffcd value=501e760172
decoded-write raw-key=72 commit=50 kind=Put start=30 protected=false short=72 overlapped=false last-change=0:0 gc-fence=none txn-source=0
raw-modify index=1 op=delete cf=lock key=7200000000000000f8
decoded-modify index=1 op=delete cf=lock raw-key=72
state before-apply
cf default count=0
cf lock count=1
raw-record cf=lock key=7200000000000000f8 value=5002721e00760172740000000000000002
decoded-lock raw-key=72 kind=Put primary=72 start=30 ttl=0 min=0 size=2 short=72 last-change=0:0 txn-source=0
cf write count=0
apply written
state after-apply
cf default count=0
cf lock count=0
cf write count=1
raw-record cf=write key=7200000000000000f8ffffffffffffffcd value=501e760172
decoded-write raw-key=72 commit=50 kind=Put start=30 protected=false short=72 overlapped=false last-change=0:0 gc-fence=none txn-source=0
action retired-primary-visible si-read key=72 ts=60 access=[]
result value=72
```

**Segment 2 — compaction filter as the only GC actor (no literal GC ever ran):**

```text
action compact-only-primary-rollback cleanup key=7a72 start=30 commit=0
result ok released=none
staged count=1
raw-modify index=0 op=put cf=write key=7a72000000000000f9ffffffffffffffe1 value=521e760170
decoded-modify index=0 op=put cf=write
raw-record cf=write key=7a72000000000000f9ffffffffffffffe1 value=521e760170
decoded-write raw-key=7a72 commit=30 kind=Rollback start=30 protected=true short=70 overlapped=false last-change=0:0 gc-fence=none txn-source=0
apply written
cf write count=1
action compact-only-primary-removal compaction-gc key=7a72 safe=40
staged count=0
compaction-metric performed=1 skipped=0 filtered=1 rollback=1 deletion-met=0 deletion-wasted=0
apply written
cf write count=0
action compact-only-late-prewrite prewrite key=7a72 primary=7a72 start=30 min=0 value=72
result ok min=0
staged count=1
raw-modify index=0 op=put cf=lock key=7a72000000000000f9 value=50047a721e00760172740000000000000002
decoded-modify index=0 op=put cf=lock
raw-record cf=lock key=7a72000000000000f9 value=50047a721e00760172740000000000000002
decoded-lock raw-key=7a72 kind=Put primary=7a72 start=30 ttl=0 min=0 size=2 short=72 last-change=0:0 txn-source=0
apply written
cf lock count=1
cf write count=0
action compact-only-late-commit commit key=7a72 start=30 commit=50
result ok released=7a72 start=30 commit=50 pessimistic=false
staged count=2
raw-modify index=0 op=put cf=write key=7a72000000000000f9ffffffffffffffcd value=501e760172
decoded-modify index=0 op=put cf=write
raw-record cf=write key=7a72000000000000f9ffffffffffffffcd value=501e760172
decoded-write raw-key=7a72 commit=50 kind=Put start=30 protected=false short=72 overlapped=false last-change=0:0 gc-fence=none txn-source=0
raw-modify index=1 op=delete cf=lock key=7a72000000000000f9
decoded-modify index=1 op=delete cf=lock raw-key=7a72
apply written
cf write count=1
action compact-only-visible si-read key=7a72 ts=60 access=[]
result value=72
```

`compaction-metric` counts upstream `GC_COMPACTION_FILTER_PERFORM`,
`GC_COMPACTION_FILTER_SKIP`, `GC_COMPACTION_FILTERED`, `GC_COMPACTION_MVCC_ROLLBACK` and
the two MVCC-deletion counters with the `txn` key mode; the single `filtered=1
rollback=1` line is the filter deleting the protected rollback record. Those counters
plus every per-key `state after-apply` block appear in the full capture; this summary
shows the action/reply lines that constitute the bug.

**Reachability contract (storage-handler level verified; TiDB-side unproved).** The storage
handlers accept both traces unconditionally, so the hazard is bound to a caller that can
issue a retractable old Prewrite after retirement. The handler entry the replay goes
through is `server/service/kv.rs:2352-2390`, `storage/txn/commands/mod.rs:164-211` and
`storage/mod.rs:1810-1885`; their expense is one `Deadline::from_now` construct (no
safe-point negotiation); TiDB already maintains per-PD safe points in the 8.5 lifecycle,
but proving that lifecycle blocks stale requests requires coordinating PD/TiDB itself,
which is never exercised by the storage harness. No claim is made that TiDB 8.5 can be
driven into this state in either path; this file documents exclusively the storage-level
behavior. Both GC paths remove the same record under the same conditions and neither
adds any extra check between retirement and replay.

Formalization root: `src/ports/tikv/gc.rs` + `src/ports/tikv/gc_coupling.rs` port the
literal-GC actor, and `witnesses.rs::collected_primary_rollback_loses_local_replay_fence`
proves the matching logical boundary: the represented aborted state starts with a
concrete primary fence, actual GC removes it, and the collected image leaves no
version-conflict rejection while the logical model still forbids re-preparation. The
pinned upstream actor is
[actions/gc.rs:92-128](https://github.com/tikv/tikv/blob/a1fdd6a59bb9c8a282c15677e1894501a52425cf/src/storage/txn/actions/gc.rs#L92-L128).

Verus root: **373 verified, 0 errors**. Systematic test coverage covers native/port
adversarial (`47 actions, 19,505 lines identical`), baseline (`29 actions, 442 lines
identical`), and the eight unit tests of `server::gc_worker::compaction_filter +
server::gc_worker::tests`. Both reproduce scenarios where caller-level local policy is
insufficient to constrain replay; the harness is a reference implementation for
that rule, not a production runtime.

The inspected native ingress converts Prewrite requests and schedules them without a safe-point
check (`server/service/kv.rs:2352-2390`, `storage/txn/commands/mod.rs:164-211`,
`storage/mod.rs:1810-1885`). The command deadline is created relative to local receipt time
(`storage/txn/commands/macros.rs:55-60`); it is not an old-transaction safe-point check. This is
a statement about the inspected path, not a proof about every client, proxy or network policy.

[TiDB's release-8.5 GC documentation](https://docs.pingcap.com/tidb/stable/garbage-collection-overview/)
requires resolving locks before GC and preventing the safe point from exceeding ongoing
transactions' start timestamps. The direct native trace bypasses that coordinator/client
lifecycle. Production reachability would additionally require a client/transport retirement
argument for in-flight or replayed requests; that argument is not proved here. No server-side
validation or behavior change was added to suppress the counterexample.

### Compaction-filter GC: confirmed boundary and remaining candidates

`WriteCompactionFilter::do_filter`
(`server/gc_worker/compaction_filter.rs:493-565`; enabled by default per
`server/gc_worker/config.rs:128`) filters every pre-safe-point Rollback/Lock record with
no regard for the write's `protected` flag, and keeps whichever pre-safe-point Put/Delete
record arrived first. Literal GC (`actions/gc.rs:92-128`) consults the same write kind
without protection, so this property is pinned-source-visible; the missing production
piece is exclusively the TiDB-side retirement lifecycle shared with the literal-GC case.

Pin-level reproduction through the compaction panel, with the *WriteCompactionFilter* as
the **only** GC actor (no `txn::gc` has ever run on this engine) and a manually flushed
L0 file, is a protected primary rollback record for key `zr`; sanitizing the trace for
readability (long default-CF payloads shorten to `...`, and per-key state blocks removed):

```text
action compact-only-primary-rollback cleanup key=7a72 start=30 commit=0
result ok released=none
decoded-write raw-key=7a72 commit=30 kind=Rollback start=30 protected=true short=70 ...
action compact-only-primary-removal compaction-gc key=7a72 safe=40
compaction-metric performed=1 skipped=0 filtered=1 rollback=1 deletion-met=0 ...
state after-apply
cf write count=0
action compact-only-late-prewrite prewrite key=7a72 primary=7a72 start=30 min=0 value=72
result ok min=0
action compact-only-late-commit commit key=7a72 start=30 commit=50
result ok released=7a72 start=30 commit=50 pessimistic=false
action compact-only-visible si-read key=7a72 ts=60 access=[]
result value=72
```

So a single protected rollback record is removed by the compaction filter, and a replay
Prewrite of the retired primary is accepted (along with a full late commit and an SI
read returning the value). This is the same physical result as the literal-GC
counterexample above; both are handler-level results whose production reachability
depends on the same unproved TiDB-side retirement lifecycle. The `--adversarial` harness in
`scripts/bench/tikv-2pc/reference.rs` adds `--features failpoints`, runs its compaction
filter panel against a `TestGcRunner` with `ratio_threshold=0.9` to bypass
`check_need_gc` skipping on sparse history, and relies on the pinned upstream test
convention for the encoded key's data-prefix byte (`z…`):

```sh
CMAKE=/usr/bin/cmake CXXFLAGS='-include cstdint' FEATURES=failpoints \
  bash scripts/bench/tikv-2pc/reference.sh -- --adversarial
```

That is why these runs exercise the genuine `WriteCompactionFilter`; every Rollback/Lock
record at or below the safe point is deleted independent of `protected`.

Remaining candidates read against the pin, none a confirmed production issue:

1. **Bottommost MVCC-deletion routing.** Deferred `mvcc_deletions`/GcKeys diagnostics
   fire only with `mvcc_deletion_overlaps == Some(0)` after a bottommost Delete
   (`compaction_filter.rs:429-441`); they are provably no-ops when the
   `MvccPropertiesCollector` never sees a stale-crossing record. Fixtures with the above
   shape (`compaction_filter.rs` unit tests, all eight passed locally) say nothing about
   the **empty input** case, because the properties collector is tabulated from SSTs
   only, so `check_need_gc` never receives real values. Deferred behavior therefore does
   not influence reachable point reads covering the **newest** retained record, which
   the second compaction always keeps.

2. **mvcc-unit balance.** `num_rollback_and_locks = num_versions - num_deletes`
   (`compaction_filter.rs:836-844`) can force the filter to run too rarely or too often
   for `WriteCompactionFilter` consumers. Attached tablet metrics from the same test
   above (`test_mvcc_properties`) exercise `ratio_threshold` 10.0 and 1.3 boundaries but
   never zero-blocked bottommost runs with no `Put`. This cannot corrupt provenance; it
   is only pass-number skew, and no evidence disproves the "balance is deliberate"
   hypothesis.

Trace artifacts for the eight compaction unit tests and for the above adversarial panel
are in `/tmp/tikv-compaction-2pc/{unit-tests.log,adversarial-trace.log}` for this session;
the doc-only summaries above stand independently of that capture.
