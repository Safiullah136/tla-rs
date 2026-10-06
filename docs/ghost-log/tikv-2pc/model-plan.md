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
| I10 | Successful commit/abort/status replies agree with durable outcome and cannot be contradicted by a later reply | response provenance; do not classify transport/storage errors as rollback; durable-before-success rule |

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

## 7. Executed: independent core, not TiKV refinement

Implemented in `src/protocol/TiKV/{model,safety}.rs`, registered in `src/protocol/mod.rs`.
`scripts/bench/tikv-2pc/witnesses.rs` exercises the actual spec functions from reachable initial
states. No `src/ports/tikv` or code-coupling certificate exists yet.

The core has thirteen action variants: Begin, Snapshot, Prewrite, IssueCommit, CommitPrimary,
AbortPrimary, ResolveCommit, ResolveAbort, PushMin, ObserveStatus, AuthorizeBypass, ReadKey,
and Stutter. ObserveStatus distinguishes committed, aborted and undecided primary outcomes.
The model uses separate sent `commit_auth`, `abort_auth` and per-snapshot `bypass` evidence;
secondary transitions consume it instead of reading a remote primary by fiat. Evidence is
append-only/replayable and its soundness is an invariant proved from its production rules.
`IssueCommit` models the client's all-prepared/fresh-timestamp rule, not a check in TiKV's
server Commit handler. Primary application can be delayed independently.

Proved:
- `init_safe`, `step_safe`, `theorem_safety`: the invariant at every prefix of every admitted
  execution, over arbitrary integer keys, positive timestamps and transaction sets.
- `atomicity`: exclusive primary decision, secondary-to-primary agreement, no committed
  key for an aborted transaction, and committed-or-still-locked coverage for every participant.
- `write_conflict_free`: conflicting committed transactions have nonoverlapping start/commit
  intervals; lock exclusion alone would not establish this.
- `read_correspondence`, `snapshot_safe`, `read_fences`: normal successful reads select the
  latest **logical** version, despite lazy physical installation; a future delayed primary
  commit cannot invalidate a recorded observation.
- `theorem_no_reversal`: primary outcomes and observations persist across arbitrary later
  prefixes. `repeatable_snapshot`: two completed reads of one key at one snapshot select
  the same writer.

**Exact abstraction limits (T1b remains necessary).** Values are writer identities; absence is
writer zero. No concrete CF_DEFAULT/short-value/encoding proof is supplied. Per-key records and
rollback evidence are retained logical history, not a claim that physical records never GC or
collapse. Each transaction starts with a logical lower bound `start_ts+1`, later pushable at
its primary; arbitrary independently supplied per-key initial minima are not yet represented.
Ordinary TTL/heartbeat/error/retry effects without durable model changes may stutter; the model
does not verify their response contents or real-time guards. Snapshots use finite globally
issued timestamps. Reads cover installed versions after resolution, later-lock starts and
sound abort/min-ts/commit-above-snapshot bypass, not committed-lock read-through, local-min
bypass, lock-only mutations, range enumeration, own-prewrite reads, or special read modes.
The last issued primary ticket is retained; superseded commit attempts and their delayed reply
provenance require an explicit request/response history before a full-API refinement claim.
There are no crashes, staging buffers, GC retirement or physical rollback-overlap actions in
this core. These are enumerated model-hardening/coupling obligations, not dropped final goals.

The model's certificate-production rules are protocol rules proved inside this model; the
claim that a real TiDB/client emits only those requests is **not proved**. In particular the
server does not authenticate user-supplied resolver/bypass lists. No invariant assumes a safe
post-state, and the proof has no `assume`, trusted proof body or bounded transaction count.

Verification exercised on 2026-10-05:

```sh
VERUS=/home/users/shuai/.local/verus/current/verus scripts/verify_tikv_2pc.sh
# Verus 0.2026.08.30.b432e82, rustc toolchain 1.97.1
# verification results:: 19 verified, 0 errors
```

The 19 are fourteen core proof functions plus a proof-step helper and four reachable-history
witnesses: lazy secondaries/delayed commit/partial preparation, min-ts push with stale commit
and stable earlier read, rollback before late prewrite, and concurrent write conflict before
and after unlock. Verification executes the proof surface; it is not a TiKV runtime smoke run.

Seven throwaway mutations were run against **the core induction proofs without witnesses**:
remove rollback fence, write-conflict check, all-prepared condition, primary min-ts check,
secondary authorization, read-lock check, or fresh timestamp issuance. Every variant reached
verification and failed one or two proof obligations (no parse/type failure counted). The
temporary copies were removed. These controls show the safety proof depends on the guards;
they do not identify a bug in unmodified TiKV. No TLC, upstream TiKV build, differential test
or #16620 replay was run.

**Next acceptance gate:** T1b, using the precise discrepancies above and `boundary-study.md`.
In parallel with that design work, the eventual port requires a noninterference contract for
both shared tables and explicit ownership of the client/TSO/storage premises. The historical
#16620 collision involves an older async write and is outside this globally fresh all-classic
core; broadening that history precedes claiming its replay.

Crate integration also passed with
`verus --crate-type=lib --no-verify --triggers-mode silent src/lib.rs` using the same verifier.
It emitted warnings in the existing Raft/Timely code. This is a type/integration check,
**not** full-crate proof verification.
