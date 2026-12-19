# slatedb/slatedb — case-study suitability (round 2: "young slot", bug-likelihood primary)

Scratch paths used below:
- clone: `scratchpad/repos/slatedb` (`git clone --depth 1`, HEAD `4478eb907b98c0a52299f359127ccba82c2716b9`, "Enable filters in range scans (#2076)", 2026-09-08)
- Specula records: `scratchpad/specula-cs/systems/slatedb/modules/distributed-compaction/runs/slatedb-dist-compaction-20260721-213543/` (original run) and `.../slatedb-byom-complete-20260903/` (BYOM follow-up). Both target upstream commit `cc69461d902560bb5f4407a506f32cd154ede79d` (`run.json`).

---

## 1. Identity

- Repo: https://github.com/slatedb/slatedb — "A cloud native embedded storage engine built on object storage." An LSM-tree KV store whose *only* durable medium is an object store (S3/GCS/ABS/MinIO/Tigris). No local WAL disk, no replication protocol: coordination happens through compare-and-swap on two objects, `.manifest` and `.compactions`.
- `gh api repos/slatedb/slatedb`: **3,394 stars**, 294 forks, 182 open issues, `archived: false`, `created_at: 2024-03-26`, `pushed_at: 2026-09-08` (active daily). Apache-2.0, member of the Commonhaus Foundation.
- Release status: **pre-1.0**. `gh api repos/slatedb/slatedb/releases`: 33 releases, latest **`v0.16.0` (2026-08-31)**; `Cargo.toml` `[workspace.package] version = "0.16.0"`. README: "We release new versions approximately every 2 months… we do not currently guarantee API compatibility."
- Language mix (`cloc .`): Rust 222 files / **131,998 code**, Markdown 17,901 (34 RFCs + website), Go 14,700 (bindings), Java/JS/Python bindings. Per-crate `cloc --include-lang=Rust`: `slatedb` 138 files / **114,590**, `slatedb-dst` 23 / 5,021, `slatedb-txn-obj` 2 / 2,825, `slatedb-common` 1,606, `slatedb-bencher` 1,609, `slatedb-cli` 1,183.
- Maintenance: very active, no successor. Governance file, code of conduct, RFC process (`rfcs/0000-template.md` … `rfcs/0034-*.md`).

## 2. Core protocol module(s)

The subsystem Specula modeled is **distributed compaction coordination** (RFC-0025, `rfcs/0025-distributed-compaction.md`): one *coordinator* and N *workers*, sharing state through two CAS'd objects. Architecture per the RFC and `compactor_state_protocols.rs`:

- Durable state = `.manifest` (LSM tree shape, checkpoints, epochs) + `.compactions` (job records: id, spec, status, owning worker, heartbeat ms).
- Job status lattice (`compactor_state.rs:246 CompactionStatus`): `Submitted → Scheduled → Running → Compacted → Completed | Failed`.
- Workers claim `Scheduled` jobs by CAS on `.compactions`, heartbeat, write output SSTs, and set `Compacted`. **Only the coordinator publishes to `.manifest`.** Durability order is checkpoint → manifest → `.compactions` (`CompactorStateWriter::write_state_safely`), with no cross-object transaction.

### LOC of the core (non-test only)

Rust files here carry enormous inline `#[cfg(test)] mod tests`. I split them with a brace-matching script (`#[cfg(test)]` item ranges removed), counting non-blank non-`//` lines:

| file | total lines | non-test lines | non-test **code** | role |
|---|---:|---:|---:|---|
| `slatedb/src/compactor.rs` | 6,802 | 1,439 | **974** | coordinator: `CompactorEventHandler` (tickers, reclaim, commit, schedule, validate) + `CompactionScheduler` trait + `Compactor::submit` |
| `slatedb/src/compactor_state.rs` | 2,629 | 1,243 | **821** | **pure state machine**: `Compaction`, `CompactionSpec`, `CompactorState::{add_compaction, merge_remote_compactions, merge_remote_manifest, update_compaction, finish_compaction, finish_drain_compaction}` |
| `slatedb/src/compaction_worker.rs` | 1,698 | 781 | **560** | worker: `poll_and_claim`, `heartbeat_owned_jobs`, `write_compacted`, `release_claim`, `handle_finished` |
| `slatedb/src/size_tiered_compaction.rs` | 1,382 | 505 | **400** | default scheduler `propose`/`validate` — **pure** |
| `slatedb/src/compactor_state_protocols.rs` | 1,206 | 336 | **212** | `CompactorStateReader/Writer`: fence, load, `write_state_safely` |
| `slatedb/src/compactions_store.rs` | 535 | 240 | **189** | `.compactions` object CAS wrapper |
| **coordination subtotal** | | | **3,156** | ← the protocol Specula modeled |
| `slatedb/src/manifest/mod.rs` | 5,287 | 1,597 | 1,050 | `Manifest`, `ManifestCore`, `LsmTreeState`, `merge_writer_and_compactor` (**pure**) |
| `slatedb/src/db_state.rs` | 1,732 | 920 | 652 | `SortedRun`, `SsTableView`, `SsTableHandle` — **pure** |
| `slatedb/src/manifest/store.rs` | 1,530 | 578 | 488 | `.manifest` object store + fencing |
| `slatedb/src/subcompaction.rs` | 583 | 320 | 174 | subcompaction range planning |
| `slatedb/src/manifest/invariants.rs` | 277 | 91 | 36 | RFC-0029 pre-CAS manifest invariant (**pure**) |
| `slatedb/src/compaction_filter.rs` | 214 | 214 | 40 | filter trait |
| **+ metadata deps subtotal** | | | **5,596** | |
| `slatedb/src/compactor_executor.rs` | 3,264 | 1,018 | 738 | tokio executor that actually merges SSTs (host; would be `external_body`) |
| **grand total measured** | 27,139 | 9,282 | **6,334** | |

**Headline core LOC: ~3.2K (coordination) / ~5.6K (coordination + manifest/db-state types), out of 114,590 in the `slatedb` crate.** Specula's own modeling brief says "about 14.7k LOC across the audited core files" — that is raw lines including test modules; the non-test figure is 4× smaller.

### Is it a separable `step(event) -> outputs`?

**Qualified yes — better than the raw async counts suggest, but it is not free.** The coordinator's event loop already has the right shape (`compactor.rs:530` `impl MessageHandler<CompactorMessage> for CompactorEventHandler`, driven by `dispatcher.rs`):

```
handle_ticker():                                   // compactor.rs:728
    self.state_writer.refresh().await?;            //  INPUT   (read .compactions, .manifest)
    self.reclaim_stale_workers().await?;           //  pure decision over self.state(), then 1 write
    self.update_distributed_compaction_metrics();  //  pure
    self.commit_compacted_entries().await?;        //  pure decision, then 1 write
    self.maybe_schedule_compactions().await?;      //  pure decision, then 1 write
    self.maybe_validate_submitted_compactions().await?;  // pure decision, then 1 write
```

Every one of those four handlers is `read in-memory `CompactorState` → decide → single `write_state_safely()`/`write_compactions_safely()` at the tail`. I read all four (`compactor.rs:747-812`, `872-928`, `1142-1178`, `1194-1252`): **there is no `.await` inside any decision loop** — the awaits are the input refresh and the terminating durable write. Clock is already injected (`system_clock: Arc<dyn SystemClock>`), randomness too (`rand: Arc<DbRand>`). That is the same "engine emits commands, runtime executes them" shape openraft has, except the split has not been *made* yet: the pure part and the I/O part live in the same `async fn`.

The **worker** side is worse. `CompactionWorkerHandler::poll_and_claim` (`compaction_worker.rs:314-410`) is a genuine CAS retry loop with `stored.refresh().await` and `stored.update(dirty).await` **inside** the loop, then a second `manifest_store.read_latest_manifest().await` between the claim and the dispatch (deliberately — the comment explains the ordering matters), then `dispatch_to_executor` which spawns a tokio task. Extracting a sync `step` here means splitting the CAS loop into `propose_claim(state) -> DirtyCompactions` + host retry, which is a real refactor of ~200 lines.

The CAS boundary itself is clean and would be trusted: `slatedb-txn-obj` (2,825 LOC) exposes `DirtyObject<T>` / `update()` / `is_sequenced_write_conflict()` over `object_store`'s `PutMode::Update(UpdateVersion)` / `PutMode::Create` (`slatedb-txn-obj/src/object_store.rs:319,328,383`) — a textbook `external_body` seam.

## 3. Code-shape metrics

Counts are on **non-test code only** (same brace-matching filter as §2), 13 files. Reproduce with the script pattern `python3 -c` over the file list; per-file breakdown shown.

| metric | total (13 files) | **coordination-6 subset** | per-file (non-zero) |
|---|---:|---:|---|
| `async fn` | **92** | **52** | manifest/store 27, compactions_store 16, compactor 15, compactor_executor 12, compaction_worker 11, compactor_state_protocols 10, subcompaction 1 |
| `.await` | **155** | **89** | compactor_executor 36, compactor 29, manifest/store 28, compactor_state_protocols 22, compaction_worker 21, compactions_store 17, subcompaction 2 |
| `tokio::` | 7 | 2 | compactor_executor 5, compactor 1, compaction_worker 1 |
| `futures::`/`StreamExt`/`FuturesUnordered` | 4 | 2 | one each in compactor, compaction_worker, compactor_executor, subcompaction |
| `unsafe` | **0** | **0** | — |
| `Atomic*` | 3 | 0 | compactor_executor 3 |
| `Ordering::` | 5 | 0 | manifest/mod 3 (`cmp::Ordering`), compactor_executor 2 |
| `Arc<` | 153 | 99 | compactor 48, compaction_worker 27, compactor_executor 23, manifest/store 21, … |
| `Mutex<`/`RwLock<` | **1** | **0** | compactor_executor 1 (`tasks: Arc<Mutex<BTreeMap<u32, TokioCompactionTask>>>`) |
| `mpsc`/`oneshot`/`watch::` | 1 | 0 | compactor_executor 1 |
| `.unwrap()` | **0** | **0** | — (project lints it out) |
| `.expect(` | 23 | 8 | compactor_state 4, compaction_worker 4, manifest/store 4, db_state 4, compactor 3, manifest/mod 3, size_tiered 1 |
| `panic!` | 1 | 1 | compactor_state 1 |
| `assert!`/`assert_eq!` | **14** | **7** | compactor_state 7, compactor_executor 3, db_state 3, subcompaction 1 |
| `debug_assert` | 5 | 1 | manifest/mod 4, compactor 1 |
| `unreachable!`/`todo!`/`unimplemented!` | 2 | 0 | manifest/mod 1, db_state 1 |
| `dyn ` | 76 | 45 | compactor 26, manifest/store 17, … (`dyn ObjectStore`, `dyn CompactionScheduler`, `dyn SystemClock`, `dyn GaugeFn`) |
| `HashMap`/`HashSet` | **37** | 26 | compactor 13, manifest/mod 8, compactor_state 7, size_tiered 6, invariants 2, compactor_executor 1 |
| `BTreeMap`/`BTreeSet` | 28 | 21 | manifest/mod 9, compactor_state 6, compaction_worker 4, compactor_executor 4, manifest/store 3, db_state 2 |
| `Ulid` | 70 | 41 | ids are ULIDs — **time-ordered**, and ordering is load-bearing (see §9) |
| `SystemTime`/`.now()` | 15 | 10 | compactor 7, manifest/store 5, compaction_worker 3 — all through `Arc<dyn SystemClock>` |
| `TODO`/`FIXME` | **2** | 2 | `compactor_state.rs:640` (Display), **`compactor_state.rs:1146` "the newest must be the first entry in sources. TODO: validate that this is the case"** ← this is a confirmed bug (§5, CR-6) |
| flatbuffers/serde in logic | 13 | 5 | manifest/mod 4 — schema is flatbuffers (`slatedb/src/generated/manifest_generated.rs`, 2,223 lines, codegen) |

**Pure-sync subset**: `compactor_state.rs` (821) + `size_tiered_compaction.rs` (400) + `db_state.rs` (652) + `manifest/invariants.rs` (36) + `compaction_filter.rs` (40) = **1,949 code lines with 0 `async fn` and 0 `.await`**. This is the part that could be ported verbatim tomorrow. Everything that decides *when* to take a step (`compactor.rs`, `compaction_worker.rs`, `compactor_state_protocols.rs`, 1,746 lines) is async today and would need the engine/runtime split described in §2.

Verus blockers, ranked:
1. **The engine/runtime split does not exist yet.** 52 `async fn` / 89 `.await` in the 6 coordination files. Favorable: the awaits are at handler boundaries, not inside decision loops (verified by reading the four coordinator handlers and `poll_and_claim`). Unfavorable: we would be *creating* the split, i.e. writing a refactor upstream would have to accept — or maintaining a fork.
2. **`HashMap`/`HashSet` iteration**, 37 sites. `finish_compaction` builds `HashSet<Ulid>` of source views and `HashSet<u32>` of source SRs and then *iterates* `tree.compacted` filtering against them — membership only, order-independent, so this is fine. But `compactor.rs`'s `prev_claimed: HashSet<Ulid>` and `worker_heartbeat_gauges: HashMap<String, …>` are metrics-only and can be host.
3. **Flatbuffers serialization** of `Manifest`/`Compactions` — clean seam, `external_body`.
4. **The manifest object is big**: `ManifestCore` carries segments, per-segment `LsmTreeState { l0: VecDeque<SsTableView>, compacted: Vec<SortedRun>, last_compacted_l0_sst_view_id, … }`, checkpoints, epochs, external SST ids. A Verus view of this is a substantial amount of ghost-type plumbing (`manifest/mod.rs` 1,050 + `db_state.rs` 652).
5. `unsafe` 0, `unwrap()` 0, atomics 0 in the coordination core — these are *not* blockers, which is unusually good.

## 4. Spec & proof availability

- **Published spec/proof for this exact protocol: none.** No TLA+, Ivy, Coq, or Isabelle model of SlateDB's compaction coordination exists upstream or in the literature (WebSearch).
- **The project does use lightweight formal methods, in-repo**: `specs/fizzbee/` holds three [FizzBee](https://fizzbee.io) models — `KeyValueStore.fizz`, `SequencedMetadataBoundary.fizz`, `WalProtocol.fizz` — with `specs/README.md` documenting how to run them. Per a FizzBee interview write-up, an engineer "discovered FizzBee while designing the manifest for SlateDB… and by the next day had a working spec that uncovered a real concurrency bug." **None of the three FizzBee specs covers distributed compaction.** So the subsystem we would target is *un*modelled by upstream, but the project is formal-methods-literate and would likely engage.
- **Specula's generated spec** (`.../slatedb-dist-compaction-20260721-213543/spec/`): `base.tla` **1,294 lines**, `MC.tla` 229, `Trace.tla` 476 (1,999 total). It is a genuinely good artifact and would be real reusable input.
  - 25 variables split into durable `.manifest` (`manifestRefs, checkpointActive, checkpointRefs, checkpointExpire, manifestVersion, manifestEpoch`), durable `.compactions` (`compactionsExists, durJob, compactionsVersion, compactionsEpoch`), coordinator-local dirty state (`coordUp, coordManifestRefs, coord…, coordJob, coordSeenManifestVersion, coordSeenCompactionsVersion`), local execution/clocks/SST store (`coordTime, workerTime, localExecuting, bufferedCtx, presentSsts, deletedSsts, outputTs`), plus `publishCount, retryCount`.
  - **27 `Next` disjuncts**, one per real handler: `StartCoordinator, CrashCoordinator, CoordinatorRefresh{Compactions,Manifest}, MaybeScheduleCompactions, ExternalSubmit, MaybeValidateSubmitted{Fail,Schedule,Drain}, PollAndClaim{,StopDuplicate}, DispatchClaimedJob, ReleaseClaimPostClaimInvalid, WriteOutputSst, Heartbeat{LoseOwnership,OwnedJobs}, HandleFinished{Success,LostOwnership,ExecError}, ReclaimStaleWorkers, CommitCompactedEntries{Fail,WriteManifest,WriteCompactions}, RefreshCheckpoint, ExpireCheckpoint, Advance{Coordinator,Worker}Clock, GcSweep`. Compare our `LNextAtomic`'s 17 branches — same order of magnitude.
  - Invariants (`MC.cfg`, `MC_hunt_family*.cfg`), verbatim from `base.tla`:
    - `NoConflictingActiveCompactions` — no two live jobs share sources, or (tiered) share a destination, or (drain) share a segment.
    - `BoundedRunningClaims` — `RunningCount(durJob) <= MaxConcurrent`.
    - `SinglePublishPerCompaction` — `publishCount[j] <= 1` and no two logically-equal jobs both publish.
    - `OnlyCurrentOwnerPublishes` — a `Compacted` record has a worker, has output, and that worker has cleared local execution.
    - `ManifestReferencesExistingFiles` — `manifestRefs ∪ AllCheckpointRefs ⊆ presentSsts`.
    - `NoPrematureReclaim` — `deletedSsts ∩ (manifestRefs ∪ checkpointRefs ∪ InFlightOutputRefs) = {}`.
    - `RecoverySafeTerminalRelation` — `publishCount>0 ⇒ status ∈ {Compacted,Completed,Failed}`; `Completed ⇒ publishCount>0`; `publishCount>0 ∧ Failed ⇒ PublishedInManifest`.
    - `FencedWriterCannotOverwriteFreshState` (= `EpochAlignment ∧ ViewVersionsMonotone`), `PublishedOutputsTracked`, `RunningHasWorker`, `CheckpointRefsKnown`, `TypeOK`.
  - Harness: `harness/src/tla_trace.rs` (1,087 lines) + `tla_trace_scenarios.rs` (578) + `instrumentation.patch` (560), with `harness/INSTRUMENTATION.md` mapping **18 code sites to spec actions** (9 in `compactor.rs`, 8 in `compaction_worker.rs`, 1 in `compactor_state_protocols.rs`). This is a ready-made action↔handler table, exactly as with openraft.
- **Our repo has nothing reusable.** The atomic spec + safety proof in `ghost-log-refinement` are Raft. Zero transfer. Everything in §6's "spec writing" and "safety proof" rows is from scratch.

**Answer to caller question 1 — is there a crisp safety property?** **Qualified yes, but the crisp ones are not where Specula's bugs are.** Ranking the candidates the caller listed:

| candidate property | crisp? | expressible in a Verus spec? | is it where the bugs are? |
|---|---|---|---|
| **Manifest-references-existing-files / no premature GC** (`ManifestReferencesExistingFiles`, `NoPrematureReclaim`) | **yes, very** | yes, and it *is* the real durable-data-loss property — an SST deleted while still referenced is unrecoverable data loss | **no** — no Specula finding violates it; but open issue **#2073** ("Scans pin snapshots but don't protect them with checkpoints → SSTs get deleted by GC under…") is exactly this property and is *open* |
| **No duplicate-destination publish** (`SinglePublishPerCompaction`, `validate_destination_overwrite`) | **yes** | yes | **yes** — CR-1 is a violation of the *admission* half; the *publish* half is masked by commit-time validation |
| **Manifest CAS / fencing monotonicity** (`FencedWriterCannotOverwriteFreshState`, epoch alignment) | yes | yes — `slatedb-txn-obj` gives a clean CAS model | partially — CR-4/PR#1840 lived here |
| **Recovery-safe terminal relation** (manifest published ⇒ record terminal, and vice versa) | yes | yes, **but requires a crash model in the spec**, which our method does not have by default | CR-2 (ruled a false positive) |
| **Ownership/lease exclusivity** (`OnlyCurrentOwnerPublishes`, heartbeat reclaim) | yes | yes | #1850/PR#1856, already fixed |
| **Compaction output equivalence** (output contains exactly the live keys of its inputs) | **crisp but out of scope** | this is an *iterator/merge* correctness property over `merge_iterator.rs` / `retention_iterator.rs` / `compaction_filter_iterator.rs`, i.e. sequential data-structure verification, not distributed refinement. Our method does not target it | not modeled by Specula at all |
| **Concurrency-limit respect** (`BoundedRunningClaims`) | yes, but it is a **resource bound, not a safety property** | trivially yes | **yes — this is where 2 of the 3 "new" bugs are** |

So: the property exists, but the durable-data-corruption properties (GC/manifest) are the ones nobody has broken, and the properties Specula actually broke are admission control and a resource bound.

## 5. Specula's bug list for this system

`overview.md` headline: **3 new + 1 known-unfixed + 1 known-fixed** across the two runs. (The BYOM run's raw `confirmed-bugs.md` says "4 reproduced", but its own `review/independent-review.md` says "The generated `4 reproduced` count is therefore not four new independent bugs" — MC-2 and MC-3 are two triggers for one root cause.) Both runs target `cc69461d90…`.

| # | finding | how found | class (rubric §5) | our method surfaces it? |
|---|---|---|---|---|
| **1** | **MC-1 / issue #1838** — two `Admin::submit_compaction` calls with the same `Full` spec both reach `Scheduled` (`Compactor::submit` writes straight into `.compactions` at `compactor.rs:478`; `validate_compaction` at `compactor.rs:949` documents that cross-compaction conflicts "are enforced upstream in `CompactorState::add_compaction` and are **not** re-checked here"). A worker claims both, and `TokioCompactionExecutor::start_compaction_job` hits `assert!(!tasks.values().any(\|t\| t.destination == dst))` → `Closed(CloseReason::Panic)`. | model checking (`NoConflictingActiveCompactions`), then public-API repro | **panic**, with an **admission-safety** root cause | **YES, twice over.** (a) Panic-freedom: that `assert!` in `compactor_executor.rs` is a proof obligation. (b) Refinement: `NoConflictingActiveCompactions` (no two live jobs share a destination) is a spec invariant; the `MaybeValidateSubmittedSchedule` segment cannot close against it. This is the single cleanest fit in the list. **Known/reported (open since 2026-06-25, `gh issue view 1838`), open unmerged PR #2018 "fix: reject conflicting compaction jobs without panicking workers".** |
| **2** | **MC-2 + MC-3 (+CR-5)** — external `Submitted` jobs are promoted to `Scheduled` by `maybe_validate_submitted_compactions` (`compactor.rs:1194`) with **no coordinator capacity gate**, while `maybe_schedule_compactions` (`compactor.rs:1142`) computes `available_capacity = self.options.max_concurrent_compactions - running_compaction_count` as an unsigned subtraction. Two workers, each with per-worker capacity 1, both claim under a coordinator limit of 1 → 2 `Running`; the next tick underflows: `attempt to subtract with overflow` → `background task panicked`. | model checking (`BoundedRunningClaims`) | **capacity/admission bound + panic**. **Not** durable-data corruption: the independent review calls the harm "an exceeded coordination invariant and compactor liveness failure". | **HALF YES, and the half we get is free.** The underflow at `compactor.rs:1144` is a plain unsigned-subtraction obligation — **Verus rejects `usize - usize` without a proof that the subtrahend is smaller, so this is caught by construction the moment the line is ported**, with no spec at all. The capacity *bound* itself only falls out if we deliberately put `RunningCount ≤ MaxConcurrent` in the spec, which is a legitimate invariant to state but is a resource bound, not safety. **New; not filed upstream.** |
| **3** | **CR-1** — an external `Submitted` entry enters via `merge_remote_compactions` (`compactor_state.rs:909`) and is promoted without re-running `add_compaction`'s global active-destination check (`compactor_state.rs:1032-1042`), so two disjoint-segment jobs both reserve destination SR 200 and both consume execution capacity. | code review + repro | **admission / wasted work.** **Masked**: commit-time `validate_destination_overwrite` (`compactor.rs:1067`) fails the loser, so no duplicate output is published and no data is corrupted. Independent review downgraded it Critical → **Minor, MASKED/WEAK**. | **YES, as the same obligation as #1.** Under a spec carrying `NoConflictingActiveCompactions`, the promotion action is unclosable. But note what this means for a paper: we would be reporting a violated *intermediate* invariant whose bad consequence the code already prevents. **New; not filed upstream.** |
| **4** | **CR-6** — `CompactionScheduler::validate` defaults to accept-everything (`compactor.rs:149`), so a custom scheduler may submit L0 sources oldest-first. `CompactorState::finish_compaction` (`compactor_state.rs:1081`) then sets `tree.last_compacted_l0_sst_view_id = first_source` — with the literal comment **"if there are l0s, the newest must be the first entry in sources. TODO: validate that this is the case"** at `compactor_state.rs:1146`. `Manifest::merge_writer_and_compactor` (`manifest/mod.rs:98`) trims writer L0 only up to that stale watermark, so an already-compacted L0 survives in the writer manifest, consumes an `l0_max_ssts` slot, and the next public `Db::flush_with_options(MemTable)` times out. Permanent until something happens to recompact it. | code review + Level-0 public-API repro | **precondition violation in the pure core → manifest holds a stale/duplicated L0 → manifests as liveness (flush stall)**. No data loss (the keys are readable in both places), but the durable manifest is in a state the code's own comment forbids. | **YES, and this is the most *method-shaped* of the five.** `finish_compaction` is a `fn`, not an `async fn`; the violated condition is a `requires` clause on a pure function that the caller does not discharge. Verus surfaces this as an unproven precondition *before* any refinement argument. The upstream fix ("move the L0 source-order invariant into compactor-level validation") is precisely what a `requires` forces. **New; a refreshed search on 2026-09-04 found no matching upstream issue or PR, and current upstream main still has the permissive default validator.** |
| **5** | **CR-4 / PR #1840** — on a `.compactions` sequenced-write conflict, the retry reloaded remote state and the merge rejected a stale remote `Compacted`/terminal entry that was absent from local state, resurrecting stale work after the manifest had already removed the sources. | code review; deduped against upstream | **safety (durable metadata inconsistency)** | **YES in principle** — `merge_remote_compactions` is a pure sync fn and the merge rule is exactly a refinement step; a wrong merge post-state is not permitted by the spec's merge action. **But it is fixed** (PR #1840 merged 2026-06-25, commit `8e8b36ce…`; the target commit is 61 commits ahead of it). Retrospective material only. Note a second, later fix in the same file: PR #2002 "prevent terminal compaction resurrection" (merged 2026-08-04) — CR-4's sibling, also dropped as known-fixed. |
| — | **CR-2** — crash between the manifest write and the `.compactions` write leaves the manifest post-compaction with the record still `Compacted`. | code review | **crash-recovery**; adjudicated **FALSE POSITIVE** — RFC-0025 defines this recovery (`Compacted → Failed` when sources are absent) and PR #1701 added it with a test. | **No** — our method has no crash model, and there is nothing to find. |
| — | **CR-3 / #1850, PR #1856** — coordinator reclaims a `Running` job whose worker is still executing locally. | code review | **safety (duplicate execution)**; **known-fixed**, dropped. | would be yes (`OnlyCurrentOwnerPublishes`), but fixed pre-target. |

**Found by model checking vs code review**: 3 by TLC (MC-1, MC-2, MC-3 — all in the "split admission control" family), 3 by code review (CR-1, CR-6, plus dropped CR-2/3/4). Of the 3 model-checking findings, 2 collapse to one root cause. **Net across both runs: 3 new (one of which is masked), 1 known-unfixed (#1838), 1 known-fixed (#1840).**

**Blunt classification for the caller (question 1).** Of the five: **zero are durable-data-corruption safety violations.** One (#1838) is a panic reachable through a legitimate admission gap; one (capacity) is a resource-bound violation whose observable consequence is an arithmetic panic and a liveness stall; one (CR-1) is a masked admission gap; one (CR-6) is a pure-function precondition violation whose consequence is a stalled flush; one (#1840) is a genuine metadata-safety bug that is already fixed. Our method would surface **four of the five** (all but CR-2, which is a false positive anyway) — but three of those four land as **panic/precondition obligations**, not as unclosable refinement segments against a data-integrity invariant. That is a real result, and it is not the headline "we found a data-loss bug in a production database" a reader will expect.

## 6. Effort estimate

| stage | estimate | notes |
|---|---|---|
| spec writing | **2-3 wk** | From scratch — nothing in our repo transfers. Mitigant: Specula's `base.tla` (1,294 lines, 25 vars, 27 actions, 11 named invariants) is a strong draft and its `INSTRUMENTATION.md` already maps 18 code sites to actions. Translating TLA+ → Verus spec + deciding how much of the two-object durable state to model is the work. A crash model (needed for `RecoverySafeTerminalRelation`) is an explicit *extension* of our method and would add 1-2 wk if wanted. |
| safety proof | **3-5 wk** | The inductive invariant is not Raft's and there is no published proof to lean on. The tractable target is the pair `NoConflictingActiveCompactions` + `SinglePublishPerCompaction` + `BoundedRunningClaims` over a 1-coordinator/N-worker CAS model; `NoPrematureReclaim`/`ManifestReferencesExistingFiles` pull in GC and checkpoints and would blow the budget. Note the invariants are *set-and-map* shaped, not sequence-shaped like Raft logs — different proof style, arguably easier (no log-matching induction). |
| Verus port | **4-6 wk** | ~3.2K coordination LOC, of which **1.9K is already `async`-free and portable near-verbatim** (`compactor_state.rs`, `size_tiered_compaction.rs`, `db_state.rs`, `manifest/invariants.rs`). The remaining ~1.7K (`compactor.rs` handlers, `compaction_worker.rs`, `compactor_state_protocols.rs`) must be re-shaped into `step(event) -> Vec<Command>`; the coordinator handlers are already I/O-at-the-edges so this is mechanical, but `poll_and_claim`'s CAS loop is a real restructure. Add `manifest/mod.rs` + `db_state.rs` view plumbing (1.7K of type definitions) and flatbuffers as `external_body`. Positives that cut cost vs raft-rs: **0 `unsafe`, 0 `unwrap()`, 0 atomics, 1 `Mutex` (in the executor, which is host anyway), clock and RNG already injected behind traits.** |
| ghost-log instrumentation | **1-2 wk** | Specula's 18-point instrumentation table is a ready-made action/handler map; the closed-segment boundaries are natural (each handler = one durable CAS write). |
| composition | **~1 wk**, mostly reusable | The composition theorem is per-node-certificates → cluster safety; here "nodes" are 1 coordinator + N workers communicating through two CAS'd objects rather than messages, so the network-boundary lemmas need re-stating against an object-store model (linearizable single-object CAS is *easier* than an asynchronous network — no reordering, no duplication, no loss). Budget 1 wk of re-derivation, not a rewrite. |
| **total** | **11-17 wk** (~3-4 months) | vs raft-rs ~1 wk for port+instrumentation+composition **with spec+proof pre-existing**; raft-rs's own spec+proof took several weeks. slatedb is the *full* cost: no spec, no proof, and a refactor to create the sync core. |

## 7. Story value

- **Protocol family: genuinely different from Raft, and that is the strongest thing about this candidate.** Not leader election, not log replication, not quorums. It is *shared-state coordination over a linearizable object store*: CAS with epoch fencing on two independent objects, lease/heartbeat-based work ownership, and an ordered multi-object publish protocol with no cross-object transaction. That is the "object storage as the coordination substrate" pattern now common in cloud-native data infrastructure (Delta/Iceberg commit protocols, WarpStream, S2, Neon). A verified core here would be the first refinement proof I am aware of for that family, and it is not a fifth Raft.
- **Notability: high and rising.** 3,394 stars, 33 releases, Commonhaus Foundation member, active daily. **Real production users** (README `## Adopters`, 21 entries): **Dropbox**, **Prisma**, Goldsky, Gadget, Tensorlake, Responsive, HelixDB, ZeroFS, Massive, Merklemap, Embucket, OpenData, s2-lite, Volga, Malstrom, Storrito, Triplox, 4og.io, Taquba, WombatKV, LixRay. Talks at P99 CONF (2024) and elsewhere. This is not a paper artifact.
- **Specula overlap: direct and rich.** Same code, same commit (`cc69461d90…`), same subsystem, and Specula published its spec, its invariants, its instrumentation map, its repros, and its own independent re-adjudication (which *downgraded* two of its own findings). That makes a like-for-like comparison unusually honest and unusually easy.
- **Are the bugs safety-typed?** Mostly no — see §5. Two panics, one masked admission gap, one precondition violation with a liveness consequence, one fixed metadata bug. Nothing that loses or corrupts durable data.
- **Awkward for the "young slot" framing**: slatedb is *immature* (v0.16.0, distributed compaction 3 months old) but *not obscure* — 3.4K stars and Dropbox in production. It arguably fits the popular slot better than the young slot on user base, while fitting the young slot on maturity.

## 8. Verdict: **Optional** (best non-Raft protocol family available; the bug story is thinner than it looks)

The protocol family is the right answer to "not another Raft": object-store CAS + epoch fencing + heartbeat-owned work, with a well-written RFC (0025), 11 already-articulated invariants, an 18-point instrumentation map, and a 1,294-line TLA+ draft handed to us. The code shape is unusually clean for an async Rust project — 0 `unsafe`, 0 `unwrap()`, 0 atomics, 1 `Mutex`, injected clock and RNG — and ~1.9K of the ~3.2K coordination core is already `async`-free. But two things must be said plainly. First, **the crisp safety properties and the actual bugs do not coincide**: the properties that mean data loss (`NoPrematureReclaim`, `ManifestReferencesExistingFiles`) have no known violations, while all five Specula findings are panics, a resource bound, a masked admission gap, and one already-fixed metadata bug. Second, **the pipeline is a from-scratch 11-17 weeks**: no spec, no proof, and we would have to create the engine/runtime split ourselves in `compactor.rs` and `compaction_worker.rs` (52 `async fn` / 89 `.await` across the coordination six).

**Single biggest risk: we spend three to four months building a spec and proof and then close everything, because the two findings our refinement obligations would genuinely fire on are (a) already reported upstream as issue #1838 with an open fix PR, and (b) a `TODO: validate that this is the case` the maintainers wrote themselves.** The remaining "new" findings are an unsigned-underflow panic (which Verus catches for free on line one of the port, requiring no spec at all) and a masked admission gap. If a maintainer merges PR #2018 and adds the L0-order validation before we finish, the case study reduces to "we proved the compaction coordinator refines its spec" — which is a fine verification result but not a bug-finding one, and the young slot was chosen for bug-finding.

---

## 9. Bug-likelihood assessment — **3 / 5**

### Maturity signals

| signal | evidence |
|---|---|
| **Release status** | **Pre-1.0**: `v0.16.0` (2026-08-31), 33 releases since 2024. README explicitly disclaims API compatibility. Storage-format compat guaranteed only between adjacent versions. |
| **Age of the protocol-critical code** (`gh api repos/slatedb/slatedb/commits?path=…`, clone is `--depth 1`) | `compaction_worker.rs`: **25 commits, first 2026-06-02** — the worker half of distributed compaction is **~3 months old**. `compactor_state_protocols.rs`: 25 commits, first 2025-12-29 (~9 mo). `compactions_store.rs`: 16 commits, first 2025-12-08. `compactor_state.rs`: 71 commits, first 2025-05-09. `compactor.rs`: 137 commits, first 2025-05-09. Newest file, newest protocol: **the distributed part is the youngest code in the subsystem.** |
| **Test suite vs core** | **2,370** `#[test]`/`#[tokio::test]`/`#[rstest]`/`#[case]` attribute sites crate-wide; 1,454 `fn test_*`/`should_*` in `slatedb/src` + `slatedb/tests`. Inline `#[cfg(test)]` in the 13 compaction files alone: **17,857 lines** of test vs **6,334** of non-test code — a **2.8 : 1 test-to-code ratio on the exact subsystem**. Plus `slatedb/tests/` (7 integration files) and `slatedb-dst` (5,021 LOC). This is a heavily tested codebase. |
| **DST** | **Yes, real and first-class.** `slatedb-dst` crate, 23 files / **5,021 LOC**, with `harness.rs`, `clocked_object_store.rs`, `deterministic_local_filesystem.rs`, `failing_object_store.rs`, `scenarios.rs`, `rescaling.rs`, and actors for `compactor`, `flusher`, `fencer`, `workload`, `bank`, `shutdown`. CI: `.github/workflows/dst-hourly.yaml` runs **hourly** (`cron: "0 * * * *"`, 60-minute budget) over 4 matrix jobs: `test_dst_bank_with_toxics`, `test_dst_is_deterministic`, `test_dst_rescaling_preserves_data`, `test_dst_segments_is_deterministic`. **This is the single strongest argument against high bug likelihood.** |
| **Fuzzing / property testing** | `proptest = "1.7.0"` in the workspace, **109** `proptest` references in `slatedb/src`, `slatedb/src/proptest_util.rs`. **63** `fail_point`/failpoint sites for fault injection. No cargo-fuzz/AFL target found; no Kani, no Loom. |
| **Jepsen** | **None found.** No Jepsen suite, no Jepsen report. |
| **Antithesis** | **No evidence of any Antithesis engagement with slatedb** (WebSearch found generic DST/Antithesis material only). The DST is home-grown. |
| **Prior formal-methods work** | **FizzBee, in-repo**: `specs/fizzbee/{KeyValueStore,SequencedMetadataBoundary,WalProtocol}.fizz` with `specs/README.md`. A FizzBee write-up records a SlateDB engineer finding "a real concurrency bug" while modelling the manifest. **Crucially, none of the three covers distributed compaction** — so our target subsystem is un-modelled by upstream, but the project has demonstrably already harvested the low-hanging model-checking fruit elsewhere and knows how to do it. Plus Specula's own two runs. |
| **Closed correctness bugs** | `gh api search/issues`: **176 `label:bug` issues (157 closed, 19 open)** in ~2.5 years. Grepping titles for consistency/loss words surfaces live ones, notably open **#2073 "Scans pin snapshots but don't protect them with checkpoints → SSTs get deleted by GC under…"** (a genuine data-loss-shaped open bug — but in the *scan/GC* path, not compaction coordination) and open **#1970 "Open can loop indefinitely in compactions-log load + compactor fencing CAS against a live previ…"** (liveness, in our subsystem). |

### Structural signals

- **Own invention vs translated reference: 100 % own invention.** This is the strongest positive signal, and it cuts the opposite way from raft-rs. There is no reference implementation of "distributed compaction coordinated through CAS on two object-store objects" to translate from — RFC-0025 designs it, RFC-0013 designs the `.compactions` persistence, RFC-0024 the segment model, RFC-0029 the GC-cutoff invariant. In raft-rs the etcd-translated trunk had zero safety bugs and every finding was in tikv's own additions; **here everything is "tikv's own additions."** Specula's five findings are all in code with no upstream ancestor.
- **`TODO`/`FIXME` in protocol paths: only 2**, but one of them is a *confirmed bug*: `compactor_state.rs:1146` — `// if there are l0s, the newest must be the first entry in sources. // TODO: validate that this is the case`. That is CR-6's root cause, verbatim, sitting in the code today. The other (`:640`) is cosmetic. Repo-wide the protocol paths are unusually TODO-clean; this is a well-groomed codebase, which lowers expected yield.
- **Rarely-exercised paths — this is where the remaining risk lives:**
  - **External/admin submission** (`Admin::submit_compaction` → `Compactor::submit`, `compactor.rs:478`). Four of five findings enter here. It is the seam between two admission paths with deliberately different guards, and `validate_compaction`'s own doc comment (`compactor.rs:949`) admits it does not re-check cross-compaction conflicts.
  - **Custom `CompactionScheduler` implementations** (`compactor.rs:124`, default `validate` at `:149` accepts everything). A public trait whose default impl has no guards, over a `finish_compaction` with an unvalidated precondition. CR-6 lives here.
  - **Multi-worker deployments** (`CompactionWorkerOptions`, `examples/src/standalone_compactor.rs`). 3 months old, and coordinator capacity vs per-worker capacity is not reconciled anywhere.
  - **Crash windows** between checkpoint / manifest / `.compactions` writes — deliberately designed (RFC-0025) and deliberately tested, but outside our method.
- **Grooming counter-signal**: `unwrap()` count in the compaction core is **0** and `unsafe` is **0**. The project lints these out. The classic panic-freedom harvest that pays off on other codebases will be thin here — the panics that exist are *deliberate* `assert!`s (14) and `expect(`s (23) encoding invariants, which is exactly the interesting kind, but there are only 37 of them.

### Property signals

Yes, there are crisp safety properties (§4 table) — the durable-data ones (`NoPrematureReclaim`, `ManifestReferencesExistingFiles`) are as crisp as anything in Raft. The problem is not the absence of a property; it is that **the properties with teeth have no known violations and the violated properties have no teeth**. Two of Specula's three "new" findings are a resource bound (`RunningCount ≤ MaxConcurrent`) and a masked admission check. That is the honest read.

### Score: **3 / 5**

Pushing up: the target subsystem is 3 months old, 100 % the project's own invention with no reference implementation, has a public extension trait with an accept-everything default validator sitting in front of an unvalidated precondition, has never been model-checked by upstream, is exercised in configurations (multi-worker, custom scheduler, admin submission) that few users run, and has a live open panic bug (#1838) plus an open liveness bug (#1970). Pushing down: **hourly DST in CI with a compactor actor and a failing/clocked object store**, a 2.8:1 test-to-code ratio on exactly these files, 0 `unwrap()`, 0 `unsafe`, an RFC-per-feature culture, a maintainer group that already uses FizzBee, **and Specula has just swept this exact subsystem twice and came out with one panic that was already filed, one resource-bound violation, one masked check, and one TODO the authors had written themselves.** Two independent search efforts on the same 3K lines is a lot of prior coverage.

A 4 would need either a violated data-integrity property or an un-swept subsystem. A 2 would ignore how young and how bespoke `compaction_worker.rs` is.

### Three most promising prove-or-find targets

1. **`slatedb/src/compactor_state.rs:1081 CompactorState::finish_compaction`** — pure `fn`, ~85 lines, 3 `expect(`s, and the live `TODO: validate that this is the case` at `:1146`. State the precondition as a Verus `requires` ("if the spec has L0 sources, `sources[0]` is the newest L0 in the target tree's `l0`") and make every caller discharge it. Callers are `maybe_validate_submitted_compactions` (trivial-move path), `commit_compacted_entries`, and `finish_compaction` (`compactor.rs`). **This reproduces CR-6 as a proof failure with no distributed reasoning at all**, and it drags in `Manifest::merge_writer_and_compactor` (`manifest/mod.rs:98`) which consumes the watermark. Highest expected value per unit of work in the whole codebase.
2. **`slatedb/src/compactor.rs:1194 CompactorEventHandler::maybe_validate_submitted_compactions` + `:949 validate_compaction` + `slatedb/src/compactor_state.rs:1015 add_compaction`** — the split-admission seam. Prove that *every* path from `Absent` to `Scheduled` re-establishes `NoConflictingActiveCompactions` (no two live jobs share a destination or sources) and `BoundedRunningClaims`. Two of Specula's findings and issue #1838 are here; the interesting question is whether a *third*, unreported path exists (e.g. `merge_remote_manifest` at `compactor_state.rs:977` re-establishing an "external SST invariant" — see `test_merge_remote_manifest_reestablishes_external_sst_invariant`). Also: the unsigned subtraction at `compactor.rs:1144` fails to verify on sight.
3. **`slatedb/src/compaction_worker.rs:314 poll_and_claim` + `:594 heartbeat` + `slatedb/src/compactor.rs:747 reclaim_stale_workers`** — the ownership/lease triangle, the youngest code (first commit 2026-06-02) and the one Specula's Family 3 flagged as needing three follow-up fixes (PRs #1730/#1753/#1786) and then two more (#1850/#1856). Ownership is keyed on `worker_id` with **no per-claim nonce** (Specula's brief calls this out explicitly): prove `OnlyCurrentOwnerPublishes` and see whether the absence of a claim generation is actually sound under reclaim → re-claim by the *same* worker id. If it is not, that is a genuine new duplicate-execution safety bug and it would be the headline this case study currently lacks. This is also the highest-variance target: the sync core here does not exist yet and must be carved out first.

## 10. What would our result look like?

**(a) If everything closes:**

> "We ported SlateDB's distributed compaction coordinator and worker (≈3.2K LOC, 27 protocol actions) into Verus and proved that every handler's ghost-log segment refines a hand-written atomic spec of the two-object CAS protocol, establishing no-conflicting-active-compactions, single-publish-per-compaction, and manifest-references-existing-files for a coordinator with N workers — the first machine-checked safety proof for the object-store-CAS coordination family, and a second protocol family beyond Raft for the method. Along the way, Verus's arithmetic obligations rejected the unsigned capacity subtraction at `compactor.rs:1144` and its precondition obligations rejected the unvalidated L0-order assumption at `compactor_state.rs:1146` — the two mechanisms behind three of the four bugs Specula reported on this subsystem — without any distributed reasoning."

That is **not** "nothing to report" — the free catches of the underflow and the TODO precondition are a real, quotable result, and the family novelty carries the paper's diversity claim. But it is a *verification* headline, not a *bug-finding* headline.

**(b) If something does not close:**

> "The refinement obligation for `PollAndClaim`/`ReclaimStaleWorkers` could not be discharged: because ownership is keyed on `worker_id` with no per-claim generation, a worker whose claim is reclaimed after a heartbeat timeout and then re-claimed by *the same worker id* cannot be distinguished from the original claim, so the segment cannot establish `OnlyCurrentOwnerPublishes`. We report the resulting duplicate-publish trace to upstream."

That is the outcome worth chasing, and target #3 is the only one of the three that could produce it. Targets #1 and #2 will almost certainly produce outcome (a) with a footnote citing #1838 and PR #2018.

**Honest bottom line for the young slot:** slatedb gives us the best *protocol-family* story of any candidate and a credible, if modest, bug story that leans on Verus's cheapest obligations rather than on refinement. It does not give us a likely durable-data-corruption finding, because the two independent sweeps that have already run over these 3K lines did not find one and the properties that would encode one have never been violated.

---

## What I could not determine

- Whether the maintainers would accept the engine/runtime refactor that the port requires (no upstream discussion of one exists). If not, we maintain a fork and the "verified artifact upstream" story evaporates.
- Whether MC-2/MC-3 (external capacity bypass), CR-1 (cross-segment destination), and CR-6 (L0 order) were ever filed upstream. The BYOM review's search on 2026-09-04 found nothing, and I found nothing under those mechanisms in the tracker, but Specula's records do not claim a filing. If Specula files them between now and our start, the bug ledger shrinks further.
- Whether PR #2018 ("reject conflicting compaction jobs without panicking workers", open since 2026-08-11, unmerged as of today) will land before we would finish; if it does, target #2 loses its known-bug anchor.
- The exact `slatedb-dst` coverage of the *distributed* (multi-worker) compaction path. `slatedb-dst/src/actors/compactor.rs` exists and the hourly matrix includes a `segments` job, but I did not verify whether DST ever runs a standalone worker against a separate coordinator — which is precisely the configuration all of Specula's capacity findings need. If it does not, bug likelihood in that configuration is higher than the DST signal suggests and the score would move to 4.
- Whether `manifest/mod.rs`'s `merge_writer_and_compactor` (the writer↔compactor manifest reconciliation, 1,050 code lines in that file) has ever been model-checked. It is not in the FizzBee specs and Specula modelled it only abstractly (`coordManifestRefs` as a set). It is a plausible fourth prove-or-find target that I did not have budget to assess.
