# Aptos Quorum Store (`aptos-core/consensus/src/quorum_store/`) — case-study suitability

Survey date: 2026-09-09. Upstream checkout: `scratchpad/repos/aptos-core` (sparse `consensus/`), HEAD `860f9b7c8ab5` (2026-09-09).
Specula record: `scratchpad/specula-cs/systems/aptos/modules/quorum-store/runs/case-studies-aptos-quorum-store/`.

## 1. Identity

Same repository as AptosBFT (see `aptosbft.md` §1): https://github.com/aptos-labs/aptos-core, 6,429 stars, pushed 2026-09-09, active, Rust 31.8M / Move 18.1M bytes, tokio 1.35.1.

Quorum Store is Aptos's **Narwhal-style data-dissemination layer** (AIP-26; Optimistic QS = AIP-106): every validator batches mempool transactions, broadcasts `BatchMsg`, collects `SignedBatchInfo` from 2f+1 validators into an aggregated-BLS **Proof of Store (PoS)**, and the consensus leader proposes PoS references / optimistic batch summaries / inline batches instead of transactions (`quorum_store/README.md`). It is not a consensus protocol; it has no agreement property of its own.

## 2. Core module

`cloc consensus/src/quorum_store`: **31 files, 9,958 LOC** (incl. `tests/` 12 files 3,263 LOC and `counters.rs` 1,255 LOC of Prometheus metrics). Non-test, non-metrics logic: **15 files, 5,411 LOC**:

| File | prod LOC | Role | Shape |
|---|---|---|---|
| `batch_proof_queue.rs` | 1,051 | proof/batch queue, dedup, expiration, pull for proposals | **sync** `&mut self` API (`insert_proof`, `insert_batches`, `pull_proofs`, `pull_batches*`, `mark_committed`, `handle_updated_block_timestamp`) |
| `batch_generator.rs` | 696 | own-batch creation, BatchId persistence, broadcast, backpressure | tokio loop (`start`, `select!` at `:642-645`) |
| `batch_store.rs` | 606 | `DashMap` cache + RocksDB persistence, per-peer quota, GC, subscribers | shared `Arc`, `DashMap`, `AtomicU64`, `spawn_blocking`, `oneshot` |
| `proof_coordinator.rs` | 517 | `SignedBatchInfo` → PoS aggregation | tokio loop + sync `IncrementalProofState` |
| `types.rs` | 492 | `Batch`, `BatchMsg`, V1/V2 verification | sync |
| `quorum_store_builder.rs` | 449 | wiring | host |
| `proof_manager.rs` | 339 | PoS queue front-end, proposal request handling, backpressure | tokio loop + sync handlers |
| `batch_coordinator.rs` | 268 | receive remote batches, persist, sign, reply | `tokio::spawn` per `BatchMsg` (`:101`), sharded |
| `quorum_store_db.rs` | 205 | RocksDB schema, `clean_and_get_batch_id` | host/storage |
| `utils.rs` 175, `batch_requester.rs` 169, `quorum_store_coordinator.rs` 153, `direct_mempool_quorum_store.rs` 152, `network_listener.rs` 120, `mod.rs` 19 | | fetch loop, orchestration, dispatch | async |

**Separability**: poor. The "protocol" is spread over six independently-spawned tokio components communicating through channels, a lock-free shared `BatchStore` (`DashMap` + atomics), per-message `tokio::spawn`, and relaxed (no-fsync) RocksDB writes (`quorum_store_db.rs`). Only `BatchProofQueue` (1.1K LOC) and `ProofCoordinator`'s aggregation state (~250 LOC) are `step`-shaped. There is no single node state; cross-component interleavings (Specula Families 1–4) are exactly the behaviour a sequential-handler model abstracts away.

## 3. Code-shape metrics (`grep -cE` summed over the 15 non-test files)

| Pattern | Count | Notes |
|---|---|---|
| `async fn` / `.await` | 15 / 39 | every component's `start` loop; `batch_requester::request_batch` |
| `tokio::` / `futures::` / `oneshot` / `spawn` | 38 / 10 / 23 / 14 | `select!` loops in 5 files; `tokio::spawn` per `BatchMsg`; `spawn_blocking` for DB bootstrap |
| `unsafe` | **0** | |
| `Atomic*` / `Ordering::` | 3 / 2 | `batch_store.rs:115` `last_certified_time: AtomicU64`, `fetch_max(.., SeqCst)` at `:477`, `load(Relaxed)` at `:489` — mixed orderings on a value that gates GC (Specula R3) |
| `DashMap` / `parking_lot` | 10 | `db_cache`, `peer_quota`, `persist_subscribers` (`batch_store.rs:116-124`) — concurrent map with per-shard locks; README documents a lock order |
| `Arc<Mutex` / `Mutex<` | 5 / 6 | `aptos_infallible::Mutex` around `TimeExpirations`, etc. |
| `.unwrap()` / `.expect(` / `panic!` / `assert!` / `unreachable!` | 14 / 48 / 2 / 12 / 1 | `assert!(current_epoch >= epoch)` `quorum_store_db.rs:174`; `expect("Must be a V1 batch")` `batch_store.rs:447`; `unreachable!()` `network_listener.rs:123` |
| `dyn` / `impl<T` | 22 / 12 | generic over `TBatchInfo` (V1/V2), `dyn QuorumStoreSender`, `dyn BatchWriter` |
| `HashMap` / `BTreeMap` | 45 / 11 | `BatchProofQueue.items: HashMap<BatchKey, QueueItem>`, `txn_summary_num_occurrences: HashMap<…>` (`batch_proof_queue.rs:169-172`), `ProofCoordinator.batch_info_to_proof: HashMap<BatchInfoExt, …>` (`proof_coordinator.rs:245`); pull ordering uses per-author `BTreeMap` — iteration-order dependence not ruled out for author selection |
| crypto (`bls12381`, `aggregate`, `verify(`) | 25 | BLS aggregate signatures (`proof_coordinator.rs:87-96`), `ValidatorVerifier` optimistic verification |
| serialization (`bcs`, `serde`) | 13 | digests |

Blockers: atomics with explicit orderings and `DashMap` in the shared store (weak-memory reasoning is out of scope by the rubric); per-message `tokio::spawn`; the interesting behaviours are cross-task races and GC/expiration timing.

## 4. Spec & proof availability

- **Papers**: Narwhal & Tusk (Danezis, Kokoris-Kogias, Sonnino, Spiegelman; arXiv 2105.11827) for the availability/PoS idea; AIP-26 and AIP-106 for Quorum Store specifics. Hand arguments only.
- **Mechanized**: LiDO-DAG (PLDI 2025, doi 10.1145/3729306) mechanizes Narwhal's DAG/availability layer at protocol level in Coq — Quorum Store deviates (no DAG, PoS-only, expiration-based GC, optimistic batches). Nothing targets Aptos's code.
- **TLA+ / other**: none upstream (code search 0). No published TLA+ for Quorum Store.
- **Specula's generated spec**: **not present in the checkout.** `pipeline-summary.md` says "Phase 2 (Spec Gen): OK (4/4 files, base: 977 lines)", "traces: 4", "confirmed-bugs.md written (456 lines)", "bug-severity.md written (43 lines)", but `.record/files.tsv` lists only an empty `spec` directory and the checkout has no `spec/*.tla`, `confirmed-bugs.md`, or `bug-severity.md` (re-running `git sparse-checkout add systems/aptos` did not add them). Available: `modeling-brief.md` (298 lines), `analysis-report.md` (30 KB), `harness/` (`tla_trace.rs`, `instrumentation.patch` 40 KB, `INSTRUMENTATION.md`), `repro/`. Invariants *proposed* in the brief §5: `ProofOfStoreUniquenessPerBatchId, QueueCanonicalAgreement, BodyAvailabilityImplication, ProofImpliesPersist, CrossEpochSurvival, GCImpliesNoOpenAgg, BatchIdMonotonicity, SelfVoteAfterPersist, NoPoSWithoutQuorumOfHonestStorage`. Harness events: `ReserveBatchId, PersistPayload, BroadcastBatchMsg, HandleBatchesMsg, ReceiveSignedBatchInfo, AggregateProof, HandleProofMsg, AdvanceCertifiedTime, Recover, EpochTransition, BuildProposal, CommitProposal, Crash, FetchBatchSuccess`. Model-checking outcomes for MC1–MC7 could not be determined from the record.
- **Our repo**: nothing reusable.

## 5. Specula's bug list (Table 1: Aptos Quorum Store — 2 new, 0 confirmed)

From `systems/aptos/overview.md`, `modeling-brief.md` §6.2/§6.3, and `repro/`. Both reported bugs come from **code review / test-verifiable items, not model checking** (T3 and R5 in the brief); the MC-targeted families (1–4) have no recorded counterexample in the checkout. No upstream issue or PR references either bug (`gh api search/issues` for `BatchRequester oneshot` / `clean_and_get_batch_id` → unrelated hits only); both sites are unchanged at HEAD.

| # | Bug | Class | Found by | Would our method surface it? |
|---|---|---|---|---|
| T3 | `BatchRequester::request_batch` (`batch_requester.rs:121-175`): after `BatchStore::clear_expired_payload` drops the `persist_subscribers` senders, the `select!` branch `result = &mut subscriber_rx` keeps re-polling a completed `oneshot::Receiver`; on tokio 1.35.1 (Aptos's version) this is a **busy-spin until the next interval tick**; on tokio ≥1.52 it panics "called after complete" (`repro/test_bug_T3_oneshot_busy_spin.rs`) | **liveness / async-runtime misuse** (not a panic on the shipped runtime) | code review + tokio unit test | **No.** The site is a `tokio::select!` loop in host code; our method does not model futures or runtime polling contracts, and no protocol action is involved. |
| R5 | `QuorumStoreDB::clean_and_get_batch_id` `assert!(current_epoch >= epoch)` (`quorum_store_db.rs:174`) panics at bootstrap if the DB holds a batch-id for a higher epoch (snapshot rollback / prior run) — `repro/test_bug_multi_specula_repro_tests.rs::specula_R5_*` | **panic** (crash-recovery / bootstrap) | code review + unit test | **Only if the RocksDB bootstrap path is in the verified scope.** Panic-freedom would flag the `assert!` as an obligation over host-supplied DB contents that cannot be discharged — but this function is storage plumbing that we would normally leave as trusted host, so by default it is not surfaced. |
| T1,T2,T4–T7, R1–R4, R6–R10 | persist return discarded, DashMap insert/GC race, counter underflows, bootstrap-vs-save race, oversized-txn loop, V2 fetch downgrade, `Relaxed` load, `unreachable!` | mostly **weak-memory / concurrency / liveness / other** | code review (audit tests are `#[test] fn …_audit() {}` placeholders) | No (concurrency between tasks, atomics orderings, liveness). |
| Families 1–4 (equivocated batches / sign-persist ordering / GC vs aggregation / proposer body availability) | open hypotheses; results not in record | mixed safety-ish (PoS uniqueness under honest author) and availability | MC intended | A spec-level `ProofOfStoreUniquenessPerBatchId` is provable for honest authors; the interesting cases require Byzantine authors + cross-task races the sequential model hides. |

## 6. Effort estimate

| Phase | Estimate | Notes |
|---|---|---|
| Atomic spec | 2 weeks | Batch/PoS lifecycle, expiration clock, per-validator store; ~977-line Specula base spec exists but is not in the checkout. |
| Safety proof | 2–3 weeks, low value | The only crisp safety properties (`BatchIdMonotonicity`, PoS uniqueness for honest authors, `ProofImpliesPersist`) are shallow; the properties that matter (`BodyAvailabilityImplication`, `CrossEpochSurvival`) are availability/liveness. |
| Verus port | 4–6 weeks for a fraction of the module | Portable: `BatchProofQueue`, `IncrementalProofState`, `ProofManager` handlers (~1.5–2K LOC). Not portable without redesign: `BatchStore` (DashMap + atomics + spawn_blocking), `BatchCoordinator` (per-message spawn), `BatchRequester` (select! loop), DB layer. Most of the 5.4K LOC would be host. |
| Ghost-log instrumentation | 1–2 weeks | Events already enumerated by Specula's harness. |
| Composition | 3+ weeks | Target property is not agreement; theorem must be restated for an availability object with Byzantine authors and time-based expiration. |
| **Total** | ~3–4 months for a weak result | |

## 7. Story value

- **Family**: dissemination/availability layer (Narwhal lineage) — different from Raft, but not a consensus protocol; no agreement property.
- **Notability**: part of Aptos mainnet; moderately known (AIP-26/106).
- **Overlap with Specula**: direct on the code, but Specula's two bugs are an async-runtime misuse and a bootstrap `assert!`, neither found by model checking.
- **Bug typing**: not safety; one liveness, one panic-in-host-storage.

## 8. Verdict: **No**

Quorum Store fails the method's hard constraints where it matters: the shared `BatchStore` is built on `DashMap` plus an `AtomicU64` with mixed `SeqCst`/`Relaxed` orderings, batches are processed by per-message `tokio::spawn` across shards, and the behaviours Specula considered interesting are precisely cross-task interleavings, GC timing and durability — none of which a sequential-handler ghost log models. There is no agreement-style safety property to prove; the crisp invariants are shallow and the valuable ones are availability/liveness, outside the method. Both Specula bugs (oneshot re-poll busy-spin; bootstrap epoch `assert!`) live in host/runtime/storage code and would not be surfaced by our obligations. **Biggest risk**: spending months to verify a ~2K-LOC sync sliver while the reported bugs and the real risk surface stay in the unverified concurrent host.
