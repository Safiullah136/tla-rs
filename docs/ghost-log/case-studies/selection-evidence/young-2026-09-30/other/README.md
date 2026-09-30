# Young non-consensus distributed protocols in Rust — discovery and first bug pass (2026-09-30)

Scope: Rust, protocol core single-threaded / no `unsafe` / no shared memory, the authors' own *distributed*
protocol with a crisp safety property, young but used, core ≤ ~8K lines. Raft, Paxos, VSR and BFT are
covered by other agents; candidates already decided in
`docs/ghost-log/case-studies/selection.md` (gossip/SWIM/CRDT, TiKV, Timely, SCTP, Restate, ureq-proto,
Crucible, trust-quorum, rumqtt, SlateDB, Neon, …) were not re-opened.

Everything here was measured on shallow clones in `../../repos/other-*` at the pinned commits. Nothing was
pushed, filed or reported upstream.

## Method

- **GitHub repo search** (`search/other/*.json`, `search/other/r2/*.json`): 30 topics × `--sort=updated` and
  `--sort=stars`, then 30 more topics (`sans-io`, `deterministic simulation`, `replicated log`,
  `consumer group`, `transaction coordinator`, `timestamp oracle`, `durable execution`, `loglet`, …),
  `gh search repos '<topic>' --language=rust --limit 40`, paced for the 30/min search limit. 538 unique
  repositories; filtered to not archived, pushed ≥ 2025-09 (or 2025-06), ≥ 4–8 stars.
- **GitHub code search** (`search/other/code/*.json`): `gh search code '<name>' --language=rust` for
  `PrepareAck, CommitDecision, AcquireLease, fencing_token, VoteCommit, PreCommit, RenewLease, LeaseExpired,
  ChandyLamport, MarkerMessage, ReliableBroadcast, CausalBroadcast, ShardHandoff, TransferOwnership,
  TxnCoordinator, GlobalAbort, VoteAbort, ReadyToCommit`.
- **crates.io** (`search/other/crates/*.json`): `curl -s -A "ghost-log-survey"
  'https://crates.io/api/v1/crates?q=<term>&per_page=100&sort=recent-updates'` for 25 terms; 1,237 crates,
  184 updated since 2025-06 with ≥ 2,000 recent downloads.
- **Named systems** from the brief checked directly (RobustMQ, Hiqlite, S2, walrus, Turso sync, SlateDB-like,
  tonbo, pgdog, Neon-like): see the reject table.
- **Counting**: `tools/shape.sh <label> <paths…>` copies `.rs` files, drops `tests/ benches/ examples/ fuzz/`
  directories, `tests.rs`/`*_test(s).rs` files and brace-matched `#[cfg(test)] mod … { }` blocks
  (`tools/strip.py`), then runs `cloc` (code lines) and `grep -c` for `async fn`, `.await`, `tokio::`,
  `unsafe`, `Atomic*`/`Ordering::*`, `Mutex|RwLock`, `Arc<`, `.unwrap()`, `.expect(`,
  `panic!|unreachable!|assert!`, `TODO|FIXME|XXX`. Counts are occurrences of lines, not semantic uses.

## Summary table

"Core" is the code the proof would cover, cloc code lines with test modules removed.

| candidate | family | pinned | ★ / downloads / users | core LOC | shape (async fn / .await / unsafe / atomics / Mutex) | safety property | bug likelihood | verdict |
|---|---|---|---|---|---|---|---|---|
| **Nisshi (Tansu) group coordinator** | membership + generation fencing over a CAS store | `16d19ced` 2026-09-29 | 1,875★; `tansu-broker` 3.4K dl (image-distributed); external bug reporters | 2,822 | 38 / 35 / 0 / 0 / 3 (check-out cache) | a commit or membership change takes effect only if it passes the fence at the CAS; a rejected commit changes nothing | **5** (2 new bugs reproduced) | **best fit; recommend** |
| **Hiqlite `dlock`** | lease lock as RSM on a Raft log | `e0a6a8e9` 2026-09-25 | 504★; 40.8K dl / 7.2K recent; Rauthy uses hiqlite but not `dlock` | 536 (292 handler) | 5 / 15 / 0 / 8 client `AtomicBool` / 0 | mutual exclusion under a lease assumption | **4** (1 new bug reproduced at handler level) | good small target; impact weak |
| **kube-leader-election** | lease leader election on the K8s API | `96fc7bde` 2026-06-16 | 56★; 4.5M dl / 2.2M recent; rev-dep quilkin | 257 | 6 / 13 / 0 / 0 / 0 | one `Acquired` per lease term | **5** (split brain reproduced) | vignette only (tiny, 2021) |
| tsoracle | TSO with leases + epoch fencing | `8fe518e6` 2026-09-24 | 54★; 44K dl but only self rev-deps | 867 core + 2,737 server | core 0/0/1/0/0; server 58/82/0/14/25 | monotone timestamps, gapless sequences, superseded lease not renewable | 2 | disciplined, no users; hold |
| Graft remote commit | log over object-store conditional put | `b07d9312` 2026-06-17 | 1,550★; 219 recent dl | 5,680 crate (345 commit path) | 14 / 22 / 23 / 4 / 3 | an LSN is committed once, never lost | 2 | reject: Antithesis-tested, `unsafe`, slowing |
| StreamHouse partition leases | ownership handoff with epochs | `cbca01eb` 2026-03-24 | 68★; 1.5K dl | 3,573 (agent) | 70 / 171 / 0 / 9 / 38 | one writer per partition epoch | 4 (S1 suspicious) | reject: async, no users, stalled |
| Golem shard manager | sharding with handoff | `8b0e2e13` 2026-09-30 | 1,502★ (repo); crate n/a | 6,619 (shard-manager) | 139 / 223 / 0 / 12 / 14 | one executor per shard | not assessed | reject: handoff and leader election in async etcd code; only `rebalancing.rs`/`model.rs` (~2.2K) are pure |
| magnetar (CleverCloud) | sans-io Pulsar client (producer dedup, txn client) | `54a0b98f` 2026-09-21 | 8★; 96K dl (`magnetar-proto`, same for every crate — likely automated) | 15,120 (`magnetar-proto`; `conn.rs` alone 20K physical) | 1 / 12 / 0 / 0 / 40 | per-producer sequence ids, no duplicate/lost send | not assessed | reject: size; a client of a broker protocol (rumqtt-like) |

## Bug leads

| id | where | what | status |
|---|---|---|---|
| N1 | nisshi `administrator.rs:1242–1310` (`Controller::offset_commit`), `2491/3082` (fence), `1845–1868` (`commit_offset` writes storage), `1266` (`update_group` after) | a generation-less (admin/simple-consumer) commit to a group with a live member, sent to a broker with no cached group (restart, or a concurrent check-out), is rejected with `UnknownMemberId` **but the offset is written** | **confirmed by a test** (`repro/nisshi_ghostlog_offset_commit.rs`, in-memory backend: stored offset 999 after rejection) |
| N2 | same | a member removed via broker 2 commits via broker 1 (stale cache): rejected with `UnknownMemberId`, **offset written** | **confirmed by a test** (stored offset 777 after rejection) |
| N3 | nisshi `administrator.rs:1836–1837`, `2491` | while `Forming`, any older generation may commit (Kafka: current generation only) | suspicious from reading |
| N4 | nisshi `administrator.rs:2527`, `3118` | `todo!()` on a storage error in OffsetFetch | suspicious from reading |
| H1 | hiqlite `client/dlock.rs:210–222` (local `Await` on any node), `dlock_handler.rs:158–213` (clock-driven local promotion) | a waiter embedded on a lagging/partitioned follower is told `Locked` while the leader keeps renewing the holder: two holders for several seconds | **confirmed by a handler-level test** (`repro/hiqlite_dlock_follower_await.patch`; two handler instances as leader and follower). Cluster path from reading only |
| H2 | hiqlite `dlock_handler.rs:92–99, 158–213, 230, 272` | promotions and grant-vs-queue decisions depend on each node's wall clock at apply time, outside the log: nodes disagree on the holder; after failover the new leader may not agree with the lease the old leader was renewing | suspicious from reading (mechanism exercised by H1) |
| H3 | hiqlite `dlock_handler.rs:391, 395, 406, 412`; `state_machine.rs:408, 541, 842–896` | `ack.send(..).unwrap()` panics the handler if a remote awaiter vanished; later lock ops then panic in apply | suspicious from reading, low probability |
| H4 | hiqlite `client/dlock.rs:55` | ticket (natural fencing token) not exposed | design limitation |
| K1 | kube-leader-election `lease.rs:212–247` | takeover via JSON merge patch without `resourceVersion`: two candidates both `Acquired` | **confirmed by a test** against a fake API server (`repro/kube_leader_election_ghostlog_split_brain.rs`) |
| K2 | kube-leader-election `lease.rs:250–270` | renew after GET without precondition: returns `Acquired` for a lease now held by someone else | suspicious from reading |
| K3 | kube-leader-election `lease.rs:273–319` | `step_down` can erase a successor's fresh acquisition | suspicious from reading |
| S1 | streamhouse `lease_manager.rs:12, 144–163`; no `epoch` in `streamhouse-storage/src` | lease epoch ("fencing token") never checked on the write path | suspicious from reading |
| T* | tsoracle `lease_flow.rs:52–184`, `serving_core.rs:356–362` | lease prepare/persist/commit serialized by `extension_lock` | OK (no leads in a short pass) |

## Ranked top 3

1. **Nisshi consumer-group coordinator.** Right family (membership + fencing over a CAS store, the stateless
   broker pattern), right size (2.8K), sequential typestate core, very active, two new safety bugs
   reproduced in one pass and six more in the same area fixed or open in the last month. The two bugs are
   exactly what the method would expose: a handler segment whose external effect (the offset write) is not
   covered by the fence decision at the linearization point. **Biggest risk:** criterion 1 needs work — the
   storage calls inside transitions and the per-broker check-out cache must be lifted to the host, and the
   Kafka surface (static membership, KIP-848 paths) must be cut to the classic protocol. Impact numbers are
   thin (stars, not downloads).
2. **Hiqlite `dlock`.** The cleanest shape found (a synchronous single-task handler), a real distributed lock
   with a bug reproduced at handler level, and a recent history of race fixes (PR #352). The result would be
   "the refinement cannot close without moving clock readings into the log", a design-level finding.
   **Biggest risk:** impact — the flagship user (Rauthy) does not enable `dlock`, and an external spec pass
   (issue #369) already went over hiqlite, which weakens novelty for the crate, not for this subsystem.
3. **kube-leader-election.** Confirmed split brain, heavily downloaded, tiny. **Biggest risk:** it is a
   257-line 2021 library — at best a paragraph-sized example, not a case study.

tsoracle is the best-engineered and has the right family, but after two passes there is no bug lead and no
identified user.

## Rejected (one line each)

| system | reason |
|---|---|
| RobustMQ (`robustmq/robustmq`, 1,827★) | storage-engine 10.2K / meta-service 14.6K code, 197 / 386 `async fn`, `Arc<` 395 / 678; no sequential core |
| walrus (`nubskr/walrus`, 1,934★) | 28 `unsafe`, 61 atomics; distributed part is 1.7K async (48 `async fn`) around Raft; last push 2026-05 |
| Chroma `wal3` + log-service | 10.9K + 4.6K code, 341 + 70 `async fn`; mature product repo |
| S2 (`s2-streamstore/s2`, 748★) | `lite` is a single-server stream store (7.7K code, 113 `async fn`); fencing tokens are a single-node CAS, not a distributed protocol core |
| Turso sync engine (`sync/engine`) | 10.1K code, 109 `async fn` used as coroutines, 7 `unsafe`, 13 atomics; protocol state in async control flow |
| Tansu/pgdog/Neon-like | pgdog already noted (2PC, async-heavy); Neon rejected in selection.md |
| rocketmq-rust HA / controller | 4.6K + 14.8K code, 161 + 285 `async fn`, 65 + 58 atomics |
| Resonate (`resonatehq/resonate`, 674★) | already has a Lean abstract machine (92 properties), TLA+ refinement check and trace checker; protocol logic lives in per-backend SQL |
| pg_durable (Microsoft, 2,827★), duroxide, taquba | durable-execution family (Restate/Temporal already cover it); 22 / 2 / 0 `unsafe`, 91 / 448 / 121 `async fn` |
| supabase/etl (2,336★) | 15.3K code, 202 `async fn`, 42 Mutex; logical-replication pipeline, not an own protocol core |
| icechunk (686★) | 19.4K code, 398 `async fn`, 71 atomics |
| chr2 (34★) | 30 `unsafe`, 207 atomics; inactive since 2026-02 |
| trains-rust (7★) | TRAINS total-order broadcast, 780-line sync core, but 4 days of activity, no users, already "formally verified" by its author |
| melin (15★), keermat-kv (11★) | no users; keermat is QuePaxa consensus (other agents' scope) |
| ZamSync (67★) | offline-first sync with HLC + version vectors: convergence family |
| rseata (88★) | Seata AT/XA 2PC, but TC is async (54 `async fn`, 12 Mutex) and no commits since 2026-03-10 |
| sekas (14★) | 2PC + shard migration, but 35.8K code, 750 `async fn`, no users |
| seamdb (6★) | inactive since 2025-07 |
| danube (180★) | broker 16.4K code, 402 `async fn`; topic ownership lives in async broker + Raft metadata |
| arkflow (1,304★), laminardb (48★) | exactly-once/checkpointing inside 25–127K async code with hundreds of atomics |
| krafka (25★) | 94K code, 739 `async fn`, 406 atomics |
| awa (33★) | job leases implemented in SQL (awa-model 23K code, 344 `async fn`) |
| aether (8★) | 13.9K code, 119 atomics, 110 Mutex; no users |
| dynamodb-lease (6★), kube-lease-manager (6★) | small and use conditional writes (lease version UUID; server-side apply with conflict) — correct pattern, too small |
| ika (208★) | "2PC" is two-party MPC cryptography |
| fe2o3-amqp | AMQP 1.0 transactions client, async; messaging-client family already represented by rumqtt |
| nisshi-sans-io | codec + client-side assignors only; the protocol core is in `nisshi-broker` (kept above) |
| GreptimeDB, fluvio, quickwit, HoraeDB (archived) | mature/large async systems |

## What could not be determined

- Who runs Nisshi in production (container pull counts not available through the APIs used), and who uses
  Hiqlite's `dlock` feature.
- Whether N1/N2 reproduce on the Postgres, SQLite/libsql, Turso and SlateDB backends (only the in-memory
  dynostore backend was run); the mechanism is in backend-independent code.
- Whether H1 is reachable end to end in a real hiqlite cluster (the test drives two handler instances; the
  client routing is from reading).
- Whether K1 behaves the same against a real API server (fake server used; relies on documented
  merge-patch semantics).
- Whether nisshi's generation numbering makes N3 harmless for the immediately previous generation.
- kube-leader-election's download count is far larger than its one reverse dependency explains; the source
  of those downloads is unknown.
- No search is exhaustive: GitHub keyword search matched descriptions poorly for multi-word topics, and
  code search is capped per query.
