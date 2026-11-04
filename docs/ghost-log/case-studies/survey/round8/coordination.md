# Round 8, coordination slice: distributed coordination and cluster infrastructure (2026-11-03)

**Scope.** Consensus, replication, membership, gossip, peer-to-peer and cluster-control protocols beyond the six done
cases (raft-rs, OpenRaft, TiKV transactions, smoltcp TCP, libp2p-kad, Timely progress), plus spec-reuse
opportunities. Already accepted elsewhere and not repeated here: quinn-proto streams, delta-rs commit, rumqttc.
Criteria are the user's of 2026-11-03 (impact first; lock-based sharing allowed; async judged by whether the core runs
as sequential steps between awaits; ~3 weeks per case).

**Method.**
- Read first: `selection.md` (§1–§2, §4, §5b), `survey/round7/{README,consensus,network,databases,external-evidence}.md`,
  `survey/rust-raft-impls.md`. Facts from round 7 are refreshed at HEAD below; where a number is carried over unchanged
  it says so.
- Repository data from `gh api` (stars, `pushed_at`, issues, PRs, security advisories) and the crates.io API
  (total / recent downloads, reverse dependencies) on 2026-11-03. Production users from project pages, READMEs and
  code search, with links. Prior verification by web search; the result is always "no public code-level proof found".
- Sizes: shallow or sparse clones, deleted after measuring (peak 16 MB). Code lines are `cloc` code lines after
  removing `#[cfg(test)] mod … {}` blocks and `tests`/`benches`/`examples`/`fuzz`/`test_utils` directories and
  `*tests.rs` files (the rule of `selection-evidence/strip_test_modules.py`), so they are comparable with round 7's
  "code" counts. Shape greps on the same stripped text: `async fn`, `.await`, `unsafe`, `Atomic*`/`Ordering::*`,
  `Mutex|RwLock`. No code was built or run; no repro was re-run in this round.

**Pinned commits (measured 2026-11-03).**

| Repository | Commit | Date |
|---|---|---|
| kube-rs/kube | `d956e12ae744ed81b4acd58df0d0cc6d91210983` | 2026-11-02 |
| quickwit-oss/chitchat | `039dffbf87ee775a0d5a2e02ab393e38d6c19842` (Quickwit pins `eaa921d3`) | 2026-10-05 |
| n0-computer/iroh-gossip | `a16f016cf1397e9924ab5690d9dfa080cb0f80b3` | 2026-11-03 |
| tikv/client-rust | `1b883bf144a8557938f6069682c61b4d39cf6bf2` | 2026-10-19 |
| libp2p/rust-libp2p | `214013627364f518afe5dba1145a0d1c25802907` | 2026-11-02 |
| caio/foca | `9b9963a28edbd412363b677d9958fe5846b82482` | 2026-08-02 |
| pubky/mainline | `f362949c731158112d6e0b4b0a25ecf059bee490` | 2026-09-30 |
| superfly/corrosion | `f7d8c911eea42a0290f855a6842695ae65b8eb2d` | 2026-10-29 |
| tikv/tikv (raftstore only) | `9d30d0a9ffdaebd53b4df8cf77abf174e4610756` | 2026-11-03 |
| ruma/ruma (state-res only) | `67ed21477e29dc6eabf3224d3c9ebb4ec73d617b` | 2026-11-02 |
| eclipse-zenoh/zenoh (routing only) | `9c47e3d82b5571a96cd8c2a2fcb3d0a28d074e57` | 2026-11-02 |
| kanidm/kanidm (repl only) | `82c4ca823d402f7a3438a18232bef0e4df3f2b09` | 2026-11-03 |
| deuxfleurs-org/garage (`main-v2`, rpc + table) | `586726edb0170bb46f604e84fba09e5659610649` | 2026-10-23 |
| ikatson/rqbit (dht only) | `374588c81934cb47bf2bc9e1d443a14ac1c0c6e1` | 2026-11-03 |
| olix0r/kubert | `a9fc02501122ff0ab7d7d5ce5d6be14cfac5eb89` | 2026-05-22 |

## 1. Ranked candidates

Ranked by impact first, then by the chance of a full case in about three weeks.

| # | System and core | Impact | Core size (code) | Shape | Safety property | Spec source, proof cost, reuse | Bug evidence | Perf route | 3 weeks | Main risks |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | **kube-rs `kube-runtime`**: watcher list-watch state machine, reflector `Store`, controller runner + scheduler | kube 88.0M downloads (24.6M recent), kube-runtime 68.0M (16.1M recent); 3,856★; CNCF Sandbox. [Adopters](https://github.com/kube-rs/website/blob/main/docs/adopters.md): AWS, Datadog, Buoyant (Linkerd policy controller), Materialize, Kong, Vector, Kubewarden. [Anvil](https://github.com/anvil-verifier/anvil) (Verus, OSDI'24) runs its verified controllers on kube-runtime's `Controller` and trusts it | 1.75K (watcher 606, store 226, object_ref 211, scheduler 199, predicate 206, runner 127, trigger 111, future map 58); 2.4K with `controller/mod.rs` (695); crate 4.5K | 0 `unsafe`, 0 atomics. `watcher::step_trampolined` awaits one list/watch call, then makes a pure transition. `Store` is `Arc<parking_lot::RwLock<HashMap>>` shared by one writer and many readers (lock-based). Runner and scheduler are poll-based `Stream`s | After `InitDone` the store equals the API object set at the snapshot's resourceVersion, and later it equals the state at the last delivered event's version (a prefix of the server's history). A deleted object never survives a completed relist. At most one reconcile per object, and at most `concurrency` in flight. A held request is never dropped | [API Concepts](https://kubernetes.io/docs/reference/using-api/api-concepts/) (list/watch, resourceVersion, 410, bookmarks, streaming lists / KEP-3157); Anvil's Verus API-server model as a possible starting point. New spec. **Cheap–moderate** | [#2110](https://github.com/kube-rs/kube/issues/2110) (2026-10-06): StreamingList never emitted `Init`, so the store kept deleted objects after a broken initial stream. Repro on 4.2.0; fixed by [#2118](https://github.com/kube-rs/kube/pull/2118), shipped in 5.0.0 (2026-11-01). [#1524](https://github.com/kube-rs/kube/issues/1524): 0.92.0 skipped list pages, so objects went missing. [#1844](https://github.com/kube-rs/kube/issues/1844)→#1882 (2026-01). [#1830](https://github.com/kube-rs/kube/issues/1830), [#1772](https://github.com/kube-rs/kube/issues/1772). Lead: `watcher.rs:636-641` | kind/k3s with 10^4 churning objects (events/s, memory, reconcile latency). Real swaps through `[patch]`: Linkerd policy controller, Vector `kubernetes_logs` | **yes** (watcher + store + runner); stretch with the `applier` wiring | The core is thin: correctness rests on the API server's list/watch contract, which is trusted. `controller/mod.rs` is stream-combinator glue. Time comes from tokio-util `DelayQueue`. Reviewers may see a client cache rather than a protocol |
| 2 | **chitchat** (Quickwit's scuttlebutt membership and KV gossip): `state, delta, digest, types, failure_detector, lib` | 380★, 309K downloads (152K recent). Quickwit (11.8K★; [joined Datadog 2025-01](https://www.datadoghq.com/blog/datadog-acquires-quickwit/)) pins chitchat at `eaa921d3` (`quickwit/Cargo.toml:69`). Quickwit runs at Binance at [1.6 PB/day](https://quickwit.io/blog/quickwit-binance-story) | 2,052 (same as round 7); crate 3,587 | Core: 0 async, `unsafe` or atomics; `&mut self` transitions with time as an input. Host: `Arc<tokio::sync::Mutex<Chitchat>>` shared by the gossip loop and API callers (lock-based) | Per-owner `(last_gc_version, max_version)` never decreases (the code's own `assert!`, `state.rs:603`). A GC'ed deletion is never resurrected. A replica's KV map for owner X is a state X had, modulo GC (ghost log = X's write history) | [Scuttlebutt](https://www.cs.cornell.edu/home/rvr/papers/flowgossip.pdf) (LADIS 2008) + `ALGORITHM.md` (64 lines). GC, reset and MTU truncation are chitchat's own and must be specified. **Moderate** | **Open [#110](https://github.com/quickwit-oss/chitchat/issues/110) reproduced by us** at `eaa921d3` (`round7/repro/chitchat-110/`), the commit Quickwit ships today. Open sibling [#127](https://github.com/quickwit-oss/chitchat/issues/127). [#195](https://github.com/quickwit-oss/chitchat/pull/195) (2026-07): monotonicity assertion failed in production. [#179](https://github.com/quickwit-oss/chitchat/pull/179)/#176 (2026-04) | `chitchat-test` (multi-process UDP, `run-servers.sh`) at 100–1,000 nodes: CPU per round, delta bytes, convergence. Quickwit multi-node cluster with the patched crate | **yes** | #110 has no upstream fix, so we must fix it (reject a live KV at version ≤ `last_gc_version`), and #127 may need a protocol change. One product. Gossip cost is not a user-visible bottleneck |
| 3 | **iroh-gossip** `src/proto` (HyParView + Plumtree) | iroh 12.9K★, 3.9M downloads (2.36M recent), at 1.4.1. iroh-gossip 150★, 964K (482K recent). [Delta Chat realtime webxdc](https://alternativeto.net/news/2024/11/delta-chat-introduces-real-time-p2p-networking-with-hole-punching-and-forward-secret-e2ee) since 1.48 ([core PR #5346](https://github.com/deltachat/deltachat-core-rust/pull/5346)). Also Nous Research's Psyche (`PsycheFoundation/nousnet`, 977★) and p2panda | 2,560 without the simulator; `sim.rs` ≈1.0K (`test-utils`); net host 2,054 | Proto: 0 async, `unsafe`, atomics or locks. Host: 28 `async fn`; the default `metrics` feature is atomic counters only | Active and passive views bounded and disjoint; self never in a view. Eager ∩ lazy = ∅ and eager ∪ lazy = active view (the #191 bug). A message is delivered at most once per cache window, never forwarded back to its sender, and comes only from a publish on its topic | HyParView (DSN 2007), Plumtree (SRDS 2007). **Cheap** (local invariants plus delivery integrity). Plumtree spec shared with Corrosion (#8) | Fix wave Oct–Nov 2026: [#161](https://github.com/n0-computer/iroh-gossip/pull/161) (one topic closed a connection other topics used), [#191](https://github.com/n0-computer/iroh-gossip/pull/191) (a late Prune/Graft/IHave from a departed neighbour made it a broadcast peer again; affects ≤ 0.101), #196, [#207](https://github.com/n0-computer/iroh-gossip/pull/207), [#217](https://github.com/n0-computer/iroh-gossip/pull/217). Closed PR [#163](https://github.com/n0-computer/iroh-gossip/pull/163) lists the broken paper claims | In-repo simulator (`src/bin/sim.rs`, `simulations/`) and e2e over iroh QUIC (`examples/chat.rs`); Delta Chat realtime channel | **yes** | The authors now assert these invariants after every event in tests (`check_invariants`), so new-bug odds are lower. The properties are local (as in kad), and what remains is mostly liveness. Fast-moving pin |
| 4 | **tikv/client-rust**: the Percolator client (committer, lock resolver, commit-point error handling) | 431★, 596K downloads (129K recent), plus SurrealDB's fork (459K, 142K recent). Base of TiKV's official [Python](https://github.com/tikv/client-py)/[C++](https://github.com/tikv/client-cpp)/Node clients and the client of TiKV's [Jepsen suite](https://github.com/tikv/jepsen-test). Also OpenDAL's TiKV service and CozoDB. SurrealDB's [docs](https://surrealdb.com/docs/running/multi-node.md) now call its TiKV mode a playground | `src/transaction` 3,978 (transaction.rs 1,157 incl. `Committer`, lock.rs 652) + `request/plan.rs` 1,254. Hand-written crate 10.7K; 19.6K generated | Async: 70 `async fn` and 209 `.await` in the transaction module. `status: Arc<AtomicU8>` (CAS transitions) is shared with the spawned heartbeat task. Secondaries commit in a spawned task; plan handlers fan out with `JoinSet`. 6 `unsafe` (`repr(transparent)` casts, codec), rewritable. One transaction is sequential between awaits | The hosts' arrival preconditions from our TiKV case: resolver evidence (`client-model.md` C-2) and the commit protocol (`gate.md` C4). Also never report Failed for a transaction that may be committed (#555), and a resolved commit_ts ≥ the primary's `min_commit_ts` (#561) | **Reuse**: our Percolator spec, and `tikv/client-model.md` already states the client's obligations (translated there from client-go). **Moderate**; the cost is the async decomposition | 2026 fix wave by outside contributors: [#547](https://github.com/tikv/client-rust/pull/547) (rollback left prewrite locks yet returned Ok), [#555](https://github.com/tikv/client-rust/pull/555) (undetermined result retried at commit points), [#556](https://github.com/tikv/client-rust/pull/556) (shared locks misresolved), [#561](https://github.com/tikv/client-rust/pull/561) (expired async-commit locks; commit_ts from secondaries alone; panic). Open [#497](https://github.com/tikv/client-rust/issues/497) (mutations partially applied while nodes crash; 0.3.0; not root-caused) and [#528](https://github.com/tikv/client-rust/issues/528) | Our TiKV cluster setup (TiKV perf B0–B3) with a Rust YCSB-style driver, or SurrealDB's [crud-bench](https://github.com/surrealdb/crud-bench) "SurrealDS" mode on TiKV | **stretch** (yes if scoped to committer + resolver, with routing and backoff as host) | Same domain and spec as the TiKV case, so it reads best as "the TiKV case's client half, in Rust" rather than a new domain. Async, an atomic status and fire-and-forget secondaries. Moderate production evidence |
| 5 | **libp2p-gossipsub** (router: mesh, backoff, IHAVE/IWANT, IDONTWANT) | 9.18M downloads (1.35M recent); repo 5.6K★. **Every named production user is blockchain**: Lighthouse (sigp fork), Fuel, Malachite, Forest. No non-blockchain production user among the 8 crates.io dependents or in code search | 8,791 non-test. Without scoring (1,017), metrics (615), protobuf codec (887) and generated code (205): ≈6.1K, incl. behaviour.rs 2,995, config 888, partial messages 617 | 0 async. `queue.rs` priority send queue shared with the handler (`Arc<Mutex<SharedInner>>` + `Arc<AtomicUsize>`). IDONTWANT removes queued messages, a protocol decision inside that mechanism | Mesh size ≤ D_high after each heartbeat. No GRAFT sent to, or accepted from, a peer in backoff. mesh ∩ fanout = ∅. Nothing sent to a peer that sent IDONTWANT for it. At most one forward per peer, never back to the source. State only for joined topics, and bounded | libp2p gossipsub v1.0–v1.2 specs (more prescriptive than kad's); [ACL2s model](https://arxiv.org/abs/2212.05197) (S&P 2024, model-level, scoring-focused). **Cheap** without scoring. Reuses kad's `NetworkBehaviour`/handler infrastructure | 4 GHSAs in 2026: [gc42](https://github.com/libp2p/rust-libp2p/security/advisories/GHSA-gc42-3jg7-rxr2), [xqmp](https://github.com/libp2p/rust-libp2p/security/advisories/GHSA-xqmp-fxgv-xvq5) (backoff overflow panics), [g3g5](https://github.com/libp2p/rust-libp2p/security/advisories/GHSA-g3g5-x568-qvqx) (2026-09), [vrx6](https://github.com/libp2p/rust-libp2p/security/advisories/GHSA-vrx6-jcp8-vm7m) (2026-10-19, unbounded backoff state). Fixes: `e0e6037` (mesh > mesh_n_high), `0d890fd` (mesh/fanout), `29efd0d` (IWANT after IDONTWANT), `6c5a10b` (2026-10-20) | N-node swarm benchmark as in our kad perf (K1–K3); libp2p test-plans | **stretch** | The blockchain-only user base works against "impact matters most". Same repository and family as kad (padding risk). The partial-messages extension is still moving |
| 6 | **foca** (SWIM membership) | 238★, 280K downloads (96K recent). Membership layer of [Corrosion](https://github.com/superfly/corrosion), which Fly.io runs on every host | 2,676 | `no_std`; 0 async, `unsafe`, atomics or locks; v2.0.0 (2026-08) | Incarnations per identity are monotone. A Down member is never revived under the same identity. Only the member raises its own incarnation. Self is never in the member table | SWIM (DSN 2002) plus foca's identity-renewal rules. **Cheap**. The same spec could take memberlist-rs | Weak: issues [#15](https://github.com/caio/foca/issues/15), #26, #29, [#32](https://github.com/caio/foca/issues/32) (2022–24); no correctness fix since 2024 | foca examples (UDP agent); Corrosion cluster | **yes** (cost) | Little bug potential; mature v2 |
| 7 | **mainline** (BitTorrent DHT, BEP 5 + BEP 44 mutable items) | 104★, 607K downloads (199K recent). Users: [pkarr](https://github.com/pubky/pkarr) (Pubky/Synonym), iroh's optional pkarr-DHT discovery, `distributed-topic-tracker` | 4,435 (RPC core 1,340 sync, on its own thread; `async_dht` wrapper) | 0 `unsafe`, atomics or locks in the core | Routing-table admission. A returned mutable item has the highest seq seen and a valid target. A majority CAS rejection is reported as failure. GET answers only from network responses | BEP 5/BEP 44. **Reuse of our Kademlia spec** for the routing table and lookup; BEP 44 is new. **Moderate** | 2026 fix wave: [#100](https://github.com/pubky/mainline/pull/100) (older item kept), [#101](https://github.com/pubky/mainline/pull/101) (CAS rejection reported Ok), [#106](https://github.com/pubky/mainline/pull/106) (GET echoed a pending local PUT), #114, [#115](https://github.com/pubky/mainline/pull/115) (target not validated) | Public DHT bootstrap; pkarr publish/resolve loop | **stretch** | Moderate impact. Pubky's company is crypto-adjacent (the protocol is not). Padding against kad |
| 8 | **Corrosion** bookkeeping (`bookie`, `sync`, `change`) + its own Plumtree | 1,872★; [Fly.io's global state on every host](https://fly.io/blog/corrosion/). Not on crates.io | 1,468 sync kernel + 836 Plumtree; agent 9,541 | Kernel sync with `Mutex` (5 hits). Plumtree has 4 `async fn` and 1 `unsafe`. The agent is async (80 `async fn`, 226 awaits) with SQLite/cr-sqlite in every transition | A version is recorded complete only when every seq is applied; anti-entropy never stops asking for a missing change. Plumtree invariants as in #3 | Docs + Plumtree paper. **Moderate**. Plumtree spec shared with #3 | [#436](https://github.com/superfly/corrosion/pull/436) (2026-03, incomplete partial marked complete), #446, #531; open [#577](https://github.com/superfly/corrosion/issues/577), [#569](https://github.com/superfly/corrosion/issues/569); Plumtree #524, #525, #551, open #582 | Local multi-agent Corrosion cluster | **stretch / no** | The database writes the bookkeeping mirrors would all be host contracts. Single vendor |

## 2. Evidence notes for the top candidates

### 2.1 kube-runtime (rank 1)

- **Why first.** It has the largest footprint in the slice by far. kube-runtime is the Rust counterpart of
  client-go's informer and controller-runtime, and it is how Rust operators see cluster state: Linkerd's policy
  controller, Vector's `kubernetes_logs`, Kubewarden, Stackable's operators. It also links to Verus directly. Anvil's
  shim (`src/shim_layer/controller_runtime.rs`) calls `Controller::new(crs, watcher::Config::default()).owns(…).run(…)`,
  and the Anvil paper lists kube-rs as trusted. Verifying the runtime discharges part of a Verus system's trusted base.
- **Core at the pin.**
  - `watcher.rs`: the states are `Empty → InitPage | InitialWatch → InitListed → Watching`. Each step awaits exactly
    one `api.list`/`api.watch`/`next()` and returns `(Option<Event>, State)`.
  - `reflector/store.rs`: `Writer::apply_watcher_event` buffers between `Init` and `InitDone`, then swaps.
  - `controller/runner.rs` + `scheduler.rs`: per-object hold through `FutureHashMap` slots, and a debounced
    `DelayQueue`.
  - The `applier` in `controller/mod.rs` composes these with `futures` combinators. It should stay host.
- **The bug that fits.** In #2110 the StreamingList branch went straight to `InitialWatch` without emitting `Init`.
  `Store` clears its buffer only on `Init`, so objects from a broken initial stream survived the retry. The
  reporter's trace: `InitApply(a), InitApply(b), InitApply(a), InitDone`, after which the store is `{a, b}` although
  `b` was deleted. This is a stale-cache safety violation with legal API behaviour. StreamingList is opt-in, not the
  default. #1524 is the ListWatch counterpart: a 0.92.0 regression that skipped list pages, so objects were missing.
  #1830 is a controller-level miss: the predicate filter drops an object that was deleted and recreated with the same
  generation. Lead: on `WatchEvent::Deleted` during `InitialWatch` the watcher logs "this is a bug" and drops the
  event, relying on the API server never sending one. The proof states that assumption as a contract.
- **Spec.** The API server is an object store with a totally ordered history indexed by resourceVersion. `list` returns
  a snapshot at a version. `watch(rv)` returns an ordered suffix, or 410. A bookmark carries a version, and the
  `k8s.io/initial-events-end` bookmark ends a streaming list. The ghost log is that history. The refinement says the
  store is `snapshot(history, rv_last)` at every `InitDone` and after every applied event.
- **Prior verification.** No public code-level proof found. Anvil (OSDI'24) treats kube-rs as trusted, and
  Sieve/Acto test controllers rather than the runtime.

### 2.2 chitchat (rank 2)

- Core unchanged since round 7 (2,052 code lines). Quickwit still pins `eaa921d3`, the commit of our #110 witness.
  The bug therefore sits in Quickwit's current build. The last core commits (2026-08 to 10) are digest compression,
  timeouts and extra cluster IDs, with no change to `apply_delta`.
- The witness (`../round7/repro/chitchat-110/`) builds three `ClusterState`s with crate-internal APIs. It shows
  A and B agreeing on `max_version` while A keeps a key that B deleted and garbage-collected. Nothing repairs it. A
  case study would re-run the witness at the pin, then fix `NodeState::apply_delta` (it skips stale entries only when
  they are tombstones, `state.rs:223-227`) and prove the no-resurrection theorem on the fix.
- Concurrency: `server.rs` wraps the core in a `tokio::sync::Mutex`. Under the relaxed criteria this is the TiKV
  latch pattern: transitions run under one lock.

### 2.3 iroh-gossip (rank 3)

- **New since round 7: a large fix wave.** It ran from #161 on 2026-10-09 to #217 on 2026-11-02. #191 fixed the
  invariant round 7 recorded as lead L18 (eager ∪ lazy ⊆ active). The fixes added test-only `check_invariants`
  to `hyparview.rs:483`, `plumtree.rs:548` and `topic.rs:422`, and to the simulator (`sim.rs:551`). They assert the
  same properties a proof would establish, after every event, in tests only.
- So the case changes character. It would be "prove the authors' own invariants for all executions and connect them
  to the net layer", with a pre-fix replay on 0.101 for the #191 class. Finding a new bug is less likely than in
  round 7.
- Delta Chat is the production user that matters: realtime webxdc channels join an iroh-gossip topic carried in an
  encrypted chat message.

### 2.4 tikv/client-rust (rank 4)

- **Why it is interesting despite modest numbers.** Our TiKV case already wrote the client's obligations, as the
  hosts' `requires`. `client-model.md` plans to discharge them from a translation of client-go (Go).
  client-rust is a real Rust client carrying the same decision procedures: `Committer::{prewrite, commit_primary,
  commit_secondary, rollback}`, the resolver in `lock.rs`, and the commit-point error handling in `plan.rs`. A port
  would discharge those obligations against production Rust code, with the spec, the coupling and the TiKV-side proof
  all reused.
- **Its 2026 fixes are exactly that interface.**
  - #561 computed a cleanup commit_ts from the secondaries without the primary's `min_commit_ts`. That is an atomicity
    and snapshot-isolation hazard.
  - #555: "Failed must never be claimed for a transaction that may already be durable".
  - #547 returned Ok while prewrite locks remained.
  - Open #497 reports mutations partially applied around node crashes on 0.3.0. It is not root-caused, so it is a
    lead only.
- **Shape cost.** Three places need care: the transaction status is an `Arc<AtomicU8>` shared with the heartbeat task
  (it could be rewritten as a lock); `commit_secondary` is spawned fire-and-forget; and the request plan retries
  across region errors. Region routing, backoff and the gRPC layer are host mechanisms.

### 2.5 libp2p-gossipsub (rank 5)

- Most active advisory stream in the slice (4 GHSAs in 2026, the last on 2026-10-19), with fixes landing weekly in
  October. The safety properties are crisp and local, and the port reuses the kad case's infrastructure.
- It ranks fifth only because its production users are blockchain clients. Under "blockchain projects are out, libp2p
  itself is fine", the code qualifies but the impact story does not.
- Relay lead L13 from round 7 is still at HEAD (`protocols/relay/src/behaviour.rs:625`, `.expect("valid connection")`)
  if a short libp2p example is wanted.

## 3. Spec reuse in this slice

| Spec | Implementations found | Note |
|---|---|---|
| Raft (ours) | none new | GitHub search (top 40 Rust "raft" repos) and crates.io: still only raft-rs and openraft in production. The rest are hosts (Qdrant, Curvine, Restate metadata and TiKV on raft-rs; Databend-meta, Hiqlite, RobustMQ and CnosDB on openraft), toys, or young (§5b). Hosts discharge host contracts only |
| Percolator (ours) | TiKV server (done) + **tikv/client-rust** (#4) | Client and server of one protocol; low padding risk, but the same domain |
| Kademlia (ours) | libp2p-kad (done) + **mainline** (#7) + librqbit-dht | BEP 5 differs from libp2p (8-node buckets, tokens, no record replication); padding risk |
| Plumtree / HyParView | **iroh-gossip** (#3) + **Corrosion's Plumtree** (#8) | Two production implementations, two vendors |
| SWIM | **foca** (#6) + memberlist-rs | memberlist-rs has few users |
| Scuttlebutt | **chitchat** (#2) | Only Rust implementation in production |
| Kubernetes list-watch | **kube-runtime** (#1) | The other implementations (client-go) are Go; Anvil's API model is Verus and could be reused |

## 4. Examined and not promoted

- **TiKV raftstore v1, region-local part.** `fsm/peer.rs` 6,467 + `peer.rs` 5,134 + `peer_storage.rs` 1,119, plus
  `fsm/apply.rs` 4,392. The `store/` tree is 43.7K, with 21 `unsafe`, 195 atomic and 109 lock hits (`StoreMeta`
  mutex, lease atomics, merge hand-off). Over 16K lines even without apply, so no in 3 weeks. Open safety issues remain
  open: [#3572](https://github.com/tikv/tikv/issues/3572), [#9579](https://github.com/tikv/tikv/issues/9579),
  [#20000](https://github.com/tikv/tikv/issues/20000), [#19421](https://github.com/tikv/tikv/issues/19421). A narrow
  persist-before-send slice for raft-rs's host contract might fit, but it was not measured.
- **Other production Rust Raft/Paxos/VSR.** None found beyond raft-rs and openraft (§3). Iggy VSR (protocol state in
  `Cell`/`RefCell` with awaits between check and update) and d-engine (lock-free `SkipMap<_, AtomicU64>` log) fail
  even the relaxed shape rule: neither is lock-based sharing.
- **Neon safekeeper.** 2.0K Paxos acceptor with the authors' TLA+, but the proposer is C and the public repo has been
  nearly frozen since 2025-07 (round 7: 5 commits in a year; last push 2026-08-31). Production code may differ from it.
- **libp2p relay / autonat / identify / request-response / rendezvous / dcutr.** 4,182 / 3,253 / 1,165 / 1,431 /
  1,533 / 790 code lines. Little protocol safety beyond reservation limits. Rendezvous had 2 resource GHSAs
  (2026-04). Users overlap gossipsub's. Relay L13 is still present.
- **memberlist-rs (al8n).** 143★, 14K recent downloads; 2026 stale-Alive resurrection fixes (#197, #200). Few
  users; it could be a second SWIM implementation under foca's spec. Round-7 count carried over, not re-measured.
- **iroh-docs / iroh-blobs.** iroh-docs: 76★, quiet since 2026-06, few users. iroh-blobs: its property is content
  integrity (verified streaming), closer to the security slice, and its store is an async actor.
- **ruma-state-res (Matrix).** 2,656 code lines, 0 async/`unsafe`, quiet since 2025-05. It is a pure resolution
  function, so the property is conformance to the spec's algorithm rather than a protocol safety property, and the
  ghost log would add little. Production use is through forks: tuwunel claims a Swiss government deployment in its
  [README](https://github.com/matrix-construct/tuwunel), and continuwuity maintains its own fork.
- **Kanidm replication.** 2,175 code lines, synchronous, 5.5K★. No replication fix since 2024, so the bug story is
  stale.
- **Garage layout transitions.** `rpc/layout` 2,075 + `rpc_helper` 547 + `table` 2,506. `RwLock` + atomics trackers;
  read-after-write across layout changes is a good property, but it belongs to the databases slice (round-7
  databases §3.11).
- **Zenoh routing.** 15,577 code lines under `net/routing`, an `Arc` resource graph with 46 atomic hits, and no
  safety spec beyond functional routing. No.
- **rqbit DHT (`librqbit-dht`).** 2,783 code lines, async with 13 lock hits. A third Kademlia implementation, but
  rqbit is a desktop client, so impact is weak.
- **kubert lease / kube-leader-election.** 420 code lines (kubert) and a small crate. kube-leader-election has 6.0M
  downloads, but the only dependent found is quilkin. Split-brain-on-takeover was already witnessed (§5b). Too small
  alone; it could be an add-on to #1.
- **Commonware, Malachite, hbbft, other BFT.** Blockchain, out.
- **Restate, GreptimeDB procedures, Fluvio.** Covered by the streaming and databases slices.
- **omnipaxos.** Already in §5b.
- **toydb, little-raft, noraft, nodedb-raft.** Not production (§5b).

## 5. Limits

- Sizes are code lines of the named files, not proof closures; each candidate's closure (callees, types, trusted
  library list) is still to be drawn.
- Bug items are leads unless stated. The only reproduced one is chitchat #110 (round 7); it was not re-run today, but
  the code at Quickwit's pin is the same commit.
- Production-user claims come from the projects' own pages (Delta Chat, Quickwit/Binance, kube-rs adopters, tuwunel)
  and were not independently confirmed.
