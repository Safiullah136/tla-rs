# Young-slot candidates — discovery pass (2026-09-09)

Scope: DISCOVERY only, per `RUBRIC2.md` §"Young slot" (base rubric:
`/home/users/zihao/ghost-log-refinement/docs/ghost-log/case-study-survey/RUBRIC.md`).
Target: Rust implementation of a protocol with a crisp SAFETY property, core ≤ ~5K LOC,
sequential handler code, ~0 unsafe/atomics, active in the last 12 months, real or emerging
users, 0.x / recently-added major feature, preferably never model-checked at code level.

Excluded as already covered: the 12 Specula Table-1 Rust systems (aptos, arc-swap, async-raft,
autobahn, hotshot, kanal, left-right, openraft, papaya, spdm-rs, sui, tikv/raft-rs) plus
slatedb, xline, omnipaxos, vsr-rs, smoltcp, rust-lightning, tendermint-rs.

Working clones (shallow) under
`<scratchpad>/repos/`.
All star / push figures from `gh api repos/<owner>/<repo>` on 2026-09-09.

---

## Also-searched-and-rejected (so the negative space is on record)

| Rejected | Why |
| --- | --- |
| `specula-cs/systems/{locksvc,dqueue,raftkvs,swiftpaxos,babylon,ccc,sregym,substrate,vibeos,vibetensor,bespoke-olap,asterinas,tokio}` | Not Rust protocol code, or not a distributed-safety target. locksvc / dqueue / raftkvs are PGo (Go from Modular PlusCal); swiftpaxos is Go; babylon is Go/Cosmos; ccc is a compiler; substrate/asterinas/tokio/vibe* are not protocol-with-safety-property in the relevant sense. `aleph-bft` is Rust but Specula found **zero** bugs and it is async-saturated. |
| `lichuang/rockraft` (36★, created 2025-12) | Thin wrapper over `openraft 0.10.0-alpha` — the protocol core is openraft, already covered. |
| `caio/foca` (235★, 211K downloads), `quickwit-oss/chitchat`, `superfly/corrosion` | Beautiful sans-io code shape, real users — but SWIM/gossip has no crisp safety property (the interesting failures are convergence/liveness). Rejected on rubric §9 "Property signals". |
| `openmls/openmls` (1024★) | Real users, sequential — but `openmls/src/group` is 33.2K Rust LOC (cloc) and MLS/TreeKEM already carries a large ProVerif/F*/Tamarin literature. Too big for the young slot. |
| `Nugine/epkv` (16★), `PirateshipOrg/pirateship` (10★), `PasinduTennage/mahi-mahi-consensus`, `cbighea/rust-quepaxa`, `conradludgate/paxosans` (4★, created 2026-07) | Zero real users — paper artifacts or personal projects. `paxosans` has the ideal sans-io shape but is 6 weeks old with no users. |
| `hyperscalers/hyperscale-rs` (30★) | README literally says "**Work in progress. Do not use.**" — no users. Otherwise attractive: fully sans-io, 0 async/0 unsafe/0 atomics in `crates/core`, and 10 in-repo Quint models verified with Apalache. Keep on a watchlist. |
| `tursodatabase/turso` `core/mvcc` | Isolation-level safety is a great property and there is 0 async/0 tokio, but **137 `Atomic`** hits and 11 `unsafe` in the MVCC core, and `database/mod.rs` alone is 11K lines. Violates the hard constraint on weak-memory reasoning. |
| `apache/iceberg-rust` `crates/iceberg/src/transaction`, `lance-format/lance` `rust/lance/src/dataset` | Manifest/commit protocols, but the conflict-resolution logic is interleaved with object-store I/O and the modules are 100–650KB of source each. No separable `step()` core. |
| Jepsen recent targets (Bufstream, Datomic, jetcd, RavenDB, RDS-PG, Capela, NATS, TigerBeetle, MariaDB Galera) | None is Rust. Capela is an unreleased closed prototype. |

---

# Ranked shortlist

## 1. `oxidecomputer/omicron` — `trust-quorum/protocol` — **bug-likelihood 4/5**

- **URL**: https://github.com/oxidecomputer/omicron/tree/main/trust-quorum
- **What**: Oxide's rack-level trust quorum: a Shamir-secret-sharing membership/reconfiguration
  protocol. Nodes (sled agents) hold key shares of a rack secret; a coordinator runs a
  prepare/commit reconfiguration across epochs; K shares reconstruct the secret that unlocks
  storage at rest. `protocol/` is a pure sans-io crate; `src/task.rs` + `connection_manager.rs`
  are the host.
- **Stars / push**: 569★ (whole omicron repo), pushed 2026-09-09. `trust-quorum/` path: 58 commits,
  first 2025-04-19, most recent 2026-08-18 ("Add the first part of a multirack join service").
- **Core LOC** (`cloc --include-lang=Rust`, measured on shallow sparse clone):
  `trust-quorum/protocol/src` = **3,720 code lines / 11 files** (node.rs 1228, validators.rs 931,
  coordinator_state.rs 770, rack_secret_loader.rs 632, crypto.rs 541 raw lines).
  Plus `gfss` (Shamir over GF(2^8)) + `types` → 4,724 total. Tests: `protocol/tests/cluster.rs`
  (1317 lines, proptest, with a checked-in `.proptest-regressions`) + `test-utils` = 2,150 code lines.
- **Code shape** (greps over `trust-quorum/protocol/src`): `async fn` **0**, `.await` **0**,
  `unsafe` **0**, `Atomic`/`Ordering::` **0**, `tokio` **0**, `panic!` **0**, `unwrap()` 40,
  `expect(` 19, `TODO` 2, `FIXME`/`unimplemented!` 0.
  Entry point is literally `Node::handle(&mut self, ctx, from, msg)` — the raft-rs `step()` shape.
- **Safety property a spec would state**: (i) at most one configuration is committed per epoch and
  committed configurations are monotone in epoch; (ii) a node that acked a commit has actually
  committed and holds its share; (iii) the rack secret is reconstructible iff ≥K shares of the
  committed epoch have been collected. These are already named in-repo:
  `NodesThatHaveAckedCommitsHaveActuallyCommitted`, `LastCommittedConfigLessThanEqualConfig`,
  `CommittedNodesHaveShares`, `NodeConfigsMatchNexus` (see below).
- **Prior formal-methods work**: **an in-repo TLA+ model** — `trust-quorum/tla/trust_quorum.tla`
  (39KB, added 2025-06-16, PR #8347) with `trust_quorum.cfg` listing the invariants above,
  `PROPERTY AllNodesUnlock`, and a bounded model (5 nodes, `MAX_EPOCH = 3`,
  `MAX_CRASHES_PER_NODE = 1`). The header explicitly says *"We explicitly ignore all crypto
  behavior"*. No code-level verification, no Verus/Kani/Ivy, no Jepsen. Not a Specula target.
- **Bug-likelihood justification (4/5)**: the protocol is **Oxide's own invention**, not a
  translation of a well-trodden reference — the single strongest signal per rubric §9. The TLA+
  model is bounded and abstracts crypto and persistence, so it does not cover the parts most
  likely to be wrong. The issue tracker already carries correctness doubts in exactly this code:
  #11050 *"`tq_load_latest_possible_committed_config` is probably wrong"* (open, 2026-08-11),
  #11201 *"Sleds that joined trust quorum but failed to initialize cannot be added again"*
  (open, 2026-08-29), #11051 *"Use of `bail_unless!` is highly problematic"*. The LRTQ→TQ upgrade
  path (`coordinate_upgrade_from_lrtq`) is a rarely-exercised, config-gated migration.
  Prove-or-find targets: `node.rs:prepare_and_commit` / `commit_configuration`,
  `validators.rs` (the ~931-line acceptance-condition wall), `rack_secret_loader.rs`.
- **Users**: real — this ships in every Oxide rack in production and gates disk decryption.

## 2. `apache/iggy` — `core/consensus` (a from-scratch VSR) — **bug-likelihood 5/5**

- **URL**: https://github.com/apache/iggy/tree/main/core/consensus
- **What**: Apache Iggy's brand-new clustering layer: a from-scratch Rust **Viewstamped
  Replication** implementation (`vsr_state.rs`, `view_change_quorum.rs`, `dvc_merge.rs`,
  `state_transfer.rs`, `state_manifest.rs`, `client_table.rs`, `vsr_timeout.rs`), TigerBeetle-style
  (deterministic tick-based timeouts, `Pipeline` trait, prepare/prepare_ok/commit).
- **Stars / push**: 4,835★, pushed 2026-09-08. Iggy graduated to an ASF **Top-Level Project**
  on 2026-08-19. The `consensus` crate: **92 commits, first on 2025-11-18**, version `0.1.0`,
  `publish = false`, clustering not yet in a release.
- **Core LOC** (cloc on shallow clone, `core/consensus/src`): **11,588 code lines / 16 files**,
  but roughly half is inline `#[cfg(test)]` — non-test source is ≈ 6.5–7K code lines
  (`impls.rs` 5684 raw lines with tests starting at line 4184; `client_table.rs` 3982 with tests
  at 2143; `plane_helpers.rs` 2246 with tests at 978). Same order as raft-rs' 6K core.
  Separate DST harness at `core/simulator` = 13,541 code lines.
- **Code shape** (greps over `core/consensus/src`): `async fn` **26**, `.await` **24**,
  `tokio` **0**, `unsafe` **0**, `Atomic` **1**, `panic!` **38**, `unwrap()` 16, `TODO` 2,
  `FIXME`/`unimplemented!` 0. The async is thin (≈1 await per async fn) and there is no runtime
  dependency in the crate — this is a sequential state machine with a few awaits at the
  message-bus boundary.
- **Safety property a spec would state**: standard VSR safety — (i) two replicas never commit
  different ops at the same op-number; (ii) the committed prefix survives every view change
  (the `dvc_merge` "do-view-change" merge must pick a log that extends every committed prefix);
  (iii) client-table exactly-once: a request with a given (client, request-number) is executed at
  most once and retries return the cached reply. Effectively linearizability of client ops.
- **Prior formal-methods work**: **none found** for this code. VSR itself has TLA+/Ivy literature
  and TigerBeetle model-checks its own Zig VSR, but this is an independent Rust re-derivation.
  Iggy ships deterministic simulation testing (`core/simulator`) but no spec and no proof.
  Not a Specula target. Note the useful adjacency: Specula's `vsr-rs` record is a *different*
  VSR implementation, so we get a family-level comparison for free.
- **Bug-likelihood justification (5/5)**: every signal points the right way. 10 months old,
  0.1.0, unreleased, 92 commits; the protocol is being re-derived rather than translated;
  the three classic VSR bug nests (view change / do-view-change log merge, state transfer,
  client table) are all present and all young; 38 `panic!`s sit in protocol paths (each becomes a
  Verus panic-freedom obligation for free). And there is a real project behind it — an ASF TLP
  with 4.8K stars whose next release is the clustering release, so a finding lands before users do.
  Prove-or-find targets: `dvc_merge.rs` (the DVC log-merge rule), `view_change_quorum.rs`,
  `client_table.rs:check_request` (dedup / exactly-once), `impls.rs` on_prepare/on_commit.
- **Users**: real and imminent — Iggy has production users today; clustering is the headline
  feature of the next release. This is the closest thing on the list to "young, but someone
  will actually run it".

## 3. `circlefin/malachite` — `code/crates/core-*` — **bug-likelihood 3/5**

- **URL**: https://github.com/circlefin/malachite (formerly informalsystems/malachite)
- **What**: flexible BFT consensus engine — a Tendermint implementation whose core is an
  effect/coroutine-based **sequential** state machine (`Co<Ctx>` yields effects; the host performs
  I/O). Split into `core-types` / `core-votekeeper` / `core-state-machine` / `core-driver` /
  `core-consensus`.
- **Stars / push**: 449★, created 2023-10, pushed 2026-08-31. Workspace version **0.8.0** (pre-1.0).
- **Core LOC** (cloc, measured): core-consensus 3,800 + core-driver 1,362 + core-state-machine 716
  + core-votekeeper 626 = **6,504 code lines**, plus core-types 1,822. Test app + MBT harness
  (`code/crates/test`) = 15,421 code lines.
- **Code shape** (greps over the four core crates): `async fn` **34**, `.await` **56**,
  `tokio` **0**, `unsafe` **3**, `Atomic` **1**, `unwrap()` **3**, `TODO` 2, `FIXME` 2.
  The `async`/`await` here is the genawaiter-style effect yield, not I/O — porting means turning
  `co.yield_(Effect::…)` into an explicit output list, which is mechanical but is real port cost.
- **Safety property a spec would state**: Tendermint agreement — no two correct validators decide
  different values at the same height; a value is decided only with a +2/3 precommit quorum in
  some round; locked/valid-round discipline (`core-votekeeper` thresholds) is never violated.
- **Prior formal-methods work**: substantial — in-repo Quint models at
  `specs/consensus/quint/{consensus,driver,votekeeper,statemachineAsync,TendermintDSL}.qnt`,
  an accountability model (`accountable-tm/`), plus a model-based-testing harness
  (`code/crates/test/mbt`). Tendermint has an extensive TLA+/Coq/Ivy literature. **But**: open
  issue #1563 *"Proposal: machine-check AgreementInv on the consensus Quint model"* (2026-06-06)
  says the agreement invariant has **not** actually been machine-checked yet.
- **Bug-likelihood justification (3/5)**: the trunk is a translation of a well-trodden protocol
  and they already do MBT against Quint, which is exactly the raft-rs situation where the
  translated trunk was clean. Recent issues skew liveness/config/panic (#1580 GossipSub panic,
  #1586 BoundedQueue) rather than agreement. Upside: 6.5K core is right-sized, the code shape is
  the best of any BFT engine we surveyed, and #1563 means "we machine-checked agreement first"
  is itself publishable. Prove-or-find targets: `core-votekeeper` threshold accounting,
  `core-driver` round/step transitions, `handle/liveness.rs` round-certificate validation
  (issue #1569 flags a stale comment there).
- **Users**: real and growing — Circle's chain work, Starknet, and 26K crates.io downloads of
  `informalsystems-malachitebft-core-consensus` (9.1K recent). Arguably straddles the
  popular/young line.

## 4. `neondatabase/neon` — `safekeeper` (Paxos-ish ProposerAcceptor + new membership reconfig) — **bug-likelihood 3/5**

- **URL**: https://github.com/neondatabase/neon/tree/main/safekeeper
- **What**: the WAL consensus between a Postgres compute ("proposer") and a fleet of safekeepers
  ("acceptors") — a Paxos variant with term histories. The **membership reconfiguration**
  (generations) layer is the young part.
- **Stars / push**: 23,057★, pushed 2026-08-31.
- **Core LOC** (cloc, measured, sparse clone): `safekeeper.rs` + `state.rs` +
  `control_file_upgrade.rs` = **2,205 code lines / 3 files**. The rest of `safekeeper/src`
  (~30 files) is timeline management, transport and WAL storage — host, not protocol.
- **Code shape** (greps over `safekeeper.rs` + `state.rs`): `async fn` **20**, `.await` **35**,
  `unsafe` **0**, `Atomic` **0**, `tokio` 3, `unwrap()` 16, `TODO` 3, `FIXME` 0. `process_msg` is
  `async` but only for the storage/flush boundary; the decision logic is sequential.
  59 mentions of `generation`/`Membership` in `safekeeper.rs` — the reconfiguration layer.
- **Safety property a spec would state**: no two proposers commit different WAL at the same LSN;
  a committed LSN is never truncated; term-history / `find_highest_common_point` recovery picks a
  log that extends every committed prefix; across a membership change, a new generation cannot
  commit without intersecting the old generation's quorum.
- **Prior formal-methods work**: **in-repo TLA+** at `safekeeper/spec/` —
  `ProposerAcceptorStatic.tla` (24KB) and `ProposerAcceptorReconfig.tla` (16KB) with MC wrappers,
  `modelcheck.sh`, and archived `tlc-results/`. Structure borrowed from Will Schultz's
  logless-reconfig. No code-level verification.
- **Bug-likelihood justification (3/5)**: the static protocol is mature, TLA+'d and battle-tested
  in production, so the "everything closes" outcome is likely there. The bug story lives entirely
  in the newer reconfiguration/generation code and in the Databricks-era additions
  (`hadron.rs`, 16KB) that the TLA+ model does not cover. Prove-or-find targets:
  `safekeeper.rs:handle_elected` / `TermHistory::find_highest_common_point`,
  the generation checks in `process_msg`, `control_file_upgrade.rs` (34KB of persisted-state
  migration, a classic divergence source).
- **Users**: heavily real (Neon serverless Postgres / Databricks). This is arguably a
  **popular-slot** candidate, and its "recently added major feature" is what makes it also
  eligible for the young slot.

## 5. `prisma-risk/tsoracle` — `crates/tsoracle-core` — **bug-likelihood 3/5**

- **URL**: https://github.com/prisma-risk/tsoracle
- **What**: distributed timestamp + sequence oracle (a TiKV-PD-style TSO). Issues strictly
  monotonic timestamps and *gapless* ID sequences, replicated through a pluggable `ConsensusDriver`
  (openraft / OmniPaxos / file). The verification target is the **window/lease allocator on top of
  an abstract log**, not the consensus itself — which is exactly the shape our composition theorem
  likes.
- **Stars / push**: 54★, created 2026-05, pushed 2026-09-04. crates.io: `tsoracle-core` 31.7K
  downloads (27.1K recent), max version 2.3.0.
- **Core LOC** (cloc, measured): `crates/tsoracle-core/src` = **2,144 code lines / 9 files**
  (allocator.rs 1283 raw, seq.rs 521, lease.rs 457, peer.rs 431, timestamp.rs 200, epoch.rs 111).
  `tsoracle-consensus` adds 746 raw lines of driver/leadership glue.
  Integration tests `tsoracle-tests` = 1,877 code lines; there is a `fuzz/` dir with a corpus.
- **Code shape** (greps over `tsoracle-core/src`): `async fn` **0**, `.await` **0**, `tokio` 1
  (a dev reference), `unsafe` **1**, `Atomic` **0**, `unwrap()` 91 (mostly in tests; the crate has
  an explicit "panic policy" lint in `lib.rs`). Cleanest shape after trust-quorum.
- **Safety property a spec would state**: (i) every issued timestamp is strictly greater than
  every previously issued one, across leader failover and crash — no duplicates, no regression;
  (ii) `get_seq(key, n)` blocks are dense, contiguous and never reused, even across a crash;
  (iii) a window is fsync'd/committed to the log before any timestamp inside it is handed out
  (the lease-before-issue rule).
- **Prior formal-methods work**: none found — no TLA+, no model checking, no Jepsen, not a
  Specula target.
- **Bug-likelihood justification (3/5)**: four months old and pre-adoption, and the
  window-allocation-across-failover interaction is genuinely subtle (this is where real TSOs
  have historically broken). Marked down because the project is unusually disciplined for its age
  (fuzzing, nightly stress CI, OpenSSF scorecard, failpoint crate, explicit panic policy) and
  because 250 recent downloads of the top-level crate suggests the user base is thin — it may
  read as a well-engineered solo/small-team project rather than a system anyone runs.
  Prove-or-find targets: `allocator.rs` (window advance + crash-safety), `lease.rs` (leader lease
  vs. epoch fencing), `seq.rs` (the `SeqUncertain` non-idempotency path).
- **Users**: emerging / uncertain — the biggest open question on this candidate.

---

## 6–10 (measured where noted, but not deep-dive material)

| # | Repo | ★ / push | Core LOC | Shape | Why it ranks here |
| --- | --- | --- | --- | --- | --- |
| 6 | `restatedev/restate` — `crates/bifrost/src/providers/replicated_loglet` | 4,399★ / 2026-09-07 | **5,838** code lines (cloc, measured) | `async fn` 57, `.await` 120, `tokio` 40, `Atomic` 15, `unsafe` 1 | Ideal *property* (Delos/LogDevice-style virtual consensus: sealed segments are immutable, quorum-committed LSNs never diverge), ideal size, real users, genuinely new feature. Rejected from the top 5 on the **hard async constraint** — the loglet is tokio all the way down with no separable `step()`. Would need a substantial re-shaping to port. |
| 7 | `commonwarexyz/monorepo` — `consensus/src/simplex` | 611★ / 2026-09-09 | 48,684 code lines (cloc, measured; heavy inline tests) | `async fn` 132, `.await` **1,204**, `unwrap()` 1,028, `unsafe` 0, `Atomic` 0 | Simplex/threshold-simplex with a real paper and a real safety theorem, very actively developed, emerging users (Alto). Far too large and far too async-saturated for a weeks-scale pipeline. |
| 8 | `Nugine/epkv` — `crates/epkv-epaxos` | 16★ / 2026-07-01 | **3,965** code lines (cloc, measured) | `async fn` 54, `.await` 201, `tokio` 10, `Atomic` 9 | Perfect size, and EPaxos is the famous "published protocol with a real safety bug" (Sutra's counterexample) — the best *prove-or-find* narrative on the whole list. Killed by "no users": self-described experimental, 16 stars. |
| 9 | `hyperscalers/hyperscale-rs` — `crates/{core,shard}` | 30★ / 2026-09-08 | core 1,320 / shard 19,741 code lines (cloc, measured) | core: `async fn` 0, `unsafe` 0, `Atomic` 0, `unwrap()` 0 | The single best *code shape* found (explicitly "sans-io pure state machines" end to end) and already carries 10 Quint/Apalache models under `specs/`. Killed by "**Work in progress. Do not use.**" and by `shard` being ~20K LOC. Revisit in 12 months. |
| 10 | `tursodatabase/turso` — `core/mvcc` | 24,210★ / 2026-09-09 | 39,187 code lines (cloc, measured; `database/tests.rs` alone is 21K lines) | `async fn` 0, `tokio` 0 — but `Atomic` **137**, `unsafe` 11 | Great property (snapshot isolation / serializability, with a Hermitage test suite already in-repo) and huge user attention, but the atomics-heavy MVCC core violates the no-weak-memory constraint and the module is 8× the size budget. The in-repo `tlaplus/` covers `sqlite-tx`, not MVCC. |

---

## Recommendation: deep-dive these 2–3

**Do a full round-1-style deep dive on `apache/iggy` `core/consensus` and
`oxidecomputer/omicron` `trust-quorum`, and hold `circlefin/malachite` as the fallback.**

These two are the pair the round-2 decision asks for, and they are complementary. Iggy is the
bug-likelihood pick: a 10-month-old, unreleased, from-scratch VSR inside an ASF top-level project
with 4.8K stars, no spec, no proof, and the three canonical VSR bug nests (do-view-change merge,
state transfer, client table) all freshly written — the closest match on this list to "young,
purpose = find bugs, but someone will actually run it". Trust-quorum is the *certainty* pick: a
3.7K-LOC crate with literally zero async, zero unsafe, zero atomics and a `Node::handle(msg)`
entry point — the only candidate whose port cost we can bound today — and it ships an in-repo TLA+
model with named invariants, so the spec-writing phase collapses the way raft-rs did, while the
model's own bounds (5 nodes, MAX_EPOCH=3, crypto abstracted away) leave exactly the gap our
method fills. Its tracker already says a core function "is probably wrong".

Malachite is the hedge if either falls through: right-sized 6.5K core, best-in-class effect-based
sequential shape, a different protocol family (BFT/Tendermint), pre-1.0, and open issue #1563
confirming that agreement has *not* been machine-checked yet — so even a clean run is a result.
Neon safekeeper should be re-scored against the **popular** slot rather than this one.
