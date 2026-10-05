# Round 7: where a refinement proof is most likely to find bugs in Rust distributed systems (2026-10-05)

Earlier rounds chose case studies by tractability first. This round asks the opposite question, at the user's
request: **which Rust distributed systems are most likely to still contain bugs that our method can find**, judged
by (1) a history of correctness bugs in the protocol core, (2) recent large changes, (3) churn, and (4) a
reputation for being complex or bug-prone. Fit with the method is scored separately, never folded into the
ranking.

Nothing here has been ported, specified or proved. "Lead" means read in the code, not run. "Reproduced" means an
executable witness was run (the three witnesses are in `repro/`). Nothing was reported upstream or discussed with
any project.

## Files

| File | Contents |
|---|---|
| `consensus.md` | 24 consensus, replication, membership and CRDT libraries; leads L1–L20 |
| `databases.md` | 33 distributed database and storage cores; leads 1–18 |
| `streaming.md` | 30 streaming, dataflow, log and durable-execution cores; leads L1–L22, the Arroyo witness (§5.1) |
| `network.md` | 34 network, P2P, routing and cluster-infrastructure protocol cores; leads L1–L15 |
| `external-evidence.md` | Bug-finding tools and papers × Rust systems, RustSec/GHSA by crate, incidents, the blockchain appendix |
| `signals.md`, `signals.json` | GitHub activity and issue-title signals for 98 repositories (`tools/signals.py`, `tools/repos.txt`) |
| `repro/` | chitchat #110 witness, Neon reconfiguration TLC experiment, libp2p-relay panic witness |

**Scores** (each slice file uses them): H = history of correctness bugs in the core, C = recent large change and
churn, X = complexity or notoriety, Fit = how well the bug-carrying core matches the method (selection.md §1–§2:
single-threaded or sans-IO, no `unsafe`/atomics/shared memory in the core, a spec source, a few thousand lines).
All 1–5.

## 1. What the evidence says overall

- **The bugs are in the new code around mature cores.** The places with the most recent safety fixes are
  2025–2026 additions: openraft's 0.10 line, Commonware Simplex's extensions, Materialize persist's schema and
  compare-and-set paths, RisingWave's checkpoint rewrites, rustls's ECH and TLS 1.3 conformance work, quinn's
  stream limits, Iggy's VSR and server, Turso's MVCC, webrtc-rs's sans-IO rewrite. The cores we already
  verified or planned (raft-rs, Timely's progress tracker, omnipaxos) are quiet.
- **Published bug-finding tools have barely looked at Rust replication** (`external-evidence.md` §1, §6). Specula
  is the only broad sweep. Jepsen has one Rust-first analysis. Most database replication layers (Neon safekeeper,
  Qdrant, Databend meta, GreptimeDB, Restate, Iggy, Fluvio), all gossip libraries and all CRDT libraries have no
  third-party result. Security advisories cluster in network stacks (hickory 42, quinn 13, quiche 9, neqo 8);
  no Raft, Paxos, gossip or CRDT crate has one, so advisory counts say nothing about replication bugs.
- **Popularity and remaining bugs are anti-correlated, but less than we assumed.** openraft (2.1K stars) received
  a run of outside safety reports in 2026, among them #1802 (commit without a quorum, latent since 2023). Our
  earlier "2/5 bug likelihood" for it (`../openraft.md`) was wrong.
- **One bug class recurs in five unrelated systems** (`streaming.md` §3): an answer or side effect that disagrees
  with the committed outcome of a conditional write (an indeterminate compare-and-set that actually committed).
  Materialize, Golem, Nisshi, Vector and Arroyo all have it; lance and delta-rs have the object-store version
  (an ambiguous conditional PUT). A ghost log that records committed CaS outcomes would cover the whole class.
- **Several earlier rejections were about the whole system, not the core that carries the bugs.** RisingWave's
  `barrier/checkpoint/` has no async, locks or atomics; Arroyo's new `arroyo-state-protocol` is sans-IO by design;
  h2's `Arc<Mutex<Inner>>` is one coarse lock around a sequential state machine. selection.md §4.9 should be
  revisited for these three.

## 2. Combined shortlist: high bug potential and a core the method can take

Ordered by our judgement of the two together. Sizes are code lines of the bug-carrying core.

| # | System and core | Size | H | C | X | Fit | Why it is here | Evidence |
|---|---|---|---|---|---|---|---|---|
| 1 | **openraft Engine** (+ crate `quorum-set`) | ≈11K | 5 | 5 | 4 | 3 | Safety bugs keep landing exactly in progress, quorum, snapshot and ack code: #1802, #1808, #1795, `cecb5de8d`. **Our Raft spec and proof carry over** | consensus §2, L3–L5 |
| 2 | **Materialize persist** `state.rs` + `trace.rs` | 3.7K | 5 | 5 | 4 | 4 | Pure transition functions under one CaS loop. A bug class recurring 2022 → 2026-09 (#36740, #38460); GC deleted a batch a reader needed (#35554). Lead L1: `compare_and_downgrade_since` has the check order #38460 fixed elsewhere. **Timely's production host** | streaming §2, §4, L1–L2 |
| 3 | **rustls TLS 1.3 client** | ≈7K | 4 | 5 | 5 | 4 | Sans-IO, no `unsafe`. RUSTSEC-2026-0285 (handshake messages accepted across a key change, 2026-09) and ~25 RFC conformance fixes since July. Lead L2: the released 0.23 branch still checks ECH rejection after `start_traffic()` | network §4, L2–L3 |
| 4 | **Qdrant consensus** (raft-rs host + new sans-IO `ConsensusStateMachine`) | 4.0K + 2.5K | 5 | 5 | 4 | 3 | Repeated lost-update, stale-read and divergence bugs in shard transfer. Lead 5: the Raft snapshot is labelled with the commit index while applied can lag. Open `hs.commit out of range` crash loop, shared with Curvine: **check against our Finding 1** | databases §3.2, leads 5–6 |
| 5 | **quinn-proto streams and flow control** | ≈2K | 5 | 3 | 4 | 4 | 11 GHSAs in 2026; MAX_STREAM_DATA opened streams beyond the RFC 9000 limit. L4: the same credit-accounting bug fixed in quinn, quiche and s2n-quic within a year. Open #2885 returns stale duplicate data | network §2, L4, L12 |
| 6 | **chitchat** (Quickwit gossip) | 2.0K | 4 | 2 | 3 | 5 | **Reproduced**: open #110 resurrects a deleted key after GC, and the two nodes never repair it (`repro/chitchat-110/`). Monotonicity assertion failed in production in 2026 (#195) | consensus §2, L1–L2 |
| 7 | **TiKV raftstore v1, region-local part** | ≈20K | 5 | 2 | 5 | 3 | Densest safety record of any slice. Open same-term two-leader reports (#3572/#9579): an uninitialized peer votes without persisting its HardState (confirmed at HEAD). Open #20000 is in Finding 9's family. **This is the deferred TiKV host for raft-rs** | databases §3.1, leads 3–4 |
| 8 | **Commonware Simplex voter `State`** | 1.7K | 3 | 5 | 5 | 3 | Sans-IO. Two unproven protocol extensions (2026-07/08); #733 wrong quorum size. L12: the same-term vote exception and term-wide nullification rest on a sketched argument | consensus §2, L12–L13 |
| 9 | **RisingWave `barrier/checkpoint/`** | 6.3K | 5 | 5 | 5 | 3 | Premature epoch commit after a worker crash (#22384), snapshot ahead of upstream (#26786). Rewritten monthly in 2026: a moving target | streaming §2, §4, L10–L12 |
| 10 | **Object-store optimistic commit: delta-rs (then iceberg-rust, lance)** | 2.5K | 4 | 3 | 3 | 4 | Normative `PROTOCOL.md`, a pure conflict checker; lost-write holes (#3622, #3665). Lead: the ambiguous conditional PUT duplicate commit that lance fixed twice. One spec, several implementations | databases §3.3–3.4 |
| 11 | **Arroyo `arroyo-state-protocol`** | 1.7K | 2 | 5 | 3 | 5 | **Reproduced at the protocol API**: a paused stale leader gets commit authorization for an epoch the new leader already committed, once GC deleted the global epoch record. Unreleased; fencing admitted unfinished (#1035) | streaming §5.1, L3–L4 |
| 12 | **libp2p-gossipsub** (+ relay) | 9.4K | 4 | 4 | 3 | 4 | Same `NetworkBehaviour` shape as kad. 3 GHSAs in 2026, mesh exceeding `mesh_n_high`. Relay panic witnessed at the behaviour level (`repro/libp2p-relay/`). **Pairs with the libp2p-kad pilot** | network §10, L13 |
| 13 | **webrtc-rs `rtc-sctp` vs sctp-proto** | 8.6K / 4.8K | 4 / 3 | 5 / 3 | 5 / 2 | 4 | The sans-IO rewrite fixed PR-SCTP Rexmit abandonment (#242); **sctp-proto, our fallback case study, still has it** (L10, read, one unit test away). In the other direction rtc-sctp lacks sctp-proto's #56 bound (L5) | network §11, L5, L10–L11 |
| 14 | **Temporal sdk-core workflow machines** | 7.1K | 4 | 3 | 3 | 4 | No async in the core. Steady replay/nondeterminism bugs; #1616 (2026-09-30) delivered a result to the wrong handle on replay | streaming §4, L15 |
| 15 | **hickory-dns DNSSEC validator + recursor cache** | 8.5K + 1.7K | 5 | 4 | 4 | 3 | 38 GHSAs on 2026-09-03, about 20 "validator accepts what the RFC forbids"; cache poisoning RUSTSEC-2026-0106. But outside auditors are sweeping it now | network §1, L1 |

Close behind: Neon safekeeper (2.0K, Fit 3; see §3), Nisshi coordinators (Fit 4; our N1/N2 still unfixed, lead L5
on aborted transactions), memberlist (sans-IO rewrite, Fit 3), Malachite (Fit 4, but its public tree is frozen),
Firezone snownet (sans-IO, Fit 4), Matrix `ruma-state-res` (2.7K, a protocol CVE, Fit 4).

**High bug potential, poor fit** (recorded so they are not re-surveyed; each would need shared-memory or
async-protocol support, which the paper excludes): Iggy VSR and server (async + `RefCell`), Turso MVCC (lock-free
skip map), loro and yrs (`unsafe`, 20–56K lines), d-engine (concurrent atomic log), Golem (100K async), Restate's
partition processor, GreptimeDB procedures, Neon pageserver, pingora, Lance's whole commit path beyond the
conflict matrix.

## 3. Links to the current plan

- **Raft spec reuse.** openraft (#1), Qdrant (#4) and TiKV raftstore (#7) would all reuse the Raft spec and
  safety proof. raft-rs is also hosted by Qdrant, Curvine and Restate's metadata server (a fork whose only change
  is a `rand` bump), so the raft-rs proof has three more production hosts. Qdrant's and Curvine's open
  `hs.commit out of range` crash loop looks like the state of our Finding 1; that is the cheapest check here.
- **Timely.** Materialize persist (#2) runs on the same production host as Timely. differential-dataflow #801
  (2026-07, dropped join output) left the same `advance_upper` pattern unpatched in `reduce.rs`, `count.rs` and
  `threshold.rs` (streaming L13).
- **libp2p-kad.** gossipsub and relay (#12) are the same shape; the relay witness already exists.
- **sctp-proto (Timely's fallback).** L10 would be a new bug in the case study we already shortlisted.
- **Multi-Paxos.** Neon's safekeeper is a Paxos-style acceptor with the authors' own TLA+. Its storage controller
  skips the spec's term-sync step during reconfiguration (a TODO at `safekeeper_service.rs:1340`). On the
  authors' own model, removing that one condition violates `ElectionSafetyFull` in an 11-step trace
  (`repro/neon-term-sync/`). Whether the code's generation checks prevent harm is not established. Neon's public
  repository has been frozen since 2025-07-31.

## 4. Cheapest checks, in order

Each is a day or less and decides whether a candidate has a bug story.

1. Qdrant / Curvine `hs.commit out of range`: is it Finding 1's state? (databases leads 5–6; our `findings.md`)
2. sctp-proto Rexmit (network L10): one unit test against upstream.
3. Materialize persist L1 (`compare_and_downgrade_since`): a test in persist's own harness.
4. rustls 0.23 ECH ordering (network L2): a client test against a rejecting server.
5. openraft `quorum-set` (consensus L3): the ordering invariant behind #1802, now in an external crate.
6. differential-dataflow L13: the #801 pattern in `reduce`/`count`/`threshold`.
7. TiKV unpersisted vote (databases lead 3): whether a test can make an uninitialized peer vote twice.

## 5. Corrections to earlier notes

- openraft's bug likelihood (`../openraft.md`): raise from 2/5; most 2026 safety reports came from outside users.
- selection.md §4.9: RisingWave, Arroyo and h2 were rejected on whole-system shape; their bug-carrying sub-cores
  fit (§1).
- Xline is dead (no master commit since 2024-12); the copy vendored into rk8s changed only transport.
- libsignal's SPQR is already verified (hax/F* and ProVerif), so it fails criterion 8.
- The webrtc-rs async crates left master in 2026-01; the sans-IO `rtc` crates replaced them.
- Iggy VSR shipped and is under active outside bug-hunting (aperiodic.io filed #4284, #4292, #4294).
- hiqlite: the openraft version resolved today (0.9.25) already has the #1802 and #1808 fixes; older lockfiles may
  not (consensus §2).

## 6. Limits of this round

- Issue-title keyword counts (`signals.md`) are leads for where to look, not bug counts; trackers differ (§ header
  of `signals.md`).
- Fix-commit counts come from `git log` on core paths with keyword filters; each slice file says which were triaged
  by hand.
- Leads were read, not run, except the three witnesses in `repro/` and the Arroyo test in `streaming.md` §5.1. A
  bug counts as found by the method only if a pilot shows the verifier flags it first (bug-hunt rule, selection.md
  §2).
- Blockchain systems are in `external-evidence.md` §5 only, per the OSDI decision.
