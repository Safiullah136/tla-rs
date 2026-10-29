# Round 7, cross-cutting slice: external evidence that Rust distributed systems are buggy

Date: 2026-10-05. Scope: the Rust repositories in `tools/repos.txt` and the tools, advisories and incidents that
bear on them. Question: **where has someone outside the project already found bugs, and where has nobody
looked?** The four per-domain surveys cover code shape, size and issue trackers; this file covers only external
evidence: published bug-finding tools, security advisories, public incidents, and community reports.

Ground rules used throughout:
- Every claim links to its source. "Claimed" marks a report without a public issue or reproduction.
- "No public result found" means our searches (web, GitHub, RustSec, GHSA) found nothing. It never means none
  exists.
- A bug found by someone else's tool is evidence that the code is bug-prone. It is not our finding (selection.md
  §2, Bugs).
- In-scope kinds for the method are safety violations, reachable panics, and code departing from the protocol.
  Liveness, resource exhaustion (DoS by unbounded growth) and shared-memory concurrency are out of scope; they
  are still counted as evidence of bug density, but marked.

Raw data (not committed): RustSec advisory-db cloned at `ef6173cb` (2026-10-03), parsed to JSON; repository
security advisories fetched with `gh api repos/<r>/security-advisories` for all 100 repositories in
`tools/repos.txt`. Both are under the session scratchpad `r7-ext/`; the commands are in §7.

## 0. Summary

1. **Specula is the only tool that has swept many Rust protocol codebases**, and its yield there is uneven. In
   the current arXiv version (Table 1, [2607.25333](https://arxiv.org/pdf/2607.25333)), 20 of 48 systems are
   Rust. Two account for most confirmed Rust protocol bugs: Autobahn (16 new, 15 confirmed) and spdm-rs
   (10 new, 8 confirmed). Mature systems give little: Solana has 0 new bugs out of 8, Substrate 0 of 1,
   raft-rs 3 new with 1 confirmed, Sui 2 with 0 confirmed.
2. **Classic distributed-system bug finders have almost never been run on Rust.**
   - Mallory (CCS'23) is the exception: it found 6 TiKV bugs.
   - Jepsen has analysed one Rust-first system: Capela (2025, 24 issues, 3 of them data safety). Capela is
     unreleased.
   - SandTable, Mocket, Remix, Modulo, CoFI and ModelFuzz tested only Java, Go, C, C++ and Python systems.
3. **Two 2026 campaigns are the strongest new signals.**
   - Antithesis reports bugs in *every* Raft implementation it tested, OpenRaft included
     ([blog, 2026-07-27](https://antithesis.com/blog/2026/finding-bugs-in-raft-implementations/)). It has
     published details only for HashiCorp Raft so far.
   - In parallel, openraft's tracker received a stream of protocol-level reports in Sept 2026: a retry that can
     double-write, a log IO marked flushed before it is flushed, and two reachable panics.
4. **Advisories concentrate in network protocol stacks, not in consensus libraries.**
   - Since 2025: hickory-dns 42 GHSAs (28 of them semantic DNSSEC or caching flaws), quinn 13 (10 in 2026),
     quiche 9, neqo 8, rust-libp2p 7, pingora 5.
   - No consensus or replication crate (raft, openraft, raft-engine, omnipaxos) has a RustSec or GHSA entry.
     Correctness bugs there go through ordinary issues, so advisory counts say nothing about them.
5. **LLM-driven bug hunting has reached these codebases.** It feeds the issue and advisory signals in point 4;
   only Agora and Specula are published papers.
   - PingCAP runs an `AI-Bug-Finder` label on TiKV: 15 issues in 2026, 11 of them severity/critical, including
     a storage data-loss bug.
   - An agent-assisted pipeline, "rust-in-peace", is credited on a quinn advisory.
   - Agora (ICML'26) found 1 safety bug in Sui's Bullshark.
   - Turso retired its data-corruption bounty because AI-generated reports flooded it.
6. **Public incidents caused by Rust distributed components are rare outside blockchains.**
   - Cloudflare, Nov 2025: an `unwrap` panic in the FL2 proxy (configuration-triggered).
   - Fly.io, Sept 2024: a global deadlock in Rust proxy code that handles Corrosion updates (concurrency, out of
     scope). Fly.io also had Corrosion-related outages; the latest is Aug 2026.
   - The blockchain incident record is long (Solana 7 halts, Polkadot/Kusama ≥7 stalls, Sui 5 halts), but few
     root causes are in the consensus protocol itself (§5).

## 1. (a) Tools and papers × Rust systems × bugs found

"Rust targets" lists only Rust systems; non-Rust targets are summarised in the last column.

| Tool / paper (venue, year) | Technique | Rust targets and bugs | Non-Rust targets (for contrast) |
|---|---|---|---|
| **Specula** ([arXiv 2607.25333](https://arxiv.org/pdf/2607.25333), 2026; see `../../survey-specula-rust.md`) | LLM-written TLA+ + TLC + trace validation | New bugs, with confirmed ones in parentheses; then the total including known bugs. **Protocols:** Autobahn 16 (15)/16; spdm-rs 10 (8)/10; async-raft 8 (0)/8; HotShot 5 (0)/5; tikv/raft-rs 3 (1)/4; Aptos Quorum Store 2 (0)/2; Sui 2 (0)/2; AptosBFT 1 (0)/1; Solana 0 (0)/8; Substrate 0 (0)/1; SONiC (C/C++/Rust) 19 (1)/25. **Concurrency crates:** arc-swap 2 (1)/7; papaya 4 (1)/4; kanal 3; left-right 2/3; crossbeam-deque 2 (1); crossbeam-skiplist 1/2; crossbeam-epoch 0/2; scc 0/1; tokio-broadcast 2. | 48 systems, 207 new bugs (68 confirmed), 249 total. Largest non-Rust yields: libspdm 25, MongoDB 15, CometBFT 10, sofa-jraft 10. *Note:* the current Table 1 has no openraft row and lists Autobahn at 16 bugs; our Sept 2026 survey recorded openraft and Autobahn at 21. |
| **Mallory** ([CCS'23, arXiv 2305.02601](https://arxiv.org/abs/2305.02601), Table 4) | Greybox fuzzing of fault schedules over Jepsen, with feedback from Lamport timelines | **TiKV: 6 new bugs.** Lost updates under split brain (found by Elle; "investigating"). Three runtime fatal errors (CVE granted): context deadline, killed PD, failure to update max timestamp. Leader not elected for a long time. Monotonic time jumping back. | Braft 2, Dqlite 9, MongoDB 2, Redis 3. 22 new bugs in total, 18 confirmed. |
| **Jepsen** ([analyses](https://jepsen.io/analyses)) | Black-box fault injection + Elle | **Capela** ([2025-08-07](https://jepsen.io/analyses/capela-dda5892)), an unreleased Rust system: 24 issues, among them 14 crashes or panics and 3 data-safety issues (vanishing partitions, lost writes). **TiDB 2.1.7** ([2019](https://jepsen.io/analyses/tidb-2.1.7)): snapshot isolation violated through TiDB's (Go) auto-retry; no TiKV storage bug reported. | About 50 analyses since 2013, almost all of non-Rust systems. |
| **Antithesis "Finding bugs in Raft implementations"** ([2026-07-27](https://antithesis.com/blog/2026/finding-bugs-in-raft-implementations/)) | Deterministic hypervisor + generic assertions | **OpenRaft**: bugs claimed; details "to be updated". | HashiCorp Raft 3 (1 safety: [#695](https://github.com/hashicorp/raft/issues/695); 2 liveness); Aeron Cluster and MicroRaft claimed. The post prompted a review of braft ([braft#539](https://github.com/baidu/braft/issues/539)). |
| **Antithesis customers** | Same | **Turso**: 5 bugs in the first runs, the first within 15 min (concurrent writes vs checkpoint) ([Turso blog](https://turso.tech/blog/carl-sverre-ruined-my-day)). **Fly.io Corrosion**: Antithesis used, results not published ([Fly blog](https://fly.io/blog/corrosion/)). | etcd ([etcd blog 2025](https://etcd.io/blog/2025/autonomus_testing_with_antithesis/); 2026 issue [etcd#22028](https://github.com/etcd-io/etcd/issues/22028)). |
| **Agora** ([arXiv 2605.29910](https://arxiv.org/html/2605.29910v1), ICML'26) | LLM multi-agent, hypothesis-driven testing | **Sui (Bullshark): 1** protocol-level logic bug. | etcd 1, EPaxos 9, relab HotStuff 4. 15 in total, all claimed as safety violations; 26% false-positive rate. |
| **PingCAP `AI-Bug-Finder`** (TiKV label, 2026) | LLM code review, run by the vendor | **TiKV: 15 issues** ([label](https://github.com/tikv/tikv/issues?q=label%3AAI-Bug-Finder)), 11 severity/critical. Most are coprocessor expression semantics that silently delete rows. Others: snapshot apply can lose restored data ([#19870](https://github.com/tikv/tikv/issues/19870)); backup-stream checkpoint beyond durable log ([#19897](https://github.com/tikv/tikv/issues/19897)). | – |
| **"rust-in-peace"** (agent-assisted pipeline; [oss-security 2026-08-06](https://openwall.com/lists/oss-security/2026/08/06/1)) | LLM agents + dynamic PoC confirmation | Credited on [quinn GHSA-hmxj-32vh-65vr](https://github.com/quinn-rs/quinn/security/advisories/GHSA-hmxj-32vh-65vr) (unbounded `retire_cids`). The post reports 63 confirmed findings across Rust crates but does not list them by crate. | – |
| **QUIC testers**: QUICTester (55 faults in 19 implementations, [Adelaide thesis](https://digital.library.adelaide.edu.au/items/0ca6ede9-85ea-4cbb-825e-e586a0a9e6bd)); MerCuriuzz ([NDSS'26](https://www.ndss-symposium.org/ndss-paper/identifying-logical-vulnerabilities-in-quic-implementations/), 14 logical vulnerabilities); QUIC-Fuzz ([arXiv 2503.19402](https://arxiv.org/abs/2503.19402v1), 10) | Non-compliance testing / stateful fuzzing | **quiche** is among MerCuriuzz's affected implementations. **quinn**: [GHSA-q8wc-j5m9-27w3](https://github.com/quinn-rs/quinn/security/advisories/GHSA-q8wc-j5m9-27w3) (2023) is credited to "QUICTester". We did not extract per-implementation counts for neqo or s2n-quic. | xquic, aioquic, and others. |
| **DNS resolver fuzzers**: ResolFuzz ([2023](https://arxiv.org/html/2310.03202v1)); ResolverFuzz ([USENIX Sec'24](https://www.usenix.org/conference/usenixsecurity24/presentation/zhang-qifan), 23 vulnerabilities in 6 resolvers) | Differential / stateful fuzzing | **trust-dns (now hickory)**: ResolFuzz shows a self-sustaining DoS. In 2026, 30 hickory GHSAs are credited to GitHub user `qifan-sailboat` (§2). ResolverFuzz's first author is Qifan Zhang; that they are the same person is plausible but **unconfirmed**. | BIND, Unbound, PowerDNS, Knot, systemd-resolved. |
| **X41 audit of Hickory DNS** ([2025](https://x41-dsec.de/security/research/job/news/2025/03/10/hickory-review-2025/)) | Manual review + semgrep | 4 findings with security impact, 7 unranked. | – |
| **LOKI** (NDSS'23), **Twins** (2020), **LiDO / LiDO-DAG** (PLDI'24 / S&P'26), **SpecTrum** (2026) | Consensus fuzzing; protocol proofs | Diem, Aptos, Sui, Lighthouse; see §5. | – |
| **ShardStore** ([SOSP'21](https://www.cs.utexas.edu/~bornholt/papers/shardstore-sosp21.pdf)) | Property-based testing and model checking against a reference model (in-house) | Amazon S3 ShardStore, a closed-source storage node: 16 issues kept from production (crash consistency, concurrency). | – |
| **Kani / Prognosis on smoltcp** (Galois, seL4 Summit 2023; see `../../selection.md` §2) | Bounded model checking | smoltcp TCP state machine and packet formats. | – |
| **Vendor DST write-ups** | Deterministic simulation | **RisingWave** (madsim): panics, deadlocks and wrong results under recovery and scaling, tracked in [#4527](https://github.com/risingwavelabs/risingwave/issues/4527) ([part 2, 2023](https://risingwave.com/blog/applying-deterministic-simulation-the-risingwave-story-part-2-of-2/)); no total given. **S2** (mad-turmoil): "17 notable" bugs ([2025-04-02](https://s2.dev/blog/dst)). **Polar Signals**' new Rust database: 2 critical bugs, one data loss and one duplication ([2025-07-08](https://www.polarsignals.com/blog/posts/2025/07/08/dst-rust)). **Turso**: DST + Antithesis; a 1 GB-boundary corruption bug; $1,000 data-corruption bounty paid to 5 people, then retired because of AI spam ([Neowin, 2026](https://www.neowin.net/news/turso-retires-bug-bounty-program-because-most-critical-issues-are-just-ai-slop/)). **SlateDB**: `slatedb-dst` crate, no bug list published. | – |
| **Project-run Jepsen suites** | Jepsen | **Restate** ([restatedev/jepsen](https://github.com/restatedev/jepsen), active 2026-09). **Garage** ([NLnet-funded suite](https://git.deuxfleurs.fr/Deuxfleurs/garage/pulls/544/files)). **openraft** (Jepsen scenarios added Aug–Sept 2026, e.g. [#2123](https://github.com/databendlabs/openraft/issues/2123)). We could not read any published bug list. | – |
| **Systems tested only in other languages**: SandTable ([EuroSys'24](https://github.com/tangruize/SandTable): PySyncObj, RaftOS, WRaft series, Xraft, ZooKeeper; 23 bugs); Mocket ([EuroSys'23](https://github.com/tcse-iscas/Mocket), a Java tool); Remix ([arXiv 2409.14301](https://arxiv.org/abs/2409.14301), ZooKeeper, 6); Modulo ([ATC'22](https://www.usenix.org/conference/atc22/presentation/kim-beom-heyn), ZooKeeper/MongoDB/Redis, 11); CoFI ([ASE'20](https://github.com/hanseychen/CoFI), Cassandra/HDFS/YARN, 7); ModelFuzz ([arXiv 2410.02307](https://arxiv.org/abs/2410.02307), etcd-raft/RedisRaft, 13); Basilisk ([OSDI'25](https://www.usenix.org/conference/osdi25/presentation/zhang-tony), protocol-level proofs, no code) | – | **No Rust target.** We found no tool or paper named "Tupac". | – |

**Reading.** Bug density measured by tools splits along maturity.
- Young or academic Rust protocol code yields many confirmed bugs: Autobahn, spdm-rs, async-raft, HotShot.
- Production Rust consensus code yields few *new* protocol bugs under model checking (raft-rs, Solana,
  Substrate, AptosBFT).
- But fault-injection and fuzzing of whole systems keep finding bugs: TiKV under Mallory, OpenRaft under
  Antithesis, Capela under Jepsen.

## 2. (b) Advisories by crate

### 2.1 Repository security advisories (GHSA) for the 100 surveyed repositories

Only 16 of the 100 repositories have any published repository-level advisory. The type columns come from a
keyword classification of the advisory titles, so they are approximate: "panic" covers
panic/crash/overflow/UAF, "DoS" covers exhaustion, loops and amplification, and "logic" is everything else
(semantic or validation flaws).

| Repository | Total | Since 2025 | High/critical | Panic | DoS | Logic | Notes (in-scope kinds in bold) |
|---|---|---|---|---|---|---|---|
| surrealdb/surrealdb | 71 | 55 | 21 | 9 | 15 | 47 | Application-level access control (permission bypass, cross-tenant `USE`, LIVE-query leaks), not a distributed protocol. |
| hickory-dns/hickory-dns | 42 | 42 | 13 | 4 | 10 | 28 | **DNSSEC validation accepts forged non-existence proofs** ([GHSA-588m](https://github.com/hickory-dns/hickory-dns/security/advisories/GHSA-588m-chg6-8jqj), [GHSA-qw83](https://github.com/hickory-dns/hickory-dns/security/advisories/GHSA-qw83-5pm2-ggp5)); **cache poisoning** across zones ([GHSA-83hf](https://github.com/hickory-dns/hickory-dns/security/advisories/GHSA-83hf-93m4-rgwq)). 38 published on 2026-09-03, 28 of those (30 overall) credited to one reporter. |
| quinn-rs/quinn | 13 | 11 | 12 | 5 | 6 | 2 | **Remote panics** in quinn-proto: [five STREAM frames](https://github.com/quinn-rs/quinn/security/advisories/GHSA-465w-v9q3-7j98), transport parameters ([CVE-2026-31812](https://github.com/quinn-rs/quinn/security/advisories/GHSA-6xvm-j4wr-6v98)), Retry token. **Protocol departure**: [MAX_STREAM_DATA opens streams over the stream limit](https://github.com/quinn-rs/quinn/security/advisories/GHSA-53rm-773f-4q8c). Plus a fix for an earlier advisory that could be bypassed ([GHSA-qfwj](https://github.com/quinn-rs/quinn/security/advisories/GHSA-qfwj-vfxf-92j2)). |
| cloudflare/quiche | 9 | 6 | 4 | 1 | 8 | 0 | **Congestion window inflated by optimistic or invalid ACK ranges** (CVE-2025-4820/4821, a protocol-logic flaw). Infinite loop on CID retirement. |
| mozilla/neqo | 8 | 6 | 1 | 7 | 1 | 0 | **Panics**: STOP_SENDING + STREAM combination, `unreachable!` in address validation, MAX_DATA above the varint limit. |
| libp2p/rust-libp2p | 7 | 6 | 7 | 3 | 4 | 0 | **Gossipsub PRUNE backoff overflow panics** (CVE-2026-33040, -34219); libp2p-quic certificate-expiry race panic; rendezvous and gossipsub unbounded state. |
| aws/s2n-quic | 6 | 2 | 1 | 0 | 6 | 0 | DoS only. |
| cloudflare/pingora | 5 | 5 | 5 | 0 | 1 | 4 | **HTTP request smuggling** (3 CVEs) and cache poisoning: parsing and state logic. |
| hyperium/hyper | 4 | 1 | 0 | 1 | 1 | 2 | Header-parsing smuggling (2021); the 2026 entry is h2 empty DATA frames. |
| vectordotdev/vector | 3 | 3 | 3 | 1 | 1 | 1 | Source and sink input handling. |
| rustls/rustls | 2 | 1 | 1 | 0 | 1 | 1 | **TLS 1.3 handshake messages accepted across encryption-level boundaries** ([GHSA-2mjx](https://github.com/rustls/rustls/security/advisories/GHSA-2mjx-qc3c-rqvc), 2026-09): a state-machine departure. |
| informalsystems/tendermint-rs | 2 | 1 | 1 | 0 | 0 | 2 | **Vote spoofing in light-client verification** ([GHSA-6jrf](https://github.com/informalsystems/tendermint-rs/security/advisories/GHSA-6jrf-4jv4-r9mw)); chain ID not checked. |
| sigp/lighthouse | 1 | 1 | 1 | 0 | 0 | 1 | **Electra effective-balance processing** ([GHSA-wm9c](https://github.com/sigp/lighthouse/security/advisories/GHSA-wm9c-xvqq-5c28)). |
| qdrant, quickwit, convex-backend | 1 each | 1 | – | – | – | – | Application security (file write, unbounded search, authorization). |

**Absent:** the other 84 repositories have no published repository advisory. These include every consensus and
replication library in the list (openraft, raft-rs, raft-engine, omnipaxos, noraft, Xline, d-engine), all
databases except SurrealDB, Qdrant and Convex, and all blockchains except Lighthouse. Agave, Sui and Aptos
disclose through their own channels (§5).

### 2.2 RustSec (crates.io), protocol and distributed crates

RustSec adds entries for crates whose repositories publish none:
- h2: 4 DoS entries (2023–2026), including CONTINUATION flood and empty DATA frames.
- tokio: 5 memory-safety or thread-safety entries (2021–2025).
- tonic: 1 DoS.
- hickory-proto/-net/-recursor: 5, mirroring the GHSAs.
- quinn-proto: 4.
- libp2p / libp2p-core: 3. libp2p-core 2019 accepted any signature as a valid ed25519 signature;
  [RUSTSEC-2019-0004](https://rustsec.org/advisories/RUSTSEC-2019-0004.html).
- async-nats/nats: 2 TLS-validation entries.
- pingora-core/-cache: 5.
- rustls 3 and rustls-webpki 6. The webpki ones are CRL and name-constraint logic, 2026.
- russh, tungstenite, ws and websocket: DoS entries.

No RustSec advisory exists for any Raft, Paxos, CRDT (automerge, yrs, loro), gossip (chitchat, foca,
memberlist) or MQTT (rumqtt) crate. Two concrete examples of the gap: async-raft has 8 bugs in Specula, and
rumqttd has our MQTT reproduction (`../../selection-evidence/mqtt-pkid-repro.rs`); neither has an advisory.
**Advisories measure security-reportable parsing and DoS flaws in network stacks; they do not measure
protocol-correctness bugs in replication code.**

## 3. (c) Incidents and postmortems involving Rust distributed components

| Date | System | What happened | In method scope? | Source |
|---|---|---|---|---|
| 2025-11-18 | Cloudflare FL2 proxy (Rust) | A ClickHouse permissions change doubled the Bot Management feature file. FL2 `unwrap()`ed the over-limit error and panicked, causing about 6 h of global 5xx errors. | Reachable panic, triggered by configuration rather than by a protocol | [Cloudflare postmortem](https://blog.cloudflare.com/18-november-2025-outage/) |
| 2024-09-01 | Fly.io proxy handling Corrosion updates (Rust) | An `if let` over an `RwLock` held the lock longer than assumed, deadlocking the whole fleet; no request reached customer apps. Corrosion's gossip spread the trigger. | No (shared-memory concurrency) | [Fly.io, "Corrosion"](https://fly.io/blog/corrosion/) |
| earlier (date not given) | Fly.io Corrosion | Adding a nullable column to a CRDT table caused a backfill storm that melted the cluster. A Consul certificate expiry caused a write storm. | Partly (resource) | [same](https://fly.io/blog/corrosion/) |
| 2026-08-09 | Fly.io Corrosion | Failed batch insertions → retries → timeouts; "app not found" errors for 4 h 20 min. | Unclear | [status mirror](https://pulsetic.com/status/fly-io/incidents/6297/) |
| (weeks before post) | Fly.io fly-proxy | A `parking_lot` `RwLock` bit-arithmetic bug turned the lock word to 0xFF…FF and deadlocked proxies in Europe. | No (atomics) | [Fly.io, "parking_lot: ffffffffffffffff"](https://fly.io/blog/parking-lot-ffffffffffffffff/) |
| 2024-08-14 | Neon us-east-1 | An EC2 failure took 0.4% of projects down for up to 2 h. | No (infrastructure) | [Neon incident review](https://neon.com/blog/incident-review-pageserver-outage-in-us-east-1) |
| 2025-05/06 | Neon | IP exhaustion and scaling limits from AI-agent load. | No | [Neon recap](https://neon.com/blog/an-apology-and-a-recap-on-may-june-stability) |
| 2019 | TiDB/TiKV | Jepsen: SI violations from TiDB's (Go) retry; fixed in 3.0.0-rc.2. | No (Go layer) | [Jepsen](https://jepsen.io/analyses/tidb-2.1.7) |
| 2023–2026 | Solana, Sui, Aptos, Polkadot/Kusama, nearcore, reth | See §5. | Few in the consensus core | §5 |

**No public postmortem found** of a correctness incident caused by the replication protocol of TiKV, Qdrant,
Databend, Materialize, RisingWave, GreptimeDB, Quickwit or Discord's Rust services.
- Materialize's GitHub issues are disabled (`has_issues=false`); its tracker is not public.
- TiKV labels 295 issues `type/bug` + `severity/critical` (85 since 2024; 134 `type/bug` + `sig/raft` overall)
  ([search](https://github.com/tikv/tikv/issues?q=label%3Atype%2Fbug+label%3Aseverity%2Fcritical)). Those are
  issues, not incidents.

## 4. (d) Systems generally regarded as complex and bug-prone, with evidence

Ordered by the strength of the external evidence. Only measured or cited facts are given; we found no community
consensus list (HN, Reddit, lobste.rs) of bug-prone Rust distributed systems, so none is quoted.

1. **TiKV** (raftstore, MVCC/Percolator, coprocessor). Five independent sources:
   - Mallory: 6 new bugs, including lost updates under split brain (unconfirmed);
   - the vendor's AI bug finder: 15 issues in 2026, among them a snapshot-apply data loss;
   - 295 critical bugs labelled by the project;
   - Jepsen 2019 at the TiDB layer;
   - our own raft-rs results (9 problems).

   Too large for one case study as a whole (404K LOC in Mallory's Table 1).
2. **openraft**. Antithesis claims bugs. Its tracker shows a recent run of protocol reports, the first three
   within the method's scope:
   - a `ForwardToLeader` retry after truncate that can double-write ([#2095](https://github.com/databendlabs/openraft/issues/2095));
   - `become_leader` marking unflushed log IO as flushed ([#2118](https://github.com/databendlabs/openraft/issues/2118));
   - out-of-order acks that regress `matching` and panic in debug builds ([#2120](https://github.com/databendlabs/openraft/issues/2120), open);
   - a panic on a purge/apply race ([#2116](https://github.com/databendlabs/openraft/issues/2116));
   - a RequestVote rejection that never adopts the higher term ([#2117](https://github.com/databendlabs/openraft/issues/2117)).

   By contrast, Specula's earlier TLC run found 0 safety bugs (see `../openraft.md`).
3. **hickory-dns**. 42 GHSAs in 2025–2026, 28 of them semantic (DNSSEC validation, bailiwick, caching), from
   differential and stateful fuzzing researchers and an X41 audit. A validator or resolver has crisp safety
   properties; its shape needs checking by the network-domain survey.
4. **quinn (quinn-proto)**. 13 GHSAs, 10 in 2026, from QUIC-specific testers and an LLM pipeline. They include
   remote panics and one stream-limit protocol violation. quinn-proto is sans-IO.
5. **Sui / Mysticeti** (blockchain, flagged).
   - Tools: Specula 2 panics, Agora 1 safety bug, and a LiDO-DAG liveness counterexample that the
     implementation is susceptible to.
   - Incident: the Jan 2026 mainnet stall, in which validators computed divergent consensus commits (§5).
6. **Solana/Agave** (blockchain, flagged). 7 mainnet halts, one of them a fork-choice bug (Sept 2022); two
   privately patched consensus-halting bugs (2024, 2026).
7. **quiche / neqo / s2n-quic**. A steady flow of QUIC advisories (9 / 8 / 6). quiche's are ACK-range
   congestion-control logic flaws; neqo's are panics.
8. **rust-libp2p**. 7 GHSAs, gossipsub panics, Kademlia lookup-termination history (see `../libp2p-kad.md`).
9. **Neon safekeeper**. The evidence is internal only: 79 issues labelled `c/storage/safekeeper` + `t/bug`
   ([search](https://github.com/neondatabase/neon/issues?q=label%3Ac%2Fstorage%2Fsafekeeper+label%3At%2Fbug)).
   Examples are assertion panics on `commit_lsn` monotonicity ([#3069](https://github.com/neondatabase/neon/issues/3069))
   and "truncate log tail with wrong part during acceptor recovery" ([#296](https://github.com/neondatabase/neon/issues/296)).
   The authors keep TLA+ models (`safekeeper/spec/ProposerAcceptor{Static,Reconfig}.tla`). The proposer
   (walproposer) is C inside Postgres; only the acceptor is Rust.
10. **Fly.io Corrosion**. Repeated incidents. The published root causes are concurrency or operations, and the
    CRDT gossip layer acts as a "blast amplifier" ([Fly.io](https://fly.io/blog/corrosion/)).
11. **polkadot-sdk** (blockchain, flagged). At least 7 finality or relay stalls with postmortems (§5).
12. **SurrealDB**. 71 GHSAs, but they are authorization and application flaws, outside a protocol-refinement
    method.

## 5. (e) Blockchain appendix (flagged; mention only for OSDI)

This appendix was compiled by a delegated search agent, and its links were not individually re-checked by us.
"Halt" means block production or finality stopped; none of the listed incidents is a confirmed safety violation
(a certified fork or a finalized rollback).

| System (Rust consensus core) | Mainnet consensus-level incidents | Bounties and advisories | Tools and papers |
|---|---|---|---|
| **Agave/Solana** (Tower BFT, `core/src/consensus*`) | **7 halts, Dec 2020 – Feb 2024.** Sept 14 2021, ~17 h, transaction flood and forking ([Jump](https://jumpcrypto.com/resources/reflections-on-solanas-sept-14-outage)). Apr 30 2022, 7 h, bot spam ran validators out of memory. Jun 1 2022, durable nonce processed twice, so execution was nondeterministic ([PM](https://solana.com/news/06-01-22-solana-mainnet-beta-outage-report-2)). **Sept 30 2022, ~8 h, fork-choice bug triggered by duplicate blocks** ([PM](https://solana.com/news/09-30-22-solana-mainnet-beta-outage-report)). Feb 25 2023, ~20 h, Turbine (block propagation) flooded by an oversized block ([PM](https://solana.com/news/02-25-23-solana-mainnet-beta-outage-report)). Feb 6 2024, ~5 h, JIT program-cache bug ([PM](https://solana.com/news/02-06-24-solana-mainnet-beta-outage-report)). | Bounty tier for consensus bugs: 3,125–12,500 SOL. Two privately patched halting bugs: Aug 2024, misaligned ELF crashes leaders ([RCA](https://www.anza.xyz/blog/agave-network-patch-root-cause-analysis)); Jan 2026, gossip crash plus forged votes in VoteStorage ([summary](https://www.anza.xyz/blog/january-2026-gossip-and-vote-processing-security-patch-summary)). Amounts paid not published. | Specula: 8 bugs, all already known (0 new). |
| **Sui / Mysticeti** (`consensus/core`) | **5 halts.** Nov 21 2024, 2.5 h, failed assertion in congestion control on the execution side ([PM](https://www.sui.io/blog/sui-mainnet-outage-resolution)). **Jan 14 2026, ~6 h, validators computed different consensus commits** (a garbage-collection edge case); checkpoint certification kept it from becoming a fork ([PM](https://www.sui.io/blog/sui-mainnet-network-stall-resolution)). May 28–29 2026, 3 halts: gas underflow, its variant, randomness state restore ([PM](https://www.sui.io/blog/sui-mainnet-halts-resolved-after-major-upgrade)). | $500K to CertiK for the "HamsterWheel" node-halting loop, found before mainnet ([report](https://cointelegraph.com/news/certik-bounty-sui-blockchain-threat-discovery)). | LiDO-DAG (S&P'26): Mysticeti liveness counterexample; the implementation is susceptible ([paper](https://flint.cs.yale.edu/publications/sp26.html)). Specula: 2 new, 0 confirmed. Agora: 1. |
| **Aptos** (AptosBFT/Jolteon, `consensus/`) | **1 halt.** Oct 18 2023, ~5 h, nondeterministic gas accounting after a performance change ([PM](https://aptosfoundation.org/currents/10-18-23-aptos-mainnet-incident-report)). | Up to $500K for consensus bugs ([HackenProof](https://hackenproof.com/programs/aptos-network)); no consensus payout published. | LOKI (NDSS'23) on Diem: 3 bugs ([paper](https://www.ndss-symposium.org/wp-content/uploads/2023-78-paper.pdf)). Twins on DiemBFT: only bugs injected on purpose ([paper](https://arxiv.org/pdf/2004.10617)). LiDO (PLDI'24): the Jolteon *protocol*, proved in Coq. Specula: AptosBFT 1, Quorum Store 2. |
| **Lighthouse** (`consensus/fork_choice`, `proto_array`) | **0 caused by Lighthouse.** The May 2023 finality loss was Prysm/Teku ([ethstaker](https://ethstaker.notion.site/Finality-issue-May-2023-3cb4d74e67c04d1f9ed31659e48c314b)). On Holesky (Feb 2025), Lighthouse followed the bad chain but did not cause the incident ([SigP](https://sigmaprime.io/blog/pectra-holesky-incident/)). | GHSA-wm9c (Electra; betas only, not mainnet; found in an audit competition). | SpecTrum ([arXiv 2608.17738](https://arxiv.org/pdf/2608.17738)): 7 of its 27 spec divergences are in Lighthouse. |
| **reth** (execution client) | Sept 2 2025: wrong state roots in v1.6.0/v1.4.8 stalled about 5% of execution nodes; not a chain halt ([The Block](https://www.theblock.co/post/369246/reth-client-state-root-bug)). | No public result found. | No public result found. |
| **nearcore** (Doomslug, `chain/`) | Jul 3 2025, about 30 min of degraded block production: a Reed–Solomon library limited to 256 recipients crashed chunk producers ([PM](https://blog.nearone.org/postmortem/2025/07/07/mainnet-decreased-block-production-rate.html)). | No public result found. | No public result found. |
| **polkadot-sdk** (BABE, GRANDPA, disputes) | **≥7 stalls with postmortems**, mostly on Kusama. Examples: Polkadot dispute storm, Mar 2023, ~20 h ([PM](https://forum.polkadot.network/t/polkadot-dispute-storm-the-postmortem/2550)); Kusama GRANDPA stopped finalizing for ~11 h, May 2025 ([PM](https://forum.polkadot.network/t/2025-05-09-kusama-dispute-storm-postmortem/12947)); Kusama validator-disabling finality stall, Feb 2024 ([PM](https://forum.polkadot.network/t/finality-stall-on-kusama-15-02-2024-post-mortem/6398)). | No public result found. | Specula on Substrate: 1 known bug, 0 new. |
| **Malachite** (Tendermint, `code/crates/core-consensus`) | No public mainnet; acquired for Circle's Arc. | Not externally audited, per its README ([repo](https://github.com/informalsystems/malachite)). | Quint spec + model-based testing by the authors; no published bug list. |
| **tendermint-rs** (light client) | n/a | GHSA-6jrf (forged votes accepted, 2025), GHSA-xqqc (chain ID, 2022). | No public result found. |

Most blockchain halts come from outside the consensus protocol: execution nondeterminism, resource and
propagation handling, runtime migrations, dispute subsystems. Three are protocol-level consensus bugs: Solana's
Sept 2022 fork choice, Sui's Jan 2026 commit divergence, and the latent Mysticeti liveness counterexample.

## 6. (f) Ranking by external bug evidence, and the gap

### 6.1 Ranking

Score = independent external sources (tools, papers, audits, outside reporters) × confirmed or in-scope
findings, with recent evidence weighted up. Vendor-internal labels count as half. Advisories that are only DoS
count as weak. "Fit" is a one-word reminder from earlier rounds or this file; the domain surveys decide it.

| Rank | System | External sources | In-scope evidence (safety / panic / departure) | Fit note |
|---|---|---|---|---|
| 1 | **TiKV** | Mallory, AI-Bug-Finder (vendor), Jepsen (2019, Go layer), Specula (raft-rs part), ours | Lost update under split brain (Mallory, unconfirmed); snapshot-apply data loss #19870; fatal panics with CVEs | Huge; slices only (raftstore, Percolator) |
| 2 | **openraft** | Antithesis (claimed), outside reporters 2026, Specula (0 safety) | Double write #2095, unflushed-as-flushed #2118, panics #2116/#2120 | Good shape (Engine); same Raft spec |
| 3 | **hickory-dns** | ResolFuzz, X41 audit, 2026 reporter campaign | 28 semantic DNSSEC/cache flaws, 4 panics | New family (DNS); shape unchecked |
| 4 | **quinn-proto** | QUICTester, agent pipeline, many outside reporters | Remote panics; a stream-limit protocol departure | sans-IO; RFC 9000 spec |
| 5 | **Sui / Mysticeti** ⚑ | Specula, Agora, LiDO-DAG, incidents | 2 panics, 1 safety (Agora), Jan 2026 commit divergence | Blockchain; DAG proof cost (survey-specula-rust §1) |
| 6 | **Autobahn / spdm-rs** | Specula | 15 + 8 confirmed | Already assessed (survey-specula-rust) |
| 7 | **Agave/Solana** ⚑ | Specula (0 new), 7 postmortems, private patches | Fork-choice bug (2022), forged-vote bug (2026) | Blockchain; huge |
| 8 | **quiche / neqo** | MerCuriuzz, QUIC testers, outside reporters | ACK-range logic flaws (quiche), panics (neqo) | QUIC; quiche has C FFI |
| 9 | rust-libp2p | Outside reporters (2026) | Gossipsub overflow panics | Kademlia already chosen |
| 10 | async-raft | Specula 8 | 4 safety | Dead since 2021 |
| 11 | Capela | Jepsen | 3 data safety, 14 panics | Unreleased; source not public |
| 12 | polkadot-sdk ⚑ | Postmortems | Finality stalls (liveness) | Blockchain |
| 13 | rustls | Outside reporter (2026) | Handshake state-machine departure | Single-node protocol; very mature |
| 14 | Turso | Antithesis, bounty | Corruption bugs (storage engine) | Not distributed |

⚑ = blockchain, mention only.

### 6.2 Popular Rust distributed systems that no published bug-finding tool has examined

For each of these, our searches found no third-party bug-finding tool, paper, or Jepsen analysis. Project-run
tests are noted, since they are not independent.

- **Replication and consensus inside databases:**
  - Neon safekeeper: authors' TLA+ only;
  - Qdrant consensus, built on raft-rs;
  - Databend meta, through openraft, which Antithesis did test;
  - GreptimeDB, Quickwit, Materialize persist/txn-wal (tracker not public), Xline/CURP (authors' TLA+);
  - Garage: project-run Jepsen only;
  - RisingWave meta/barrier: own DST only;
  - Restate Bifrost: own Jepsen only;
  - SlateDB (own DST), Iggy, Fluvio, d-engine, hiqlite, rnacos, robustmq.
- **Dataflow:** Timely and differential dataflow (protocol-level proofs only), Hydro, Arroyo, Feldera.
- **Membership and gossip:** chitchat, foca, memberlist, iroh-gossip, and Corrosion's CRDT layer (Antithesis
  used, nothing published).
- **CRDT libraries:** automerge, y-crdt, loro, diamond-types. Only authors' fuzzing and protocol-level proofs.
- **Messaging and transport:** rumqtt/rmqtt (our own reproduction aside), lapin, nats.rs, webrtc-rs/sctp-proto,
  str0m, iroh, litep2p, boringtun.
- **Routing:** holo, rustybgp, maghemite.
- **Infrastructure:** Crucible, omicron trust-quorum (authors' TLA+), kube-rs, linkerd2-proxy, Temporal
  sdk-core, Golem, ractor, kameo.
- **Consensus libraries:** omnipaxos (authors' bounded TLA+), noraft, toydb, commonware.

The gap is widest exactly where §0 point 4 says advisories are silent: replication protocols inside databases
and the gossip and CRDT layers. Neon's safekeeper and Qdrant are the two widely deployed systems that have
neither a published external tool result nor a public incident. Neon, however, has a long internal bug record.

## 7. Reproducing the counts

```bash
git clone --depth 1 https://github.com/rustsec/advisory-db       # at ef6173cb, 2026-10-03
# parse the TOML front matter of advisory-db/crates/*/*.md; filter by crate name
while read r; do gh api "repos/$r/security-advisories?per_page=100" \
  --jq ".[] | [\"$r\", .ghsa_id, .published_at[0:10], .severity, (.cve_id // \"-\"), .summary] | @tsv"; \
done < <(grep -v '^#' tools/repos.txt | grep .)
gh api -X GET search/issues -f q='repo:tikv/tikv is:issue label:type/bug label:severity/critical'   # 295
gh api -X GET search/issues -f q='repo:tikv/tikv is:issue label:AI-Bug-Finder'                      # 15
gh api -X GET search/issues -f q='repo:neondatabase/neon is:issue label:c/storage/safekeeper label:t/bug'  # 79
```

The Specula counts come from the PDF's Table 1 (`pdftotext -layout`). The Mallory counts come from its Table 4.
