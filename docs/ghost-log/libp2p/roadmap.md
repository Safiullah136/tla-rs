# The libp2p-kad line: claims, spec, scope, schedule

> Started 2026-10-04 with the survey (`survey.md`) and Shuai's first proof on a corrected fork
> (`first-cut.md`). This roadmap was written on 2026-10-05, on branch `libp2p-kad-spec`, after an
> assessment of that first cut. Phases are the **K line** (K0–K8). Boundary rows are **KG1–KGn**, so that
> nothing clashes with the raft-rs (A, B) or Timely (D, G) numbering (`../README.md` §6–§7). The status
> table in §1 is the only record of progress.

## 0. Claims and the structure of the artifacts

**What the case study is for.** raft-rs shows the method on a consensus library, Timely on a dataflow
progress protocol. libp2p-kad adds an overlay network: a routing table, iterative lookups and a
replicated record and provider store, driven by timers and by replies from untrusted peers. It also
brings the strongest industrial impact of the three (15.2M downloads; Forest, fuel-core, rust-ipfs,
Substrate; `survey.md` §1) and ten findings in the current release (`findings.md`). The target claim has
three parts:

```
③c:        [the port of the unmodified libp2p-kad protocol core] refines an abstract Kademlia node spec;
           N nodes under any causal schedule satisfy the record-lifetime, response-binding and quorum
           theorems, and the lookup theorem under its stated topology premise    ← full-strength proof
detection: every finding that is a code/spec mismatch appears as a failed obligation of the unmodified
           code against a spec committed before the port                         ← §6
bridge:    port fidelity (diff-1 ledger + differential traces against the original crate)
```

**What is ours and what is not.** No code-level verification of any Kademlia implementation has been
found (`survey.md` §2, criterion 8). The spec and its safety proof are ours, written from the Kademlia
paper and the libp2p specification (route A, `../case-studies/selection.md` §1 criterion 3). The ten
findings are ours (user, 2026-10-05); §6 is about recording *how* they surface in the proof, not about
who found them.

**Sources, pinned.**

| Source | Version | Where |
|---|---|---|
| rust-libp2p, crate `libp2p-kad` 0.49.0 | `4c083786` (2026-10-04). `master` at `2e3407e8` (2026-10-05) has a byte-identical `protocols/kad`; the crates.io release differs only in a macro import (`findings.md` §2) | `third_party/libp2p-kad.lock`, `scripts/fetch_libp2p_kad.sh` |
| libp2p Kademlia DHT specification | `libp2p/specs` `kad-dht/README.md`, last changed in `89582889` (2025-03-11) | https://github.com/libp2p/specs/blob/master/kad-dht/README.md |
| Kademlia | Maymounkov and Mazières, IPTPS 2002; §2.3 lookups, §2.4 routing table, §2.5 storing and expiry | |
| The first cut | commits `03cd90bf` … `e0f13d14` | `first-cut.md` |

**Size of the target.** 5,017 non-test lines without the wire codec and the connection handler
(`behaviour.rs` 2,400, `query.rs` 364, `kbucket.rs` 361, `query/peers/closest.rs` 280,
`closest/disjoint.rs` 262, `kbucket/bucket.rs` 261, `jobs.rs` 202, the memory store 139). No `unsafe`, no
atomics, no shared state; `async` only in the handler (`survey.md` §1).

## 0.1 Status: the line is closed (2026-10-08)

> **Fixes (branch `libp2p-kad-fixes`, 2026-10-08/09):** the confirmed code bugs are fixed in the verified port, each
> with its gate removed and a regression test that fails on upstream; see [fixes.md](fixes.md) §0. KAD-14 is held for
> the user; KAD-17's fix is in the trusted handler.

The libp2p-kad line stops here by decision (user, 2026-10-08), after K7-2 brought the disjoint paths into
the gate. What remains of K7 (client/server mode, provider address retention) changes no theorem and has
not turned up a defect in the survey or in the bug-link runs. What stands:

- **Verified.** The port of the unmodified libp2p-kad core (`src/ports/kad/`, all 21 files of
  `protocols/kad/src` at the pin, 98.1% verbatim at the K1 seed, every later edit in the T ledger of
  `port-audit.md`) refines the abstract Kademlia node spec (`src/protocol/Kademlia/`). This covers the routing
  table, the closest, fixed and disjoint lookups, GET, ordinary and custom-destination PUT, provider
  advertisement and discovery, both maintenance jobs, and bootstrap. Each entry point closes a ghost-log
  segment of the spec's actions (K3, K7). N nodes' logs under a causal schedule form a behavior of the
  distributed model (K4, `theorem_compose`). Over that behavior hold the spec's theorems: record lifetime
  (`theorem_bounded_lifetime`), response binding, the PUT quorum, provider intent, table placement and
  retention, no recontact within a lookup step, candidate provenance, the lookup result
  (`theorem_global_closest` under its topology premise) and path disjointness (`theorem_disjoint_paths`).
  Every abort of the code in the gate is proved unreachable (K2). The kad modules give 747 items, 0
  errors, and no automatically chosen triggers on the pinned Verus. On rolling 0.2026.10.04 the crate's
  only errors are the two baseline ones outside this line's gate.
- **Trusted** (§5): hash injectivity (KG1), the stream transport and the handler (KG2, KG20), the clock
  (KG3), stores other than `MemoryStore` (KG5), the protobuf codec (KG7), the application's key conversion
  (KG23), the bootstrap's target walk (KG36), and the disjoint iterator's `ResultIter` merge (KG18 row).
  Also the environment rows on counter and identifier overflow (KG17, KG19, KG35) and the scope rows: a
  fresh store (KG11) and the application API outside the proof (KG34: `Behaviour::new`, `store_mut`,
  `query_mut`, `set_mode`).
- **Findings** (`findings.md` §4). 18 findings, KAD-04's cases counted once. 14 are caught by the
  refinement proof, 3 by the exec-safety pass (KAD-11 to -13), and KAD-09 lies outside the spec. Nine
  were found by the verifier before any witness: KAD-11 to -18 and KAD-04 case D. Each code violation is
  a gate row with a witness on the original and on the fork (KG10, KG12, KG13, KG15, KG16, KG21,
  KG25–KG33, KG37, KG38). In the wild, on the public IPFS DHT (K8-3, three 10-minute runs): KAD-18's
  condition about 225 times a run, KAD-16's in about 39,000 replies a run, KAD-02's 240–608 times a run
  (10–31 of them taken by the waiting phase); KAD-01 never. No
  finding has been reported upstream.
- **Fidelity and evaluation** (`port-audit.md` §6–§7). On a fork of rust-libp2p whose kad crate is the
  port:
  - upstream's suite passes as on the original (73 unit and 4 integration tests, disjoint behaviour tests
    included);
  - every witness prints what it prints on the original;
  - the lifecycle differential agrees step for step with the original (3,788 traces);
  - the shim known-answer tests pass (291,345 checks; display and `with_p2p` deviations only);
  - the `ipfs-kad` example works on the public IPFS DHT (10/10, as upstream);
  - interoperability with go-libp2p-kad-dht v0.42.2 matches upstream in 12 of 12 runs.

  Performance: P-K1 (a key snapshot per `next`) is fixed. P-K2 (the pool's id snapshot in `poll`) is
  recorded, at 1.6× the original on the query microbenchmark and within 5–8% on network lookups.
  Rerun after K7-2d with disjoint workloads ([evidence/k7-2d-perf.txt](evidence/k7-2d-perf.txt)): the four
  workloads as before, local disjoint lookups at 1.27× (2,196 vs 1,727 ms; P-K2 again), disjoint network
  lookups about 10% slower when no lookup stalls.
- **O-K1: KAD-10 in practice, a 10 s stall of disjoint lookups (diagnosed 2026-10-08).** With disjoint paths, a lookup
  in the 30-node network workload sometimes takes about 10 s where the others take tens of milliseconds. Over 10 runs
  that happened to 10 lookups in 7 runs on upstream, 6 in 5 and 9 in 4 on the fork, and 4 in 3 on upstream with
  only the first cut's KAD-10 correction. It never happened with disjoint paths off. Instrumented
  (`scripts/bench/libp2p-kad/perf/stall/`, [evidence/k7-2d-stall.txt](evidence/k7-2d-stall.txt)), every request of
  a stalled lookup is answered. One reply reaches a peer whose owning path has finished: that path takes nothing,
  and the outcome stays `Waiting`. Paths that reach the peer later wait for a request that is no longer out, until
  the idle connection closes or the per-peer timeout expires (10 s either way). This is exactly the case gate KG38
  excludes, and the verifier flagged it at failure-log #37. The first cut's correction records the outcome only
  when a non-owning path takes it, so it misses the case where no path was waiting yet. Recording the outcome
  whenever it is still `Waiting` (`kg38fix.diff`) removes the stall: 20 of 20 runs with no lookup over 1 s, and
  upstream's suite passes.
- **Not done, and why.**
  - Client/server mode: bringing `set_mode` into the verified API, plus a spec rule that a client answers
    no inbound request, which the handler enforces (KG20). It changes no theorem.
  - Provider address retention: KAD-04 case C stays pending. Since failure-log #25 the announced
    addresses are the node's choice, so stale ones violate nothing; it was neither ruled a violation nor
    given a spec constraint.
  - Caching needs nothing: the write-back is the application's `put_record_to`, already verified (K7
    row).
  - The rest of KG34 (the constructor and direct store access).
  - The fix of P-K2, which needs a specification of mutable iteration over hash maps. **Done on branch `libp2p-kad-perf`, merged into `libp2p-kad-fixes` (2026-10-09)**: trusted forwards over std's `iter_mut` with a prophecy; the query workloads at upstream's speed (`port-audit.md` §6).

## 1. Progress

| Phase | Content | Status |
|---|---|---|
| First cut | Shuai's proof on a corrected fork: standalone ports of the lookup iterators, query phases, response correlation, routing, records, providers and maintenance, each against its own model; conditional composition; ten findings with witnesses | **Done 2026-10-04/05** (`first-cut.md`). 456 items verified, 0 errors, no `assume` / `admit` / `external_body` (re-run 2026-10-05, 26 s). Assessed in §2: it verifies the corrected fork against code-shaped models, so it does not yet support the detection claim |
| K0 | The abstract Kademlia node spec, the distributed model and their safety proofs (records, providers, RPCs and queries first; the routing table and lookups re-homed from the first cut second); model-checkability review by inspection; blind review; committed before any K1 port | **K0a and K0b done 2026-10-05** (`spec.md`): `src/protocol/Kademlia/`, about 3,000 lines, 66 items, 0 errors on pinned and rolling Verus, no automatically chosen triggers. Theorems: record lifetime (finite stays finite; bounded under timely delivery), response binding, PUT quorum, provider intent, routing-table placement and admission, retention of connected entries, locality of demotion, no lookup recontact, candidate provenance, the lookup result, and exact global results under navigability. Model-checkability review in `spec.md` §4. **Blind review not started** |
| K1 | Port of the unmodified upstream core, in the crate, with a diff-1 ledger | **Done 2026-10-05** (`port-audit.md`): `src/ports/kad/`, all 21 files of `protocols/kad/src` at the pin, 98.1% of 11,906 lines verbatim; 202 seed rewrites (import re-anchoring and proc-macro attributes) and 7 let chains rewritten as nested `if` (edition 2024 → 2021); twenty external crates as shims, faithful where the protocol computes (SHA-256, FNV, 256-bit arithmetic, `PeerId`) and signature-level for the handler I/O and the codec. Builds with 0 errors; no file in `verus!` yet |
| K2 | Exec obligations and panic-freedom (every abort `requires false`) | **Done 2026-10-08** (`port-audit.md` §4.3; started 2026-10-05): steps 1–8: records, the store, the periodic jobs, the TTL conversion, addresses, the fixed and closest iterators, the bucket. Step 3's abort needs a positive job interval that `Config` does not ensure (KAD-11); step 8's pending deadline needs a bounded pending timeout that `Config` does not ensure (KAD-12); step 9's inbound-request handlers need bounded record and provider TTLs that `Config` does not ensure (KAD-13); all witnessed (`findings.md` §5). The disjoint-paths iterator, outside the gate at first, was verified in K7-2: its four `unreachable!()` arms (`abort`, `requires false`) are proved unreachable. Every abort of the code in the gate now has `requires false` and a verified call site |
| K3 | Instrumentation and coupling; every failed obligation logged before any fix or witness (§6) | **design written 2026-10-06** (`coupling.md`: the ghost log, the views, the request identity as a ghost field, sites, expected failures, work order K3-1 to K3-9); failure log opened (`failure-log.md`); **K3-1 done** (`src/protocol/Kademlia/ghost_log.rs`, 12 items, pinned and rolling) **K3 complete 2026-10-08** (K3-9: `coupling.md` §14; the failure log closed at 35 entries; `findings.md` §4 the detection record) **K3-10 (2026-10-16):** the application events bound to the log's outputs (`coupling.md` §17, `src/ports/kad/outputs.rs`; the last output-binding gap of `../theory/contract-framework.md` §8.1) **K3-11 (2026-10-17):** the deferred table maintenance as the library's segment-level `Exchange` (`coupling.md` §18, `src/protocol/Kademlia/defer.rs`) |
| K4 | Composition: N node certificates, the stream transport contract and a causal schedule ⇒ the distributed theorems of §3.4 | **done 2026-10-08**: `protocol/Kademlia/compose.rs` (`theorem_compose`: N logs with `log_inv` and `fully_closed`, a schedule whose clock never goes back (`sched_ok`) and under which every consumed packet was sent in time (`causal`) form an `is_behavior` of `dist.rs`, each schedule entry a clock step and a node step; corollaries `theorem_compose_response_binding`, `theorem_compose_finite`, the other distributed theorems likewise); the port's `Behaviour::theorem_port_compose` (each node's `inv`, the ranks the index space 0..N per KG1, one configuration). **2026-10-15 (A14 T6):** the segments, the schedule, the fold and its invariant are the library's (`protocol::ghost_log_compose`), over the node logs translated by `ghost_log_bridge`; `compose.rs` is the Kademlia instance (`impl ComposeProtocol for KadNodeP`: a segment is a clock step followed by a node step, the environment premise is the clock bound plus the consumed packet in the network in time) and keeps the port's names and the fine-grained `theorem_compose`; later the same day the node log itself became the core's `Entry<KadNodeP>` (`ghost_log.rs` over the library's group operations; the translation module retired, `first-cut.md`) |
| K5 | Fidelity and performance: differential traces port vs. original, benchmarks, a version option in `integration/prepare.py`, a fork with the verified core under the real `Swarm` | **done** 2026-10-08 (`port-audit.md` §6): the fork (`scripts/bench/libp2p-kad/fork/make_fork.sh`) builds with the real crates and passes upstream kad's suite (73 unit + 4 integration tests) as the original does; the K2/K3 witnesses and the first cut's (KAD-01 to KAD-10) print the same on the port as on the original (all 18 findings reproduce on the verified code); the first cut's lifecycle differential (3,788 traces, 306,543 observations) is equal step for step; benchmarks (`scripts/bench/libp2p-kad/perf/`): within noise on table inserts and the store, within 5–8% on swarm lookups; finding P-K1 (a key snapshot in `ClosestPeersIter::next`, 6× on the query workload) fixed with verified code, P-K2 (the query pool's id snapshot, 1.6×) recorded; the faithful shims match the real crates on 291,345 known-answer checks |
| K6 | The detection record: each failed obligation of K3 mapped to its finding and witness; `findings.md` §4 rewritten from it | **done 2026-10-08 (with K3-9)**: `findings.md` §4 |
| K7 | Widening: disjoint paths, bootstrap, caching, client/server mode, provider address retention | **Closed 2026-10-08** after bootstrap, disjoint paths and the caching check (client/server mode and provider address retention not done, §0.1): K7-1 bootstrap done 2026-10-08 (coupling.md §15): the spec's `Continue` (lookup facts per step), the status counter (`boot_ok`), `bootstrap()`, both arms and automatic bootstrap verified; KG22 lifted; KAD-02 caught (failure-log #36, KG37) and witnessed without `finish` (`BOOTSTRAP_TIMEOUT`). K7-2 disjoint paths (2026-10-08, coupling.md §16): the spec's paths (`Split`, `SendPathRequest`, `Join`, `TimeoutPath`, `FinishPath`, `ReportPaths`) with `theorem_disjoint_paths`; the disjoint iterator verified against them (every method, `next` included); KAD-10 caught at the iterator (failure-log #37, KG38, a code violation by the user's ruling); the behaviour coupled with disjoint paths (a lookup's paths in its view, each path's steps logged, `ReportPaths` at the end), KG18 lifted. Caching (checked 2026-10-08): nothing to widen. At the pin, `Caching::Enabled` only collects the closest peers that answered a GET without a record (`cache_candidates`, in the verified `GetRecordRes` arm, for either setting: `Config::wf` does not constrain it) and reports them when the query finishes; the write-back is the application's `put_record_to`, a verified PUT to chosen destinations. Open: client/server mode (`set_mode` is outside the verified API, KG34; the automatic switch on external addresses is verified; refusing inbound requests in client mode is the handler's, KG20) and provider address retention (KAD-04 case C, pending: the announced addresses are the node's choice since failure-log #25) |
| K8 | Evaluation: the fork inside a real user, interoperability with go-libp2p-kad-dht, the bug link | **Done 2026-10-08** (`port-audit.md` §7): K8-1 the fork on the public IPFS DHT (rust-libp2p's `ipfs-kad` example, 10/10 as upstream); K8-2 interoperability with go-libp2p-kad-dht v0.42.2 (records, providers, lookups both ways; same as upstream in 12/12; observation I-1: providers without an external address are dropped by Go); K8-3 the bug link: on the public IPFS DHT, KAD-18's condition about 225 times per 10 minutes, KAD-16's constantly, KAD-02's 10–31 times, KAD-01's never |

**A18-4 (2026-10-30, branch `run-theorem`).** The distributed model has no global clock: a node's step
carries its own reading, a packet its sender's (`dist.rs`). The composition's schedule-level premises
(`sched_ok` with the clocks in order, `causal`) are derived from per-packet contracts by the library's run
theorem: `compose.rs::theorem_run` and the port's `Behaviour::theorem_port_run` ask only that each node
runs one call at a time, that every packet a segment consumed was emitted to that node by a segment that
began earlier, and (with Δ) `timely_log`. The binding, lookup, routing and global theorems no longer
rest on any relation between the nodes' clocks; only the lifetime bound with Δ compares two clocks, through
`timely`, a property of each packet. Kademlia protocol modules 101 items, the port's `behaviour` 218, 0
errors.

## 2. What the first cut established, and why the spec is redone

**What it established.** The ghost-log machinery works on this code: write logs, segments that close
only when an action holds, replay to a model state. The ports cover far more than the survey planned. The
spec-level theorems on the routing table (bucket placement, connected entries never displaced by
automatic replacement, pending-entry timing) and on lookups (no peer contacted twice, discovery only from
accepted replies, exact global results under the `k_navigable` cut premise) are real and are kept in K0.
The differential harness (68,228 scan snapshots; lifecycle traces for the closest, fixed, disjoint and
bucket surfaces) and the ten witnesses are reused as they are.

**Why it does not support the detection claim.** A spec that can expose a bug has to be written without
knowledge of the fix, has to be violated by the original code, and has to be satisfiable by a different
correct implementation. The first cut's models fall short in four ways:

1. **Spec functions copy the fixed code.** `encoded_ttl`, `clamp_expiry`, `classify_spec` and
   `replaced` spell out the corrected formula or case split. Any other correct implementation would
   fail them as surely as the original does.
2. **Where the bugs are, the spec is too weak.** The record store's `Remove` and the maintenance job's
   `TakeRecord` are unguarded, and the provider `Ignored` step does not distinguish a local provider, so
   KAD-04 and KAD-07 are legal sequences of spec steps. What rejects them are function postconditions
   added with the fix.
3. **The models carry implementation detail.** The lookup model holds the `stalled` flag, the
   `no_progress` counter, the α capacity, the progress-range heuristic and the seed truncation to 20; the
   bucket model holds the code's vector order and split index. This is the code's scheduling and
   representation, which the method keeps in the coupling (`../method/design.md` §5, and the rule that the
   spec stays abstract and model-checkable).
4. **The verified code is the corrected fork, in standalone ports.** The ports change data structures
   (ordered maps and hash maps to vectors, `PeerId` to a precomputed distance, `Instant` to `u64`) and have
   no diff-1 ledger, so the bridge to the crate is differential testing only; and the original code was
   never verified against any model.

The re-injection experiment of `findings.md` §4 shows the consequence: six findings can be re-injected,
each makes exactly one function fail, and in three of them only a clause that restates the fix fails.

## 3. The spec (K0)

### 3.1 Shape

This section is the design; what K0a built from it, and where it fixed what the design left open, is
`spec.md`.


One node is an abstract state machine; the distributed model holds N of them and a grow-only set of
packets, as for Raft (a global clock until A18-4, 2026-10-30: since then each node's step carries its
own reading). The spec describes what the protocol allows, not how
libp2p-kad schedules it: no α, no stalled mode, no snapshot jobs, no vectors.

| State (per node) | Meaning |
|---|---|
| `store: Map<Key, Record>` | at most one record per key; a record is key, value, publisher, deadline (`None` = never expires) and two ghost fields, the deadline of its original publication and its hop count |
| `providers: Map<Key, Map<PeerId, ProviderEntry>>` | provider entries this node serves, each with a deadline and an address set |
| `provided: Map<Key, Set<Addr>>` | this node's own intent to provide, with the addresses it advertises |
| `table` | the routing table as a set of peers per bucket with a connected/disconnected status and at most one pending candidate per bucket (K0b) |
| `pending: Map<RpcId, Request>` and `issued` (ghost, never shrinks) | outstanding requests: peer, kind, key, value, owning query and step |
| `queries: Map<QueryId, Query>` | kind, key, value, quorum, step, the peers that answered in the current step, the distinct peers whose echoes were accepted, the records found |
| `outputs: Seq<Output>` (ghost) | what the node reported to its application, in order |

A packet is `{src, dst, rpc, body, sent_at}`; `rpc` names the stream the request opened, and a response
travels on the request's stream. `sent_at` is ghost.

### 3.2 Actions and their sources

| Group | Action | Guard and effect | Source |
|---|---|---|---|
| Records | `PublishLocal(key, value, d)` | the record is stored with deadline `d`; its origin deadline is `d`, hops 0 | paper §2.5 |
| | `RemoveLocal(key)` | the application removes a record | the `RecordStore` interface |
| | `Expire(key)` | **the record currently stored under `key` has a deadline at or before now**; it is removed | paper §2.5 ("expire 24 hours after the original publishing") |
| | `RecvPut(pkt)` | a received record may be stored, with a deadline **no later than the one it arrived with** and not yet expired; the node echoes the request on the same stream, and may echo without storing (application filtering) | spec, `PUT_VALUE`: "stores it … and as a response echoes the request"; paper §2.5 on cached copies expiring earlier |
| | `SendPut(q, peer, record)` | the record is the one **currently stored**, or one found by query `q`, and not expired; the wire deadline is `None` exactly when the record's is `None`, and otherwise at most the remaining lifetime plus the wire granularity `G` | spec, value storage; the TTL field is a rust-libp2p extension (#1189) |
| | `ServeGet(pkt)` | the reply carries the stored record for the **requested key** if present and unexpired | spec, `GET_VALUE` |
| Providers | `StartProviding(key)` / `RejectProviding(key)` | success adds `key` to `provided` and reports success; rejection changes nothing and reports an error | the API; spec, provider advertisement |
| | `StopProviding(key)` | `key` leaves `provided` | spec: providers republish only what they "want to provide" |
| | `SendAddProvider(q, peer, key)` | **`key` is in `provided` now, with the addresses sent** | same |
| | `RecvAddProvider(pkt)` | only a provider entry naming the sender is recorded, with a finite deadline; or it is ignored | spec, `ADD_PROVIDER` |
| | `ExpireProvider`, `ServeGetProviders` | expired entries are removed; replies carry only unexpired entries | spec, provider record expiration |
| RPCs and queries | `SendRequest(q, peer, body)` | a fresh `rpc` joins `pending` under `q`'s current step | spec, RPC messages |
| | `RecvResponse(pkt)` | **`pkt.rpc` is pending, from that peer, of the matching kind; a GET reply's record has the requested key; a PUT reply echoes the requested key and value**; the request leaves `pending` and its query records the answer | spec, RPC messages, `GET_VALUE`, `PUT_VALUE` |
| | `RecvMismatch(pkt)` | a pending request answered with the wrong kind or content counts as a failure | same |
| | `EndStep(q)` | the step ends and **all its pending requests are cancelled**; the query either finishes or starts its next step | spec, value retrieval step 1: "we cancel outstanding requests" |
| | `ReportPut(q)` | success is reported **only if the distinct accepted echoes reach the quorum over the distinct targets**, failure only if they do not | spec, value retrieval ("Q responses from distinct nodes") |
| Routing (K0b) | `Insert`, `Update`, `Remove`, `ApplyPending` | the bucket rules of paper §2.4 and the survey's R1–R4 | paper §2.4, `survey.md` §3 |
| Lookup (K0b) | contact, reply, timeout, finish | a lookup finishes normally only when every known peer closer than the k-th answered one has answered, failed or timed out | paper §2.3, spec, peer routing |
| Time | `Tick(t)` | the global clock advances (removed in A18-4: a node's step carries its own reading) | |

Declared widenings, each safe and each a choice to be checked in the blind review: a receiver may
shorten any deadline (local policy); a node may echo a PUT without storing it; a node may reject
`StartProviding` and any inbound record or provider entry (resource limits); the wire granularity `G` is
a parameter. There is deliberately no action that drops an unexpired record on its own (§9, first open
question).

### 3.3 What each finding is expected to violate

| Finding | Spec clause | Obligation where the unmodified code should fail | Expected |
|---|---|---|---|
| KAD-04 | `Expire`: the current record is expired; `SendAddProvider`: the key is provided now, with these addresses | the guard at the close of the maintenance segment, which the code checks against its snapshot rather than the store | caught: the deferred-effect window of `../method/failure-patterns.md` Pattern 1 |
|  | *pending (2026-10-07):* with `SendAddProvider`'s addresses widened (failure-log #25) only failures A and B remain catchable; C, stale addresses, is re-evaluated at the end of K3 |  |  |
| KAD-05 | `SendPut`: a finite deadline stays finite on the wire | the emission rule: the semantic message has a finite deadline, the wire message decodes as never expiring | caught |
| KAD-06 | `RecvPut`: the stored deadline is no later than the received one | the update at the close of the receive segment | caught |
| KAD-01 | `RecvResponse`: binding to the pending request's key, value and kind | the receive segment cannot close with a label of the request it answers | caught; the upstream TODO is cited |
| KAD-02 | `EndStep` cancels the step's requests | the late reply's `rpc` is no longer pending, yet the code changes the next step's state | caught if the code's stream identity is coupled to `rpc` |
| KAD-07 | `StartProviding`: success means provided | the output coupling of `start_providing`'s result | likely caught |
| KAD-03 | `ReportPut`: failure only below the quorum over distinct targets | the guard of the failure report | caught only if `put_record_to` is in the port |
| KAD-08 | `ServeFindNode` / `ServeGet`: the closer peers are distinct (`closest_reply`, added in K0b) | the emission of a reply that lists the same peer twice | caught at the abstract level, contrary to the first estimate; still unreachable in practice (synthetic hash geometry) |
| KAD-09, KAD-10 | none at the abstract level (a set of addresses, query statistics) | at most a functional contract, or the later `Remove` of an address whose output differs | not expected; reported as functional-contract findings |

### 3.4 Theorems

Proved on the spec, before any code:

- **Lifetime, unconditional:** a record whose original publication had a finite deadline never has an
  unbounded deadline anywhere: in any store, in any packet in flight, in any query's found set, or in any
  output.
- **Lifetime, bounded:** if every packet is received within Δ of being sent, a copy that travelled `h`
  hops expires no later than the original deadline plus `h·(G + Δ)`.
- **Response binding:** every record a node reports for a query has the query's key and came from a peer
  that this query's current or earlier step asked, on the stream of that request.
- **Quorum:** a reported PUT success is backed by at least the quorum of distinct peers, each of which
  sent an echo of exactly this key and value on a request of this query. (An echo is not proof of storage,
  and the theorem does not say it is.)
- **Provider intent:** after `StopProviding(key)`, the node sends no further `ADD_PROVIDER` for `key`.
- **Routing and lookup (K0b):** the first cut's routing-table and lookup theorems, restated over the
  abstract table and lookup state.

The model-checkability review follows the Timely spec review (`spec/timely-spec.md`, on branch `timely-1`): finite peers, keys, values and a time
horizon; every guard a finite local predicate; the ghost history fields dropped for model checking.

## 4. The correspondence: spec ↔ code (sketch, to be rewritten after K3)

> Superseded by `coupling.md` (the K3 design, 2026-10-06), §2–§4; the table below is kept as the K0-time sketch.

| Spec action | Code site |
|---|---|
| `RecvPut`, `PublishLocal` | `Behaviour::record_received`, `Behaviour::put_record`, `MemoryStore::put` |
| `Expire`, `SendPut` from maintenance | `PutRecordJob::poll` (`jobs.rs`), with the snapshot as debt inside an open segment |
| `SendAddProvider`, `StopProviding` | `AddProviderJob::poll`, `Behaviour::start_providing` / `stop_providing` |
| `RecvResponse`, `RecvMismatch` | `process_kad_response` (`handler.rs`) then the `HandlerEvent` arms of `Behaviour::on_connection_handler_event` |
| `EndStep`, `ReportPut` | `Behaviour::query_finished`, `query_timeout`, the `QueryPool` |
| the TTL clause of `SendPut` / `RecvPut` | `record_to_proto` / `record_from_proto` (`protocol.rs`), the one piece of the codec inside the verified region |
| routing actions | `KBucketsTable`, `KBucket::insert` / `apply_pending` / `update`, `Addresses` |
| lookup actions | `ClosestPeersIter`, `FixedPeersIter`, `ClosestDisjointPeersIter` |

The same ghost-log idioms as raft-rs apply: a maintenance pass is one segment per emitted or removed
entry; one inbound response is one `Recv` segment; a batch of closer peers is a BR2-style decomposition
into insertions.

## 5. Scope: the gate and the boundary rows

**Inside the gate at K3:** one `Behaviour` with the `MemoryStore`, server mode, the closest and fixed
iterators, ordinary and custom-destination PUT, GET, provider advertisement and discovery, both
maintenance jobs, record filtering as a nondeterministic application choice.

**Boundary rows (KG1–KG9, provisional).**

| # | Type | Issue | Resolution |
|---|---|---|---|
| KG1 | trusted | `PeerId` and record keys enter the spec through SHA-256; distinct identities have distinct keys | hash injectivity is assumed, as the first cut does |
| KG2 | transport contract | a request stream carries at most one response, and the response reaches the request that opened the stream; the `Swarm` authenticates the source; [K3-4b] the swarm never refuses a dial whose condition is `Always`, the behaviour dialing with the default condition: since A17 (2026-10-18) the premise `dial_premise` / `swarm_premise` of `on_swarm_event_k3` (`surface/scope.rs`), the host's promise about the event it hands in; it was an unconditional axiom (`axiom_dial_condition(error)` for every `error`), false as stated; [K3-5] a response event answers a request this node issued to its source for the query and phase its token names, with the body the arm reads (`transport::response_pkt`): since A17b (2026-10-18) the premise `response_premise` of the four `*Res` arms of `event_premise`, stated of the node's view at the entry; it was `axiom_response(v, ..)`, an admitted lemma over every node `v`, false at a node with nothing issued | the handler's substream bookkeeping and libp2p's security layer are mechanisms under a written contract |
| KG3 | trusted | `Instant` is monotonic (since A18-4 the model has no global clock: each node reads its own); a second is a positive number of ticks (`view::axiom_ticks_per_sec_pos`, added on branch `libp2p-kad-fixes` for KAD-05) | clock skew is outside the spec |
| KG4 | environment | record filtering, `Validator`-style selection, the application's own PUTs and removals | nondeterministic choices of the spec |
| KG5 | trusted | `RecordStore` implementations other than `MemoryStore` | a trait contract, as raft-rs's `Storage`. [K3-2b] `MemoryStore` is proved against it (its methods verified, its views defined), except for what std's collections do under `ProviderRecord`'s class-only `Eq`/`Hash` (`pset`, three forwards) and that a `HashSet` iterator yields its records |
| KG6 | not a constraint | the `Swarm`'s polling order, the handler's async I/O, the job and query scheduling | scheduling, unmarked |
| KG7 | trusted | the protobuf codec, except the record TTL conversion | a mechanism |
| KG8 | spec widening | resource limits (records, providers, queries, streams) | the spec allows rejection |
| KG9 | premise | the bounded-lifetime theorem needs delivery within Δ | stated on the theorem, not on the node; since A18-4 a per-packet contract of the run (`timely_log`): the receiver's reading at the receipt is at most the sender's reading at the sending plus Δ, which bounds the delay plus the receiver's clock lead |
| KG11 | scope (K3) | the behaviour starts from an empty store owned by the local node (`with_config` requires it); a store persisted across restarts is outside the gate | a precondition of `with_config` |
| KG12 | code violates (K3), **fixed on branch `libp2p-kad-fixes` (2026-10-08)** | `start_providing` reports success although the store may drop the node's own provider record (KAD-07, failure-log #2) | the fix refuses the local node's own record with `Error::MaxProvidersPerKey` when the key's list is full; `record::store::axiom_own_record_room` is deleted (`fixes.md` §4) |
| KG13 | code violates (K3), **fixed on branch `libp2p-kad-fixes` (2026-10-08)** | with `record_ttl = None`, `record_received` stored a received finite deadline as "never expires" (KAD-06, failure-log #4) | the fix keeps the received deadline when no local TTL caps it; the gate (`record_ttl is Some`, `Config::kg13`) is deleted (`fixes.md` §4) |
| KG15 | code violates (K3), **fixed on branch `libp2p-kad-fixes` (2026-10-08)** | the closest-peers walk visited bucket 0 twice when the target's distance has bit 0 set (or is zero), so a peer in bucket 0 would appear twice in a reply (KAD-08, failure-log #11) | the fix zooms out as soon as the walk reaches bucket 0; the schedule names each bucket once and `view::axiom_no_unit_distance` is deleted (`fixes.md` §4) |
| KG16 | code violates (K3) | closer-peer replies are cut at `K_VALUE` (20), not at the configured replication factor, contrary to `find_closest_local_peers`' documentation (KAD-14, failure-log #13) | the replication factor is `K_VALUE` (`Config::kg16`, required by `with_config`) |
| KG17 | environment (K3) | a query's `QueryStats` counters (`u32`, incremented per request, success and failure) could overflow after 2^32 events; a query is bounded by its timeout (60 s by default) | since A17 (2026-10-18) no assumption: the three increments abort instead of wrapping (`checked_inc_u32`, T-A17; upstream wraps). Until then `axiom_query_stats_bounded(s)` for every `s`, false as stated |
| KG18 | gate (K3), **lifted 2026-10-08 (K7-2)** | disjoint query paths were outside the gate | K7-2 (coupling.md §16): the spec's disjoint paths with `theorem_disjoint_paths`, the disjoint iterator verified method by method, and its coupling into the behaviour (each path's steps logged: `Split`, `SendPathRequest`, `Join`, `TimeoutPath`, `FinishPath`, `ReportPaths`); the `ResultIter` merge is trusted for what `into_result` states |
| KG38 | code violates (K7-2), **fixed on branch `libp2p-kad-fixes` (2026-10-08)** | the disjoint iterator recorded a request's outcome only if the owning path took it (KAD-10, failure-log #37; in practice a 10 s stall, O-K1) | the fix records the outcome whenever none is recorded yet; `axiom_owner_waits` is deleted and the iterator's invariant proves what it assumed (`fixes.md` §4) |
| KG19 | environment (K3) | the pool's query identifier is `next_id.wrapping_add(1)`; after `usize::MAX` queries an identifier could repeat and `continue_*`'s `assert!` fire | since A17 (2026-10-18) no assumption: the increment aborts instead of wrapping (`checked_inc_usize`, T-A17; upstream wraps and would reuse an identifier). Until then `axiom_query_ids_bounded(n)` for every `n`, false as stated |
| KG20 | trusted boundary (K3) | the transport: dialing, `pending_rpcs` and its drain, the handler's streams (coupling.md §9 D9, user's decision 2026-10-06) | a request handed to the behaviour by `QueryPool::poll` leaves as that request's packet or is lost; the record it carries is encoded by `record_to_proto` at the send. [outputs, 2026-10-16] Narrowed: every wire-bound `NotifyHandler` the behaviour queues is a `Send` of its log (`queue_ok_seq` in `inv`; `poll_k3` ensures it of what it hands the swarm; coupling.md §3.1), so the handler is trusted to encode the message it was given, to send a reply on the stream its `request_id` names (`stream_rpc`, 2026-10-16 second pass), to tag request streams with the query, and for the `pending_rpcs` drain (`preload_new_handler`, external) |
| KG21 | code violates (K3), **fixed on branch `libp2p-kad-fixes` (2026-10-08)** | `put_record_to` evaluated the quorum over the number of destinations given, duplicates included, while the query contacts each distinct peer once (KAD-03, failure-log #16) | the fix drops repeated destinations before the quorum; the `requires` is deleted (`fixes.md` §4) |
| KG22 | gate (K3), **lifted 2026-10-08 (K7-1)** | bootstrap was outside the gate; the application's `query_mut(..).finish()` is outside the verified API (KG34) | K7-1 (coupling.md §15): `bootstrap()`, both bootstrap arms and automatic bootstrap (periodic and throttled) are verified; a bootstrap's phases are steps of one spec query (`Continue`) |
| KG23 | trusted boundary (K3) | `get_closest_peers` is generic over the application's key type `K`; the key it hashes into (`Into<Key<K>>`) and the bytes it sends (`Into<Vec<u8>>`) are two conversions the code does not relate | both conversions go through forwards stating the same bytes (`kbucket::app_key_bytes`), as they are for `PeerId` and `record::Key` |
| KG31 | code violates (K3-7), **fixed on branch `libp2p-kad-fixes` (2026-10-08)** | the record job removes a key when its snapshot copy has expired, without looking at the record stored now (KAD-04 case A, failure-log #32) | the fix removes a key only if the record stored under it has expired; `jobs::axiom_job_removes_expired` is deleted (`fixes.md` §4) |
| KG32 | code violates (K3-7), **fixed on branch `libp2p-kad-fixes` (2026-10-08)** | the provider job announces its snapshot copies without checking that the node still provides the key (KAD-04 case B, failure-log #33) | the fix hands out a provider copy only while the node provides the key; `jobs::axiom_job_provider_current` is deleted (`fixes.md` §4) |
| KG33 | code violates (K3-7), **fixed on branch `libp2p-kad-fixes` (2026-10-08)** | the record job publishes its snapshot copies without checking the record stored now (KAD-04 case D, failure-log #34) | the fix hands out a record copy only if it is still the stored record; `jobs::axiom_job_record_current` is deleted (`fixes.md` §4) |
| KG34 | scope (K3-9) | the application API the proof does not cover: `Behaviour::new` (the default `Config`; [K7-1] its automatic bootstrap is in the gate now, the constructor is not yet verified), `store_mut` (direct access to the store, past the ghost provenance), `iter_queries_mut` / `query_mut`, `set_mode` and the node's own mode, the read-only accessors (`protocol_names`, `mode`, `iter_queries`, `query`), `get_closest_local_peers` / `kbuckets` / `kbucket` (the lazily applied table maintenance K3-8g's catch-up logs) | the application builds the behaviour with `with_config` under the gates and does not use the mutable accessors; the read-only accessors change nothing; the connection setup (`handle_established_*`, `preload_new_handler`) is the transport (KG20) |
| KG35 | environment (K7-1) | the bootstrap status counts running bootstraps in a `usize` (`on_started`'s `+= 1`) and a bootstrap's progress step counts its phases (`step.next()`'s `+ 1`) | since A17 (2026-10-18) no assumption: `on_started`'s counter and `ProgressStep::next`'s `+ 1` abort instead of wrapping (T-A17; upstream wraps); likewise a query's progress step and provider count (KG17). Until then `axiom_bootstraps_bounded(n)` / `axiom_bootstrap_phases_bounded(n)` for every `n`, false as stated |
| KG36 | trusted boundary (K7-1) | the bootstrap's targets: random keys tried against each bucket (the walk `bootstrap_targets_k3`, a closure-heavy shell) | the walk only applies pending candidates (`walked`); the targets it lists are peers' keys (`Key::from(PeerId::random())`): `std_specs::next_target_k3` |
| KG37 | code violates (K7-1), **fixed on branch `libp2p-kad-fixes` (2026-10-09)** | a reply to a request of a bootstrap phase that has ended (timed out, finished with farther peers waited for, or ended by `finish`) is matched by the query identifier alone and taken as the next phase's answer from that peer (KAD-02, failure-log #36) | the fix tags requests with the query's phase and drops the outcome of another phase's request; `transport::axiom_phase_reply_gate` is deleted (`fixes.md` §4) |
| KG24 | gate (K3), **lifted 2026-10-07 (K3-7 part 1)** | the periodic jobs (record replication and publication, provider publication) are not coupled yet (K3-7) | `with_config` requires no job interval (`Config::kg24`); `inv` keeps both jobs absent; `poll`'s job section is a shell that does nothing then |
| KG25 | code violates (K3), **fixed on branch `libp2p-kad-fixes` (2026-10-08)** | `record_to_proto` floored a record's remaining lifetime to whole seconds: under one second left it wrote 0, which the wire reads as "does not expire" (KAD-05, failure-log #23) | the fix rounds up and saturates; the axiom is now `transport::lemma_encoded_with_lifetime`, which uses one clock-unit fact, `view::axiom_ticks_per_sec_pos` (KG3) (`fixes.md` §4) |
| KG26 | code violates (K3), **fixed on branch `libp2p-kad-fixes` (2026-10-08)** | after `stop_providing`, a running publication of the key kept announcing the node (KAD-15, failure-log #24) | the fix sends an announcement only while the node provides the key; the `requires` and `providing_ok` are deleted (`fixes.md` §4) |
| KG27 | trusted (was: code violates (K3-5); **fixed on branch `libp2p-kad-fixes`, 2026-10-09**) | a peer that confirms the protocol on a connection the node dialed runs in server mode: since A17 (2026-10-18) the premise `event_premise` of `on_connection_handler_event_k3` (`surface/scope.rs`), the host's promise about the event; it was an unconditional axiom (`axiom_confirmed_server(c, source)` for every `c`), false as stated. Before the fix the handler also confirmed on the first inbound stream, so a client-mode peer the node dialed that opened a stream was reported too (KAD-17, failure-log #26; user's decision 2026-10-07) | the fixed handler confirms only on an outbound stream the remote accepted or on the protocols it advertises, which a client-mode peer does not do (kad-dht spec); the handler is trusted (KG20) (`fixes.md` §4) |
| KG28 | code violates (K3-5), **fixed on branch `libp2p-kad-fixes` (2026-10-09)** | the handler hands every response to the behaviour without checking it against the request (`process_kad_response`), and the arms accept a reply of another kind, a GET_VALUE record for another key, and a PUT_VALUE echo of another key or value or on another request's stream (KAD-01, failure-log #27, #28, #30) | the fix checks a reply against the query's current phase and fails the request on a mismatch; `transport::axiom_response_gate` is deleted (`fixes.md` §4) |
| KG30 | code violates (K3-4b), **fixed on branch `libp2p-kad-fixes` (2026-10-08)** | a dial failure or the last connection's close fails the peer in every query (`on_failure`) while its request may still be in flight on another connection or parked in `pending_rpcs`; the reply was then reported (`FoundRecord`, `FoundProviders`) although the query counts the peer as failed (KAD-18, failure-log #31) | the fix reports a reply's record or providers only if the query took the reply; `transport::axiom_late_reply_gate` is deleted (`fixes.md` §4) |
| KG29 | code violates (K3-5), **fixed on branch `libp2p-kad-fixes` (2026-10-08)** | `GetProvidersRes` learnt a reply's providers as lookup candidates; the spec's lookup learns the closer peers (KAD-16, failure-log #29) | the fix makes only the closer peers candidates (the providers' addresses still filed); KG29's half of the axiom is deleted (`fixes.md` §4) |
| KG10 | trusted (was: code violates (K2); **fixed on branch `libp2p-kad-fixes`, 2026-10-09**) | `Config::new`'s defaults meet `Config::wf` (`new` stays outside `verus!`). Before the fix: `Behaviour::with_config` needed bounded TTLs, positive bounded job intervals, a bounded bucket pending timeout and a bounded periodic bootstrap interval, and `Config`'s setters accepted any `Duration` (KAD-11, KAD-12, KAD-13) | by inspection of `new`'s defaults; the setters keep `wf`, now `Config`'s type invariant, and `with_config` has no precondition on the configuration (`fixes.md` §4) |
| KG39 | **retired 2026-11-23 (A24, `coupling.md` §21)**: the input record is the library's `IoRec`, extended by the verified entry from its own arguments; the shell makes no token. Until then: trusted boundary (IOMatch-in, 2026-11-01) | the trait shell `on_connection_handler_event` hands the dispatcher the token of the event it forwards: the dispatcher's premise `tok.view() == (source, event)` (`surface/inputs.rs`; the shell's `Tracked::assume_new()`, outside `verus!`) | the shell is one line that mints one token and passes it with the event; no other code can mint a token or extend the input record, so every recorded input is an event handed in (`coupling.md` §19) |

Rows for code that violates the spec are added in K3 as they appear, one per finding, so that the rest of
the proof can proceed without fixing the code first.

## 6. The evidence protocol for detection

The ten findings are already known, so the order of the work is the evidence:

1. The K0 spec is committed, with its source table, before the first K1 commit. It does not read the
   correction patch.
2. Someone who has not read `findings.md` reviews it and records, clause by clause, that each guard traces
   to a source in §3.2 rather than to a fix.
3. K1 ports the unmodified upstream code; K5's differential test runs against the original crate, not the
   fork.
4. In K3, every failed obligation is logged as it happens: file, function, clause, spec action, the Verus
   output, the commit. It is then classified: the spec was too strict (the spec is widened, with the
   reason recorded) or the code violates the spec (a KG row, or a finding).
5. Only then is a witness attached: the existing one for KAD-01 to KAD-10, a new one for anything else.
6. K6 rewrites `findings.md` §4 from that log: finding → failed obligation → commit.

In the paper, the ten are described as a detection experiment of the same kind as raft-rs's historical
re-injections (`../raftrs/historical-bugs.md`): a spec written independently, failing where expected.
Anything the verifier flags beyond the ten is a discovery in the strict sense, and the larger the
unmodified surface, the more chances there are for one.

## 7. Schedule

Ordering as for raft-rs and Timely: the spec first, since everything after it depends on it; the port
starts only after the spec commit, because of §6.

| Phase | Estimate | Acceptance |
|---|---|---|
| K0a: records, providers, RPCs, queries | 1–2 weeks | the lifetime, binding, quorum and provider theorems verified on pinned and rolling Verus, zero trigger notes; the blind review recorded |
| K0b: routing table and lookups | 1 week | the first cut's theorems restated over the abstract state |
| K1 | 1–2 weeks | the inside-the-gate files compile in the crate, diff-1 ledger complete, verbatim share measured (raft-rs 98%, Timely 97.8%) |
| K2 | 1 week | every abort proved unreachable or flagged |
| K3 | 3–4 weeks | every inside-the-gate path closes its segments or has a KG row; the failure log complete |
| K4 | 1–2 weeks | `theorem_compose` and the distributed theorems for the port |
| K5 | 1–2 weeks | identical traces on the first cut's surfaces and the integration witnesses; benchmark table |
| K6 | alongside K3 | `findings.md` §4 rewritten |
| K7 | 2–3 weeks | each widening deletes a gate row |
| K8 | 2–3 weeks | the fork runs a real user's tests; interoperability run against go-libp2p-kad-dht |

## 8. End state

A fork of rust-libp2p at the pinned commit whose `libp2p-kad` protocol core is the verified port, usable
without source changes by the crate's users, with: the abstract spec and its proofs (K0), the refinement
and composition proofs (K1–K4), fidelity and performance evidence (K5), the detection record (K6) and the
findings with their replay on the newest upstream (`findings.md`).

## 9. Non-goals

- Liveness: buckets refilling, lookups completing, records surviving churn. Kademlia's resilience is
  mostly here, and the method does not reach it (`survey.md` §6).
- Byzantine peers beyond what the response-binding theorem covers; Sybil and eclipse attacks.
- The transport, the security handshake, the `Swarm` and the async handler.
- Conflict resolution between record versions, which the specification leaves to the application.

## 10. Risks

| Risk | Where it bites | Mitigation |
|---|---|---|
| `behaviour.rs` is 2,400 lines with large event matches | K1, K3 | port only the record, provider and response arms first; split lemmas by arm (the raft-rs `step` lesson) |
| The spec turns out too strict for correct code | K3 | widen the general action with the reason recorded, never add an implementation-specific action (`../spec/raft-spec.md` §1, simplification rule) |
| The spec turns out too abstract to expose some findings | §3.3 | already expected for KAD-09 and -10; reported as functional-contract findings, not hidden |
| Parallel work on the same files on Shuai's branch | all | this line lives on `libp2p-kad-spec`; merges are coordinated, never forced |
| The headline property is weaker than Raft's | the paper | lead with the lifetime and binding theorems and the ten findings in the current release |

## 11. Open questions for K0

- ~~May a node forget an unexpired record on its own (eviction, crash)?~~ **Decided 2026-10-05 (user): no.**
  Records leave a store only by expiry or by an application request (paper §2.5). With such an action,
  KAD-04's deletion would be an availability bug rather than a safety violation; the blind review may still
  record an objection.
- What is `G`: one second, as the wire format suggests, or zero with the receiver absorbing rounding?
- Is echoing a PUT without storing it a widening we accept, or should filtered records not be echoed?
- One record per key, as the memory store keeps, or a set of versions, as the specification's
  `Validator.Select` suggests?
- The querier forwards found records to cache candidates without storing them; does that need its own
  action, or is it `SendPut` from a query's found set, as written above?

## 12. The audit surface (A16 applied, 2026-10-17)

raft-rs's A16 (`../raftrs/roadmap.md` §3) applied to the node port, in two passes the same day: first the
clause predicates and the manifest, then (after the question "why is kad not finished") the rest, with one
visibility edit to diff-1 (`port-audit.md` §4.6).

- **The index.** [audit-surface.md](audit-surface.md) (since the first run of `scripts/locality/audit_surface.py`,
  roots: `Kademlia::compose::theorem_compose`, the behaviour's `inv`, `poll_k3`), checked in the rolling job.
  The port's own surface after the move: 915 lines, of which views 162 (`surface/views.rs` 28,
  `surface/couple.rs` 18 for `queries_view` / `table_of`, the rest the query, bucket and record views
  beside their structures), coupling 92 (`surface/couple.rs` 83; `behaviour.rs` 8: the replay accessors and
  the two one-line wrappers), bindings 170 (`surface/transport.rs` 97, `surface/outputs.rs` 70), trusted 491
  (the contracts of the trusted items the closure reaches); the generated node view 20 apart
  (`views-generated`), structural 24 apart.
- **The directory.** `src/ports/kad/surface/`: `views.rs` (was `view.rs`), `views_gen.rs` (the node view,
  generated), `transport.rs` and `outputs.rs` (moved from the port's root; every `crate::ports::kad::view::`,
  `transport::`, `outputs::` path rewritten), `couple.rs` (the 22 clause predicates of `inv`, `inv_body`
  and `jobs_ok`, moved verbatim out of `behaviour.rs`, which keeps the lemmas and re-exports the names),
  `view_schema.json`, `trusted.txt`. `behaviour.rs`: 10,564 → 10,264 lines. The port re-verifies as it was
  (the whole port, 645/0 at rlimit 10).
- **What it took, and the two wrappers.** The clauses read the behaviour's private fields; the 27 fields are
  `pub(crate)` since A16 (visibility only, recorded in the ledger). `inv` and `node_view` are named in the
  contracts of the port's public entry points, and Verus lets a public contract name a `pub` function only,
  while a `pub open` body may not read `pub(crate)` fields; so `behaviour.rs` keeps each as a one-line
  `pub closed` wrapper (`inv(&self) { self.inv_body() }`, `node_view(&self) { self.node_view_body() }`) and the
  definitions live in `surface/couple.rs` and `surface/views_gen.rs`. A reviewer reads the definitions; the
  wrappers are the price of the port's public API.
- **The trusted manifest.** `surface/trusted.txt`: every `external_body`, `assume_specification`, `uninterp`
  and `admit` of `src/ports/kad`, 213 items on 187 lines (125 external bodies, 47 uninterpreted views and
  model constants, 12 std specifications, 3 admitted axioms), each with its reason, the KG row named where
  one applies; `scripts/trusted_manifest_lint.py --port src/ports/kad --manifest src/ports/kad/surface/trusted.txt`
  in the lint job. The reasons are the items' own doc lines cut to one.
- **The node view as a table.** `surface/view_schema.json` → `surface/views_gen.rs` (`node_view_body`) and
  [views.md](views.md): the 12 fields of the spec's `Node`, each with its expression, behaviour field and
  note. The messages have no single view: the wire and application bindings are predicates
  (`transport.rs`, `outputs.rs`).
- **The scope as a derived table.** The port has no gate predicate: what the theorem covers is said by the
  KG host assumptions (§5, `coupling.md` §6) that enter the proof as admitted axioms and uninterpreted facts,
  and by `inv`'s clauses. [gate.md](gate.md) lists every trusted item whose reason names a KG row, by row
  (`scripts/kad_scope_table.py`, derived from the manifest, `--check` in the lint job). It is a view of the
  manifest, not a second source.

Nothing here changes the proof or its result; it changes where a reviewer looks.

### 12.1 A17: the nine environment axioms (2026-10-18)

An outside review of `13644fb5` found that the trusted manifest listed 3 of the port's 55 `admit()`s (the
scanner only matched `admit();` on a line of its own) and that one of the unlisted ones,
`axiom_bootstraps_bounded(n: nat) ensures n < usize::MAX`, is false as stated: instantiated at `usize::MAX` it
proves `false`. Nine admitted axioms had that shape, an environment assumption written as a universal lemma
over every value instead of a hypothesis about the values the environment produces: the counter bounds
KG17 (`axiom_step_bounded`, `axiom_count_bounded`, `axiom_query_stats_bounded`, `axiom_phase_bounded`), KG19
(`axiom_query_ids_bounded`), KG35 (`axiom_bootstraps_bounded`, `axiom_bootstrap_phases_bounded`), and the two
event facts KG27 (`axiom_confirmed_server(c, source)`) and KG2 (`axiom_dial_condition(error)`). None of the
proofs used them to derive a contradiction (each was called on the live value), but a trusted base that can
prove `false` is not a trusted base.

They are gone. The counters: the nine `+= 1` / `+ 1` / `wrapping_add(1)` sites (a query's `QueryStats`, its
`ProgressStep`, its provider count, its phase, the pool's `next_id`, the bootstrap status's request counter and
its step) abort instead of wrapping (`shims::std_specs::checked_inc_usize` / `checked_add_usize` /
`checked_inc_u32`, trusted one-liners with the contract `n + 1`; the ledger's T-A17): where upstream would wrap
silently, the port stops, and no assumption remains. The two event facts are what they always were, the
host's promises about the events it hands the behaviour, and they now sit where such promises belong: in the
`requires` of the `_k3` entry bodies (`event_premise(source, &event)` for `on_connection_handler_event_k3`,
`swarm_premise(&event)` / `dial_premise(&ev)` for `on_swarm_event_k3` / `on_dial_failure`), defined in
`surface/scope.rs`, the port's scope category, as Mako's `coupled(ev)`; the trait shells (outside `verus!`)
pass them through, which is the host's obligation (KG2, KG27 in §5). The manifest now lists every `admit()`
(the scanner takes any form) and every `external_body` type: 259 trusted items on 249 lines. The touched
modules re-verify (374/0 at rlimit 10); the forty-six remaining admits are the key-model, codec, XOR-metric,
clock and handler-boundary axioms, each a hypothesis about a trusted mechanism, none about a counter.

The index was revised at the same time (`../raftrs/roadmap.md` §3 A16, "Revised 2026-10-18"): it now unfolds
the port's own opaque predicates (`query_inv`, `live_ok`, `table_inv`, `maint`, `pq_ok` and what they name),
roots the public entry points (31: `Behaviour`'s API and the four `_k3` bodies, each listed with the names of its
`requires`) and `RecordStore`'s 11 method declarations (the host's store), and unfolds the trusted contracts.
The honest figure for the port's own surface is 1,301 lines (views 261, scope 18: the three event premises,
coupling 343, bindings 183, trusted 496), not the 915 of §12, which was the closure of the theorem and `inv`
alone.

**A17b (2026-10-18, the second review).** The review of `859d4c76` found the tenth axiom of the same shape:
`axiom_response(v: Node, source, m, phase, body, record) -> pkt`, admitted with no `requires`, promised for
*every* node `v` a packet whose request `v.issued` holds; at `init_node(0)`, whose `issued` is empty, it
proves `false` (the reviewer's probe verified). It is now the predicate `transport::response_pkt(v, source, m,
phase, body, record, pkt)` (the former `ensures`), and the host's premise of a response event is that some
packet satisfies it at the node's view when the event arrives: `event_premise`'s four `*Res` arms call
`Behaviour::response_premise(source, query_id, body, record)` with the body the arm reads from the event
(`closer_of(closer_peers)`, the providers, the record, the PUT echo's key and value), and `lemma_response` /
`lemma_put_ack` take the packet by `choose`. The three clock axioms (`axiom_handled_after`,
`axiom_encoded_after`, `axiom_reply_encoded_after`: a reading taken now against the handler's reading of the
event's packet, for every `now`) have the same universal shape but are consistent (the clock functions are
uninterpreted; the trivial model satisfies them); they are KG3's monotonic clock, listed as admits, and not
yet attached to the reading they speak of. The manifest: 258 items on 248 lines. The index now also resolves
the library's trait method declarations to the protocol instance's implementations (`KadNodeP`'s
`action_holds`, `cfg_ok`, ...: seven more instance rows), and its check compares the entry-point and
host-contract tables too. The own figure is 1,347 (views 264, scope 32, coupling 343, bindings 212, trusted
496).


## 13. Certified before sent (2026-11-15, branch `kad-send`)

The rule (`../openraft/roadmap.md` §0.7): for every message, (1) the segment it belongs to is certified, (2) its
`Send` is recorded, (3) it is handed out.

**What the port already had.** A segment is recorded whole (`gl::full_seg`, the `log_*` functions), and only with
`gl::lemma_full_seg`, whose premise is the specification's step (`snode::node_step`). So a record is certified when
it is made: (1) and (2) are one step, as in OpenRaft. What was missing was the order of (2) and (3): the swarm
queue was filled by `self.queued_events.push_back` anywhere, in three places before the segment was recorded.

**The send interface.** `hand_out(q, glog, x, Ghost(id))` (`behaviour.rs`) is `push_back` for a message to the
handler that goes on the wire (`is_message`). It requires `entry_ok(x, id, glog@)`: the node's log records a `Send`
from this node to the peer whose body the message says (`send_need`). It takes the queue and the log as the two
fields, not `self`, so it can be called while a query of the pool is borrowed.

| Site | Before | Now |
|---|---|---|
| `on_connection_handler_event_k3`: the `FindNode`, `GetProviders` and `GetRecord` replies | recorded (`log_serve`), then pushed; `sent_ok` shown after the push | `sent_ok` shown before; `hand_out` |
| `record_received`: the echo of a stored record | recorded, then pushed | `hand_out` |
| `record_received`: the echo of a record not stored (the local node is its publisher) | pushed, then recorded | recorded, then `hand_out` |
| `poll_k3`: a query's outbound request | pushed while the query was borrowed; `log_sent` after the branches | `log_sent` is called in each of the four branches (ghost code only; the executable statements are as they were), in the sending branch before `hand_out` |

**Not through the interface.** A stream reset and a mode change are not messages (`is_message` is false). The
events for the application (`GenerateEvent`, twenty sites) still enter the queue by `push_back`; their binding is
`queue_ok_seq` at the step's end, as before. `pending_rpcs` (a request kept for a peer being dialed, handed to the
handler by the unverified `preload_new_handler`) has no binding at all: KG20, unchanged.

**Status.** `ports::kad::behaviour`: 221 verified at the default rlimit, no trigger notes. **Gate green** at `929720ba`
(2026-11-15: format, test, lint, rolling 9,448 verified / 0 errors, drift, mako; no trigger notes; a fresh
checkout; logs `~/gate-logs/kad-send-929720ba`). Not merged.
