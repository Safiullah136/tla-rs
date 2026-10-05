# rust-libp2p Kademlia (`libp2p-kad`) as a case-study candidate

Survey date: 2026-10-04. Prompted by Shuai's suggestion that libp2p's DHT is "usually hard to get right,
especially the failure recovery part". Scored against the fixed criteria of `../selection.md` §1.
**Work status:** the private branch now includes complete lookup ports, query correlation/phase
control, routing, records/providers, and conditional distributed composition. §8 distinguishes
checked contracts, executable source evidence, and environmental premises. The original assessment
below is historical; this is not an unconditional proof of the whole DHT.

## 0. Summary

- **Code shape is good.** The Kademlia behaviour is a sequential state machine driven by the Swarm on one
  task. The crate has no `unsafe`, no atomics, no `Arc`/`Mutex`/`RefCell`; `async` appears only in the
  per-connection handler (four `.await`s on substream I/O) and in tests. The handler is the natural host
  boundary. The core (behaviour, k-buckets, query iterators, jobs, record store) is 5,017 non-test lines.
- **The spec source is weak on exactly the parts that matter.** The libp2p kad-dht specification (3,506
  words, 40 normative keywords) fixes the wire format and says the routing-table maintenance and lookup
  algorithms are "one possible algorithm; implementations may diverge". A TLA-style spec has to be written
  from the Kademlia paper plus this document, and its safety proved by us (criterion 3, route A).
- **The safety properties are real but local.** They cover routing-table admission and eviction, lookup
  termination and result correctness, and record quorum and expiry. There is no global invariant of the
  kind Raft's committed-log or Chord's ring order provides: Kademlia's correctness under churn is
  probabilistic and eventual, i.e. liveness, which the method cannot reach. The "failure recovery" story
  Shuai has in mind is mostly on that side.
- **The bug history includes relevant local logic.** Of 34 merged fix PRs, two fixed lookup-progress
  classification (#4932, #4934; early unsafe completion has not been established here),
  one fixed routing-table admission (#1611: a node added before its protocol was confirmed), and several
  were debug-assert or arithmetic-overflow panics (#1291, #1437, #1491, #1492, #2092). The same classes
  recur in go-libp2p-kad-dht (#808, #811, #330). An open issue (#5418) is a candidate for a new finding.
- **Impact is strong but has just shifted.** 15.2M downloads (1.6M in the last 90 days); users include
  Forest (Filecoin), fuel-core, rust-ipfs and Substrate. Polkadot, the largest user, made Parity's litep2p
  the default backend in polkadot-sdk 2503-7, so its mainnet path no longer runs this crate. litep2p's own
  Kademlia (7,913 lines) implements the same libp2p spec but its core is `async`, so it fails criterion 1.
- **Verdict.** Viable as the non-consensus case study, with industrial impact and concrete local
  properties, but with a weaker headline property than Raft. §8 now covers the lookup lifecycle,
  local routing/storage transitions, and explicitly conditional distributed guarantees on a corrected
  private fork. The retained #4932 witness is a progress/capacity bug, not unsafe normal completion.

## 1. What was measured

| Item | Value | Source |
|---|---|---|
| Repository, pin | `libp2p/rust-libp2p` at `4c083786` (2026-10-04), crate `libp2p-kad` 0.49.0 | `git log -1` |
| Crate, non-test code lines | 6,391 (21 files) | cloc after `strip_test_modules.py`, `behaviour/test.rs` removed |
| Without generated protobuf | 6,270 | same |
| Core: without `protocol.rs` (wire codec) and `handler.rs` (per-connection) | **5,017** | same |
| Largest files (non-test code) | `behaviour.rs` 2,400; `handler.rs` 801; `protocol.rs` 452; `query.rs` 364; `kbucket.rs` 361; `query/peers/closest.rs` 280; `closest/disjoint.rs` 262; `kbucket/bucket.rs` 261; `jobs.rs` 202 | cloc by file |
| `unsafe`, `Atomic*`, `Arc<`, `Mutex`, `RwLock`, `RefCell`, `Cell<` | 0 in every file | grep |
| `async fn` / `.await` | 0 / 4 in `handler.rs` (one async block for substream I/O); 9 / 14 in `bootstrap.rs`, all inside `#[cfg(test)]` | grep |
| Time | `Instant::now()` at 9 sites in `behaviour.rs`, 4 in `bucket.rs` (pending-node timeout), 1 in `kbucket.rs`, 6 in `jobs.rs` (periodic republish), 2 in `record.rs` (expiry); the query iterators take `now` as a parameter | grep |
| Randomness | `kbucket.rs` (random key in a bucket's range, for refresh), `jobs.rs`, `closest.rs` | grep |
| `panic!`/`assert!`/`unreachable!` (files include their test modules) | behaviour 5, handler 7, kbucket 15, bucket 15, closest 18, disjoint 23, jobs 8, memory store 14, bootstrap 15 | grep |
| Property tests | quickcheck properties for buckets (ordering, full bucket, pending), iterators (termination, parallelism, no duplicates, timeout) | `#[cfg(test)]` modules |
| Issues/PRs with `kad` in the title | 215 (52 issues, 163 PRs); 34 merged PRs titled as fixes | GitHub search |
| Downloads | 15,192,566 total, 1,632,823 recent; 10 direct reverse dependencies on crates.io (most users depend on the `libp2p` umbrella) | crates.io API |
| Spec | `libp2p/specs` `kad-dht/README.md`: 3,506 words, 40 MUST/SHOULD/MAY | wc, grep |

**How the behaviour is driven.** `Swarm::poll_next_event` polls the behaviour on the task that owns the
Swarm; connection handlers are spawned per connection by the pool's executor and talk to the behaviour only
through `HandlerEvent`/`HandlerIn` values. So the behaviour is the single-threaded protocol core, and the
handler plus the Swarm is the host, the same cut as raft-rs's `RawNode` versus its host. Timers (pending-node
replacement, per-peer query timeout, periodic jobs, record expiry) and the random refresh targets become
nondeterministic inputs of the spec, as ticks did for raft-rs.

## 2. Criteria

| # | Criterion | Assessment |
|---|---|---|
| 1 | Code shape | **Pass.** Sequential core, no shared state, `async` confined to the handler. The `RecordStore` is a trait with an in-memory implementation (139 lines); a persistent store would be host code. |
| 2 | Crisp safety property | **Partial.** Several local invariants (§3), each a real "never reaches a bad state" property, but none global. Lookup success, table refill after churn and data availability are liveness. |
| 3 | Spec source, abstract spec, our proof | **Partial.** Sources: Maymounkov–Mazières (2002) and the libp2p spec. The spec must be written by us; the routing-table and lookup rules are explicitly non-normative in libp2p's document, so "the spec" is our reading of the paper. Keeping it abstract is easy (XOR metric, buckets as sets, lookups as sets of contacted/responded peers). Our safety proof: the invariants in §3 are inductive and local to one node; no cross-node argument is needed for them, which makes the proof cheaper than Raft's but also less impressive. |
| 4 | Size | **Pass.** 5,017-line core, below raft-rs's 6K reference. |
| 5 | Practical impact | **Pass, with a caveat.** 15.2M downloads; Forest, fuel-core, rust-ipfs, Substrate. Polkadot's default moved to litep2p (2503-7, after a year of Kusama testing), so the largest deployment now runs a different Kademlia. |
| 6 | Evaluation in a real system | **Plausible.** The behaviour is a plug-in to the Swarm; the verified port can replace it in the `ipfs-kad` example or in Forest. Measurable: lookup latency and completion rate on a local network under churn; interoperability against go-libp2p-kad-dht as a bonus, since the wire format is shared. Not yet tried. |
| 7 | Bug story | **Partial for the present proof.** §4: progress classification (#4932, #4934), admission (#1611), panics (#1291, #1437, #1491, #1492, #2092), two open issues to explain (#5418, #5981). §8 reproduces #4932, but the scan theorem does not cover the defective `on_success` heuristic. |
| 8 | Distance from prior work | **Pass.** No code-level verification of any Kademlia implementation found. Formal models of Kademlia: a Maude specification analysed by time-bounded model checking (Pita and Riesco, 2015). For other DHTs: Zave's Chord correction and Alloy analysis (TSE 2017), and the TLAPS proof of Pastry's CorrectDelivery (Lu, Merz, Weidenbach). Those give us the proof shape and the vocabulary. |
| 9 | Different family and spec source | **Pass.** Overlay routing, not consensus; spec from a protocol paper and an industry document rather than a TLA+ spec. |
| 10 | Different side of the method | Shows the method on a system whose spec has to be extracted from prose, and on properties about a data structure (the table) rather than a replicated log. Timers and randomness as spec inputs. |
| 11 | One story | Does not join the TiKV or Paxos threads. |

## 3. Safety properties a spec would promise

Stated as invariants of one node; `self` is the local key, `d` the XOR distance, `k` the bucket size.

**Routing table.**
- R1 Placement: every entry in bucket `i` has `d(self, entry)` in bucket `i`'s range; `self` is never an entry; no key appears twice; every bucket has at most `k` entries and at most one pending node.
- R2 Admission: explicit application `add_address` may admit an unconfirmed/disconnected peer. Automatic **new-entry** admission requires the `OnConnected` policy, a protocol-confirmed dialer connection, and an address. Advertisements and confirmed listener connections alone do not admit an absent entry. Existing-entry updates precede that policy gate; protocol confirmation is not evidence of remote server mode.
- R3 Eviction: a connected (responsive) entry is never evicted in favour of a newcomer. A full bucket of connected nodes drops the newcomer; otherwise the newcomer becomes pending and replaces the least-recently connected *disconnected* node only after the pending timeout, and the pending node is dropped if that node reconnects first (`apply_pending`, `update`). This is Kademlia's anti-churn rule and the one piece of "failure recovery" that is a safety property.
- R4 Demotion: a connection failure only changes the status or addresses of the failing peer; it never removes another entry.

**Lookups** (the closest-peers iterator, and the disjoint-paths variant).
- L1 A lookup contacts only peers it learned from the table or from responses, each at most once.
  The scan gates **new** requests at `α` in `Iterating`, and at `max(k, α)` in `Stalled`.
  After leaving `Stalled`, existing requests may temporarily exceed `α`; timeouts stop counting
  toward this limit even though the underlying RPC may remain live. A blanket `in-flight ≤ α`
  invariant would be false.
- L2 Normal completion: when `next` first reports completion, every known candidate closer than the
  `k`-th responded peer is resolved (succeeded, failed, or timed out), or all candidates are exhausted.
  Explicit `finish()` is cancellation and is not subject to this guarantee. Late responses from
  `Unresponsive` peers are accepted before finish. Historical PRs #4932/#4934 concern the progress
  heuristic; the concrete #4932 witness in §8 demonstrates spurious `Stalled`, **not** an L2 violation.
- L3 Result: the result is exactly the `k` closest peers among those that responded, in distance order; failed and unresponsive peers are never in it.

**Records and providers.**
- P1 A corrected-fork `PutRecord` success requires distinct accepted callbacks with matching phase, response kind, key and value. Ordinary quorum uses the configured replication factor; custom quorum uses distinct destinations. Acknowledgement is not application acceptance or storage.
- P2 Serving checks expiry and removes expired records on access. Inbound finite expiry is clamped rather than erased by a disabled local TTL. Relative wire TTL rounds up to seconds; transit and rounding can extend a deadline, so a hard sender-deadline/no-resurrection theorem would be false.
- P3 Provider entries express announcements/local intent, not content availability. Returned entries are filtered for expiry. Missing-record cache candidates are the bounded nearest peers that returned no record; they need not be closer than the first record holder. Conflict selection and repair are application responsibilities.

**Unconditional guarantees not supplied.** Arbitrary churn/connectivity does not guarantee globally
nearest discovery, bucket refill, refresh-target coverage, or replica survival. §8's global lookup,
retrieval, repair and bounded-progress results require explicit additional environmental premises.

## 4. Bug history

| Item | Date | What the code did | Class | Which property |
|---|---|---|---|---|
| PR #4932 | 2023-12 | Iterator progress decided by the last reported peer only; a response with a closer peer earlier in the list counted as no progress, causing a spurious `Stalled` transition | protocol logic | progress/capacity; §8 reproduces it, without claiming an L2 violation |
| PR #4934 | 2024-04 | "Closer" measured against the single closest peer, not the `k`-th; corrected the progress range | protocol logic | progress heuristic; no termination-safety counterexample established here |
| Issue #1611 | 2020-06 | A node was added to the table on connection, before protocol negotiation, so nodes not speaking Kademlia entered it | admission | R2 |
| Issue #1163 | 2019-06 | A finished lookup kept contacting `NotContacted` peers | efficiency | none (opposite of L2) |
| PR #1291 | 2019-10 | Arithmetic underflow when active queries exceeded the job capacity | panic | panic-freedom |
| PR #1492 / issue #1491 | 2020-03 | Right-shift overflow computing a record's decreasing expiry; Polkadot debug builds panicked | panic | P2, panic-freedom |
| Issues #1437, #2092 | 2020-02, 2021-06 | `debug_assert` failures in `connection_updated` (a "disconnected" peer was connected) | panic / state consistency | R4-adjacent |
| PR #4971 / issue #4960 | 2023-12 | Handler keyed in-flight requests by `QueryId`, assumed unique; bootstrap issues several per id, requests were dropped or delayed | host layer | outside the core |
| PR #5349 | 2024-06 | Bootstrap with no known peers never reset its timer; polled forever | liveness | none |
| Issue #5269 | 2024-03 | `FIND_NODE` for the node's own key returned no peers (spec: return the closest peers); go-libp2p interop | spec conformance | a response-content property, if the spec states one |
| Issue #5418 (open) | 2024-05 | `get_providers` finished with no record and an empty closest-peers list while the table was non-empty | unexplained | L3 / P3: a candidate finding |
| Issue #5981 (open) | 2025-04 | Inbound substreams have no timeout; the substream limit is exceeded under load | host layer | outside the core |
| Issue #6217 (open) | 2025-11 | `PUT_VALUE` response fields deviate from the spec | wire format | outside the core |
| go-libp2p-kad-dht #808, #811, #330 | 2020–2023 | Peers falsely advertising the protocol, unresponsive servers, and peers without routable addresses were added to the table | admission (Go) | R2, same class in another implementation |
| go-libp2p-kad-dht #139 | 2018 | `PutValue` did not put to `k` peers | quorum (Go) | P1 |

Reading: the admission and termination rules are where both implementations went wrong, and both are
properties the spec can state. The panics are the raft-rs Finding pattern again. Nothing in the history is a
global safety violation, because the protocol has none to violate.

## 5. Alternatives looked at

| Implementation | Pin | Size | Shape | Note |
|---|---|---|---|---|
| paritytech/litep2p Kademlia | `5a3ba9f` (2026-10-02) | 7,913 code lines, 17 files | 40 `async fn`, 88 `.await`, 9 atomics in the protocol core | Same libp2p spec, now Polkadot's default. Fails criterion 1 as is. Would be the second implementation of one spec (the Raft/noraft pattern) if its core could be cut out; not assessed further. |
| sigp/discv5 | `8dc0696` (2026-09-23) | 12,858 code lines | 42 `Arc`, 61 `Mutex`/`RwLock`, 69 `async fn`, 21 spawns | Ethereum's discovery (Lighthouse). Different protocol; shape rules it out. |
| go-libp2p-kad-dht | — | — | Go | Not a target; its issue history is evidence for §4. |
| Rust Chord implementations | — | RingsNetwork/rings (220 stars, Chord over WebRTC) is the only maintained one; the rest are student projects | | Chord has the global ring invariant Zave proved, i.e. a real safety story for failure recovery, but no production Rust implementation to verify. |

## 6. Shuai's point, answered

"Failure recovery is hard to get right" is true of DHTs, and Zave's Chord work shows a protocol whose
published ring-maintenance rules were wrong under joins and failures. For Kademlia the difficulty is real
but sits mostly on the liveness side: the protocol tolerates failures by redundancy (`k` per bucket, `α`
parallel requests, `k` replicas), and "recovery" means buckets eventually refill and lookups eventually
route around dead nodes. The safety content of recovery is R3 and R4: never evict a live node for an
unverified one, and let a failure affect only the failing peer. Those we can prove; the eventual-repair
half we cannot. If the goal is a case study whose headline is failure recovery, a Chord-family protocol
fits better, but there is no production Rust implementation of one.

## 7. Recommendation and a pilot

- Treat libp2p-kad as a candidate for the **non-consensus slot**, competing with Timely (§4.1 of
  `../selection.md`): Timely has a stronger spec source (the authors' Isabelle and TLAPS proofs) and a
  cleaner global property; libp2p-kad has stronger industrial impact and a better bug story, but a weaker
  property. Do not add it as a sixth study.
- **Pilot direction.** Start with the closest-peer scan and its normal-completion condition, then
  extend the code-to-log coupling through discovery and callbacks before claiming a complete iterator
  proof. The original suggestion to use #4932 as a termination-safety negative control was too strong:
  the authentic historical witness below establishes a progress/capacity regression, not early finish.
  The scan proof instead has semantic controls for ignoring a nearer pending request, missing timeout
  accounting, and certifying cancellation as normal completion.
- If adopted: host boundary at the handler; timers and random targets as spec inputs; the record store as
  a trait contract (like raft-rs's `Storage`); interoperability with go-libp2p-kad-dht as the evaluation
  that no other case study offers.

## Sources

- rust-libp2p `protocols/kad` at `4c083786`; libp2p/specs `kad-dht/README.md` at the 2026-10-04 clone.
- GitHub issues and PRs cited by number in §4 (rust-libp2p and go-libp2p-kad-dht).
- crates.io API, 2026-10-04.
- Polkadot forum, "Announcing the stabilization of the litep2p network backend" (litep2p default in
  polkadot-sdk 2503-7).
- P. Zave, "Reasoning about identifier spaces: How to make Chord correct", IEEE TSE 2017 (arXiv 1610.01140).
- I. Pita, A. Riesco, "Specifying and analyzing the Kademlia protocol in Maude", LNCS 9399, 2015.
- T. Lu, S. Merz, C. Weidenbach, "A machine-checked correctness proof for Pastry" (TLAPS).
- P. Maymounkov, D. Mazières, "Kademlia: A peer-to-peer information system based on the XOR metric", 2002.

## 8. Private corrected-fork refinement

Baseline: private `raft-rs` at `bb315f505aba78e57fd9a8a30109a11c5087895d`.
Work branch: `work/libp2p-kad-log-refinement`. Upstream:
[`libp2p/rust-libp2p` at `4c08378612b6d410a22d141a0fe9df3e114b8755`](https://github.com/libp2p/rust-libp2p/tree/4c08378612b6d410a22d141a0fe9df3e114b8755/protocols/kad),
crate `libp2p-kad` 0.49.0.

The immutable checkout in `third_party/rust-libp2p` retains the original counterexamples.
`third_party/libp2p-kad-correctness.patch` is the complete production-source correction;
`third_party/libp2p-kad-corrected.lock` binds it to the base commit and its SHA-256.
The corrected checkout and generated integration crates are ignored build artifacts, not a second
untracked source of truth. `integration/prepare.py` checks the original checkout and the patch hash
before constructing the two whole-crate witnesses. Their dependencies use the tracked integration
`Cargo.lock` and `--locked`.

### Bug findings log

These are the concrete failure cases investigated in the work committed as
[`09b1ea65`](https://github.com/ZhangZihao270/ghost-log-refinement/commit/09b1ea65),
not merely a list of changes made to obtain a proof. Zihao's earlier `9231885b` contributed the survey
and historical issue inventory; the witnesses and corrections below were added in this work.
Finding IDs group related contract failures; they are not a count of distinct vulnerabilities or CVEs.

**Status shared by KAD-01 through KAD-10:**

- **Affected revision:** immutable upstream `4c08378612b6d410a22d141a0fe9df3e114b8755`.
  The public-status check on 2026-10-05 resolved public `master` to that exact commit, so these
  observations still apply to public `master` at that check.
- **Private correction:** included in `09b1ea65` and the hash-checked patch named above.
  This work has not submitted these findings or fixes as public upstream issues/PRs.
- **Novelty:** targeted searches of public issues, PRs and relevant discussions found no exact
  matching defect report for KAD-01 through KAD-09. KAD-10's novelty was not separately assessed.
  This is not an exhaustive novelty result. Related prior discussions are identified explicitly;
  “unfixed” does not mean “previously unknown.”
- **Evidence boundary:** the witnesses call the actual original/corrected crate implementations.
  RPC witnesses inject authenticated-peer/connection events at the Swarm boundary after real
  codec/handler conversion; they are not deployed-network attacks. Maintenance witnesses install
  actual collected snapshots as running job state to select an interleaving deterministically.
  KAD-08 uses synthetic hash geometry. KAD-10 distinguishes an upstream return-value/cache defect
  from the payload-loss regression introduced by our initial correction.

Source locations below are relative to upstream `protocols/kad/src/`. The original witness asserts
the observed bad outcome, while the corrected witness asserts the revised outcome; therefore both
witness programs should exit successfully. Successful execution of the original witness does not
mean the defect is absent.

#### KAD-01 — Responses are not bound to the requested key, value and RPC kind

- **Source:** `behaviour.rs` response handling and `handler.rs` response conversion.
  **Witness:** [rpc.rs][kad-rpc-witness], default mode.
- **Failure:** issue a GET for A, then deliver a GET response containing a record for B. Upstream
  emits `FoundRecord` despite `matching_key=false`. For PUT quorum-one, an acknowledgement with
  the wrong key, wrong value, or both still produces success. A `FIND_NODE` response to a pending
  GET is counted as `success=1 failure=0`.
- **Impact:** the application receives an unrelated GET result, or a PUT succeeds on an
  acknowledgement that does not match its request. This is response-correlation failure, not
  evidence of remote durable storage or a cryptographic-authentication bypass.
- **Private fix / observed result:** check active request kind and GET key or PUT key/value before
  consuming the response; wrong-key GET emits no record, mismatched PUT does not satisfy quorum,
  and wrong-kind GET records `success=0 failure=1`.
- **Prior public context:** [open #6217](https://github.com/libp2p/rust-libp2p/issues/6217) concerns
  PUT response wire shape, not this validation failure. The expectation that echoed PUT values
  match was already discussed in [#1144's review](https://github.com/libp2p/rust-libp2p/pull/1144#discussion_r287119797).
  We do not claim that expectation itself is new.

#### KAD-02 — A reply from an earlier query phase is accepted by its successor

- **Source:** `query.rs` continuation/identity handling, `handler.rs`, and `behaviour.rs`.
  **Witness:** [rpc.rs][kad-rpc-witness], `BOOTSTRAP previous_phase_response_accepted`.
- **Failure:** start bootstrap with an RPC outstanding; call the public query `finish()`; poll the
  continuation; deliver the old phase's reply. The reused public query ID lets the reply update the
  new phase: `previous_phase_response_accepted=true`.
- **Impact:** a completed phase's response is attributed to a different active phase. The witness
  uses the public finish/continuation path; it does not assert unsafe normal iterator completion.
- **Private fix / observed result:** retain the public ID but issue a fresh internal generation for
  every phase and carry it through handler contexts. The old reply is rejected. The normal two-phase
  PUT witness still retains its public ID and succeeds on a matching store-phase acknowledgement.
- **Prior public context:** [merged #4971](https://github.com/libp2p/rust-libp2p/pull/4971) fixes
  concurrent RPC bookkeeping under a shared query ID, not late cross-phase acceptance.
  [Merged #1567](https://github.com/libp2p/rust-libp2p/pull/1567) deliberately retained public IDs
  across phases; public ID stability itself is not the defect.

#### KAD-03 — Duplicate custom destinations inflate the PUT quorum denominator

- **Source:** `behaviour.rs::put_record_to` and the deduplicating fixed-peer iterator.
  **Witnesses:** [rpc.rs][kad-rpc-witness] and [records_behaviour.rs][kad-record-behaviour-witness].
- **Failure:** call `put_record_to` with `[P, P]` and `Quorum::All`. Upstream computes `required=2`
  from two input entries, but contacts the one distinct peer once. Even its matching acknowledgement
  leaves `quorum_all_succeeded=false`.
- **Impact:** an otherwise successful write to every distinct requested destination cannot satisfy
  the requested quorum.
- **Private fix / observed result:** deduplicate destinations before computing quorum and reuse that
  buffer for the iterator. The witness has `required=1` and `quorum_all_succeeded=true`.
  Ordinary replication-factor quorum semantics are intentionally unchanged.

#### KAD-04 — Maintenance acts on obsolete record/provider snapshots

- **Source:** `jobs.rs`, `PutRecordJob` and `AddProviderJob`.
  **Witness:** [records_jobs.rs][kad-job-witness], reached by `--records`.
- **Failure A:** collect an expiring record snapshot, replace the stored record at the same key with
  a fresh value, then poll the old snapshot at expiry. Upstream removes the replacement:
  `RECORD_JOB stale_expired_snapshot: replacement_survives=false`. The corresponding provider
  replacement is also deleted.
- **Failure B:** remove the local provider after its snapshot is collected. The queued job still
  emits it: `PROVIDER_JOB stopped_after_snapshot: emitted=true`.
- **Failure C:** replace provider addresses after collection. The old snapshot is still emitted:
  `PROVIDER_JOB replaced_addresses: stale_emitted=true`.
- **Impact:** fresh local data can be deleted; pending local publication can outlive a stop or a
  replacement. The stop case is not a claim that already-sent remote advertisements can be revoked.
- **Private fix / observed result:** compare the full current entry before emission or removal,
  including provider expiry and addresses. Replacements survive; stopped/stale provider snapshots
  are not emitted.
- **Prior public context:** [open #4817](https://github.com/libp2p/rust-libp2p/issues/4817) discusses
  snapshot allocation; [merged #5980](https://github.com/libp2p/rust-libp2p/pull/5980) discusses
  provider garbage collection. Neither reviewed discussion reports these replacement/stop sequences.

#### KAD-05 — Wire TTL conversion loses finite lifetime information

- **Source:** `protocol.rs::record_to_proto` / `record_from_proto`.
  **Witness:** [records_protocol.rs][kad-wire-witness], reached by `--records`.
- **Failure A:** encode a record with about 800 ms of remaining lifetime. Flooring to whole seconds
  produces `ttl=0`, whose decoded meaning is unbounded: `finite=false`.
- **Failure B:** encode a lifetime greater than `u32::MAX` seconds. The unchecked narrowing wraps;
  the recorded large-lifetime witness encoded `ttl=8` instead of saturating.
- **Impact:** a finite record can become unbounded on decode, or a very long lifetime can become
  short. Actual subsequent retention also depends on the receiver's local TTL policy.
- **Private fix / observed result:** ceil finite TTLs to seconds and saturate at `u32::MAX`.
  The subsecond witness produces `ttl=1 finite=true`; the large witness produces `4294967295`.
  Only an unbounded lifetime encodes zero.
- **Prior public context:** [merged #1492](https://github.com/libp2p/rust-libp2p/pull/1492) fixed a
  different overflow in distance-based right shifting. TTL is a Rust-specific wire extension
  introduced by [#1189](https://github.com/libp2p/rust-libp2p/pull/1189); this finding concerns its
  lifetime-preservation semantics, not a claimed shared TTL contract across all implementations.

#### KAD-06 — Disabling local TTL erases a received finite expiry

- **Source:** `behaviour.rs::record_received`.
  **Witness:** [records_witness.rs][kad-record-witness], `RECORD_INBOUND` in `--records`.
- **Failure:** configure `record_ttl=None`, use unfiltered storage, and receive a record expiring in
  60 seconds. Upstream stores it but changes the deadline to unbounded:
  `filtered=false ack=true stored=true ... finite=false`.
- **Impact:** “no additional local TTL cap” becomes “discard the sender's finite expiry.”
  This is distinct from the wire-rounding error in KAD-05.
- **Private fix / observed result:** preserve the inbound deadline when there is no local cap;
  otherwise use the earlier deadline. The same witness stores `finite=true`.
  Filtered records remain offered to the application rather than automatically stored.

#### KAD-07 — Local provider registration succeeds without retaining publication intent

- **Source:** `record/store/memory.rs::add_provider` and `behaviour.rs::start_providing`.
  **Witness:** [records_witness.rs][kad-record-witness], `PROVIDER_SATURATION` in `--records`.
- **Failure:** set per-key provider capacity to one, fill it with a remote provider, then call
  `start_providing` locally. Upstream returns success while retaining no local provider entry:
  `started=true local_intent_retained=false`.
- **Impact:** the caller believes local publication was registered, but the `provided` index has
  no corresponding entry for subsequent republication.
- **Private fix / observed result:** return `MaxProvidersPerKey` for a new local provider that
  cannot be retained. The witness gets `started=false`; existing remote entries are not evicted.
- **Prior public context / qualification:** [merged #5536](https://github.com/libp2p/rust-libp2p/pull/5536)
  deliberately keeps old providers and drops newcomers. That policy is known and remains intact
  for remote announcements. The finding is the local success/intent mismatch, not newcomer dropping
  in general; upstream agreement on that API interpretation has not been obtained.

#### KAD-08 — Nearest enumeration visits bucket zero twice

- **Source:** `kbucket.rs::ClosestBucketsIter`.
  **Witness:** [routing_source.rs][kad-routing-witness], reached by `--routing`.
- **Failure:** install a key at XOR distance one and enumerate toward it. Upstream visits bucket zero
  twice, produces a 257-entry bucket schedule, and returns that key twice:
  `routing-distance-one count=2 bucket0_visits=2`.
- **Impact:** the nearest-peer enumeration violates uniqueness.
- **Private fix / observed result:** handle a bucket-zero starting point without revisiting it.
  The schedule has 256 entries and the witness prints `count=1 bucket0_visits=1`.
- **Reachability qualification:** this uses synthetic `KeyBytes` hash geometry, not a found pair of
  naturally SHA-256-hashed peer IDs at distance one. A practical network trigger was not established.

#### KAD-09 — Replacing an address can introduce duplicates

- **Source:** `addresses.rs::Addresses::replace`.
  **Witness:** [routing_addresses_source.rs][kad-address-witness], reached by `--routing`.
- **Failure:** start with `[A, B]`, then replace A with the already-present B. Upstream returns success
  but leaves `[B, B]`.
- **Impact:** address-set uniqueness is lost. The witness also observes changed last-address removal
  semantics: removing B reports success while another B remains.
- **Private fix / observed result:** remove A when B already exists, leaving `[B]`; the existing rule
  prohibiting removal of the last address then applies.
- **Prior public context:** [merged #4816](https://github.com/libp2p/rust-libp2p/pull/4816) corrected
  `Addresses::remove` for an absent address, a different failure from replacement introducing duplicates.

#### KAD-10 — Disjoint callback result and cache ignore an accepting nonowner

- **Source:** `query/peers/closest/disjoint.rs::on_success` / `on_failure`.
  **Witness:** [disjoint_source.rs][kad-disjoint-witness], `--disjoint-traces`.
- **Failure:** use `k=1`, two paths and seeds A/B. A discovers nearer C on its owning path. The other
  path finishes on A while the first still waits for B/C. B's owner is now finished, but the nonowner
  still accepts B's callback. Upstream updates that child yet returns `success:false` or
  `failure:false`, and leaves the shared response cache at `W` (waiting).
- **Observed original/corrected comparison:** the success trace changes the nonowner states to
  `[W,S,S]` in both variants, but only the corrected version returns true and caches `S`.
  The failure trace changes them to `[W,S,F]`; only the corrected version returns true and caches `F`.
- **Private fix:** return the disjunction of actual child acceptances and cache the first accepted
  outcome once. Continue passing referrals only to the owner.
- **Attribution boundary:** untouched upstream still delivers the matching GET payload in the
  [RPC witness][kad-rpc-witness]. Dropping that payload occurred only after our first acceptance
  guard trusted the incorrect boolean; that regression is recorded separately below.
  The public issue search above did not separately establish novelty for this iterator API case.

#### Reproducing the logged findings

First run the integrated gate in “Fidelity boundary and reproduction” below; it builds both variants
and runs KAD-01 through KAD-09 and the whole-behaviour disjoint payload check. The individual commands
are then available from the repository root:

```bash
base=scripts/bench/libp2p-kad/target
for variant in integration integration-fixed; do
    exe="$base/$variant/target/debug/kad-integration-witness"
    "$exe"             # RPC binding, phases, custom quorum, disjoint payload
    "$exe" --records   # TTL, maintenance, inbound expiry, provider capacity
    "$exe" --routing   # bucket-zero and address uniqueness
    printf '%s\n' \
      '1:2:2,3|n:0:5|n:0:5|n:0:5|s:2:1|n:0:5|n:0:5|s:3:-|r' \
      '1:2:2,3|n:0:5|n:0:5|n:0:5|s:2:1|n:0:5|n:0:5|f:3|r' \
      | "$exe" --disjoint-traces
done
```

The last two inputs are KAD-10's success/failure traces, using fixture ranks C=1, A=2, B=3.
Their penultimate snapshots expose the callback boolean and shared cached response described above.
The lifecycle differential gate also retains these traces against the corrected source.

#### Historical findings and mistakes in our own work — not new upstream bugs

- **HIST-01: #4932.** Already fixed upstream; originally catalogued in Zihao's survey. Our historical
  parent/fix witness reproduces its progress/capacity difference, not unsafe normal completion.
- **OWN-01: disjoint payload loss after adding the response guard.** KAD-10's false callback result
  made our initial corrected `Behaviour` discard a valid GET record accepted by a nonowner path.
  The intermediate fork printed `matching_record_delivered=false`; untouched upstream and the final
  corrected fork print `true`. This was our regression, fixed before `09b1ea65`, not a claim that
  original upstream discarded that payload.
- **OWN-02: requiring identical source/received record expiry.** Our initial retrieval composition
  used full-record equality across TTL encoding and receipt. Relative TTL rebasing invalidates that
  premise for ordinary finite records. The correction relates content separately from per-peer
  send/receive clocks and permits distinct repair deadlines. This was a specification/composition
  mistake, not an upstream defect.
- **Additional corrective boundaries, not independently reproduced findings:** fail-stop query-ID
  allocation avoids wraparound reuse; maintenance separates outgoing default publication expiry
  from an originally unbounded stored record. They are covered by the corrected contracts, but are
  not counted here as additional original-source executable counterexamples.
- **Not bugs claimed by this work:** a PUT ACK is not proof of storage, a provider advertisement
  completion is not remote confirmation, and local `stop_providing` cannot revoke messages already
  received by other nodes.

[kad-rpc-witness]: ../../../../scripts/bench/libp2p-kad/integration/rpc.rs
[kad-record-behaviour-witness]: ../../../../scripts/bench/libp2p-kad/integration/records_behaviour.rs
[kad-job-witness]: ../../../../scripts/bench/libp2p-kad/integration/records_jobs.rs
[kad-wire-witness]: ../../../../scripts/bench/libp2p-kad/integration/records_protocol.rs
[kad-record-witness]: ../../../../scripts/bench/libp2p-kad/integration/records_witness.rs
[kad-routing-witness]: ../../../../scripts/bench/libp2p-kad/integration/routing_source.rs
[kad-address-witness]: ../../../../scripts/bench/libp2p-kad/integration/routing_addresses_source.rs
[kad-disjoint-witness]: ../../../../scripts/bench/libp2p-kad/integration/disjoint_source.rs

### Local contracts

The Verus ports are in `src/ports/libp2p_kad/`. These are explicit ports with ghost instrumentation,
not a proof of every line of the production crate or a mechanically proved source translation.
They use the same code-to-write-log-to-model structure as the private raft case study.

| Area | Concrete obligations |
|---|---|
| `model.rs`, `ghost_log.rs`, `closest.rs`, `ordered.rs` | Constructor truncation before sorted deduplication; full-width stable distance identities; dynamic discovery; success, failure, timeout and late callbacks; progress/stalled decisions; exact waiting accounting; no repeated contact; normal completion versus cancellation; ordered successful result extraction |
| `fixed.rs` | Deduplicated finite backlog, cursor/contact correspondence, capacity and timeout accounting, accepted callbacks, completion and successful result membership |
| `disjoint.rs` | Round-robin child scheduling, one owner per contacted peer, cached outcomes, owner-only referrals, actual child-delivery certificates, aggregate callback acceptance, and the sorted deduplicated union of child results |
| `correlation.rs`, `phases.rs`, `responses.rs` | Fresh internal phase generations with stable public query identity; request kind/key/value correlation; stale-token rejection; exact finish/timeout phase transitions; distinct accepted PUT acknowledgements coupled to actual successful fixed-iterator callbacks |
| `routing*.rs` | Full 256-bit XOR geometry and bucket indexing; resident uniqueness/capacity and connected partition; pending admission, cancellation, application and replacement; lazy maintenance; nearest enumeration; address-set replacement; the concrete population estimator |
| `records.rs`, `records_store.rs` | Custom-destination deduplication and quorum accounting; inbound filtering and publisher handling; bounded record/provider storage; local-provider index coherence; local provider saturation and remote drop semantics; exact accepted store transitions |
| `records_time.rs`, `records_expiry.rs`, `records_jobs.rs` | Local expiry, finite wire TTL encoding/decoding, distance-based TTL policy, one-way provider dispatch accounting, maintenance scheduling, snapshot revalidation, stopped providers and replacement/expiry races |

The closest-iterator replay logs the actual write order. A timeout updates the waiting count before
the peer state; contact updates the peer state before the count. Only a closed segment must satisfy
the atomic action, so an intermediate counter/state mismatch is allowed. Dynamic insertions preserve
old identities and states rather than treating a shifted rank as the same peer.

Normal completion requires a resolved prefix containing `k` successes, or exhaustion of all known
candidates. Cancellation is a separate action. Public child cancellation can still advance the outer
query phase according to the source lifecycle; it is not a normal-completion certificate.
Disjoint results are the source's untruncated union, not an invented global `k`-element truncation.
The callback boolean is the disjunction of *actual* child acceptances, including a nonowner child
when the owner has already finished.

The routing population function retains its source semantics: it scans selected set-bit buckets,
filters the first selected bucket, sums later selected buckets, excludes bucket zero, and does not
apply pending replacements. It is an estimator, **not** an exact count of all closer peers.
The TTL policy first floors a duration to whole seconds, then performs the checked right shift.
The source's `usize`-to-`u32` exponent narrowing is retained, including wrap; monotonicity is stated
only before that narrowing wraps.

Quorum means distinct accepted acknowledgements, not evidence that the remote peer stored anything.
Provider advertisement completion means local dispatch through the source's one-way path, not remote
receipt or provider availability. Application-filtered inbound records are not silently promoted to
accepted store writes.

### Production correction changelog

These changes are applied only to the private corrected fork:

1. Allocate a fresh internal generation for every query phase while preserving the public query ID.
   Counter exhaustion fails rather than reusing a live or historical identity.
2. Carry phase identity through handler request contexts. Before consuming a response, check its
   active phase, kind, GET key, and PUT key/value. Reject stale or mismatched responses.
3. Gate discovered addresses, record/provider payloads and PUT votes on actual iterator acceptance.
   In disjoint mode, return acceptance from any accepting child and cache the first accepted outcome
   once; only the owner receives referrals. A finished owner must not discard a valid nonowner reply.
4. Sort/deduplicate custom PUT destinations before computing the quorum denominator, then reuse that
   destination buffer.
5. Preserve a finite inbound deadline when local TTL is unbounded.
6. Emit routing bucket zero once during nearest enumeration, not twice.
7. Replacing address A with an already-present B removes A without duplicating B.
8. Encode finite TTL using ceiling seconds, clamped to `u32::MAX`; only an unbounded TTL encodes zero.
9. Revalidate the complete current record/provider snapshot before maintenance emits or removes it.
   A stopped provider or replaced record invalidates stale work. Keep a publication deadline separate
   from the original stored expiry so an expired outgoing default does not delete unbounded storage.
10. Reject local-provider insertion into a saturated per-key list with `MaxProvidersPerKey`, without
    evicting remote providers or creating an empty zero-capacity entry. Preserve existing-local update
    and remote accepted-but-dropped behavior.

The existing provider integration test now waits for its matching terminal `StartProviding` event,
rather than treating the first unrelated `ModeChanged` event as completion.

The disjoint payload regression was exercised through the actual codec, handler and `Behaviour`:
with a finished owning path and another path still awaiting the same peer, the guarded pre-fix fork
discarded a matching GET record; the corrected fork delivers it. Immutable-upstream witnesses retain
the other original failures instead of silently testing only the corrected implementation.

### Conditional distributed composition

`composition_lookup.rs` proves exact global nearest results for a normally completed actual lookup
log under a **finite, stable, live ordered peer universe**, truthful complete responses, timely
delivery, and `k_navigable`. The latter is an explicit cut property: every seed-containing known set
that still misses a globally nearest peer has an outgoing referral from its locally nearest prefix.
Connectivity, bucket capacity, and random hashes alone do not establish it.

`composition_progress.rs` counts contacts and responses from the actual ghost log: at most `N`
contacts, no more successful callbacks than contacts, and at most `2N + 1` closed segments. Its
bounded-progress premise requires every `B`-step unfinished host window to advance that semantic log.
Stuttering polls are included. Under this premise, completion takes at most `B(2N + 1)` host steps;
combining it with the lookup premises gives the exact global result. This is stronger than weak
fairness and is **not** a proof of scheduler/network fairness from the Swarm.

`composition_storage.rs` composes actual lookup logs and actual replica store traces:

- **Retrieval:** nearest-replica overlap, a source record live at send time, honest complete reply
  delivery, and application acceptance of the delivered value imply a corresponding accepted stream
  result. Content equality is key/payload/publisher equality, **not expiry equality**.
- **Wire time:** a per-peer send/receive clock and the real TTL transform relate source and delivered
  records. Finite deadlines remain finite and live at receipt, but may be rebased by transit and
  ceiling rounding. The bound allows `max(source expiry, send time) + transit + one second`;
  unbounded remains unbounded. Representability is an explicit premise.
- **Repair:** finite coverage by actual accepted store writes yields content convergence on lookup
  destinations while preserving unrelated records, provider state and store limits. Destination
  deadlines may differ; each accepted winner write must remain live through the stated interval.
  Non-destination replicas are framed by empty repair logs.

The executable composition smoke uses the real TTL functions, a finite source deadline rebased on
receipt, conflicting records, content-based winner selection, and different receiver-clamped repair
deadlines. Neither an ACK nor an assumed final state substitutes for the accepted-write trace.

These theorems do not establish automatic conflict resolution, durable replication, linearizability,
unconditional recovery under churn, Byzantine discovery, provider availability, or eventual repair
without the stated application/environment actions.

### Fidelity boundary and reproduction

- Ordered maps and stores use explicit vector representations in the ports. The full 256-bit XOR
  ordering is covered, but hashing, `PeerId`, raw record-key identity and address decoding remain at
  the boundary. Participating raw identities must inject into the modeled identities; provider
  addresses use a lossless canonical byte encoding.
- Time uses `u64` nanosecond ticks and explicit representability conditions. Source adapters use real
  `Instant`/`Duration`, hashing, peer IDs, codec messages and handler/behaviour paths.
- Entry-time cached capacity decisions and concrete branch/write order are retained. A poll may
  expire peers and still return the entry-time capacity result.
- Ghost logs erase. The standalone ports are verification artifacts, not production replacements.
  Finite differential traces support source fidelity; they do not themselves prove translation
  equivalence, hash injectivity, arbitrary network behavior, or the external runtime.
- No `assume`, `admit`, `external_body`, or `--no-verify` escape is used in the proof modules or gate.
  Verus, SMT and vstd remain the trusted verification base.

The retained historical witness executes the actual parent and fix sources for
[#4932](https://github.com/libp2p/rust-libp2p/pull/4932):
parent `c1925e5e612bd609e57d6ac50a7b28cf16a1aa2c`,
fix `d8d548250092752958a96ae7fd83b8ab553839be`.
For `[near, far]`, the parent spuriously enters `Stalled`, admitting two waiting requests where the
fix/current code admit one. It uses current dependency/key types, not the historical dependency graph.
This is a progress/capacity counterexample, **not unsafe normal completion**.

With Verus `0.2026.08.02.b677dd5` and its Rust `1.97.1` toolchain:

```bash
VERUS=/path/to/verus bash scripts/verify_libp2p_kad.sh
```

The gate verifies and compiles all ports; runs executable phase, response, lookup-progress, record,
expiry and storage-composition smokes; builds both whole-source variants with locked dependencies;
executes original/corrected witnesses and the corrected crate's existing tests; compares lifecycle,
routing and TTL traces; and requires three isolated semantic mutants to fail logical obligations.
The mutants ignore a nearer waiting peer, lose timeout accounting, or certify cancellation as normal
completion. Temporary mutant sources are removed automatically.

Python 3, Cargo, Git and access to pinned dependencies are required. Generated crates, source
checkouts and Cargo/Verus outputs stay in ignored directories. This is not a whole-repository or
deployed-network verification.

### Observed integrated gate

The complete command above passed:

- **Verus: 456 verified, 0 errors**, with compiled executable smokes. Four `inconsistent_fields`
  warnings concern enum-field projection syntax; the proof does not use the unavailable projections.
- **75 corrected whole-crate tests passed**, with zero failures or ignored tests.
- Both whole-source variants ran the codec/handler/behaviour, routing, and record/provider witnesses.
  Original counterexamples remain observable; corrected witnesses satisfy the revised contracts.
- **68,228 scan snapshots** matched poll/result rank, all peer states/deadlines, waiting count,
  finished flag and progress mode.
- Every lifecycle trace below matched every recorded state/result observation. Closest and fixed
  compare with the immutable source; disjoint and routing compare with the corrected source.

| Differential surface | Complete traces | Exact observations |
|---|---:|---:|
| Closest lifecycle | 1,348 | 119,080 |
| Fixed lifecycle | 520 | 45,940 |
| Disjoint lifecycle | 743 | 69,619 |
| Bucket lifecycle | 705 | 71,432 |
| Full-width geometry, nearest order and population | 408 | 408 |
| Distance-based expiry policy | 64 | 64 |

The global-progress smoke completed a real multi-hop port lookup with exact nearest results `[5,10]`,
seven contacts, six accepted responses, fourteen polls, twenty host steps, six waits, and four
rank-shifting callbacks. Record/provider and finite-TTL retrieval/repair composition smokes passed.
All three semantic negative controls were rejected by logical proof obligations, not parsing errors.

