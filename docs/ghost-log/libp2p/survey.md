# rust-libp2p Kademlia (`libp2p-kad`) as a case-study candidate

Survey date: 2026-10-04. Prompted by Shuai's suggestion that libp2p's DHT is "usually hard to get right,
especially the failure recovery part". Scored against the fixed criteria of `../case-studies/selection.md` §1.
**Status:** this is the selection survey, kept as written on 2026-10-04 before any proof. What came
after lives next to it: the first proof, on a corrected fork, in `first-cut.md`; the ten findings in
`findings.md`; the plan in `roadmap.md`. Where the text below mentions later work, it points to
`first-cut.md`.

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
  properties, but with a weaker headline property than Raft. The first cut (`first-cut.md`) covers the lookup lifecycle,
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
| 7 | Bug story | **Partial for the present proof.** §4: progress classification (#4932, #4934), admission (#1611), panics (#1291, #1437, #1491, #1492, #2092), two open issues to explain (#5418, #5981). `first-cut.md` reproduces #4932, but the scan theorem does not cover the defective `on_success` heuristic. |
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
  heuristic; the concrete #4932 witness in `first-cut.md` demonstrates spurious `Stalled`, **not** an L2 violation.
- L3 Result: the result is exactly the `k` closest peers among those that responded, in distance order; failed and unresponsive peers are never in it.

**Records and providers.**
- P1 A corrected-fork `PutRecord` success requires distinct accepted callbacks with matching phase, response kind, key and value. Ordinary quorum uses the configured replication factor; custom quorum uses distinct destinations. Acknowledgement is not application acceptance or storage.
- P2 Serving checks expiry and removes expired records on access. Inbound finite expiry is clamped rather than erased by a disabled local TTL. Relative wire TTL rounds up to seconds; transit and rounding can extend a deadline, so a hard sender-deadline/no-resurrection theorem would be false.
- P3 Provider entries express announcements/local intent, not content availability. Returned entries are filtered for expiry. Missing-record cache candidates are the bounded nearest peers that returned no record; they need not be closer than the first record holder. Conflict selection and repair are application responsibilities.

**Unconditional guarantees not supplied.** Arbitrary churn/connectivity does not guarantee globally
nearest discovery, bucket refill, refresh-target coverage, or replica survival. The first cut's global lookup,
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
  `../case-studies/selection.md`): Timely has a stronger spec source (the authors' Isabelle and TLAPS proofs) and a
  cleaner global property; libp2p-kad has stronger industrial impact and a better bug story, but a weaker
  property. Do not add it as a sixth study.
- **Pilot direction.** Start with the closest-peer scan and its normal-completion condition, then
  extend the code-to-log coupling through discovery and callbacks before claiming a complete iterator
  proof. The original suggestion to use #4932 as a termination-safety negative control was too strong:
  the authentic historical witness in `first-cut.md` establishes a progress/capacity regression, not early finish.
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
