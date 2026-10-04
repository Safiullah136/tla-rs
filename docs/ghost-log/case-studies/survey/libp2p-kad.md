# rust-libp2p Kademlia (`libp2p-kad`) as a case-study candidate

Survey date: 2026-10-04. Prompted by Shuai's suggestion that libp2p's DHT is "usually hard to get right,
especially the failure recovery part". Scored against the fixed criteria of `../selection.md` §1.
**Work status:** the scoped closest-peer scan now has an executable Verus port and a ghost-log
refinement proof; §8 records its exact scope. The rest of this document is the original broader
case-study assessment, not a claim that the whole DHT has been proved.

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
  properties, but with a weaker headline property than Raft. The scan pilot in §8 now verifies the
  normal-completion guard and reproduces #4932's distinct progress bug. The latter must not be
  presented as a verifier-discovered termination-safety defect.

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
- R2 Admission: a peer enters the table only after the handler confirmed it speaks the Kademlia protocol on an established connection, and only with at least one address (`connection_updated`, on `ProtocolConfirmed`). Issue #1611 was a violation.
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
- P1 A `PutRecord` succeeds only if at least `quorum` distinct peers acknowledged; the success set contains only acknowledging peers.
- P2 A stored record's expiry never exceeds the configured TTL and decreases with the number of closer nodes beyond `k` (`record_received`; PR #1492 fixed an overflow here); an expired record is never served and is removed on access.
- P3 A node returns as providers only peers that announced that key and whose records have not expired; cache candidates are peers that responded without the record and are closer than the first peer that had it.

**What is not a safety property.** That a lookup finds the key's `k` closest live nodes, that the table is
refilled after churn, that bootstrap populates every non-empty bucket, that records survive node failures.
These are what "the DHT works" means in practice, and they are out of scope.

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

## 8. Active scan proof on the private branch

Baseline: private `raft-rs` at `bb315f505aba78e57fd9a8a30109a11c5087895d`.
Work branch: `work/libp2p-kad-log-refinement`. Upstream:
[`libp2p/rust-libp2p` at `4c08378612b6d410a22d141a0fe9df3e114b8755`](https://github.com/libp2p/rust-libp2p/blob/4c08378612b6d410a22d141a0fe9df3e114b8755/protocols/kad/src/query/peers/closest.rs).
`third_party/libp2p-kad.lock` records the commit and SHA-256 of `closest.rs`;
`scripts/fetch_libp2p_kad.sh` materialises it without resetting an existing checkout.

### What is proved

`src/ports/libp2p_kad/` contains three separate layers:

| File | Obligation |
|---|---|
| `model.rs` | Atomic `Timeout`, `Contact`, `Complete`, and `Cancel` transitions; exact waiting-count invariant; resolved-prefix completion condition; preservation of non-`NotContacted` status |
| `ghost_log.rs` | Replay actual `Peer`, `Waiting`, and `Finished` writes; require each closed segment to satisfy its model action; prove the complete sequence of closed segments is an invariant-preserving model behavior |
| `closest.rs` | Port `ClosestPeersIter::next` (upstream lines 304–382), `finish` (385–387), and the capacity decision (414–422); discharge each segment's guard from the concrete scan path and maintain `state() == replay(initial, log)` |

This is a proof from **any well-formed input snapshot**, not a proof that upstream constructors and
callbacks establish the snapshot. The executable adapter computes the waiting count; Verus checks its
loop, all scan bounds/arithmetic, loop termination, and the ghost instrumentation. There are no
`assume`, `admit`, `external_body`, or `--no-verify` escapes in these proof modules or their gate.
The SMT/Verus/vstd trusted base remains the same as for the other case studies.

An upstream call can time out several peers before returning. Each timeout logs the waiting-count
write followed by the peer-state write, then closes a `Timeout` segment. Contact logs the opposite
write order, exactly as upstream does. Only the closed segment must be a valid atomic transition:
the intermediate counter/state mismatch is permitted. Completion and cancellation log the actual
finished flag write under different action labels. Calls that only return waiting/capacity, and calls
on an already-finished snapshot, stutter unless they first performed timeout transitions.

For **normal completion**, either a resolved prefix contains at least `k` successful peers, or all
known candidates are resolved. Thus a nearer `Waiting` or `NotContacted` candidate cannot be skipped.
This does not assert that `k` live peers exist, that all network-nearest peers were discovered, or that
every lookup eventually completes.

### Port fidelity and assumptions

- The ordered `BTreeMap<Distance, Peer>` values become a rank-indexed `Vec<PeerState>`. Map iteration
  order is the abstraction boundary. The port does not implement SHA-256, XOR distance, `PeerId`,
  insertion, or borrow lifetimes; output ranks stand for the corresponding original `PeerId`.
- `Instant`/`Duration` become `u64` ticks. The port requires representable `now + peer_timeout`; the
  upstream witness uses checked host-`Instant` conversions. Time monotonicity or fairness is not needed
  for this local safety theorem.
- `k` and `α` must be positive. The snapshot adapter is new verification/harness code, **not** a
  translation of `with_config`. It permits snapshots with more waiting peers than the current capacity.
- Statement/branch ordering, the `Some`/`None` result counter, and the **entry-time cached**
  `at_capacity` decision are retained. Expiring a peer may therefore return `AtCapacity` with zero
  waiting peers; silently recomputing capacity would change upstream behavior.
- Ghost fields and operations erase. `next` performs no runtime log allocation or snapshot copying.
  The standalone port is not installed as a replacement for the production `libp2p-kad` crate.

The source-inclusion harness in `scripts/bench/libp2p-kad/` executes the unmodified pinned iterator
with real `PeerId`, key hashing, XOR distances, and time types. Deterministic callback scenarios cover
nearer pending/uncontacted peers, timeout plus late success, both orderings of `k` and `α` in stalled
mode, cancellation, ordered successful results, and exhaustion. A snapshot adapter compares the
port and upstream scan field-for-field; it is fidelity evidence, not a reachability proof.

The historical witness executes the actual parent and fix sources for
[#4932](https://github.com/libp2p/rust-libp2p/pull/4932):
parent `c1925e5e612bd609e57d6ac50a7b28cf16a1aa2c`,
fix `d8d548250092752958a96ae7fd83b8ab553839be`.
For a response `[near, far]`, the parent spuriously enters `Stalled`, allowing two waiting requests
where the fix and current code allow one. It uses current real key/dependency types, not the entire
historical dependency graph. This witness **does not demonstrate unsafe normal completion**.

### Reproduction

With Verus `0.2026.08.02.b677dd5` and its Rust `1.97.1` toolchain installed:

```bash
VERUS=/path/to/verus bash scripts/verify_libp2p_kad.sh
```

The command fetches/checks the pin, verifies and compiles the scan, runs its executable smoke,
runs the upstream witnesses and bounded differential checks, then requires three isolated semantic
mutants to fail proof obligations. Temporary mutants are removed automatically; generated upstream
sources and Cargo artifacts are confined to ignored directories. Python 3, Cargo, Git and access to
the pinned upstream/dependencies are required; no network daemon is launched.

Observed integrated gate on 2026-10-04:

- Verus: **26 verified, 0 errors**, with compilation and an executed timeout/contact/completion smoke.
- Upstream: all deterministic callback scenarios above passed, including authentic parent/fix #4932.
- Differential: **68,228 snapshots** matched exactly on poll/output rank, every peer state/deadline,
  waiting count, finished flag and mode. Exhaustive snapshots of zero through four peers use seven
  peer states (including deadlines before/at/after `now`), four `(k, α)` pairs, all three modes, and
  zero/nonzero timeout; larger deterministic cases reach 64 peers.
- Negative controls: each of ignoring nearer waiting, dropping the timeout decrement, and treating
  cancellation as normal completion was rejected by a logical Verus obligation, not a parse error.
- One unused-import warning comes from the unmodified upstream `record/store.rs` included by the
  witness crate. No whole-repository verification or network-level integration was run.

### Remaining proof boundary

This is **not yet a proof of the complete closest-peer iterator or the DHT**. The unproved code-to-log
boundaries are `with_config`, discovery and progress updates in `on_success`, late-success/failure
callbacks, `into_result`, the disjoint iterator, query/behaviour integration, routing-table admission
and eviction, records/providers, and the Swarm/handler. Upstream callback witnesses do not discharge
those proof obligations. Extending the log through `on_success` is the next substantive boundary:
it changes both the candidate universe and progress mode, so stable ranks cannot simply be reused
across insertion without a proved identity/order mapping.
