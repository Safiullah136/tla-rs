# The first cut: a proof on a corrected fork (Shuai, 2026-10-04)

> **Code location (2026-10-15).** The first cut's code (`src/ports/libp2p_kad/`, Shuai's rewrite of the lookup,
> store and routing components) and its harness (`scripts/verify_libp2p_kad.sh`, the `port_*.rs`/`verify.rs`
> scan and the `controls.py`/`differential.py`/`lifecycle.py` scripts) were removed from `main` after the K line
> (`src/ports/kad/`, the verbatim port of the whole crate) superseded them: the K line re-proves the first cut's
> safety theorems in K0 and re-finds its bugs (`fixes.md`). They remain on the branches
> `work/libp2p-kad-log-refinement` and `libp2p-kad-fixes`, where the paths below resolve. What has no
> counterpart on `main` is the conditional liveness results (`composition_progress.rs`, `composition_storage.rs`).


> Recorded with commits `03cd90bf`, `09c0694b`, `09b1ea65` and `e0f13d14` on branch
> `work/libp2p-kad-log-refinement`; moved here from the survey on 2026-10-05 and kept as written. The
> findings log that used to sit in this section is now `findings.md`. What this cut establishes, what it
> does not, and why the spec is being rewritten before the next proof: `roadmap.md` §2.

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


## Local contracts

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

## Production correction changelog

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

## The lookup log as an instance of the common library (2026-10-14, on `libp2p-kad-fixes`; done on a scratch branch `kad-library`, fast-forwarded here 2026-10-15 and deleted)

The lookup's ghost log (`src/ports/libp2p_kad/ghost_log.rs`) is a segment list: each segment the writes it
made and the action it claims, replayed from the lookup's own initial state. Since 2026-10-14 that module is
an instance of `src/protocol/ghost_log_segs.rs`, the library's segment-list encoding (`SegProtocol`:
state, write, action; `apply`, `step`, `wf`), which carries `replay`, `log_wf`, `close`, `behavior`,
`is_behavior`, `lemma_segment_at` and `theorem_log_refines` once for every protocol, and relates the
encoding to the entry stream of `ghost_log_core` (`flatten`, `lemma_flatten_replay`). What stays here is
`Write`/`apply_write`, the `KadLookup` instance (ten lines) and the three lookup theorems (identity across
insertions, the contact step, distinct contacts): 167 lines against 220. The twenty port files that use the
log are unchanged. The record of the step is in `docs/ghost-log/raftrs/roadmap.md` §3 A14, T1.

**The node-level log, by translation (2026-10-15; superseded the same day, below).** The node's ghost log (`src/protocol/Kademlia/ghost_log.rs`,
its own `Entry` and `log_inv`, two consumers) is also an instance of the core, without a change to it:
`src/protocol/Kademlia/ghost_log_bridge.rs` (370 lines) maps each of its records to a record of the core
(`translate`: `Open` to `Tick`, with the clock reading and the packet consumed moved into the label of
the segment's `Close`; `Set` to `Set`; `Send` to `Send`) and proves that its `log_inv` implies the core's
`log_inv_from` of the translated log (`lemma_translate_log_inv`), so the core's entry theorem gives the
node log's behavior (`theorem_node_log_behavior`). The three differences the roadmap listed are absorbed
in the translation: the opener's payload becomes label data, the structural alternation is what makes
every core boundary a node-log `Open`, and the set of packets sent is the set of the core's send
sequence. The lookup encoding gained the framework's `Valid` the same day (`SegProtocol::enabled`,
`writes_enabled`, `valid`, `lemma_valid_push`, `lemma_valid_of_true`); the lookup answers `true`, as Raft
does, so `Valid` is empty for it. Both of kad's logs are now instances of the framework's contracts.

**The composition on the library's fold (2026-10-15, A14 T6).** `protocol/Kademlia/compose.rs` (402 → 428
lines, with a new coarse theorem) no longer carries its own segment views, boundary lemmas, schedule count
and fold invariant: those are `protocol::ghost_log_compose`'s, over the translated node logs
(`ghost_log_bridge::translate`; `KadNodeP` gained `LocalInv`, with a trivial binding, since the consumed
packet sits in the label, and trivial routing, since a packet names its own destination). The module is
the Kademlia instance of `ComposeProtocol`: the model's `DState`, one segment as a clock step followed by
a node step (`dstep`, `dnext`), the environment premise (`admits`: the clock has not passed the segment's
reading, and the consumed packet is in the network, in time), and `lemma_step` from the library's segment
facts. The port's names (`certs_ok`, `sched_ok`, `causal`, `ds_at`, `behavior_of`, `steps_of`,
`theorem_compose`, the two distributed corollaries) are kept with their meanings; the fine-grained
behavior the spec's distributed theorems consume (two model steps per schedule entry, with explicit
steps) is proved on the library's fold invariant, and `theorem_compose_coarse` is the library's theorem
itself. The lookup-level `composition_*.rs` (conditional lookup correctness) is unrelated to this fold and
stays as it is.

**The node-level log as a direct instance (2026-10-15, later the same day).** With the composition on the
library's fold, nothing was left that needed the node log's own record type, so the translation route was
retired: `protocol/Kademlia/ghost_log.rs` (438 → 270 lines) now defines the node log as the core's
`Entry<KadNodeP>` directly (a segment opens with a `Tick`, closes with a `Close` whose `KadLabel` carries the
step, the clock reading and the packet consumed), `replay` as the core's `replay_from(init_node(id), ·)`,
`log_inv` as the library's `group_ok_from` (`log_inv_from`, `wf`, `routed`), and the two segment lemmas the
port calls (`lemma_local_seg`, `lemma_full_seg`) over the library's group operations in their `_from` form
(`lemma_group_open_from/set_from/send_from/close_from`, added to `ghost_log_local.rs`). The node log's own
push lemmas, segment predicates and send sets are gone, and `ghost_log_bridge.rs` with them; `node_inv.rs`
carries `node_ok` along the core's entry theorem instead of its own segment induction; `compose.rs` lost its
translation glue. The port (`src/ports/kad/`, 19,348 lines) is unchanged: it never matched on an entry, and
every name it uses (`Entry`, `Field`, `replay`, `log_inv`, `fully_closed`, `apply_sets`, `local_seg`,
`full_seg`, the lemmas) kept its signature. Kad's node log is now an instance in the same sense as raft-rs's
and Mako's: its ghost operations are the library's, written in proof form like Mako's.

**H for the node port (2026-10-15).** The port's `Behaviour` kept twelve ghost fields beside the log. Six of
them were copies of spec fields the code has no counterpart for (`gnext_seq`, `gpending`, `gissued`,
`goutputs`, `gmanual`) or derived from the log (`gtouched`, the spec table's domain); they are gone, read
from the replay instead (`gpending()` is `replay(id, glog).pending`, and so on), 37 ghost writes and 21
frame clauses with them. The port's ghost helpers (`log_end_step`, `log_report_*`, `log_timeout`,
`catch_up`, `log_lookup`, `log_maint`, `log_request_failed`) now state what their segment does to those
fields in their contracts, since a caller can no longer read it off a field frame; two local segments
(`start_providing`'s report and its rejection) name the appended output explicitly. What stays beside the
log, and why: `gcfg` and `gnow` are inputs (the configuration, the clock reading of the current entry
point); `grec` (a record's origin and hop count), `gqueries` (the per-query spec metadata the pool lacks)
and `gtab` (the exec table as the log last saw it) are representation state, the ghost half of a relational
abstraction, as raft-rs's view maps are; none is a history. The port's proofs were otherwise untouched.

**The log only grows (2026-10-15, after an audit against the framework).** The audit found that six
places replaced the ghost log by an existentially chosen one: `choose|l| log_inv(l) && fully_closed(l) &&
replay(l) == target` (three in `behaviour.rs`, for the pool's timeouts; the two timeout lemmas of
`query_log.rs` behind them). Such a log is certified, so the composition theorem still applied to it, but
it need not extend the log the node had, so "the log is the node's history" held only up to the state it
replays to, and the host contract's link between recorded and real sends was unsupported at those points.
raft-rs has `log_grows` (A11) for this; the kad port had nothing. Now: the two timeout lemmas return the
concrete log they build (one `Timeout`/`EndStep` segment at a time) with `log_grows(log, l)`; the three
sites use it; `ghost_log.rs` states `log_grows` element-wise (so growths chain without a lemma) and proves,
once and as broadcast lemmas, that a local or general segment extends the log it is appended to; the
segment lemmas of `query_log.rs`/`table_log.rs` that iterate (seeds, buckets, path moves) and the port's
lemmas that return a log say so in their contracts; and every entry point and ghost helper of `Behaviour`
with `ensures self.inv()` (49 of them) now also ensures `log_grows(old(self).glog@, self.glog@)`. No
`choose` over logs remains in the port.

**The proof, by the raft-rs accounting (2026-10-15, `scripts/locality/kad_measure.py`: the port's own
proof modules by role over VIR extents, the ported files by line, each ghost line refinement-related or
ordinary by the names it uses; raft-rs figures as in `../raftrs/roadmap.md`, Mako's in `../mako/roadmap.md`).**

| Part | kad node port | Mako | raft-rs |
|---|---|---|---|
| ghost lines inside the ported files (contract 2,368, proof 3,617, recording 120, spec/proof items 6,099, fields 10) | 12,214, of which 4,039 refinement-related | 2,505 / 409 | 7,511 / ≈2,170 |
| the port's own proof modules (`view`, `reply`, `table_log`, `query_log`: segment lemmas 912, segment shapes 275, view algebra 344, views 64) | 1,883 (1,595 in items) | 2,560 | 5,958 |
| the protocol-side ghost-log instance (`ghost_log`, `node_inv`, `compose`; 1,618 before the day's refactor, 989 before the growth lemmas) | 1,052 | 2,537 | 2,537 |
| total, library excluded | 15,149 | 7,602 | ≈16,000 |

Refinement only, implementation side: 4,039 + 1,595 ≈ 5,630 lines (Mako ≈ 2,570, raft-rs ≈ 6,650).
The templated part is small: no ghost operations and no bookkeeping lemmas of the port's own; 109
recording lines, 275 segment-shape lines (what each call records), 21 frame clauses. The reasoning is
the segment lemmas (913: a recorded shape is one `node_step`) and the refinement-related proof lines
inside `behaviour.rs` and the query modules (2,106). The representation layer (views and their algebra)
is 408 lines.

Covered code: 7,748 exec lines in the ported files (the trusted shims and the transport contract,
1,146 lines, apart); 332 exec functions, 261 verified bodies, 63 trusted (300 lines: the handler
boundary, the codec, the clock, the hashes, KG1–KG3). The ratios, on 7,749 (Mako on 3,297, raft-rs on
7,200 in parentheses):

| Numerator | Lines | Ratio |
|---|---|---|
| implementation-side refinement proof | 5,630 | 0.7 : 1 (0.8, 0.9) |
| + ordinary verification in the ported files (panic and overflow freedom, the data structures' contracts: 8,159) | 13,800 | 1.8 : 1 (1.4, 1.7) |
| + the protocol-side ghost-log instance | 14,860 | 1.9 : 1 (2.2, 2.0) |
| + the common library (4,032, eight modules) | 18,890 | 2.4 : 1 (3.2, 2.4) |
| + the Kademlia spec and its safety proofs (4,190) | 23,080 | 3.0 : 1 (8.8, 5) |

The implementation pays 1.8 lines per covered line, 0.7 of them refinement: the refinement share is the
smallest of the three, the ordinary share the largest, because rust-libp2p's data structures (the
k-buckets, the query pool, the closest-peer iterators, the record store) carry contracts of their own
that Raft's state machine does not need.

What the day's refactor changed in these numbers: the protocol-side instance 1,618 → 989 lines (the node
log's own push lemmas, segment predicates, send sets and the translation module gone); the port's ghost
fields 12 → 6; `behaviour.rs` 10,229 → 10,245 (the helpers' contracts gained the replay-view clauses the
dropped field frames used to carry, and every entry point the growth clause). Measured after the growth
fix below.

## Output coupling (2026-10-16)

The emission rule of coupling.md §3.1 had been stated, not proved: the log recorded `Send`s, and the
handler was assumed to send what they describe. It is now a theorem about the node's output queue, the
analogue of raft-rs's `wire_ok` and Mako's `sends_recorded` for a core whose outputs wait in
`queued_events` until the swarm polls.

- `transport.rs` (+116): the sender's side of the message views. `reply_body_ok` reads a reply's spec body
  from the `HandlerIn` (closer peers by rank, providers as a set, a served record's key and value);
  `says` covers requests too (some encoding reading and provenance, `request_body`); `sent_ok(id, log, peer,
  ev)` is "the log has a `Send` from `id` to `peer`'s rank whose body `ev` says", trivially true for a stream
  reset or a mode change; `queue_ok_seq` lifts it over a queue; two broadcast lemmas keep both as the log
  grows.
- `protocol/Kademlia/ghost_log.rs` (+69): `recorded(log, pkt)` and the structural lemmas that place a
  segment's packets in the log (`lemma_full_seg_recorded`).
- `behaviour.rs` (+≈170): `inv` gains `queue_ok_seq(queued_events@, gid, glog@)`; `poll_k3` ensures
  `sent_ok` of any `NotifyHandler` it returns (the queue's head was certified when queued); six queueing
  sites prove their message recorded (the two PUT echoes, the three served replies, the poll's request
  through `log_sent`, whose contract now states the one event that may sit on the queue ahead of its
  record). The ghost helpers that re-establish `inv` learn the queue clause (`log_sent`, `log_response`, the
  four table loggers); two helpers that never touched it now say so (`provider_peers`, `table_addrs_k3`).
  Two trusted shell functions state what they queue: `applied_event_k3` (one event for the application,
  returns an event) and `determine_mode_from_external_addresses` (`ModeChanged` for the application,
  `ReconfigureMode` for the handlers: nothing for the wire).

The exec code is unchanged. Module verification: `ports::kad::behaviour`, `ports::kad::transport`,
`protocol::Kademlia::ghost_log` 257 verified, 0 errors, no automatically chosen triggers; the gate's rolling
job over the whole crate after the commit. Not bound yet: `GenerateEvent` (the events for the application)
against the spec's `outputs`; the `pending_rpcs` drain stays with KG20.

*Second pass (the same day), after an outside check.* `sent_ok` had matched a reply by sender, receiver and
part of the body: a reply with another `request_id`, or a served record with its deadline dropped, passed.
Now `rpc_ok` binds a reply's recorded packet to `stream_rpc(request_id)`, a trusted view of the stream the
inbound axioms delivered the request on (each gained a `request_id` argument and the ensures
`pkt.rpc == stream_rpc(request_id)`), and `reply_body_ok` covers a served record's publisher and lifetime
shape (`exists t. ttl == proto_ttl(expires, t)`). The request side keeps its stream identity in KG2 (the
handler tags the stream with the query; `axiom_response` reads it back). 257 verified, 0 errors, no chosen
triggers.

## Conditional distributed composition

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

## Fidelity boundary and reproduction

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

## Observed integrated gate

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
