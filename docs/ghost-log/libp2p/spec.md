# The abstract Kademlia node spec (K0, as built)

> Written 2026-10-05 with K0 (`roadmap.md` §1, §3). Subject: `src/protocol/Kademlia/`, about 3,000 lines,
> 66 items verified, 0 errors, no `assume`, `admit` or `external_body`, and no automatically chosen
> triggers, on the pinned and the rolling Verus. K0a covers records, providers, requests and queries; K0b
> adds the routing table and lookups. Like the rest of K0, this spec was written from the Kademlia paper
> and the libp2p specification before any port of the unmodified code (`roadmap.md` §6).

## 1. Files

| File | Contents |
|---|---|
| `types.rs` | identities, the uninterpreted `bucket_of` (shared prefix length) and `dist` (XOR distance), deadlines (`Option<nat>`, `None` = never expires), records with the ghost fields `origin` and `hops`, wire records with a relative `ttl`, packets with the stream identity `rpc` and the ghost `sent_at`, requests, queries, outputs; `decode`, `encodes`, `quorum_ok`, `request_matches` |
| `node.rs` | one node: the state, `init_node`, the 30 actions of `Step`, the step relation `node_step` |
| `dist.rs` | N nodes, the global clock, the grow-only network, `next` (a tick, or one node's step that consumes a packet already sent and, under `Config::delta`, within `delta` of its sending), `is_behavior` |
| `lifetime.rs` | the lifetime invariant and `theorem_finite_stays_finite`, `theorem_bounded_lifetime` |
| `binding.rs` | the structure of requests and queries, evidence in the network, and `theorem_response_binding`, `theorem_put_quorum`, `theorem_provider_intent` |
| `routing.rs` | buckets, the routing actions, `closest_reply`, and `theorem_table_placement`, `theorem_connected_retained`, `theorem_demotion_local` |
| `lookup_defs.rs` | candidates and their states, `rank`, `ready`, `closest_set`, `learn` (what a reply teaches) |
| `lookup.rs` | the lookup invariant and `theorem_no_recontact`, `theorem_candidate_provenance`, `theorem_lookup_result` |
| `global.rs` | navigability, the counting lemma `lemma_top_len`, and `theorem_global_closest` |

## 2. The actions as built

The design is `roadmap.md` §3.2. What the code fixed that the design left open:

| Action | As built | Note |
|---|---|---|
| `PublishLocal` | stores the record with the given live deadline, as its own origin, at hop 0 | |
| `RemoveLocal` | removes the record under a key | an application request |
| `Expire` | removes the record under a key **only if the record now stored there** has expired | there is no action that drops a live record (user, 2026-10-05) |
| `RecvPut` | stores the received record with any live deadline no later than the decoded one, or declines; echoes key and value either way | declining and echoing anyway is the declared widening for application filtering |
| `ServeGet` | replies with the stored record for the requested key if it is live, encoded faithfully; otherwise with no record | |
| `StartQuery` | starts a GET, PUT or GET_PROVIDERS query; a PUT carries the record it publishes, which must be **live and either the one now stored under its key or one a query has found**, and a quorum of at least one that never exceeds the replication factor or the number of distinct destinations | republication of a stored record therefore checks the store at the moment the query starts |
| `SendRequest` | issues a request of the query's current step on a fresh stream; a PUT request carries the query's record, encoded faithfully at the moment of sending, and goes only to a chosen destination when there are any | |
| `RecvResponse` | consumes a response only on a pending stream, from the peer asked, of the matching kind, with a record for the requested key or an echo of the requested key and value; records the answer | |
| `RecvMismatch` | a pending request answered with the wrong kind or content stops being pending | |
| `RequestFailed` | a pending request fails without a response (a stream error, an unsupported protocol, a dial failure) and stops being pending; a lookup's candidate is marked failed, as for a mismatched reply | [K3-5] the transport-failure step coupling.md §9 D9 announced |
| `RecvLate` | consumes a response to a request of its query's current step that is no longer pending (a connection's failure failed it while it was in flight or parked for a dial), from the peer asked, matching the request; what it reports is output (a record is also found); the candidates and the pending requests stay | [K3-4b] widened, failure-log #31: no theorem needs replies only to pending requests (`theorem_response_binding` asks for an issued request); the same step keeps KAD-02 (a reply from an earlier step) outside |
| `EndStep` | ends the query's step or the query, and **cancels every pending request of the query** | |
| `ReportPut` | reports success exactly when the distinct accepted echoes reach the quorum, failure otherwise, and ends the query | |
| `StartProviding`, `RejectProviding`, `StopProviding` | success records the intent and the node's own provider entry and reports success; rejection only reports an error; stopping removes both | |
| `SendAddProvider` | advertises the node as provider of a key **it intends to provide now, with the addresses it intends to advertise**, on a fresh stream; no response is expected | ADD_PROVIDER is one-way in rust-libp2p, and the specification defines no reply |
| `RecvAddProvider` | records a provider entry only for the sender itself, with a finite future deadline, or ignores it | |
| `ExpireProvider`, `ServeGetProviders` | removes an expired entry; replies only with live entries for the requested key | |
| `Insert`, `ManualInsert` | adds a peer that is neither an entry nor the candidate of its bucket, into a bucket with room; `Insert` only a server-mode peer, `ManualInsert` any peer, recorded as added by the application | spec, "Client and server mode"; the application path is a declared widening |
| `SetPending`, `ApplyPending`, `DropPending`, `UpdatePendingStatus` | a server-mode newcomer to a full bucket waits as the candidate until a deadline; after it, it replaces **a disconnected entry**; the candidate may be dropped or change status at any time | paper §2.4. Any disconnected entry may be replaced; rust-libp2p picks the least recently connected one, which the spec does not require |
| `UpdateStatus`, `RemoveEntry` | changes the status of one entry; removes one entry | |
| `ServeFindNode`, and the closer peers of `ServeGet` / `ServeGetProviders` | replies with closer peers satisfying `closest_reply`: distinct routing-table entries, at most `k`, nothing left out unless the list is full of entries no farther | spec, `FIND_NODE`, `GET_VALUE`, `GET_PROVIDERS` |
| `Seed` | adds a routing-table entry other than the node itself as a candidate of an active query | spec, "Peer routing": seeded from the routing table |
| `SendRequest`, lookup case | a lookup request (FIND_NODE, GET_VALUE, GET_PROVIDERS, or the first step of an ordinary PUT) goes only to a candidate **not yet contacted**; an ordinary PUT then publishes only to an answered candidate with fewer than `k` answered candidates closer | spec, "Peer routing", "Value storage" |
| `RecvResponse`, lookup case | the answering candidate becomes answered; each closer peer that is new and not the node itself becomes a candidate referred by it | spec, "Peer routing", step 3 |
| `Timeout` | a waiting candidate becomes unresponsive; its late reply is still accepted | |
| `RecvMismatch`, lookup case | a lookup request answered with the wrong kind or content marks its candidate failed; a mismatched reply to a publication marks nothing | |
| `ReportClosest` | a FIND_NODE query ends and reports **the answered candidates with fewer than `k` answered candidates closer**, only when the lookup is ready: every candidate resolved, or every candidate within some distance resolved with at least `k` of them answered | spec, "Peer routing", step 1; with distinct distances the reported set is the `min(k, answered)` closest |

The finding-to-clause table of `roadmap.md` §3.3 holds as written, with one refinement for KAD-04: a
maintenance pass that removes a replaced record fails `Expire`'s guard; one that republishes a replaced
record fails `StartQuery`'s; one that advertises a stopped or re-addressed provider fails
`SendAddProvider`'s.

## 3. Theorems

| Theorem | Statement | Proof |
|---|---|---|
| `theorem_finite_stays_finite` | in every reachable state, a stored record whose original deadline was finite has a finite deadline, and a record in flight whose original deadline was finite travels with a finite lifetime | the invariant `life_inv` over stores, queries' records, found records, outputs and packets; each action preserves it (`lemma_node_life`) |
| `theorem_bounded_lifetime` | with delivery within `d`, a stored copy that went through `hops` transfers expires no later than its original deadline plus `hops · (granularity + d)` | the same invariant; one hop is `lemma_send_bound` then `lemma_receive_bound` |
| `theorem_response_binding` | every record a node reports for a query has the query's key; the request it answers was issued for that query to that peer; and the reply is in the network, from that peer, on that request's stream | the invariant `binding_inv`; evidence is kept as packets in the grow-only network (`lemma_answered`) |
| `theorem_put_quorum` | a reported PUT success counts at least the required number, at least one, of distinct peers; each echoed exactly this key and value on a request of this query, and the echo is in the network; with chosen destinations, every one of them is a destination | `binding_inv`; acknowledgements are added only by `RecvResponse` (`lemma_answered`), reported by `ReportPut` (`lemma_report_put`) |
| `theorem_provider_intent` | a new ADD_PROVIDER packet names its sender and carries a key the sender intends to provide in the state it was sent from, with exactly the intended addresses | the guard of `SendAddProvider` |
| `theorem_table_placement` | every routing-table entry is in its own bucket, is not the node, and is a server-mode peer or one the application added; no bucket holds more than `k` entries; a pending candidate is a server-mode peer outside the bucket | `routing_inv`; one bucket changes per step (`lemma_set_bkt_ok`) |
| `theorem_connected_retained` | a connected entry stays, connected, through every step but its explicit removal or its own demotion | `ApplyPending` replaces a disconnected entry only |
| `theorem_demotion_local` | demoting a peer changes that peer's status and nothing else | definition |
| `theorem_no_recontact` | a query never sends two lookup requests to the same peer | `lookup_inv`: an issued lookup request's candidate is never `NotContacted` again, and a new one needs `NotContacted` |
| `theorem_candidate_provenance` | every candidate is not the node and was taken from the routing table or referred by a candidate that answered | `lookup_inv`; an answered candidate stays answered |
| `theorem_lookup_result` | a reported closest set belongs to an ended FIND_NODE query that was ready, and is its answered candidates with fewer than `k` answered candidates closer; the query never changes afterwards | `lookup_inv`: pending requests belong to active queries, and only active queries change |
| `theorem_global_closest` | under the premises below, the reported set is exactly the `k` closest members of the live world | `lemma_global_closest`: the `k` closest candidates answered (from readiness and health); navigability then forces the known set to hold the `k` closest of the world; the counting lemma closes the gap |

The premises of `theorem_global_closest`, all about the environment, none about the node: the
candidates lie in a world `w` of live peers; no candidate failed or timed out; every reply carried the
peer's complete referral list; distances to the target are distinct (true of XOR distances of distinct
keys, KG1); and the referral graph is `k`-navigable (the first cut's `k_navigable`, restated over sets).
Without navigability no lookup can promise global results; it is a property of the topology.

What the theorems do not say: an echo is not proof of storage; nothing is said about values being right,
only about where they came from; nothing is said about liveness.

`bucket_of` and `dist` are uninterpreted: every theorem above holds for any assignment of buckets and
distances. K3 gives them their concrete definitions (the shared prefix length and the XOR of SHA-256
keys); the proofs, which never look inside them, stay valid.

## 4. Model-checkability, by inspection

The criterion is the one of the Timely spec review (`spec/timely-spec.md` on `timely-1`): a model
checker must be able to enumerate states and steps of a small instance.

- **State.** With finitely many peers, keys, values and addresses and a time horizon, every field is
  finite: the store is a map from keys, provider entries a map from key and peer pairs, intents a map from
  keys to address sets, pending requests and queries maps indexed by counters bounded by the number of
  steps. `issued`, `outputs`, `origin`, `hops` and `sent_at` are ghost history; a model checker drops them
  together with the theorems that read them.
- **Steps.** Every guard is a finite, local predicate of one node's state and the consumed packet. The
  free choices are bounded: a deadline up to the horizon, a peer, a record taken from a finite store or
  found set, a subset of finite provider entries.
- **No implementation structure.** There is no concurrency limit, no stalled mode, no snapshot, no job,
  no ordering of internal containers. These stay on the code side and are absorbed by the coupling.

## 5. Next

- The blind review of `roadmap.md` §6, item 2: clause by clause against the sources of `roadmap.md` §3.2.
- K1: the port of the unmodified upstream code, after the spec commit.
- Gate status at K0a (2026-10-05): the five modules verify on the pinned (0.2026.08.02) and the rolling
  (0.2026.10.04) Verus with 34 items, 0 errors and no automatically chosen triggers; `format`, `lint` and
  `drift` pass. The whole-crate rolling run reports two errors that are already on the base commit
  `e0f13d14` and are not in this spec: `membership_induction.rs:230` (Raft) and an rlimit on the loop at
  `ports/libp2p_kad/disjoint.rs:685` (the first cut). The `test` job failed twice, with different tests
  each time and "database is locked" from the shared cargo cache, while another session's gate was building;
  it needs a rerun on a quiet machine.
