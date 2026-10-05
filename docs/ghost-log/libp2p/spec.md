# The abstract Kademlia node spec (K0a, as built)

> Written 2026-10-05 with the first part of K0 (`roadmap.md` §1, §3). Subject: `src/protocol/Kademlia/`,
> about 1,500 lines, 34 items verified, 0 errors, no `assume`, `admit` or `external_body`, and no
> automatically chosen triggers. K0a covers records, providers, requests and queries; the routing table
> and lookups (K0b) come next. Like the rest of K0, this spec was written from the Kademlia paper and the
> libp2p specification before any port of the unmodified code (`roadmap.md` §6).

## 1. Files

| File | Contents |
|---|---|
| `types.rs` | identities, deadlines (`Option<nat>`, `None` = never expires), records with the ghost fields `origin` and `hops`, wire records with a relative `ttl`, packets with the stream identity `rpc` and the ghost `sent_at`, requests, queries, outputs; `decode`, `encodes`, `quorum_ok`, `request_matches` |
| `node.rs` | one node: the state, `init_node`, the 18 actions of `Step`, the step relation `node_step` |
| `dist.rs` | N nodes, the global clock, the grow-only network, `next` (a tick, or one node's step that consumes a packet already sent and, under `Config::delta`, within `delta` of its sending), `is_behavior` |
| `lifetime.rs` | the lifetime invariant and `theorem_finite_stays_finite`, `theorem_bounded_lifetime` |
| `binding.rs` | the structure of requests and queries, evidence in the network, and `theorem_response_binding`, `theorem_put_quorum`, `theorem_provider_intent` |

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
| `EndStep` | ends the query's step or the query, and **cancels every pending request of the query** | |
| `ReportPut` | reports success exactly when the distinct accepted echoes reach the quorum, failure otherwise, and ends the query | |
| `StartProviding`, `RejectProviding`, `StopProviding` | success records the intent and the node's own provider entry and reports success; rejection only reports an error; stopping removes both | |
| `SendAddProvider` | advertises the node as provider of a key **it intends to provide now, with the addresses it intends to advertise**, on a fresh stream; no response is expected | ADD_PROVIDER is one-way in rust-libp2p, and the specification defines no reply |
| `RecvAddProvider` | records a provider entry only for the sender itself, with a finite future deadline, or ignores it | |
| `ExpireProvider`, `ServeGetProviders` | removes an expired entry; replies only with live entries for the requested key | |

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

What the theorems do not say: an echo is not proof of storage; nothing is said about values being right,
only about where they came from; lookups reaching the closest peers is K0b.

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

- K0b: the routing table (buckets as sets with status and one pending candidate) and lookups, with the
  first cut's routing and lookup theorems restated over the abstract state; FIND_NODE and the closer peers
  carried by GET and GET_PROVIDERS replies.
- The blind review of `roadmap.md` §6, item 2: clause by clause against the sources of `roadmap.md` §3.2.
- Gate status at K0a (2026-10-05): the five modules verify on the pinned (0.2026.08.02) and the rolling
  (0.2026.10.04) Verus with 34 items, 0 errors and no automatically chosen triggers; `format`, `lint` and
  `drift` pass. The whole-crate rolling run reports two errors that are already on the base commit
  `e0f13d14` and are not in this spec: `membership_induction.rs:230` (Raft) and an rlimit on the loop at
  `ports/libp2p_kad/disjoint.rs:685` (the first cut). The `test` job failed twice, with different tests
  each time and "database is locked" from the shared cargo cache, while another session's gate was building;
  it needs a rerun on a quiet machine.
