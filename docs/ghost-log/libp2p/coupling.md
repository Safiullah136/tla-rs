# Coupling design for libp2p-kad (K3): the ghost log, the views, the request identity, sites and work order

> Written against the code before the K3 work (2026-10-06), as the raft-rs coupling design (`../raftrs/coupling.md`)
> and the Timely D7 design were. It fixes the shape of the ghost log, how the port's state and messages read as
> the K0 spec's, where each spec action happens in the code, what each known finding is expected to violate, and
> the order of the work. §8 lists the questions the design leaves to the work, each with the default taken.
> The roadmap's §4 sketch is superseded by §3–§4 here.

## 0. Conclusion

- **One ghost log per node, spec side proved once.** A new module `src/protocol/Kademlia/ghost_log.rs` defines
  the entries, `replay` into the spec's `Node`, and `log_inv`: every closed segment is one `node_step`. Its lemmas
  (open, set, send, close) are proved once, blind to the port, as `src/protocol/Raft/ghost_log.rs` is for Raft.
- **The port is instrumented, not changed.** Ghost fields on `Behaviour` (the view state the code does not keep:
  request numbers, the pending and issued maps, record ghost fields, the output history) and ghost operations next
  to the port's statements. Every handler-boundary function gets `requires old(self).inv() ensures self.inv()`.
- **The network boundary of the model is the behaviour/handler boundary.** A request leaves the node when the
  behaviour queues `ToSwarm::NotifyHandler` with a request `HandlerIn`; a response arrives when the handler
  delivers a response `HandlerEvent`. The handler, its streams and the codec are KG2/KG7 mechanisms under a
  written contract; the one piece of the codec in the verified region is the TTL conversion (`protocol.rs`).
- **The request identity is made explicit as a ghost field.** The spec's `rpc` (the stream a request opened)
  travels as a `Ghost<RpcId>` on the request `HandlerIn` variants and comes back on the matching `HandlerEvent`
  responses and errors. That the handler returns on a response the identity of the request whose stream carried
  it is the KG2 contract, stated on the handler's interface. This is what lets KAD-01 and KAD-02 surface: the
  behaviour receives the identity but does not check the response against the request it names.
- **Order of the work (§7):** the log layer first, then the local API (stores and providers), the inbound request
  handlers, the request identity and responses, the query lifecycle, the maintenance jobs, the routing table.
  Each step logs every failed obligation before any fix or witness (roadmap §6, `failure-log.md`).

## 1. The ghost log (spec side)

```
enum Entry {
    Open { now: nat, recv: Option<Packet> },   // start of an action; the clock reading and the consumed packet
    Set(Field),                                 // one field of `Node` replaced by its new value
    Send(Packet),                               // one packet the action sends
    Close(Step),                                // end of the action, labelled with the spec step it takes
}
```

- `replay(log)` folds the `Set`s over `init_node(id)`. A `Field` carries a whole field value (`Store(Map<Key,
  Record>)`, `Pending(Map<nat, Request>)`, ...): the port's maps are large, but the values are ghost and a whole-
  field `Set` keeps `replay` trivial.
- A segment is `Open … Close`. `log_inv(c, log)`: for every closed segment, `node_step(c, now, replay(start),
  replay(end), recv, sends, step)` where `now` and `recv` come from its `Open`, `sends` is the set of its `Send`s.
  Only closed segments are constrained; the open one is the action in progress.
- **One clock reading per segment.** `node_step` has one `now`. Code that reads the clock twice inside one action
  (the GET arm reads it for the expiry check; `put_record` inside its TTL `match`) is coupled with the first
  reading, and the later one is shown not to change a guard (time is monotonic, KG3: every guard involving `now`
  is `live(..)`, which is antitone, or a deadline computation, which the spec lets the node shorten). Where that
  fails, the action is split into two segments.
- **Code steps that change no spec state record nothing.** A `QueryError` for a publication request, a statistics
  update, a dial: no segment. Only steps that change a coupled field or send a packet open one.
- The theorem the module proves: a log with `log_inv` is a sequence of `node_step`s from `init_node`. K4 composes
  N such logs with the network into the global model of `global.rs`.

## 2. State view: how a `Behaviour` reads as a `Node`

**In the one format (2026-11-22, §20).** StateMatch is `inv_body`'s `gl::replay(gid, glog) == node_view()`, with
`replay_fields_inv(replay)` (the ties) and `code_inv()` beside it (`surface/couple.rs`). The view is generated from
`surface/view_schema.json`, whose fifth column is the source. The table below is generated
(`python3 scripts/statematch_lint.py kad --table`; the lint checks the marks, that each `[replay]` accessor's body is
the replay's field, the ties and their order). The table that follows it is the design table of 2026-10, kept for
the code sites it names.

| `Node` field | Source | View reads | Tie | Clauses, when, relation |
|---|---|---|---|---|
| `id` | code | `id` | | |
| `store` | mixed: the record from the code's store; `origin`, `hops` from the replay | `Map::new(st.dom(), \|k: spec::Key\| record_view(st[k], self.grec_of()[k]))` | `tie_store`: `true` | when: -; relation: true. reason: the code's `Record` keeps no provenance (`origin`, `hops`); the view takes it from the replay, and no clause compares it with the code. |
| `providers` | code | `Map::new(pv.dom(), \|kp: (spec::Key, spec::PeerId)\| provider_view(pv[kp]))` | | |
| `provided` | code | `Map::new(pv.dom().filter(\|kp: (spec::Key, spec::PeerId)\| kp.1 == id).map(\|kp: (spec::Key, spec::PeerId)\| kp.0), \|k: spec::Key\| provider_view(pv[(k, id)]).addrs)` | | |
| `next_seq` | replay | `self.gnext_seq()` | `tie_next_seq`: `true` | when: -; relation: true. reason: the code numbers no requests; the spec's sequence numbers name requests only in the replay (`pending`, `issued`). |
| `pending` | replay | `self.gpending()` | `tie_pending`: `waits_ok(self.queries, s.pending)` | A lookup in the pool that has not finished waits for a candidate only with a lookup request to it pending (`waits_ok`, K3-4b). when: always; relation: subset (a waited-for candidate has a pending request). `tie_issued`'s `puts_ok` reads `pending` as well. |
| `issued` | replay | `self.gissued()` | `tie_issued`: `puts_ok(self.queries, s.pending, s.issued)` | A publication's second phase puts to each target once: its PUTs went to targets the pool emitted, distinct ones, and a pending one goes to a target that has not acknowledged (`puts_ok`, K3-5). when: always; relation: subset, distinct. It reads `pending` too, and holds one clause of the pool alone (acknowledgements among the emitted targets); opaque, it is not split (rule 4). |
| `next_query` | code | `self.queries.spec_next_id()` | | |
| `queries` | mixed: a pool query's candidates, paths, owner and acknowledgements from the pool; the rest from the replay | `queries_view(self.queries, self.gqueries_of())` | `tie_queries`: `query_inv(self.queries, s.queries, self.gcfg@)` | Every query of the pool has a record it agrees with (`pq_ok`: its kind, step, quorum and activity, the target of a lookup), and every record's id is below the pool's next one (`query_inv`, K3-6). when: always; relation: eq per pool query (`pq_ok`), bound (ids). It holds the pool's own well-formedness too; opaque, it is not split (rule 4). |
| `outputs` | replay | `self.goutputs()` | `tie_outputs`: `true` | when: -; relation: true. reason: outputs are handed to the application, not kept; IOMatch binds the queue to them (`queue_ok_seq` below, `event_ok`). |
| `table` | replay | `self.gtable()` | `tie_table`: `&&& s.table == table_of(s.table.dom(), self.gtab@) &&& table_inv(self.gtab@, s.table.dom(), self.gid(), self.gcfg@) &&& live_ok(self.gtab@, self.kbuckets)` | The spec's table is the touched buckets of the logged routing table `gtab` (AUX: the table as far as the log has reached), which is well formed, the node's and of the model's capacity, its untouched buckets empty (`table_inv`); the live table is it with each bucket maintained at most once (`live_ok`: the maintenance the application's walks did, which the next entry point logs, `catch_up`). when: always; relation: eq (through `gtab`), bound (the live table ahead by maintenance). |
| `manual` | replay | `self.gmanual()` | `tie_manual`: `true` | when: -; relation: true. reason: the code keeps no record of the peers the application added by hand. |

The design table (2026-10):

| `Node` field | Code | View |
|---|---|---|
| `id` | `local_peer_id` | `peer_rank(id)`: an injective uninterpreted map from `PeerId` to the spec's ranks (KG1) |
| `store` | `MemoryStore::records` | key: `key_view(record::Key)` (injective, KG1); value: `value_view(Vec<u8>)`; publisher by `peer_rank`; `expires: Option<Instant>` read by `ticks` (KG3); `origin` and `hops` from the ghost map `rec_ghost: Map<Key, (Option<nat>, nat)>` on `Behaviour`, set where a record is stored |
| `providers` | `MemoryStore::providers` (per key, a vector) | `(key, peer) ↦ { expires by ticks, addrs: addr_view(multiaddrs) }`; the local node's own entries included |
| `provided` | `MemoryStore::provided` (the local node's records) | `key ↦ addrs`; see §8 Q2 for the addresses |
| `next_seq`, `pending`, `issued` | none: ghost fields of `Behaviour` | maintained at each request send (§3.1), response and step end |
| `next_query`, `queries` | `QueryPool` (`queries`, `next_id`) and each `Query`'s `QueryInfo` and peer iterator | `kind` from `QueryInfo`; `step`: a ghost counter per query, advanced where the spec ends a step; `active`: in the pool and the iterator not finished; `required`: the quorum; `acks`: `PutRecordPhase::PutRecord::success` as a set; `found`: ghost; `cands`: the closest or fixed iterator's peer states, keyed by `peer_rank` of the key's preimage; `referrer`, `replies`: ghost |
| `outputs` | the `GenerateEvent`s pushed to `queued_events` and the results of the API calls | `replay(log).outputs` (`goutputs`): the `Set` records of the field, one per reporting step. **K3-10 (2026-10-16):** every `OutboundQueryProgressed` the behaviour hands the application whose result the spec reports is bound to a recorded output (`outputs.rs`, `event_ok`; §17) |
| `table`, `manual` | `KBucketsTable` (K0b) | bucket index from the code's `BucketIndex`, coupled to the spec's uninterpreted `bucket_of` by an axiom of the view (KG1); `manual`: ghost, set by `add_address` |

The view is a spec function `node_view(&Behaviour) -> Node`; the coupling clause of `inv` is `node_view(self) ==
replay(self.log@)`. The `QueryPool`, now opaque, is opened in step K3-6 (§7); the K2 leftovers there and in
`entry.rs` are discharged as part of that step.

## 3. Message views

### 3.1 Outbound requests and their responses

| Code (behaviour) | Spec packet | Spec step |
|---|---|---|
| `NotifyHandler { peer, event: HandlerIn::FindNodeReq { key, query_id, rpc } }` | `FindNode { key }` on `rpc` | `SendRequest` |
| `HandlerIn::GetRecord { key, query_id, rpc }` | `GetValue { key }` | `SendRequest` |
| `HandlerIn::GetProvidersReq { key, query_id, rpc }` | `GetProviders { key }` | `SendRequest` |
| `HandlerIn::PutRecord { record, query_id, rpc }` | `PutValue { record: wire_of(r, ttl) }`, `ttl` = what `record_to_proto` computes from `r.expires` at the send (§3.3) | `SendRequest` |
| `HandlerIn::AddProvider { key, provider, query_id }` | `AddProvider { key, provider, addrs }` | `SendAddProvider` (no response, no pending entry) |
| `HandlerEvent::{FindNodeRes, GetRecordRes, GetProvidersRes, PutRecordRes} { .., query_id, rpc }` | the matching response body on `rpc` | `RecvResponse` or `RecvMismatch` |
| `HandlerEvent::QueryError { query_id, rpc }` | none (a transport failure) | a lookup candidate fails (`Timeout`); for a publication, no segment |

`rpc` is the added `Ghost<RpcId>`. The `SendRequest` segment closes at the poll that builds the request
(`log_sent`), whether the request goes to the handler at once or is parked in `Query::pending_rpcs` until the
dial completes; the parked request's later handoff (`preload_new_handler`) is outside the verified region
(KG20). **The emission rule, proved 2026-10-16** (the analogue of raft-rs's `wire_ok` and Mako's
`sends_recorded`): every `NotifyHandler` in `queued_events` whose event goes on the wire (a request or a reply;
a stream reset or a mode change does not) is a `Send` the log records, from this node to the peer's rank, with a
body the event says (`transport::says`: a request's `request_body` at some encoding reading and provenance, a
reply's `reply_body_ok`). The rule is a conjunct of `inv` (`transport::queue_ok_seq`), kept by every entry point,
and `poll_k3` ensures it of the event it hands the swarm (`transport::sent_ok`). A reply is also bound to its
stream: `rpc_ok` asks the recorded packet's `rpc` to be `stream_rpc(request_id)`, the stream the inbound
axioms delivered the request on (KG2 (ii), as a trusted view), and a served record's publisher and the shape
of its lifetime (`proto_ttl` of the record's deadline at some reading) are part of `reply_body_ok`. What the
handler is trusted for is then: it encodes the message it was given, a reply travels on the stream its
`request_id` names, and a request's stream is tagged with its query (KG2, read back by `response_pkt`, the premise `response_premise` of the response arms since A17b, 2026-10-18; `axiom_response` before).

### 3.2 Inbound requests and their replies

`HandlerEvent::{FindNodeReq, GetRecord, GetProvidersReq, PutRecord, AddProvider}` carry the remote's request; their
`request_id` stands for the remote's `rpc` (the handler's inbound-stream bookkeeping, KG2), and the reply
`HandlerIn::*Res { request_id }` is the spec's `reply(s, pkt, ..)` on the same stream. One handler event is one
`Recv` segment, except the GET arm, which first removes an expired record (`Expire`) and then serves (`ServeGet`):
two segments in one call.

### 3.3 Wire records and the TTL

The handler encodes a record with `record_to_proto` and decodes one with `record_from_proto`, both in the verified
region (K2 step 4). K3 gives them functional contracts: `record_to_proto` returns `ttl_of(expires, now)`, the
whole seconds of the remaining lifetime, `0` for none and `1` for an expired record; `record_from_proto` returns
`decode`. The `Send` of a PUT_VALUE or a GET_VALUE reply carries `wire_of(r, ttl_of(r.expires, now))`, evaluated
at the send's clock reading (KG2: encoding happens in the same handler poll that writes the stream, and KG3 keeps
the readings in order). `encodes(c, r, w, now)` is then an obligation at the send, which is where KAD-05 is
expected to fail.

## 4. Sites: where each action happens, and what each finding should violate

| Code site | Segments (spec steps) | Expected |
|---|---|---|
| `put_record` | `PublishLocal` (the store write), then `StartQuery(Put, targets: None)` | discharges; note that the code stores with the record's own deadline and attaches the configured TTL only to the copy it publishes, which `query_record_source` must admit (§8 Q3) |
| `put_record_to` | `StartQuery(Put, targets: Some(..))` | KAD-03: `quorum_ok` counts distinct targets, the code counts the iterator's length |
| `get_record` | `Expire` if the local copy is expired; `StartQuery(Get)`; a local hit is reported at once (§8 Q1) | open: the spec has no local-hit output |
| `start_providing` / `stop_providing` | `StartProviding` or `RejectProviding` / `StopProviding` | KAD-07: the store can drop a full provider list's newcomer and still return `Ok` |
| `remove_record` | `RemoveLocal` | discharges |
| `QueryPool::poll` → `Waiting(Some(peer))` → `NotifyHandler` or `pending_rpcs` | `SendRequest` (for a lookup also the candidate's `contact`) | KAD-05 on a PUT_VALUE with a sub-second lifetime |
| the iterator's timeout in `next` | `Timeout` | discharges (K2 already proves the counters) |
| `query_finished` / `query_timeout` | `EndStep` (a PUT's lookup phase ending, a GET's end), `ReportPut`, `ReportClosest` | KAD-03 (`ReportPut`'s quorum); `EndStep` must cancel the step's pending requests, which the code does not do (§8 Q4) |
| `HandlerEvent::*Res` arms, `discovered` | `RecvResponse` / `RecvMismatch` | KAD-01: no binding of a GET reply's key or a PUT echo's key and value to the request; KAD-02: a late reply whose `rpc` was cancelled with its step is still applied to the query |
| `record_received` | `RecvPut` | KAD-06: with `record_ttl = None`, `expires.or(None).min(None)` is `None`, later than a finite received deadline |
| `provider_received` | `RecvAddProvider` | discharges (the sender check is in the arm) |
| GET / GET_PROVIDERS / FIND_NODE request arms | `ServeGet` (after `Expire`), `ServeGetProviders`, `ServeFindNode` | KAD-08 at the `closest_reply` clause (distinct peers), unreachable in practice |
| `PutRecordJob::poll` | per emitted record `SendPut` (as a request of a republish query), per removed record `Expire` | KAD-04: the expiry test runs on the snapshot copy, `Expire`'s guard is on the current record |
| `AddProviderJob::poll` | per emitted record `SendAddProvider` | KAD-04: the record may have been stopped or replaced since the snapshot |
| `connection_updated`, `add_address`, `address_failed`, `on_dial_failure`, `on_connection_closed`, `KBucketsTable::entry` | the routing steps of `routing.rs` | KAD-09 at most as a functional contract (the spec's addresses are a set) |

The maintenance passes are the deferred-effect window of `../method/failure-patterns.md` Pattern 1: one segment
per emitted or removed entry, with the snapshot as debt inside an open segment, as raft-rs's batch idioms.

## 5. Instrumentation rules

- No port statement changes. Instrumentation adds ghost fields (`Ghost<..>` on `Behaviour`, `Query`, the request
  and response messages), ghost operations (`open`, `ghost_set`, `ghost_send`, `close`) and proof blocks. The
  ledger gets a new class, **I** (instrumentation), one row per ghost field and per message variant touched;
  ghost code is erased and does not count against the verbatim share, which `port_diff_kad.sh` measures over
  executable lines only.
- Each handler-boundary function (the `NetworkBehaviour` methods, the public API) carries `requires old(self).inv()
  ensures self.inv()`; `inv` = coupling ∧ `log_inv` ∧ the log fully closed ∧ `wire_ok` ∧ the K2 `wf`s.
- Contracts that restate a fix are not allowed (the lesson of the first cut, `findings.md` §4): an obligation that
  fails is logged as it fails, against the spec clause it violates.

## 6. Boundary rows

The rows of roadmap §5 stand. K3 adds one row per code-violates-spec failure as it appears (so that the rest of
the proof proceeds without fixing the code), and makes KG2's contract concrete: (i) a response `HandlerEvent`
carries the `rpc` of the request whose stream delivered it; (ii) an inbound request's `request_id` identifies the
remote's stream, and a reply sent with it travels on that stream; (iii) the handler delivers each response at
most once. KG10 (the configuration's durations, K2) stays.

## 7. Work order

| Step | Content | Acceptance |
|---|---|---|
| K3-1 | `ghost_log.rs`: entries, `replay`, `log_inv`, the four lemmas, the base case (`init_node`) | verified on pinned and rolling Verus, no automatically chosen triggers. **Done 2026-10-06**: 12 items (the empty log, open, set/send, close, and the bookkeeping of what the open segment has sent) |
| K3-2 | the view of the store and the providers; the local API: `put_record` (store half), `remove_record`, `start_providing`, `stop_providing` | each closes its segment or has a failure-log entry (KAD-07 expected). **K3-2a done 2026-10-06**: the four close their segments; failure-log #1 (spec widened: `PublishLocal`) and #2 (KAD-07, KG12); the store's view is the `RecordStore` contract (KG5), `with_config` establishes `inv` from a fresh store (KG11). K3-2b, `MemoryStore`'s conformance to the contract: **done 2026-10-08**: `get`, `put`, `remove`, `add_provider`, `providers`, `remove_provider`, `with_config` verified against the trait's contract (views `records_view_m`, `providers_view_m` = a ghost record by class `gpv`; invariant `wf_m`: each key's list holds records for that key, each provider once, exactly the ghost record's, and `provided` is its part for the owner); `lemma_provided_conforms` for `provided`; KAD-07 caught at the store (failure-log #35, KG12) |
| K3-3 | the inbound request arms: `record_received`, `provider_received`, GET, GET_PROVIDERS, FIND_NODE; the contracts of `record_from_proto` / `record_to_proto` | KAD-06 and KAD-08 logged as they fail. **K3-3a done 2026-10-06**: `record_received` (five paths) and `provider_received` (four paths) close their segments; the consumed packet comes from KG2's contract (`transport.rs`), the clock order from KG3; failure-log #3–#6, KAD-06 caught (#4, KG13). The GET, GET_PROVIDERS and FIND_NODE arms need the routing table's view (`closest_reply`) and move to after K3-8. **K3-3b/c done 2026-10-06**: the closest-peers reply: the bucket schedule verified exactly (KAD-08 caught, failure-log #11, KG15), the reply proved a valid `closest_reply` from the schedule, the trusted sort and XOR geometry (failure-log #12, spec widened for the requester; #13, KAD-14, KG16). The GET, GET_PROVIDERS and FIND_NODE arms themselves (their segments) are logged with the dispatcher in K3-4/5 |
| K3-4 | the request identity: `Ghost<RpcId>` on the messages, `next_seq`/`pending`/`issued`, `SendRequest` from `poll` and from `pending_rpcs` | KAD-05 logged at the PUT emission. **K3-4b** (the swarm's connection events: dial failure, closed connection, address events) designed 2026-10-07, §12. **Part 1 done 2026-10-07**: `inv` gains `waits_ok`, kept at every site (`lemma_waits`, with `shrinks`; the send site needs a lookup's contact to issue its request, now part of `sent_one`); 564 verified. **Part 2 done 2026-10-07**: `on_swarm_event` verified (C1–C3; no new failure); a dial failure and a closed connection log `RequestFailed` per lookup that waited for the peer; KG2 gains the dial condition; 594 verified. **Part 3 done 2026-10-07** (C4): KG2's response clause restated (a lookup's request need not be pending; `axiom_request_outcome` removed, a failure's request now comes from `waits_ok`); `lemma_response` ties each response arm's `GenerateEvent` to one spec output (`reports_output`); failure-log #31 (a reply after its candidate failed is still reported, witnessed on upstream): a code violation, new KAD-18, gate KG30 (the user's decision; a first widening `RecvLate` withdrawn). K3-4b is complete |
| K3-5 | the response arms and `process_kad_response`: `RecvResponse` / `RecvMismatch` | KAD-01 and KAD-02 logged. **K3-5a done 2026-10-07** (§11): the dispatcher verified (`on_connection_handler_event_k3`) with the arms that serve requests (FIND_NODE, GET_VALUE), report a request's failure (`RequestFailed`), confirm or deny the protocol, and the K3-3 arms; the response arms and GET_PROVIDERS are shells, next (K3-5b). New boundary row KG27; failure-log #26 (decided later: a code violation, KAD-17). **K3-5b part 1 done 2026-10-07**: the three lookup response arms verified under KG28 (KAD-01, #27/#28) and KG29 (new KAD-16, #29); left: `PutRecordRes` (the PUT echo half of KAD-01) and GET_PROVIDERS requests. **K3-5b part 2 done 2026-10-07**: `PutRecordRes` verified under KG28 (#30, the PUT echo half of KAD-01); `inv` gains `puts_ok`; left: GET_PROVIDERS requests. **K3-5 COMPLETE 2026-10-07 (part 3)**: GET_PROVIDERS requests verified without a new failure; every arm of the dispatcher refines the spec. KAD-02 is not reachable inside the gate (it needs a query that continues after an external `finish`, i.e. bootstrap or `query_mut`, K7) |
| K3-6 | the query lifecycle: `QueryPool` and `Query` opened; `StartQuery`, `EndStep`, `ReportPut`, `ReportClosest`, `Seed`, `Timeout` over the closest and fixed iterators; the K2 leftovers of `query.rs` and `ProgressStep` | KAD-03 logged. **K3-6c part 1 done 2026-10-06**: the query view (§9 D1/D2: a pool query's `kind`, `required`, `step`, `found`, `referrer` and `replies` come from its ghost record, set at the start from the values the code passes; that `QueryInfo` carries the same record is the obligation of `SendRequest`, 6d), `query_inv` in `inv`; `put_record`, `start_providing` and `put_record_to` log `StartQuery` and the seeds (`log_new_query`); failure-log #14/#15 (spec too strict: no liveness guard on a publication's start, a published copy may expire earlier than the stored record; §8 Q3), #16 (KAD-03, KG21), #17 (spec too strict: a node may originate a publication without storing the record). **K3-6c part 2 done 2026-10-06**: `get_record`, `get_closest_peers` (and `get_n_closest_peers`), `get_providers` start their queries; expired local copies are logged as `Expire` / `ExpireProvider`; the local hits are the new steps `ReportLocal` / `ReportLocalProviders` (failure-log #18/#19, spec too strict; §8 Q1). A `GetClosestPeers` query's key is the spec key of the walk's target bytes. `address_failed` moves to K3-4 with its callers (`on_connection_established`, the dial-failure arm), which are not coupled yet; its effect on the spec is the lookup's maintenance, and its walk over the pool touches only the queries' address books (transport, D9). **K3-6d design** §10 (2026-10-07); **6d-1 done**: `QueryPool::poll` verified with a per-outcome contract. **6d-2 done 2026-10-07**: `query_finished` / `query_timeout` log every query's end (failure-log #20: a closest-peers query's number of results is the application's, spec too strict, `FindNode { count }`; #21: two invariants on a publication's acknowledgements, proof incomplete, kept by K3-5's response arm); bootstrap gated off (KG22). **6d-3 done 2026-10-07**: `Behaviour::poll` verified; every request it hands out is a spec `SendRequest` / `SendAddProvider` whose wire content the code's request matches (failure-log #22 spec too strict: an overdue record re-originated; #23 KAD-05, KG25; #24 new KAD-15, KG26; #25 spec too strict, §8 Q2: announced addresses are the node's choice). K3-6 is complete |
| K3-7 | the maintenance jobs with their snapshot segments | KAD-04 logged. Designed 2026-10-07 (§13). **Part 1 done 2026-10-07**: KG24 lifted (`with_config` takes the job intervals; `inv` keeps `jobs_ok`); the jobs' `poll` contracts (`job_removed`; a provider job's snapshot copies never expire, `own_snapshot`, through `provided_owned_k3`, KG5); `run_jobs_k3` verified, the record job's removals logged as `Expire` (`lemma_job_expires`): KAD-04 case A caught (failure-log #32, gate KG31); `start_add_provider` / `start_put_record` shells until part 2. **Part 2 done 2026-10-07**: both verified (`StartQuery` and the seeds, as `start_providing` and `put_record`); KAD-04 case B caught (failure-log #33, gate KG32) and a new face, case D, an outdated record republished (failure-log #34, gate KG33). K3-7 is complete; KAD-04 case C stays pending |
| K3-8 | the routing table (K0b actions) through `KBucketsTable` and `entry.rs`; the K2 leftovers of `entry.rs` and `kbucket.rs` | KAD-09 classified. **Moved ahead of K3-4 to K3-6 (2026-10-06)**: the query view needs it (`Seed` requires the peer to be in the table) and so do the GET, GET_PROVIDERS and FIND_NODE replies (`closest_reply`). **K3-8a done**: the bucket's view (entries by rank with their status, the pending candidate) with distinct entries as an invariant, and functional contracts for every bucket mutator, all verified. **K3-8b done**: the entry API and `KBucketsTable::entry` verified (new-style `&mut` contracts; the four `expect("...; QED")` discharged). **K3-8c done**: the spec's table is the code's (`gtouched`, `table_inv`); every `apply_pending` the table does is logged (`table_log.rs`); failure-log #7 (`JoinPending`) and #8 (`bucket_size`), both spec too strict. **K3-8d/e done**: `remove_peer`, `remove_address`, `add_address` refine the spec; failure-log #9 (`SetPending` for application peers) and #10 (zero pending timeout), both spec too strict. **K3-8f done**: `connection_updated` refines the spec (no new failure; it assumes a peer reported connected runs in server mode, the handler's KG2 clause to be stated when the handler events are coupled). Left for later: `address_failed` (its address lookup goes through `Option::as_mut().and_then(..)` and it walks the query pool; its only effect on the spec is the lookup's maintenance) moves to K3-6; the public `kbuckets()`/`kbucket()` hand the application iterators that apply pending candidates lazily, after the call returns. **K3-8g done** (the user chose catch-up over a gate): the invariant relates the live table to the logged one (`gtab`) by at most one maintenance per bucket, and every entry point that touches the table first logs that maintenance (`catch_up`) |
| K3-9 | the failure log closed; `findings.md` §4 rewritten from it (K6) | every gate path closes or has a boundary row. **Done 2026-10-08** (§14): every failure classified (35 entries); `handle_pending_outbound_connection` verified behind a shell (its table lookup logged); the rest of the API under KG34 or KG20; `findings.md` §4 is the detection record. **K3 is complete** |

## 8. Questions left to the work, with the default taken

- **Q1. `get_record`'s local hit.** The code reports a locally stored record as the query's first result
  (`peer: None`). The spec's `Output::Found` names a remote peer and a request. Default: widen the spec with a
  local-hit output, guarded by the record being stored and live (a general action, as `feedback-abstract-spec`
  asks), and record the widening and its reason in the failure log. **Taken 2026-10-06** (failure-log #18, and #19
  for the providers).
- **Q2. The addresses of the local provider.** The store keeps the local node's provider record without
  addresses; the ADD_PROVIDER request carries the external addresses captured when the publication's lookup ended.
  The spec sends `provided[key]`, fixed at `StartProviding`. Default: the view of `provided[key]` is the address set
  the node currently advertises, and `StartProviding` / a new `UpdateProvided` step lets it change; whether the
  stale addresses of KAD-04's third case then violate `SendAddProvider` is decided when K3-7 runs. **Taken otherwise
  2026-10-07** (failure-log #25, the user's decision): `SendAddProvider` announces whatever addresses the node chooses.
- **Q3. The record a publication sends.** `put_record` stores the record with its own deadline and publishes a copy
  whose deadline may be the configured TTL. `query_record_source` asks the published record to be the stored one or
  one found by a query. Default: widen `StartQuery(Put)` to admit the stored record with a deadline no later than
  the stored one (the receiver may shorten anyway); logged as a widening. **Taken 2026-10-06** (failure-log #15).
- **Q4. Ending a step without cancelling.** The code ends a PUT's lookup phase by replacing the iterator; requests
  still in flight are not cancelled, and their replies are matched by `query_id` alone. The spec's `EndStep` cancels
  them. This is KAD-02's mechanism, and no widening is taken: the failure is logged at the late reply's arm.
- **Q5. One clock reading per segment** (§1). Default as stated there; any split is recorded.

## 9. K3-6 design: the query view (written against the code before the work, 2026-10-06)

The closest and fixed iterators are coupled (K3-6a): the closest iterator reads as the spec's candidates and
its `next`, `on_success`, `on_failure` and result are the spec's `contact`/`Timeout`, `learn`, `failed`, `ready`
and `closest_set`; the fixed iterator emits only the peers it was built with. This section fixes how the pool
and the queries above them read, before the work.

**D1. Where the query ghost state lives.** On `Behaviour`, keyed by `QueryId`, not in `Query`: a step counter,
the records found, the referrers and the replies, the candidates of a finished lookup step, and the queries the
pool has removed. `Query::new` and the pool's `continue_*` stay as they are; the ghost maps change where the
behaviour starts, advances and ends queries.

**D2. `queries`.** The spec's `queries` is the union of the pool's queries (active) and the removed ones (a ghost
map, inactive). A pool query reads as: `kind` from its `QueryInfo` (D3); `step` the ghost counter; `active`
true; `required` the PUT quorum; `acks` the PUT phase's `success` as a set of ranks; `found` ghost; `cands` the
closest iterator's candidates while the query looks up, otherwise the ghost copy taken when the lookup ended
(D4); `referrer`, `replies` ghost. `next_query` is the pool's `next_id`.

**D3. Kinds.** `GetClosestPeers` and `Bootstrap` read as `FindNode { key }`; `GetRecord` as `Get`; `GetProviders`
as `GetProviders`; `PutRecord` as `Put { record, targets }` (`targets: Some` for `put_record_to`); `AddProvider`
as `FindNode { key }` for its lookup, after which its ADD_PROVIDER sends are the spec's `SendAddProvider`, which
belongs to no query. Bootstrap is outside the gate (roadmap K7); it reads as above so that the view is total, and
its sites are not coupled yet.

**D4. The PUT's second step.** The code replaces the lookup's closest iterator by a fixed iterator over the
lookup's result (`continue_fixed`); the spec keeps the lookup's candidates and asks each publication target to be
`among_closest` of them. The ghost copy of the candidates is taken where the code takes the result; the fixed
iterator's members are the result (K3-6a), which `lemma_result` proves is `closest_set`, i.e. `among_closest`.

**D5. Gates.** `disjoint_query_paths = false` (the disjoint iterator is K7); the view reads a `ClosestDisjoint`
iterator as no query and the gate keeps the pool free of them.

**D6. Exec obligations not met in K2.** `Query` and `QueryPool` were opaque in K2. Entering `verus!` they bring
the counters of `QueryStats` (`u32 += 1`) and the identifier `next_id.wrapping_add(1)`; whatever the verifier
reports is logged (K2-class, in `port-audit.md`), not hidden by a contract.

**D7. Expected failures.** `get_n_closest_peers` lets the application choose the number of results; the spec's
`ReportClosest` uses the replication parameter (spec too strict, or a gate). `EndStep` cancels the step's pending
requests, which the code does not do (§8 Q4: KAD-02, at the late reply's arm, K3-5). `ReportPut`'s quorum and
`put_record_to`'s duplicate targets (KAD-03).

**D8. Order.** 6b: `QueryPool`, `Query`, `QueryPeers` into `verus!` (exec safety, the views of D2–D4, the gate of
D5). 6c: the behaviour's query view replaces the stand-ins `gqueries`/`gnext_query`; the API that starts queries
(`get_record`, `put_record`, `put_record_to`, `get_closest_peers`, `get_providers`, `start_providing`) closes
`StartQuery` and `Seed`. 6d: `QueryPool::poll` and the behaviour's `poll` (`SendRequest`, with K3-4's request
identity), `query_finished`/`query_timeout` (`EndStep`, `ReportPut`, `ReportClosest`); the response arms are K3-5.

**D9. The transport is trusted, not coupled (user's decision, 2026-10-06).** Dialing, holding a request in
`Query::pending_rpcs` until the connection is up, draining it in `on_connection_established`, and the handler's
streams and encoding are transport, not protocol logic, and are not coupled step by step. A request's
`SendRequest` closes where `QueryPool::poll` hands the peer to the behaviour (the request is in flight from then
on; the spec's network delays and loses packets); a trusted contract (boundary row KG20) states that what the
behaviour hands to the handler, directly or after the dial, leaves as that request's packet or is lost, and KG2
keeps stating that a response event carries the identity of the request whose stream delivered it. No ghost
`RpcId` is threaded through `HandlerIn`/`HandlerEvent`/`pending_rpcs`. Two things stay coupled: the encoding of a
published record (`record_to_proto`, where KAD-05 lives: the contract says the handler encodes at the send, with a
reading no earlier than the poll's), and the effect of a transport failure on the query (`on_dial_failure`,
`QueryError`, a closed connection: the candidate fails), for which the spec gets a general step.

## 10. K3-6d design: requests and query ends (written against the code before the work, 2026-10-07)

**E1. `QueryPool::poll` (6d-1).** The loop `for (&query_id, query) in self.queries.iter_mut()` becomes a loop over
the map's keys in its iteration order (a trusted forward that lists them, as `btree_keys` does for a `BTreeMap`)
with `get_mut` (T3; the same queries visited in the same order, the same `break`s). Its contract, per outcome:
every query visited advanced by `Query::next` (candidates timed out, the spec's `Timeout`), at most one of them
contacting the peer it returns (`Waiting(Some((query, peer)))`, the reference handed back new-style: the pool
holds what the caller leaves in the query), or one removed and returned (`Finished`, `Timeout`); nothing else
changes. `QueryPoolState` enters `verus!`.

**E2. `Behaviour::poll` (6d-2).** The function runs the periodic jobs and the automatic bootstrap before its event
loop. Until K3-7 (jobs) and K7 (bootstrap) they are gated off: `with_config` requires no record replication or
publication interval, no provider publication interval, no periodic bootstrap interval and no automatic bootstrap
throttle (boundary rows, to be deleted by those steps). In the loop: draining `queued_events` changes no spec
state; `take_applied_pending` reports maintenance already logged (`catch_up`); the pool's outcomes are logged:

- each timed-out candidate of each query the pool visited: `Timeout { query, peer }`;
- `Waiting(Some((query, peer)))`: `SendRequest { query, peer, ttl }` with the request `to_request` builds (its
  contract maps a `QueryInfo` to the spec's request body), the pending and issued maps and `next_seq` (the
  stand-ins become real), the packet as the segment's send. Whether the behaviour notifies a connected handler,
  dials and parks the request in `pending_rpcs`, or drops a request to itself, the request is in flight from
  here (D9, KG20; a dropped one is a lost packet). An ADD_PROVIDER request of a provider publication's second
  phase is `SendAddProvider`, which belongs to no query (D3);
- a PUT request's record is encoded by `record_to_proto` at the send (KG20): the wire TTL is the record's
  remaining lifetime in whole seconds at a reading no earlier than the poll's. `encodes` asks the record to be
  live then and the TTL within a granularity of its remaining lifetime. Expected failures: an expired record sent
  with a one-second TTL (failure-log #1, #14), KAD-05 (a sub-second lifetime).

**E3. The PUT record.** A PUT query's spec record is its ghost record's (set at the start); the code sends the
record in its `QueryInfo`. `query_inv` gains: for a PUT query of the pool, the ghost record's key, value,
publisher and deadline are those of the info's record. The starts establish it.

**E4. Query ends (6d-3).** `Finished` and `Timeout` go to `query_finished` / `query_timeout`: a lookup's end is
`ReportClosest` (D7: `get_n_closest_peers` lets the application choose the number of results, the spec uses the
replication parameter), a GET's end `EndStep { finish: true }`, a PUT's lookup phase `EndStep { finish: false }`
followed by the publication phase on a fixed iterator over the lookup's result (D4), its end `ReportPut` (KAD-03,
gated by KG21 at `put_record_to`). The ghost record of a query the pool removes keeps it, inactive (D2).
`EndStep`'s cancellation of the step's pending requests is not done by the code (§8 Q4: KAD-02, logged at the
late reply's arm in K3-5).

## 11. K3-5 design: the handler's events (written against the code before the work, 2026-10-07)

`on_connection_handler_event` dispatches every event a connection handler delivers. Its arms are the inbound
requests K3-3 left (FIND_NODE, GET_PROVIDERS, GET_VALUE), the responses to the node's own requests, and a request's
failure.

**F1. The dispatcher.** As for `poll`, the trait method's body becomes a verified inherent method (T13-shell)
that requires and keeps `inv`.

**F2. Inbound requests.** KG2 gains one clause per request kind: the event is that request's packet from the
source, on a stream the source opened. The reply the behaviour queues (`NotifyHandler { event: *Res { request_id } }`)
is the reply packet on that stream (KG2/KG20). FIND_NODE is `ServeFindNode` (its closer peers are K3-3c's
`closest_reply`); GET_PROVIDERS is one `ExpireProvider` per expired entry (each at its own clock reading, §1)
and `ServeGetProviders`, whose segment takes the first reading (a provider live at a later reading was live at
an earlier one); GET_VALUE is `Expire` for an expired record and `ServeGet`, the record encoded at the send
(KG25, as for a publication). `provider_peers` looks up a provider's addresses in the routing table (`entry`):
that walk's maintenance is logged first (`catch_up`).

**F3. Responses.** KG2 gains: a response event (`FindNodeRes`, `GetProvidersRes`, `GetRecordRes`,
`PutRecordRes`) for query `q` from `source` is a response packet on the stream of a request the node issued to
`source` for `q`, its body the event's content. Which of those requests it answers is not known to the
behaviour: the proof must hold for any of them. `RecvResponse` accepts a response only to a pending request of
the query's current step whose kind it matches; otherwise the code must leave the spec state unchanged. Expected
failures: KAD-01 (a GET reply's record for another key, a PUT echo of another key or value: `request_matches`)
and KAD-02 (a late reply to a request the step's end cancelled, or to an earlier step, applied to the query).
`discovered` is the spec's `learn` (the closer peers other than the node become candidates referred by the
source); the addresses it files are the transport's (D9). A GET reply's record is `found` and a `Found` output;
a PUT echo is an acknowledgement; GET_PROVIDERS' providers are a `Providers` output. The two invariants of #21
(a publication's acknowledging peers distinct, a met quorum finished) are kept here.

**F4. A request's failure.** `QueryError` (a stream error, an unsupported protocol, a timeout of the stream)
and, later (K3-4), a dial failure are a new general spec step `RequestFailed { seq }`: a pending request is
dropped without a response, and a lookup's candidate fails (the transport-failure step D9 announced). The same
ambiguity as in F3 applies: an error about an earlier step's request fails the current step's candidate.

**K3-5a as built (2026-10-07).** F1, F4 and the FIND_NODE and GET_VALUE halves of F2 are done. The KG2 clause for
an outcome (F3, F4) is stated once, `transport::axiom_request_outcome`: the outcome concerns some request the node
issued to the source for the query, and while the query is active and in the step that request was issued at, the
request is still pending (a stream yields one outcome). The proof reads the spec's pending requests through the
code's candidates with three facts: the node-local invariants of `binding.rs` and `lookup.rs` hold of the state the
log replays to (`node_inv.rs`, `lemma_log_node_ok`, by induction over the log's segments), a request's step is its
query's (`step_ok`, new), and a lookup in the pool is in its first step (`pq_ok`). So a failure that changes a
candidate is the failure of the pending lookup request to it, and is `RequestFailed`. The `ProtocolConfirmed` arm
needs the newcomer to run in server mode; the handler does not ensure it on the inbound path (KG27, failure-log #26:
a code violation, KAD-17, decided 2026-10-07).

**K3-5b part 1 as built (2026-10-07).** A response for query `q` from `p` is `RecvResponse` exactly when `q` is a
lookup in the pool; any other response changes nothing the spec sees. For a lookup, the request it answers is
pending (KG2 with `step_ok` and "a lookup is in its first step"), so `p` is a candidate the lookup waited for,
and since a lookup in the pool has not finished (now an invariant of every lookup), the iterator learns from the
reply (`on_success_collected`'s new completeness clause). What the code does not ensure is that the reply matches
the request (KG28) and that it learns only the closer peers (KG29).

**K3-5b part 2 as built (2026-10-07).** A publication counts an acknowledgement once per target only because its
fixed iterator emits each target once and a PUT_VALUE request leaves only for the target just emitted; the spec
allows a resend, so this is a property of the code, kept in `inv` as `puts_ok`. The request an echo answers is a
PUT_VALUE request of the publication's own step (KG28 with the request steps of `step_ok` and `pq_ok`), hence the
pending one to the source.

**K3-5 as finished (2026-10-07).** Every handler event is coupled. The trusted clauses it added are KG2's request
and outcome clauses (`axiom_inbound_*`, `axiom_request_outcome`, `axiom_response`; the last is the entry premise `response_premise` since A17b), KG20's reply encoding
(`reply_encoded_at`), and the three gates of code violations, KG27 (KAD-17, failure-log #26), KG28 (KAD-01) and KG29
(KAD-16). KAD-02, the other finding this step was expected to meet, needs a query phase that a late reply can
reach after an external `finish`; inside the gate (no bootstrap, `query_mut` outside the verified region) the
request steps make every reply that changes a query an answer to one of its current requests.

## 12. K3-4b design: the swarm's connection events (written against the code before the work, 2026-10-07)

`on_swarm_event` hands the behaviour the swarm's view of its connections: a connection established, closed, a
dial that failed, a connection whose remote address changed, and the node's own listen and external addresses.
Of the state these events touch, the spec sees the routing table's entries and their status, and a lookup's
candidates. It does not see addresses (the table's address books and a query's are the transport's, D9), the set
of connected peers, or the connection map.

**C1. The shell.** As for `poll` and the handler events, the trait method's body becomes a verified inherent
method (T13-shell) that requires and keeps `inv`. The listen and external address sets and the automatic choice of
the node's own mode change nothing the spec sees; the `NewListenAddr` arm triggers the bootstrap, which the gate
keeps disabled (KG22): `trigger` must keep `disabled()`.

**C2. Address events.** `address_failed` (from `on_connection_established`'s failed addresses and the dial
failure's transport errors) and `on_address_change` edit the address book of a table entry (`entry.value()`) and
those of the queries; the table's view, being entries and status, stays. They log nothing. KAD-09 (a replaced
address that duplicates one already listed) stays outside the spec, whose addresses are a set.

**C3. A dial failure and a closed connection.** Both tell every query in the pool that the peer failed
(`Query::on_failure`), the second only when the peer's last connection closed, and the second also reports the
peer disconnected to the table (`connection_updated`, K3-8f). A lookup that waited for the peer fails it; this is
`RequestFailed { seq }` for the lookup's request to the peer, one segment per such query. Unlike a stream's error,
no event names the request; the proof finds it with a new invariant, `waits_ok`: a lookup in the pool that has not
finished has, for each candidate it waits for (waiting or timed out), a pending request to that candidate. A
publication's second phase also fails its target in its iterator, which the spec does not see (the publication's
candidates are its ghost record); its request stays pending in the spec. The pool walk
(`for query in self.queries.iter_mut()`) becomes a loop over the pool's identifiers with `get_mut` (T3, as in
`QueryPool::poll`). The dial error that the code marks `unreachable!` (`DialPeerConditionFalse(Always)`) needs a
trusted clause: the swarm never reports it (KG2).

**C4. The outcome clauses of KG2, restated.** K3-5 states that an outcome on a stream concerns a request that is
still pending while its query's step lasts (`axiom_request_outcome`, `axiom_response`, now `response_pkt`): a stream yields one outcome,
and only an outcome removed a pending request. C3 removes pending requests without an outcome: the request may be
in flight on another connection (a dial failure while connected) or parked in the query's `pending_rpcs`, which
the dial failure does not clear and the next connection to the peer sends. So the two clauses lose "pending" and
keep what the transport ensures: the outcome concerns a request the node issued to the source for the query. With
`waits_ok` and no-recontact (`node_lookup_ok`), a lookup that still waits for the source has that request pending.
A response for which the lookup no longer waits changes no candidate in the code; where the code still reports an
output from it (a GET_VALUE reply's record, a GET_PROVIDERS reply's providers), the spec has no step, and the
expected result is a failure for the user to classify (code violation: a reply accepted after its request failed,
KAD-02's family; or spec too strict).

**Order.** Part 1: `waits_ok` in `inv`, kept by every site that changes a lookup's candidates or the pending
requests. Part 2: C1–C3. Part 3: C4, the response and error arms re-proved under the restated clauses.

## 13. K3-7 design: the periodic jobs (written against the code before the work, 2026-10-07)

`poll` runs two jobs before the query pool (KG24 has gated them off so far). `AddProviderJob` copies the node's own
provider records into a snapshot when its interval elapses, then, one call at a time, removes each snapshot copy that
has expired (`store.remove_provider`) and hands back the next live one, for which the behaviour starts a provider
publication (`start_add_provider`). `PutRecordJob` does the same with the stored records (`store.remove` for an
expired copy; the next live one, its deadline set from the TTL when it is the node's own record on a publication run,
starts a record publication, `start_put_record`). The snapshot is held across `poll` calls; the store is not frozen
in between.

**J1. The gate lifted.** `with_config` accepts the job intervals again (`Config::kg24` keeps only the bootstrap
half, KG22); `inv` keeps the jobs well formed instead of absent. `run_jobs_k3` becomes a verified body (the
`for i in 0..num` loops stay as they are, or become index loops, T3).

**J2. A job's removal.** A job's `poll` ensures what it did to the store: the keys (provider keys) of the snapshot
copies it removed, each copy expired at the reading `now`, and no other change. The behaviour logs one `Expire`
(`ExpireProvider`) per removal that changed the store. The guard is on the record stored *now*: `Expire` requires
the current record under the key to have expired. The code checks the snapshot copy, which may have been replaced
since the snapshot (a new `put_record`, an inbound PUT). Expected failure: KAD-04 case A, for records and for
provider records.

**J3. A job's emission.** `start_add_provider` and `start_put_record` become verified and log `StartQuery` (as
`start_providing` and `put_record` do, `log_new_query`). A provider publication in the pool must be for a key the
node still provides (`providing_ok`, KG26): the snapshot copy may belong to a key the application stopped providing
after the snapshot. Expected failure: KAD-04 case B. A record publication's `StartQuery` requires the record to be
the stored one up to an earlier deadline, one a query found, or an origination (`query_record_source`): the snapshot
copy may have been replaced or removed since. Expected failure: a fourth face of the snapshot window, publishing a
record that is no longer stored; to be classified when it appears. KAD-04 case C (stale addresses) stays pending:
since failure-log #25 the announced addresses are the node's choice, and `start_add_provider` passes only the key.

**Order.** Part 1: J1 and J2 (the jobs' `poll` contracts, the removals logged). Part 2: J3.

## 14. K3-9: the entry points, closed (2026-10-08)

Every way into the behaviour, with what covers it.

| Entry point | Status |
|---|---|
| `with_config` | verified: establishes `inv` from a fresh store under the gates (KG10, KG11, KG13, KG16; KG18 and KG22 lifted in K7) |
| `put_record`, `put_record_to`, `remove_record`, `get_record`, `get_closest_peers`, `get_n_closest_peers`, `get_providers`, `start_providing`, `stop_providing`, `add_address`, `remove_address`, `remove_peer`, `find_closest_local_peers` | verified: `inv` in, `inv` out, every change logged |
| `poll`, `on_connection_handler_event`, `on_swarm_event`, `handle_pending_outbound_connection` | verified bodies behind T13 shells (`poll_k3`, `on_connection_handler_event_k3`, `on_swarm_event_k3`, `handle_pending_outbound_connection_k3`) |
| `handle_established_inbound_connection`, `handle_established_outbound_connection` (`preload_new_handler`) | the transport (KG20): a handler is created and the requests parked for a dial are handed to it; the spec logged them at `poll` |
| `bootstrap` | verified (K7-1, §15): `StartQuery(FindNode)` for the node's own key and its seeds, counted by the status |
| `kbuckets`, `kbucket`, `get_closest_local_peers` | the lazily applied maintenance of the walks the application drives, logged by the next entry point (`catch_up`, K3-8g; KG34) |
| `Behaviour::new`, `store_mut`, `iter_queries_mut`, `query_mut`, `set_mode` | outside the verified API (KG34; `query_mut` also KG22) |
| `protocol_names`, `mode`, `iter_queries`, `query` | read-only (KG34) |

## 15. K7-1 design: bootstrap (written against the code before the work, 2026-10-08)

Bootstrap is the last query kind outside the gate (KG22). It is a lookup of the node's own key followed by one lookup
per bucket farther than the first non-empty one, each for a random key falling in that bucket; the code runs them
all under one `QueryId`: when a phase ends (`query_finished`, or `query_timeout`), the bootstrap arm takes the next
target and puts a fresh closest iterator under the same identifier (`continue_iter_closest`). Requests of the ended
phase are not cancelled. Their replies are matched by the identifier alone, so a reply of the earlier phase from a
peer the new phase waits for is accepted as that peer's answer for the new target: KAD-02's mechanism (§8 Q4). The
first cut reached it with the application's `query_mut(..).finish()`; inside the gate a phase can also end with
requests in flight on its own (the closest iterator finishes once its closest `num_results` candidates answered,
farther ones may still be waited for; a timed-out phase continues too).

**B1. The spec's step.** A new action `Continue { query, key }`: an ended node lookup (`FindNode`, not active) starts
over for a new key under the same identifier: `kind` becomes `FindNode { key, count }` (the same `count`), `step`
grows by one, the query is active again with no candidates (the seeds follow as `Seed` steps), `found`, `referrer`,
`replies` empty; pending requests stay as they are (the ending step cancelled the query's), no packet, no output.
The libp2p specification describes bootstrap as these lookups; the spec does not fix the targets (the code draws
them at random), so any key is allowed. Whether the action is restricted to bootstrap queries is not the spec's
concern: any ended node lookup may continue.

*B1 as built (2026-10-08).* `Step::Continue` in `node.rs`, guarded by `reported` (no `Closest` output names the
query: the result theorem reads the query's state; other outputs cannot name a node lookup). The lookup facts became per step: a pending request is of its query's current step (`pending_ok`),
an issued lookup request of the current step went to a contacted candidate (`issued_ok`), two lookup requests of one
query go to different peers when they are of the same step (`node_lookup_ok`; `theorem_no_recontact` now says so),
and an issued request's step is at most its query's (`node_struct_ok`, `issued_ok`). A node lookup's request of an
earlier step may carry another key (`issue_consistent`), and `grows` lets a node lookup change its key. Proofs:
`lookup.rs` (the `Continue` case; `lemma_lookup_query_change` takes the step), `binding.rs` (`lemma_continue`),
`node_inv.rs` (the `Continue` case; `lemma_node_steps` reads the lookup facts). The port is untouched by it.

**B2. The code's sites.** `bootstrap()` is `StartQuery { FindNode { key: local key, count: K_VALUE } }` with the table's
closest peers as seeds, as `get_closest_peers`; with no known peer it starts nothing (`NoKnownPeers`). The bootstrap
arms of `query_finished` and `query_timeout` end the phase as any lookup (`EndStep { finish: true }`, no output; the
`Bootstrap` progress event carries the target and a count, no protocol state); when a target remains they log
`Continue` and the seeds of the new iterator. The targets (random keys tried against a bucket) and the walk over the
buckets that picks them are trusted for what they return (any keys; the walk's maintenance logged as the other
walks', K3-8g).

**B3. The view.** `pq_ok` admits a bootstrap query: it looks up, its spec kind is `FindNode` for the iterator's target
with `count` the iterator's `num_results`; its spec step is the ghost counter, no longer always 0. The clause
"a lookup is in its first step" becomes "a lookup's step is its query's spec step", and every place that relied on
step 0 (the response arm: the request a reply answers is the pending one, because a lookup contacts each peer
once) is re-proved per step.

**B4. Expected failure.** The response arm: a reply from `source` for a bootstrap query whose current phase waits for
`source` may answer a request of an earlier step (issued, no longer pending: the ending step cancelled it), and the
code learns from it. No spec step consumes it (`RecvResponse` needs the pending request). This is KAD-02, logged as
a failure at that arm; the gate, if the user rules it a code violation as KAD-18, is "a reply that changes a lookup
answers a request of the query's current step".

**B5. Automatic bootstrap.** `with_config` requires no periodic interval and no throttle and `inv` keeps the status
disabled (KG22). Lifting it couples `poll`'s bootstrap timer (it calls `bootstrap()`) and `bootstrap_on_low_peers`
(a timer only). Done after B1–B4.

**B6. What stays out.** `query_mut(..).finish()` and the rest of KG34.

*B2–B5 as built (2026-10-08).* `bootstrap()` verified: `catch_up`, the table's closest keys collected (T9-call
`collect_vec`, as upstream collects), `NoKnownPeers` with no peer, otherwise `on_started` and `log_new_query` for
`FindNode` of the node's own key (the local key is an honest key, a new clause of `inv`). The arms
(`bootstrap_finished_k3`, `bootstrap_timeout_k3`) are verified: the finished arm ends the phase (`log_end_step`;
`query_timeout`'s `log_timeout` does it for the timeout arm), takes the targets (the closure's walk is the shell
`bootstrap_targets_k3`, KG36), and either continues (`continue_phase_k3`: `catch_up`, the next iterator by
`continue_iter_closest`, now with a contract, and `log_continue`: the walk's maintenance, `Continue`, the seeds)
or finishes (`on_finish`). Both rest on two invariant facts: `boot_ok` (the status counts every bootstrap query in
the pool; `on_finish`'s `debug_assert!` on an empty counter is an abort; `log_removed` hands the arm a count with room,
`boot_room`), and `announce_ok`'s new clause (a first phase looks up the node itself: the arm's `debug_assert_eq!`).
The phase that ends reported no result because its spec query was active (`closest_ok`), which `Continue` needs.
`pq_ok` admits a bootstrap query (a node lookup of its target, `step` not last, the target its peer's key); the
request it sends is `FIND_NODE` for the target's peer identity. Automatic bootstrap: `inv` no longer keeps the
status disabled and `with_config` no longer requires KG22 (`Config::wf` already bounds the periodic interval, KG10);
`poll`'s timer calls the verified `bootstrap()`. The response arm failed where expected (B4): failure-log #36,
KAD-02, gate KG37. 657 verified.


## 16. K7-2 design: disjoint paths (written against the code before the work, 2026-10-08)

With `disjoint_query_paths`, a lookup runs `parallelism` closest iterators side by side (S/Kademlia's disjoint
paths, `ClosestDisjointPeersIter`). All start from the same known peers. The first path to yield a peer sends the
request and owns the peer (`contacted_peers`, `initiated_by`); a reply's closer peers reach only the owner, and the
other paths learn only the outcome, without referrals. That keeps the paths disjoint: a path's candidates come from
the table or from replies to its own requests. A path that yields a peer someone else contacted joins that contact:
while the reply is outstanding it waits, and afterwards it gets the cached outcome (`ResponseState`). The result is
the union of the paths' results, closest first, without duplicates.

**C1. The spec.** A lookup gets `paths: Seq<Map<PeerId, Cand>>` (empty for an ordinary lookup, whose candidates stay
`cands`) and `owner: Map<PeerId, nat>`; `cands` becomes the outcome of the one request to each contacted peer (the
shared state). The steps:
- `SendRequest` contacts a peer from path `i` that no path contacted: `owner[p] = i`, the path's state and `cands[p]`
  are `Waiting`.
- `Join { query, path, peer }`: path `i` takes a peer that another path contacted. The path waits while the request
  is outstanding (`cands[p]` is `Waiting`); otherwise it gets the recorded outcome.
- A reply (`RecvResponse`): the owner path learns the closer peers; every path waiting on `p`, and `cands[p]`, become
  `Succeeded`. Failures (`RecvMismatch`, `RequestFailed`) are the same with `Failed` and no learning.
- `Timeout`: per path.
- `ReportClosest`: every path `ready`; the reported set is the union of the paths' `closest_set`.

Theorems: the existing ones per path, and *path disjointness*: a candidate of path `i` came from the table or was
referred by a peer that path `i` owns (`theorem_candidate_provenance`, per path).

**C2. The view.** A `ClosestDisjoint` iterator reads as `paths` (its iterators' candidates), `owner`
(`contacted_peers`' `initiated_by`), and `cands` (the response cache: `Waiting`, `Succeeded`, `Failed`). `next`
(the cycle over the paths, `unreachable!` arms) is coupled like the closest iterator's `next`, one path at a time.

**C3. Expected failure (KAD-10).** When a reply reaches a peer whose owner path has finished, the owner does not
accept it (`updated = false`), so the cache stays `Waiting`, although waiting paths took the outcome. A path that
later joins that peer then waits for a request that is no longer outstanding. The spec's `Join` gives it the recorded
outcome. The failure is expected at the response arm (the cache is not the recorded outcome), or at `next`, where a
path waits without an outstanding request (`waits_ok`).

**C4. Cost.** The `Query` record gains two fields: every query construction changes (four in the spec, one in the
port's log). `lookup.rs`'s invariants get a per-path form, `binding.rs` is unaffected (requests keep their kinds),
and the port couples a second iterator (about 700 lines of upstream code). This is larger than K7-1.

*C1–C3 as built (2026-10-08).* The spec (C1) is as designed, with each path's own referrers and a `done` flag (a
finished path changes no more; the code finishes paths early, so `FinishPath` has no readiness guard and `ReportPaths`
asks every path to be ready). `paths.rs` proves `query_paths_ok` of every behavior: every owned peer was contacted by
a path that knows it as contacted, every contacted peer has an owner, and a path's candidates came from the table or
from the reply of a peer the path owns and that answered (`theorem_disjoint_paths`). The iterator (C2) is verified
method by method against that semantics: `with_config_collected`, `on_failure`, `on_success_collected`, `finish`,
`is_finished`, `finish_paths_collected`, and `next`. `next` steps each path once, in the cycle's order; the n
positions are distinct and cover the paths (`lemma_cycle_distinct`, `lemma_cycle_cover`), so the iterator reports
`Finished` exactly when every path has. Its views are `path(i)`, `owner_of`, `cache_of`, and the same by rank. The
expected failure (C3) came at `on_success_collected` / `on_failure`: the outcome is recorded only if the owner took it
(failure-log #37, KAD-10, gate KG38, a code violation by the user's ruling).

*The behaviour coupling as built (2026-10-08).* KG18 is lifted: the behaviour runs with disjoint paths and refines the
spec's path steps.
- **The query's views.** A disjoint lookup's `cands()` is the union view (C2): every peer that some path knows or
  some path contacted, its state the recorded outcome if contacted (`Waiting`, `Succeeded`, `Failed`) and
  `NotContacted` otherwise (`ucands`). Each path's candidates and end (`path_cands`, `path_done`) and the owners
  (`owner`, from `initiated_by`) are read from the iterator alone (`QueryPeerIter`'s views), so a change of the info,
  the addresses or the statistics keeps them. `Query::wf` adds two facts about the iterator: the recorded outcomes are
  consistent (`outcomes_ok`: an outcome is the owner path's, and no unfinished path still waits for the peer), and the
  paths share the target and the number of results. View lemmas in `disjoint.rs` turn the iterator's contracts into the
  spec's terms (`lemma_next_view`, `lemma_failure_view`, `lemma_success_view`, `lemma_finish_view`, `lemma_fresh`);
  `next`'s is called inside `next` itself, since its result borrows the iterator.
- **The pool's record.** `query_view` adds the paths (candidates and end from the iterator, how each candidate was
  learned from the ghost record) and the owners. `pq_ok` adds that a lookup has spec paths exactly when its iterator
  is disjoint, one per path, and that a finished path is ready: in the gate's scope only `next` finishes a lookup's
  path, and it finishes a path when the path is ready.
- **The segments.** A new lookup, or a bootstrap's next phase, logs `Split { n }` (`n` the parallelism) after
  `StartQuery` / `Continue` and before its `Seed`s, which seed every path. `QueryPool::poll` logs each query's moves
  path by path (`query_log::lemma_path_moves`: `Join` for a peer another path contacted, then `TimeoutPath` if the path
  timed out waiting; `TimeoutPath`; `FinishPath`), and a contact as `SendPathRequest` from the path that owns the peer.
  A reply logs `RecvResponse`, whose `learn` is `learn_paths` (the owner path learns the closer peers, every other
  path waiting for the peer takes the answer); a failure logs `RequestFailed`, whose `failed` is `outcome_paths`. KG38
  is used where the owner must take the outcome. A finished node lookup logs `ReportPaths` with the union of the
  paths' results. The merge (`ResultIter` in `into_result`) is trusted for what `into_peerids_iter` and
  `peerinfos_k3` state: each path's result is a closest iterator's (verified), merged without duplicates.
- **Publications.** A publication's second phase keeps its lookup's ghost record, paths included, and publishes to
  peers in one path's result. That is the spec's PUT guard.
- **Port changes.** Ghost only: proof blocks in the `Query` arms and in `poll`, ghost bindings. Two code-level
  changes: `continue_iter_closest_collected` builds the disjoint iterator with `with_config_collected` (T13-shell; the
  `with_config_k3` forward is gone), and `try_finish_k3` requires a non-disjoint query (its one caller is a
  publication's second phase, a fixed iterator).

The coupling needed no new gate. 747 items verify, with no automatically chosen triggers. Upstream's suite passes on
the fork (73 + 4 tests, including its behaviour-level disjoint tests such as
`disjoint_query_does_not_finish_before_all_paths_did`), and the lifecycle differential is unchanged
([evidence/k7-2d-fidelity.txt](evidence/k7-2d-fidelity.txt)).

## 17. K3-10: the application events bound (2026-10-16)

The output binding on the application side (`../theory/contract-framework.md` §1.2, obligation 2; the wire side
is `transport::sent_ok`, in place since K3). `src/ports/kad/outputs.rs` (port-owned) defines `event_ok(e, log)`:
for an `OutboundQueryProgressed` whose result the spec reports, some `Set` of the `outputs` field in the log ends
in an output that says the same; for every other event, true. `queue_ok_seq` (the clause of `inv` over
`queued_events`) now has one conjunct per kind of entry (`entry_ok`), and `poll_k3` ensures `event_ok` for the
event it returns, as `query_finished`, `query_timeout` and `bootstrap_finished_k3` do for theirs.

| Event result | Bound to | Where the output is recorded |
|---|---|---|
| `GetRecord(Ok(FoundRecord(pr)))` | `Found` / `FoundLocal { query, record }`: same query, `record` agrees with `pr.record` in key, value and publisher (`record_agrees`; the deadline is the clock's, the provenance ghost) | `RecvResponse` (the GET_VALUE reply, `lemma_response`), `ReportLocal` (`get_record`'s local hit) |
| `GetProviders(Ok(FoundProviders { providers, .. }))` | `Providers` / `ProvidersLocal { query, providers }`, the set of ranks of the event's peers | `RecvResponse` (the GET_PROVIDERS reply), `ReportLocalProviders` (`get_providers`' local hit) |
| `GetClosestPeers(Ok(GetClosestPeersOk { peers, .. }))` | `Closest { query, peers }`, the set of ranks of `peers` | `ReportClosest` / `ReportPaths` (`query_finished`) |
| `PutRecord(r)`, `RepublishRecord(r)` | `PutOk` for `Ok`, `PutErr` for `Err`, of the same query and the key `r` names | `ReportPut` (`query_finished`; `query_timeout` with `success = false`) |
| `Bootstrap(_)`; `GetRecord` / `GetProviders` ending with nothing further or timing out; `GetClosestPeers(Err(Timeout))`; `StartProviding` / `RepublishProvider` | nothing: the spec has no output for them (`ProvideOk` / `ProvideErr` are reported at `start_providing`, where the code emits no event; a provider announcement's finish and a bootstrap's are informational) | — |

The record of an output is read off the segment shape (`outputs::lemma_local_seg_write`, `lemma_full_seg_write`:
write `i` of a segment is record `len + 1 + i`), so the binding is monotone under `log_grows` without any fact
about replay (`lemma_event_ok_grows`, folded into `transport::lemma_queue_ok_grows`). Since 2026-10-17 the
witness, the queue and its three lemmas are the library's (`src/protocol/ghost_log_bind.rs`: `witnessed`, `bound`,
`lemma_bound_grows` / `_extend` / `_pop`); `transport::send_need`, `entry_need` and `outputs::event_need` /
`out_need` say what each kind of entry needs of a record, and `sent_ok` / `queue_ok_seq` / `event_ok` keep their
names as the instances. For a response arm, which
queues the event before `log_response` logs the reply, `log_response` takes the queue at entry plus at most that
one event (`reports_event`) and `lemma_response` says the output pushed is the segment's third write and agrees
with it (`response_output`).

What changed in the code: `node_ids_k3` (the providers' identities collected into a `HashSet`) gained its
specification (the set is the peers' identities; `outputs::lemma_ids_ranks` reads it as the spec's providers), and
at four sites of `query_finished` / `query_timeout` the event's result, statistics and step are bound to locals
before the event is built so that the proof can name the event (`port-audit.md` §2, T3-bind). Nothing else in the
exec code moved.

Not bound: the `RoutingUpdated`, `UnroutablePeer`, `RoutablePeer`, `PendingRoutablePeer` and `ModeChanged` events (the
spec has no outputs for the routing table's reports; `InboundRequest` is bound since §23); the
application-visible `QueryStats` and `ProgressStep` fields (not in the spec).

## 18. K3-11: the deferred maintenance as the library's `Exchange` (2026-10-17)

§8.1 of `../theory/contract-framework.md` recorded the gap: `live_ok` and `catch_up` show that the difference between
the live table and the logged one can be filled by legal segments, but not that logging the maintenance *after* the
segments logged in between is the same as the real order. That is now a library rule with a kad instance.

- `src/protocol/ghost_log_defer.rs` (the library): a segment as what it records (`Seg`), `seg_holds`, `commute` (from
  every state the two segments' writes compose either way, and each holds from the state the other leaves exactly when
  it holds from the state before), `lemma_swap_segs` (the framework's `Exchange` for two adjacent segments) and
  `lemma_defer` (a segment `d` logged after a chain it preceded: when it commutes with every segment of the chain, the
  real order `log ++ d ++ chain` is certified too and ends in the same state).
- `src/protocol/Kademlia/defer.rs` (the instance): `table_step` (the nine routing steps), `table_free` (every step but
  those and the four that read the table: `ServeGet`, `ServeGetProviders`, `ServeFindNode` through `closest_reply`,
  `Seed` through `in_table`); `lemma_free_frame` (a table-free step holds from a state with another table as from the
  original, and leaves the table as it finds it), `lemma_table_frame` (a routing step reads and writes nothing but
  `table` and `manual`), `lemma_maint_commutes` (a maintenance segment, one `Set(Table)` under a routing step, commutes
  with every table-free segment), and `theorem_deferred_maintenance`.

What stays a discipline of the port rather than a theorem: an entry point that reads or writes the table calls
`catch_up` first (§8, K3-8g), so every segment logged while maintenance is pending is table-free, which is the
theorem's side condition. The theorem is not wired into `inv`: the port's certificate is the logged order, which it
proves directly; the rule says that certificate is also the real order's.


## 19. IOMatch at the boundaries: the inputs and the application channel (2026-11-01)

A check of the port against the paper's framework (StateMatch, IOMatch, LogRefines; `Reflex/Section/verification-framework.tex`
§4) found the three predicates, under other names, in one invariant, with two gaps on IOMatch:

| Paper | The node port |
|---|---|
| StateMatch | `inv`'s `replay(gid, glog) == node_view()` (`surface/couple.rs`, the view `views_gen.rs`), with the coupling clauses (`table_inv`, `query_inv`, `live_ok`, `puts_ok`, `waits_ok`, ...). Six spec fields the code keeps no copy of are read from the replay (§2, H of 2026-10-15), and the table is matched through the logged copy `gtab`, ahead of which `live_ok` lets the live one run (§8, §18) |
| IOMatch, outputs | `queue_ok_seq` in `inv` and `poll_k3`'s `sent_ok` / `event_ok` (§3.1, §17) |
| IOMatch, network inputs | **was missing**: the packet a segment consumed (its `Close` label) was tied to the event handed in only inside the proofs, by KG2's trusted functions. Now `recv_ok` in `inv` (below) |
| IOMatch, application calls | **was missing**: the application entry points ensured `inv` and `log_grows` only, so nothing tied a call's arguments or result to what the log records. Now each states it (below) |
| LogRefines | `inv`'s `log_inv(gcfg, gid, glog) && fully_closed(glog)` (the library's `log_inv_from`) |
| Step contract | every verified entry point: `requires inv`, `ensures inv && log_grows(old, new)`; the trait methods are T13 shells over the `_k3` bodies |
| Composition | `theorem_port_compose`, `theorem_port_run` (`dist::is_behavior`) |

**Network inputs** (`surface/inputs.rs`; commit "kad IOMatch-in"). The paper's form: the receive interface's contract
provides a ghost input record, and IOMatch says every consumed message has its counterpart in it.
- The record is `Behaviour::ginputs: Tracked<InputLog>`, the events handed in, with the peer each came from. Only
  `InputLog::record` adds to it, and only with an `EventToken`. Verified code cannot make a token: its field is
  private and the one way to obtain one is `Tracked::assume_new()`, which is `external` to Verus. The trait shell
  `on_connection_handler_event` (outside `verus!`) makes one per event and passes it with the event; the dispatcher's
  `requires tok.view() == (source, event)` is the shell's promise, as `inv` is at the shell (T13; KG39). Nothing else can
  enter the record, so every entry of it is an event the host handed in.
- `reads(id, input, p)`: what a packet must be for the event to be its delivery, from KG2's inbound contracts
  (`axiom_inbound_*`: source, destination, stream, body) and `response_pkt` (a response's source, destination, stream
  owner and body). `recv_ok(id, hist, log)` in `inv`: every packet a `Close` label in the log consumed, some event of
  the record reads as.
- The five helpers that consume (`record_received`, `provider_received`, `log_serve`, `log_response`,
  `log_put_response`) take the token and record it where they consume; `lemma_response`, `lemma_put_ack` and
  `lemma_put_response` take the record and keep `recv_ok`. Everything else logs through `local_seg` or `full_seg`
  with no packet: `quiet(l0, l1)` (no consuming `Close` between) holds of them by broadcast lemmas, and the log's
  producers (`seeds_log`, `buckets_log`, `bucket_log`, `op_log`, `entry_log`, `walk_log`, `closest_log`,
  `lemma_timeouts` and the lemmas under it, `lemma_job_expires`, `lemma_send_step`, `lemma_contact_log`, `lemma_sent`,
  `lemma_request_failed`) state it; `lemma_recv_ok_quiet` carries `recv_ok` along quiet growth.

**The application channel** (`surface/app.rs`; commit "kad IOMatch-app"). Stated of the log's state (`replay`):

| Entry point | Its IOMatch clause |
|---|---|
| `get_record(key)` | started the log's next query, kind `Get { key }` |
| `put_record(record, quorum)` | `Ok(q)`: started the next query, a publication of the record's key and value to the closest peers; `Err`: started none |
| `put_record_to(record, peers, quorum)` | started the next query, a publication of the record's key and value to chosen destinations |
| `get_closest_peers(key)`, `get_n_closest_peers(key, n)` | started the next query, `FindNode` for the key's hash (KG23), count 20 or `min(n, 20)` |
| `get_providers(key)` | started the next query, kind `GetProviders { key }` |
| `start_providing(key)` | `Ok(q)`: the node provides the key, and started the next query, `FindNode` for the key with the replication count; `Err`: started none |
| `stop_providing(key)` | the node does not provide the key |
| `bootstrap()` | `Ok(q)`: started the next query, `FindNode` for the node's own key, count 20; `Err`: started none |
| `remove_record(key)` | removed the record under the key, or changed nothing |
| `remove_peer(peer)`, `remove_address(peer, address)` | if the call reports an entry removed, the peer has none in the log's table |
| `add_address(peer, address)` | a `Pending` result: the peer is its bucket's pending candidate |

Not bound, and why:
- `add_address`'s `Success`. After the entry is inserted or updated, the code calls `kbuckets.bucket(&key)` for the
  event's bucket range, which applies a timed-out pending entry; when the peer is the bucket's oldest disconnected
  entry, that evicts it, so "the peer is in the table" is not true of every `Success`. The event reports
  `RoutingUpdated` for the peer even then (upstream behaviour; not examined further).
- Which records `remove_record` removes. The code removes the record only if this node published it, but it reads
  the publisher through `Cow`'s `Deref`, whose specification is signature-level, so the publisher test is not related
  to the stored record without changing the call. The spec's `RemoveLocal` allows any record; the clause binds the
  key.
- The configuration setters, `kbuckets` / `kbucket` (the walks, already bound by `walked`), and the API outside the
  verified region (KG34).

The kad modules verify with both (276 verified, 0 errors at the default rlimit; no auto-chosen triggers), and the
audit index is regenerated: bindings 212 to 293 lines (`inputs.rs`, `app.rs`; `audit_surface.py` gains the two
modules and `app.rs` as roots).

## 20. StateMatch in the one format: inventory and plan (phase 0, 2026-11-22)

The format is `theory/contract-framework.md` §8.4; OpenRaft, raft-rs, smoltcp and quinn are in it. kad is closer than
the others were. Its StateMatch is already one equation, `gl::replay(gid, glog) == node_view()` in `inv_body`
(`surface/couple.rs`). The view is generated (`views_gen.py` from `surface/view_schema.json`), and six fields read the
replay through accessors (`gnext_seq`, ..., `behaviour.rs`, H of 2026-10-15). What is missing is the marks, the ties
and one field read from AUX state. Measured at `main` `139a00f6`.

### 20.1 What stands between kad and the format

1. *No marks, no ties.* The schema's third column names a code site, not a source. The clauses that tie replay fields
   to the code sit among the other clauses of `inv_body` (`table_inv`, `query_inv`, `live_ok`, `puts_ok`, `waits_ok`).
2. *`table` reads AUX state.* `table: table_of(self.gtouched(), self.gtab@)`. `gtab` is the routing table as the log
   has reached it (AUX in §8.3's census: the live table `kbuckets` runs ahead until `catch_up` logs the maintenance,
   `live_ok`). Rule 2 allows no AUX in the view.
3. *One mirror in the pool.* `ClosestDisjointPeersIter::glearned` (`query/peers/closest/disjoint.rs`, MIRROR in the
   census, KAD-10) is the peers learned from recorded replies. A disjoint lookup's union view `ucands` takes its
   domain from it, and `query_view` reads a lookup's `cands` from the pool, so `queries` reads a mirror. It lives in
   a code object that does not see the log: 29 uses, all in `disjoint.rs`; `ucands` has 45 uses in `disjoint.rs` and
   `query.rs`.

Rule 5 is met already. The coupling predicates take the spec maps as arguments (`query_inv(pool, meta, c)`,
`waits_ok(pool, pending)`, `puts_ok(pool, pending, issued)`, `table_inv(kb, touched, id, c)`), and the lemmas apply
them to states the node does not hold (`waits_ok(p1, pend1)`, ...).

### 20.2 The fields

| Field | Today | Target source | Tie (existing clauses, moved unchanged) | Relation |
|---|---|---|---|---|
| `id` | `self.gid()` | code | — | — |
| `store` | `record_view(st[k], grec_of()[k])` | mixed: the record from the code's store; `origin`, `hops` from the replay | none: `true`, reason: the code's `Record` has no provenance | — |
| `providers`, `provided` | the store's provider records | code | — | — |
| `next_seq` | `gnext_seq()` | replay | none: `true`, reason: the code numbers no requests | — |
| `pending` | `gpending()` | replay | `waits_ok(self.queries, s.pending)`; `puts_ok` names it (under `issued`) | subset (a waited-for candidate has a pending request) |
| `issued` | `gissued()` | replay | `puts_ok(self.queries, s.pending, s.issued)` | subset (a publication's PUTs go to targets the pool emitted), distinct (one per target) |
| `next_query` | `queries.spec_next_id()` | code | — | — |
| `queries` | `queries_view(pool, gqueries_of())` | mixed: a pool query's candidates, paths, owner, acknowledgements from the pool; the rest from the replay | `query_inv(self.queries, s.queries, cfg)` | eq (`pq_ok`) per pool query; bound (ids below `next_id`) |
| `outputs` | `goutputs()` | replay | none: `true`, reason: outputs are handed out; IOMatch binds them (`queue_ok_seq`, `event_ok`) | — |
| `table` | `table_of(gtouched(), gtab@)` | replay (way T1 below) | `table_of(table.dom(), gtab) == table`, `table_inv(gtab, table.dom(), ..)`, `live_ok(gtab, kbuckets)` | eq through the logged table; the live table ahead of it by maintenance |
| `manual` | `gmanual()` | replay | none: `true`, reason: the code keeps no record of the peers added by hand | — |

Out of the ties:
- *Code alone* (to a `code_inv`): `wf`, the table's local key and its hash, the store's owner, `own_ok`, `jobs_ok`,
  `boot_ok`, `announce_ok`, the clock's granularity (a K constant against the code's unit).
- *LogRefines*: `glog_bound`, `log_inv`, `fully_closed`.
- *IOMatch*: `queue_ok_seq`, `recv_ok`.

`query_inv` and `puts_ok` hold some code-only clauses too (`pool.wf()`, acknowledgements among the emitted targets).
They are opaque, and splitting them would change every proof that reveals them. Rule 4's "cannot be split" applies:
each goes whole under its main field.

### 20.3 Decisions

- *T1, the table (recommended; the format requires it).* The view reads `table` from the replay (an accessor
  `gtable()`). The equation the view gave, `replay.table == table_of(replay.table.dom(), gtab)`, moves into
  `tie_table` beside `table_inv` and `live_ok`. Same strength. `gtab` stays as AUX, named only in the tie. Proofs
  that read the table through `node_view()` read it through the tie instead (30 uses of `table_of` in
  `behaviour.rs`).
- *The mirror `glearned`.*
  - (G1) Keep it, as a recorded exception: a MIRROR inside a code object the log does not reach. The lint allows it
    by name. About a day and a half for the whole of kad.
  - (G2) Remove it. `ucands` takes the learned set as an argument, and `query_view` passes the replay's query's
    domain, which makes a disjoint lookup's `cands` mixed by domain. The iterator's lemmas restate `ucands` with the
    argument (`disjoint.rs`, `query.rs`), and the log's reply steps prove what `glearned`'s own updates proved. About
    three more days, and the only part of this plan with real proof risk.

### 20.4 Plan

1. *Marks.* The schema gets a source per field (`views_gen.py` writes it as the comment, as for raft-rs). `table`
   reads `gtable()` (T1).
2. *The ties.* In `surface/couple.rs`: `tie_<field>(&self, s: snode::Node)` per replay or mixed field, each with
   `when:` / `relation:` (or `true` and a reason); `replay_fields_inv(&self, s)`; `code_inv(&self)`. `inv_body` becomes
   LogRefines, `replay == node_view`, `replay_fields_inv(replay)`, `code_inv`, IOMatch. All open, so the proofs see
   the same conjuncts.
3. (G2 only) *The mirror goes.*
4. *Checks.* A kad row in `scripts/statematch_lint.py` (the accessors checked against their bodies, as raft-rs), the
   field table into §2, at least three negative controls, the gate. Top theorems unchanged.

### 20.5 Record (2026-11-22)

The user chose T1 and G1. Done as planned, in one step (the view and the ties go together: once `table` reads the
replay, the equation it carried must already be in `tie_table`).
- *Marks.* `view_schema.json` gives every field a source; `provided` is one line now, so that its mark sits on its
  line. `table` reads `gtable()`, an accessor of the replay like the other six.
- *The ties.* Eight, in `surface/couple.rs` (§2's table): four are `true` with a reason (`store`, `next_seq`,
  `outputs`, `manual`), four wrap the existing predicates unchanged (`waits_ok`, `puts_ok`, `query_inv`, and for
  `table` the old view equation with `table_inv` and `live_ok`). `code_inv` holds nine clauses of the code alone.
  `inv_body` is LogRefines, `replay == node_view`, `replay_fields_inv(replay)`, `code_inv`, IOMatch.
- *What the proofs needed.*
  - The four `log_*` helpers spell `inv`'s clauses out as preconditions; with the table off the view they need
    `tie_table`'s equation as one more (`v.table == table_of(v.table.dom(), t0)`). `with_config` asserts it for the
    empty table.
  - `lemma_fresh_paths` and its one caller failed with the same query as before (the AIR of the lemma is
    identical): Z3 answers `unknown` (incomplete quantifiers) once the module's context changes. The lemma now
    asserts its conjuncts, and the caller calls it right after `continue_iter_closest`, which ensures them, instead
    of further down. Inlining the ties (`#[verifier::inline]`) did not help and was taken out.
- *Result.* kad and Kademlia modules: 802 verified, 0 errors, as before, in the same time (7 min 14 s both).
- *Audit surface.* The index is regenerated: coupling +11 (the eight ties, `replay_fields_inv`, `code_inv`,
  `gtable`), -1 (`gtouched`: the table reads the replay directly now).

Negative controls (each mutant, all kad and Kademlia modules verified):

| Mutant | Result | Where it fails |
|---|---|---|
| A `[code]` field of the view reads the wrong value: `next_query: spec_next_id() + 1` (`views_gen.rs`) | 13 errors | `bootstrap`, `get_providers`, `put_record`, `log_continue`, ... |
| A tie replaced by `true`: `tie_pending` | 30 errors | `add_address`, `connection_updated`, `query_finished`, `lemma_response`, ... |
| A clause of a tie replaced by `true`: `tie_table`'s equation | 20 errors | `get_record`, `remove_peer`, `remove_address`, `add_address`, ... |

Unlike quinn's, they fail downstream: kad's proofs read the ties themselves.

**Gate (2026-11-22).** On `4b3b02a1` (this branch with `origin/main` `b80ac422` merged in), clean and pushed: format,
lint, test, rolling, mako, drift all pass; rolling 10,446 verified, 0 errors (the same count as `main`'s last gate:
kad's proofs are as many as before); 0 trigger notes; the audit surface matches every index. Logs in
`~/gate-logs/kad-statematch-4b3b02a1`. Not merged into `main`.

## 21. The I/O records on the library's `IoRec` (A24, KIO; 2026-11-23)

Until here the behaviour had one record of its own for the events handed in (`ginputs`, §19) and none for the
messages it hands out: the queue was certified against the log (`queue_ok_seq`), and the run model read both
directions off the log. Now both directions are records of the library's kind (`protocol/ghost_log_io.rs`), extended
only by the wrappers the lint lists (`scripts/io_boundary_lint.py`), and every step states each direction.

**The send record**, `Behaviour::gsent: IoRec<Out>` (`surface/io.rs`). An entry is `(peer, event, packet)`: the
message for a handler, the peer it is for, and the packet of the `Send` the log records for it. A message is on its
way out by one of two ways, and each has one wrapper:

| Way out | Wrapper | Its contract |
|---|---|---|
| the swarm queue (`queued_events`), which the swarm takes through `poll` | `hand_out` (the send interface since SR) | requires `send_rec(id, log, peer, event, p)`: the log records `p` as sent, from this node to the peer, with a body the event says, on the stream it names; ensures the queue gained the message and `sent_gains(.., [(peer, event, p)])` |
| the list of requests parked for a dial (`Query::pending_rpcs`), which a new connection's handler is given | `park_recorded`, called where `poll_k3` parks the request, after the step is logged | the same premise; `sent_gains(.., [(peer, event, p)])` |

The packet is the step's own. A reply's is named where the reply is built (`snode::reply(..)`). A request's comes
from the step that logs it: `lemma_send_step` now states `sent_new` (the log gained, in this segment, a `Send` the
request says), `log_sent` passes it on, and `poll_k3` takes that packet. This matters because a request does not
determine its packet: two lookups for one key that contact one peer hand out equal events, and `sent_ok` ("some
`Send` of the log says this event") is met by either packet. A record built from `sent_ok` could hold the first
packet twice and the second never.

`tx_ok(id, sent, log)` joins `inv`: every entry of the send record is a `Send` of the log that says it.

**The receive record**, `Behaviour::grecvd: IoRec<Input>`. The entry `on_connection_handler_event_k3` crosses
`(source, event)` from its own arguments before anything else, on every path (until now only the arms that had the
log consume a packet recorded the event, with a token the trait shell made by `Tracked::assume_new()`). The token,
`InputLog` and KG39 are gone: the shell forwards its arguments and nothing else. The five helpers that consume a
packet take the entry's name and require it to be the record's last (`handed`). `recv_ok` in `inv` is as it was,
over the new record.

**The steps** (`step_contracts.py`, strict since this step; 17 steps):

| Step | Send | Receive |
|---|---|---|
| `on_connection_handler_event_k3` | `sent_some`: a served request's reply, a stored record's echo, or nothing | `recvd_gains(.., [(source, event)])` |
| `poll_k3` | `sent_some`: the requests of the queries that ran, queued or parked | `recvd_same` |
| the 15 others (the application's calls, `on_swarm_event_k3`, `on_dial_failure`) | `sent_same` | `recvd_same` |

`sent_some(s0, s1)` is "the record gained some messages, in order" (how many a poll hands out is decided inside
it); with `tx_ok` each is a `Send` of the log. The helpers below the steps state the two records as they were, and
the loops that change the behaviour carry it.

**The run model** (`exec_bridge.rs`). A node's `sent` is the packets of its send record (`io::pkts`), no longer
every `Send` of its log; `kad_call` has `sent_some`, and `lemma_exec_io` exports `tx_ok` from `inv`. So the network
premise `net_ok` now asks that a consumed packet be one its sender put on a way out, not one its sender only
logged. A node's `recvd` is still read off the log (the packets its segments consumed): the receive record holds
events, the event a handler hands in is not the event the sender handed out (KG2, KG20), and which packet an event
is read as is decided by the arm that consumes it. `recv_ok` ties the two (`lemma_exec_recv`).

**What stays open.**
- *The record is "put on a way out", not "left".* It is extended when the message enters the queue or the parked
  list, as OpenRaft's is when a command enters its queue. A queued message leaves at a later `poll` (verified code:
  the queue's only exit, and `poll_k3` still states `sent_ok` of what it returns); a parked request leaves when a
  connection to its peer is made, or never (its query ends first). For the run theorem this is the safe side: its
  premise is about packets that were consumed, and each of those was put on a way out.
- *`preload_new_handler` is not verified* (KG20, as before): that it gives a handler only parked requests, each
  once, is read from its seven lines. The lint keeps it the only caller of `on_behaviour_event`, and `poll_k3` the
  only place a request is parked. Verifying it needs an invariant over every query's parked requests ("each is in
  the send record"), kept by every function that touches the pool; not done.
- *The parking site and its record are tied by reading, not by a statement.* Inside `poll_k3` the push to
  `pending_rpcs` and the call of `park_recorded` are a few lines apart; dropping the call would still verify
  (`sent_some` allows nothing gained). The same invariant would close it.
- *Data that is not a message* (the application's events, `GenerateEvent`) stay bound by `event_ok` (§17), not in
  the send record.

**Changes to executable code**: none. `hand_out` gained two ghost parameters and the entry lost its token
parameter (`port-audit.md` §4.5).

**Controls** (`scripts/kad_io_negative_controls.sh`, 8 verified and 3 lint; 11 of 11 rejected on `9c083ca2`): a
wrapper that records nothing (`hand_out`, `park_recorded`); `hand_out` without `send_rec` in its premise; a poll
that says it handed nothing out; `inv` without `tx_ok`; a run's call without `sent_some`; the entry not recording
its event, and saying nothing was handed in; and the lint: a record extended in `poll_k3`, a request parked
outside `poll_k3`, a handler given an event outside `preload_new_handler`.

**Gate (2026-11-23).** On `4766537c`, clean and pushed: format, test, lint, rolling, drift, mako all pass; rolling
10,575 verified, 0 errors; 0 trigger notes; the audit surface matches every index. (The first run, on `9c083ca2`,
failed in lint alone: the two record fields were not in the ghost-field census.) Logs in
`~/gate-logs/kad-io-4766537c`.

**Merge gate (2026-11-23).** On `b577f1a5` (this branch with `origin/main` `960bb8da` merged in, which brought
Timely's records; `io_boundary_lint.py` keeps both rows and lists no case as pending): all six jobs pass; rolling
10,582 verified, 0 errors; 0 trigger notes. Logs in `~/gate-logs/kad-io-b577f1a5`.

## 22. IOMatch at the step, against the log (2026-11-24; theory/contract-framework.md §8.6)

§21 left the two halves of IOMatch against the log in `inv` (`tx_ok`, `recv_ok`): true after every step, but said
of the whole record. The two steps that do I/O now state them of the call, in the library's forms.

**Send (`io::sent_step`, the library's `sent_among`).** At `poll_k3` and at the handler entry: the send record only
grew, and every message it gained in this call is a `Send` of the log after the call, with the packet the record
holds (`rec_in`). It follows from `tx_ok` after the step and the gain (`lemma_sent_step`); the entry gets it by a
broadcast, `poll_k3` by a call at each of its five returns (a loop body is its own query). *Among*, not *equal*: a
request is recorded by the step that builds it and is handed out, or parked, by a poll; and the log's sends to
other ends are not in this record.

**Receive (`inputs::rx_step`, the library's `recvd_among`).** At the handler entry: the receive record only grew,
and every packet a segment consumed in this call, the event handed in at this call reads as (`rx_reads`). This
does not follow from `recv_ok`, which says "some event of the record": the call has to say which. So the helpers
on the entry's paths state what they add to the log:

- the five that have the log consume a packet (`log_serve`, `log_response`, `log_put_response`,
  `provider_received`, `record_received`) ensure `rx_new(id, tok, l0, l1)`: every packet consumed between the two
  logs, the event `tok` reads as. `lemma_response`, `lemma_put_ack` and `lemma_put_response` take the event and
  ensure it of the log they build;
- the eight that log without consuming (`catch_up`, `log_lookup`, `log_maint`, `log_expire_provider`,
  `provider_peers`, `table_addrs_k3`, `connection_updated`, `log_request_failed`) ensure `quiet(l0, l1)`, which
  they proved inside and did not export.

The entry chains them (`group_rx`: quiet growth before and after the one consuming segment) and states `rx_step`
at its three exits (`lemma_rx_step`). *Among*, not *equal*: an event may be handed in and no packet consumed,
where the spec has no step for it (a stale phase, a mismatched reply).

**The step check.** Kademlia is `log_io`: `poll_k3` and the entry are marked `in log`.

**What it does not change.** No executable line. The run model still reads `recvd` off the log; `sent_some` stays
beside `sent_step` (the run model's `kad_call` reads it). The two open points of §21 are as they were.

**Controls** (`scripts/kad_io_negative_controls.sh`, 4 restated, 12 to 15 added): the send half claimed without
`tx_ok`; `rx_new` saying nothing of what is consumed; a consuming helper without `rx_new`; and the step check on a
poll without `sent_step`.

**Audit surface.** Regenerated: bindings +4 (`rec_in`, `rx_reads`, `rx_step`, `sent_step`), library +3 (`gain`,
`recvd_among`, `sent_among`), the two entries restated.

**Gate (2026-11-24).** On `a8fafac8`, clean and pushed: all six jobs pass, 10,613 verified, 0 errors, 0 trigger
notes; controls 15 of 15 rejected. Merged with `origin/main` `b5a934ae` (TiKV's steps, the library's
`recvd_within`) at `f7b8c8d8`: all green, 10,617 verified, 0 errors, 0 trigger notes. Logs in
`~/gate-logs/kad-iomatch-step-a8fafac8` and `-f7b8c8d8`.

## 23. The inbound requests' reports bound to the log (KCH, 2026-11-30; the user)

The kinds of raft-rs's A26 for this case (`../theory/contract-framework.md` §8.8), the application-out column: five
kinds of event were under the contract `event_ok`; `InboundRequest` was not (§17: "the spec has no outputs for the
inbound side's reports"). It has no output in the spec, but it has a record in the log: the segment that served the
request. The report is now bound to it, by the mechanism §17 built (`ghost_log_bind`: `witnessed`, `bound`).

- **The need** (`surface/outputs.rs`, `inbound_need`; `event_need` returns it for an `InboundRequest`):

  | Report | The record it needs |
  |---|---|
  | `FindNode { num_closer_peers }` | a `Send` of a `FindNodeResp` whose closer peers are `num_closer_peers` many |
  | `GetProvider { num_closer_peers, .. }` | a `Send` of a `GetProvidersResp` with as many closer peers |
  | `GetRecord { num_closer_peers, .. }` | a `Send` of a `GetValueResp` with as many closer peers |
  | `PutRecord { source, .. }` | a `Send` of a `PutValueResp` (the echo) to `source` |
  | `AddProvider { .. }` | the close of a `RecvAddProvider` segment over an `AddProvider` packet (an announcement has no reply) |

- **Where it holds.** `event_ok` is `event_need` witnessed in the log, so the queue's clause of the invariant
  (`queue_ok_seq`) asks it of every queued report, and `poll_k3` ensures it of the report it hands the application.
  It stays as the log grows (`lemma_event_ok_grows`, the library's).
- **Proof.** At the three serving arms of `on_connection_handler_event_k3` the report is named (`let ghost`) and
  witnessed by the reply `log_serve` recorded (`lemma_inbound_ok_reply`). In `record_received` and
  `provider_received` the report is queued inside a branch: each new entry of the queue is shown bound
  (`put_report` / `add_report`, `lemma_put_report_ok` by the echo, `lemma_add_report_ok` by the segment just closed).
  No executable line changed.

**Not bound in the reports.** `num_provider_peers` (the reply holds the providers as a set of ranks; the report counts
a vector); `present_locally` (the reply's record is the wire copy; equal to it, not stated); the record a filtered
`PutRecord` or `AddProvider` hands the application for it to store (`record: Some(..)`: the application's to keep or
drop, the node did not store it); `connection`.

**The rest of the row** (§8.8) stands as surveyed: the routing table's events and the dial requests unbound;
`set_mode` and `QueryMut::finish` unverified (KG34); `store_mut` hands out the store past the log, and closing it is
a change of the public interface, not made.

**Verified.** `ports::kad::behaviour`, `surface::{outputs, transport, couple}`: 257 verified, 0 errors. Controls,
seven, each rejected: the three counts off by one; the echo to another peer; the announcement's report bound to
another kind of segment; a report naming a count the reply does not have; a report queued with no witness.


**Gate.** `3333647e`: six jobs pass, 10,714 verified, 0 errors, 0 notes; the audit surface matches the regenerated
index (on the branch; `main` has moved since, so the merge needs a gate on the merged tree).

**Merge gate.** `4b9647e9` (`main` at `d81604d1` merged in, no conflict): six jobs pass, 10,717 verified, 0 errors,
0 notes.
