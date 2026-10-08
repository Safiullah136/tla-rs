//! [K0] One Kademlia node as an abstract state machine (docs/ghost-log/libp2p/roadmap.md §3.1–§3.2):
//! the record store, provider entries, the node's own intent to provide, outstanding requests and
//! queries. Routing and lookups are K0b; here the peers a request goes to are a free choice.
//!
//! Each action is one guarded transition. A step that consumes a packet names it in `recv`; the
//! packets a step sends are exactly `sent`. The spec says what the protocol allows, not how an
//! implementation schedules it: there is no concurrency limit, no snapshot, no job.
use vstd::prelude::*;
use super::types::*;
use super::routing::*;
use super::lookup_defs::*;

verus! {

pub struct Node {
    pub id: PeerId,
    pub store: Map<Key, Record>,
    pub providers: Map<(Key, PeerId), ProviderEntry>,
    pub provided: Map<Key, Set<Addr>>,
    pub next_seq: nat,
    pub pending: Map<nat, Request>,
    /// Ghost: every request this node ever issued, by sequence number.
    pub issued: Map<nat, Request>,
    pub next_query: nat,
    pub queries: Map<QueryId, Query>,
    pub outputs: Seq<Output>,
    /// The routing table, by bucket index.
    pub table: Map<nat, Bucket>,
    /// Ghost: the peers the application added to the routing table itself.
    pub manual: Set<PeerId>,
}

pub open spec fn init_node(id: PeerId) -> Node {
    Node {
        id,
        store: Map::empty(),
        providers: Map::empty(),
        provided: Map::empty(),
        next_seq: 0,
        pending: Map::empty(),
        issued: Map::empty(),
        next_query: 0,
        queries: Map::empty(),
        outputs: Seq::empty(),
        table: Map::empty(),
        manual: Set::empty(),
    }
}

#[allow(inconsistent_fields)]
pub enum Step {
    PublishLocal { key: Key, value: Value, expires: Option<nat> },
    RemoveLocal { key: Key },
    Expire { key: Key },
    RecvPut { stored: bool, expires: Option<nat> },
    ServeGet { ttl: Option<nat>, closer: Seq<PeerId> },
    StartQuery { kind: QueryKind, required: nat },
    SendRequest { query: QueryId, peer: PeerId, ttl: Option<nat> },
    RecvResponse,
    RecvMismatch,
    RequestFailed { seq: nat },
    EndStep { query: QueryId, finish: bool },
    /// [K7-1] An ended node lookup that reported no result starts over for another key (bootstrap's next target).
    Continue { query: QueryId, key: Key },
    ReportPut { query: QueryId, success: bool },
    ReportLocal { query: QueryId },
    ReportLocalProviders { query: QueryId, providers: Set<PeerId> },
    StartProviding { key: Key, addrs: Set<Addr> },
    RejectProviding { key: Key },
    StopProviding { key: Key },
    SendAddProvider { peer: PeerId, key: Key, addrs: Set<Addr> },
    RecvAddProvider { accept: bool, expires: Option<nat> },
    ExpireProvider { key: Key, peer: PeerId },
    ServeGetProviders { providers: Set<PeerId>, closer: Seq<PeerId> },
    // lookups (lookup_defs.rs)
    ServeFindNode { closer: Seq<PeerId> },
    Seed { query: QueryId, peer: PeerId },
    Timeout { query: QueryId, peer: PeerId },
    ReportClosest { query: QueryId, peers: Set<PeerId> },
    // [K7-2] disjoint paths (S/Kademlia)
    Split { query: QueryId, n: nat },
    SendPathRequest { query: QueryId, path: nat, peer: PeerId },
    Join { query: QueryId, path: nat, peer: PeerId },
    TimeoutPath { query: QueryId, path: nat, peer: PeerId },
    FinishPath { query: QueryId, path: nat },
    ReportPaths { query: QueryId, peers: Set<PeerId> },
    // routing table (routing.rs)
    Insert { peer: PeerId, connected: bool },
    ManualInsert { peer: PeerId, connected: bool },
    SetPending { peer: PeerId, connected: bool, deadline: nat, manual: bool },
    ApplyPending { bucket: nat, victim: PeerId },
    JoinPending { bucket: nat },
    DropPending { bucket: nat },
    UpdateStatus { peer: PeerId, connected: bool },
    UpdatePendingStatus { bucket: nat, connected: bool },
    RemoveEntry { peer: PeerId },
}

pub open spec fn consumes(step: Step) -> bool {
    matches!(step, Step::RecvPut { .. } | Step::ServeGet { .. } | Step::RecvResponse | Step::RecvMismatch
        | Step::RecvAddProvider { .. } | Step::ServeGetProviders { .. } | Step::ServeFindNode { .. })
}

/// A response to `pkt`, on the stream `pkt` opened.
pub open spec fn reply(s: Node, pkt: Packet, body: Body, now: nat) -> Packet {
    Packet { src: s.id, dst: pkt.src, rpc: pkt.rpc, body, sent_at: now }
}

/// A new request from `s`, on a fresh stream.
pub open spec fn request(s: Node, peer: PeerId, body: Body, now: nat) -> Packet {
    Packet { src: s.id, dst: peer, rpc: RpcId { requester: s.id, seq: s.next_seq }, body, sent_at: now }
}

pub open spec fn wire_of(r: Record, ttl: Option<nat>) -> WireRecord {
    WireRecord { key: r.key, value: r.value, publisher: r.publisher, ttl, origin: r.origin, hops: r.hops }
}

/// [K3-6d, failure-log #22] The record a publication sends at `now`: the record itself while it is live; once its
/// deadline has passed, a fresh origination (origin `now`, no transfer), its lifetime at most a granularity.
pub open spec fn wire_out(r: Record, ttl: Option<nat>, now: nat) -> WireRecord {
    if live(r.expires, now) { wire_of(r, ttl) } else { WireRecord { origin: Some(now), hops: 0, ..wire_of(r, ttl) } }
}

/// [K3-6d, failure-log #22] A publication's faithful encoding: a live record as `encodes` asks, a record past its
/// deadline re-originated with a lifetime of at most a granularity.
pub open spec fn publishes(c: Config, r: Record, ttl: Option<nat>, now: nat) -> bool {
    if live(r.expires, now) { encodes(c, r, wire_of(r, ttl), now) }
    else { ttl matches Some(d) && d <= c.granularity }
}

/// The outstanding requests that survive the end of `q`'s current step: none of `q`'s.
/// [K7-2] Every unfinished path gains a seed it does not have.
pub open spec fn seed_paths(ps: Seq<Path>, peer: PeerId) -> Seq<Path> {
    Seq::new(ps.len(), |i: int| if ps[i].done || ps[i].cands.contains_key(peer) { ps[i] } else {
        Path { cands: ps[i].cands.insert(peer, Cand::NotContacted), referrer: ps[i].referrer.insert(peer, None), ..ps[i] } })
}

/// [K7-2] What a path joining a contacted peer takes: the request's outcome, or waits for it.
pub open spec fn joined(x: Cand) -> Cand {
    match x { Cand::Succeeded => Cand::Succeeded, Cand::Failed => Cand::Failed, _ => Cand::Waiting }
}

/// [K7-1] `o` reports `q`'s closest peers.
pub open spec fn closest_of(o: Output, q: QueryId) -> bool {
    o matches Output::Closest { query, .. } && query == q
}

/// [K7-1] Some output of `s` reports `q`'s closest peers (a lookup's result: the result theorem reads the query).
pub open spec fn reported(s: Node, q: QueryId) -> bool {
    exists|j: int| 0 <= j < s.outputs.len() && closest_of(#[trigger] s.outputs[j], q)
}

pub open spec fn cancel(pending: Map<nat, Request>, q: QueryId) -> Map<nat, Request> {
    Map::new(pending.dom().filter(|k: nat| pending[k].query != q), |k: nat| pending[k])
}

/// A record a node may publish: its stored record, perhaps with an earlier deadline (the publisher may shorten a
/// lifetime, as a receiver may; [K3-6, failure-log #15]), one a query found, or a record it originates, as
/// `PublishLocal` does but without storing it: its deadline is its origin and it has made no transfer
/// ([K3-6, failure-log #17]).
pub open spec fn query_record_source(s: Node, record: Record) -> bool {
    (s.store.contains_key(record.key) && record == (Record { expires: record.expires, ..s.store[record.key] })
        && no_later(record.expires, s.store[record.key].expires))
    || (exists|q: QueryId| #[trigger] s.queries.contains_key(q) && s.queries[q].found.contains(record))
    || (record.origin == record.expires && record.hops == 0)
}

pub open spec fn request_for(s: Node, q: QueryId, peer: PeerId, ttl: Option<nat>, c: Config, now: nat)
    -> (Request, Body)
{
    let query = s.queries[q];
    let req = |kind: RequestKind| Request { peer, query: q, step: query.step, kind };
    match query.kind {
        QueryKind::FindNode { key, .. } => (req(RequestKind::FindNode { key }), Body::FindNode { key }),
        QueryKind::Get { key } => (req(RequestKind::Get { key }), Body::GetValue { key }),
        QueryKind::GetProviders { key } => (req(RequestKind::GetProviders { key }), Body::GetProviders { key }),
        QueryKind::Put { record, .. } => if is_lookup(query) {
                (req(RequestKind::FindNode { key: record.key }), Body::FindNode { key: record.key })
            } else {
                (req(RequestKind::Put { key: record.key, value: record.value }),
                    Body::PutValue { record: wire_out(record, ttl, now) })
            },
    }
}

/// A request may go out: a lookup request only to a candidate not yet contacted; a publication only
/// with a faithful encoding, to a chosen destination or, for an ordinary PUT, to one of the closest
/// peers its lookup found.
pub open spec fn send_request_ok(c: Config, now: nat, s: Node, q: QueryId, peer: PeerId, ttl: Option<nat>) -> bool {
    let qr = s.queries[q];
    &&& s.queries.contains_key(q) && qr.active
    &&& if is_lookup(qr) {
            &&& ttl.is_none()
            &&& qr.cands.contains_key(peer) && qr.cands[peer] == Cand::NotContacted
            &&& !is_disjoint(qr) // [K7-2] a lookup with paths sends from a path (`SendPathRequest`)
        } else {
            match qr.kind {
                QueryKind::Put { record, targets } => {
                    &&& publishes(c, record, ttl, now)
                    &&& match targets {
                        Some(t) => t.contains(peer),
                        // [K7-2] with disjoint paths, a target may also be in one path's result (the code
                        // publishes to the union of the paths' results)
                        None => among_closest(qr.cands, c.replication, record.key, peer)
                            || exists|i: int| 0 <= i < qr.paths.len()
                                && in_closest(#[trigger] qr.paths[i].cands, c.replication, record.key, peer),
                    }
                },
                _ => false,
            }
        }
}

/// The effect of an accepted response `pkt` answering request `seq` of query `q`.
pub open spec fn answered(s: Node, pkt: Packet, now: nat) -> Node {
    let seq = pkt.rpc.seq;
    let q = s.pending[seq].query;
    let query = s.queries[q];
    let s1 = Node { pending: s.pending.remove(seq), ..s };
    match pkt.body {
        Body::GetValueResp { record, closer } => {
            let q1 = learn(query, pkt.src, closer, s.id);
            match record {
                None => Node { queries: s1.queries.insert(q, q1), ..s1 },
                Some(w) => Node {
                    queries: s1.queries.insert(q, Query { found: q1.found.push(decode(w, now)), ..q1 }),
                    outputs: s1.outputs.push(Output::Found { query: q, from: pkt.src, seq, record: decode(w, now) }),
                    ..s1
                },
            }
        },
        Body::PutValueResp { .. } => Node {
            queries: s1.queries.insert(q, Query { acks: query.acks.insert(pkt.src), ..query }),
            ..s1
        },
        Body::GetProvidersResp { providers, closer } => Node {
            queries: s1.queries.insert(q, learn(query, pkt.src, closer, s.id)),
            outputs: s1.outputs.push(Output::Providers { query: q, from: pkt.src, seq, providers }),
            ..s1
        },
        Body::FindNodeResp { closer } => Node {
            queries: s1.queries.insert(q, learn(query, pkt.src, closer, s.id)),
            ..s1
        },
        _ => s1,
    }
}

pub open spec fn accepted_response(s: Node, pkt: Packet) -> bool {
    let seq = pkt.rpc.seq;
    &&& pkt.rpc.requester == s.id
    &&& s.pending.contains_key(seq)
    &&& s.pending[seq].peer == pkt.src
    &&& s.queries.contains_key(s.pending[seq].query)
    &&& s.queries[s.pending[seq].query].active
    &&& s.pending[seq].step == s.queries[s.pending[seq].query].step
    &&& request_matches(s.pending[seq].kind, pkt.body)
}

pub open spec fn node_step(c: Config, now: nat, s: Node, s2: Node, recv: Option<Packet>, sent: Set<Packet>,
    step: Step) -> bool
{
    &&& consumes(step) == recv.is_some()
    &&& match recv { Some(pkt) => pkt.dst == s.id, None => true }
    &&& match step {
        // ---- records
        Step::PublishLocal { key, value, expires } => {
            // [K3-2, failure-log #1] no `live(expires, now)` guard: storing a record the application chose,
            // whatever its deadline, is a local write; an expired one is removed by `Expire` and is never
            // served (`ServeGet`) or sent in a publication (`SendRequest`'s `encodes`), which keep their guards
            &&& s2 == Node { store: s.store.insert(key,
                    Record { key, value, publisher: s.id, expires, origin: expires, hops: 0 }), ..s }
            &&& sent == Set::<Packet>::empty()
        },
        Step::RemoveLocal { key } => s2 == Node { store: s.store.remove(key), ..s } && sent == Set::<Packet>::empty(),
        Step::Expire { key } => {
            &&& s.store.contains_key(key) && !live(s.store[key].expires, now)
            &&& s2 == Node { store: s.store.remove(key), ..s }
            &&& sent == Set::<Packet>::empty()
        },
        Step::RecvPut { stored, expires } => {
            let pkt = recv.unwrap();
            match pkt.body {
                Body::PutValue { record: w } => {
                    &&& if stored {
                            &&& live(expires, now) && no_later(expires, decode(w, now).expires)
                            &&& s2 == Node { store: s.store.insert(w.key, Record { expires, ..decode(w, now) }), ..s }
                        } else { s2 == s }
                    // [K3-3, failure-log #3] a record that is not stored may also be refused without an echo (the
                    // stream is reset): the declared widening "a node may reject any inbound record" (roadmap §3.2)
                    &&& sent == set![reply(s, pkt, Body::PutValueResp { key: w.key, value: w.value }, now)]
                        || (!stored && sent == Set::<Packet>::empty())
                },
                _ => false,
            }
        },
        Step::ServeGet { ttl, closer } => {
            let pkt = recv.unwrap();
            match pkt.body {
                Body::GetValue { key } => {
                    &&& s2 == s
                    &&& closest_reply(c, s, key, closer, pkt.src)
                    &&& if s.store.contains_key(key) && live(s.store[key].expires, now) {
                            &&& encodes(c, s.store[key], wire_of(s.store[key], ttl), now)
                            &&& sent == set![reply(s, pkt,
                                    Body::GetValueResp { record: Some(wire_of(s.store[key], ttl)), closer }, now)]
                        } else {
                            &&& ttl.is_none()
                            &&& sent == set![reply(s, pkt, Body::GetValueResp { record: None, closer }, now)]
                        }
                },
                _ => false,
            }
        },
        // ---- requests and queries
        Step::StartQuery { kind, required } => {
            &&& match kind {
                // [K3-6, failure-log #14] no `live(record.expires, now)` guard: a publication may start with a record
                // whose deadline has passed; no request carries it unless `SendRequest`'s `encodes` finds it live
                QueryKind::Put { record, targets } => quorum_ok(c, targets, required)
                    && query_record_source(s, record),
                QueryKind::FindNode { count, .. } => required == 0 && 1 <= count <= c.replication,
                _ => required == 0,
            }
            &&& s2 == Node {
                    queries: s.queries.insert(s.next_query,
                        Query { kind, step: 0, active: true, required, acks: Set::empty(), found: Seq::empty(),
                            cands: Map::empty(), referrer: Map::empty(), replies: Map::empty(), paths: Seq::empty(), owner: Map::empty() }),
                    next_query: s.next_query + 1,
                    ..s }
            &&& sent == Set::<Packet>::empty()
        },
        Step::SendRequest { query, peer, ttl } => {
            let (req, body) = request_for(s, query, peer, ttl, c, now);
            &&& send_request_ok(c, now, s, query, peer, ttl)
            &&& s2 == Node {
                    pending: s.pending.insert(s.next_seq, req),
                    issued: s.issued.insert(s.next_seq, req),
                    next_seq: s.next_seq + 1,
                    queries: if is_lookup(s.queries[query]) {
                            s.queries.insert(query, contact(s.queries[query], peer))
                        } else { s.queries },
                    ..s }
            &&& sent == set![request(s, peer, body, now)]
        },
        Step::RecvResponse => {
            let pkt = recv.unwrap();
            &&& accepted_response(s, pkt)
            &&& s2 == answered(s, pkt, now)
            &&& sent == Set::<Packet>::empty()
        },
        Step::RecvMismatch => {
            let pkt = recv.unwrap();
            let seq = pkt.rpc.seq;
            &&& pkt.rpc.requester == s.id && s.pending.contains_key(seq) && s.pending[seq].peer == pkt.src
            &&& is_response(pkt.body) && !request_matches(s.pending[seq].kind, pkt.body)
            &&& s2 == Node {
                    pending: s.pending.remove(seq),
                    queries: if s.queries.contains_key(s.pending[seq].query) && lookup_kind(s.pending[seq].kind) {
                            s.queries.insert(s.pending[seq].query, failed(s.queries[s.pending[seq].query], pkt.src))
                        } else { s.queries },
                    ..s }
            &&& sent == Set::<Packet>::empty()
        },
        // [K3-5, coupling.md §11 F4] a pending request fails without a response (the transport's failure: a stream
        // error, an unsupported protocol, a dial failure); a lookup's candidate fails, as on a mismatched reply
        Step::RequestFailed { seq } => {
            let req = s.pending[seq];
            &&& s.pending.contains_key(seq)
            &&& s2 == Node {
                    pending: s.pending.remove(seq),
                    queries: if s.queries.contains_key(req.query) && lookup_kind(req.kind) {
                            s.queries.insert(req.query, failed(s.queries[req.query], req.peer))
                        } else { s.queries },
                    ..s }
            &&& sent == Set::<Packet>::empty()
        },
        Step::EndStep { query, finish } => {
            &&& s.queries.contains_key(query) && s.queries[query].active
            &&& s2 == Node {
                    pending: cancel(s.pending, query),
                    queries: s.queries.insert(query, if finish { Query { active: false, ..s.queries[query] } }
                        else { Query { step: s.queries[query].step + 1, ..s.queries[query] } }),
                    ..s }
            &&& sent == Set::<Packet>::empty()
        },
        // [K7-1, coupling.md §15 B1] the libp2p specification's bootstrap: a lookup of the node's own key, then lookups
        // of keys in farther buckets; the code runs them under one identifier, so the spec lets an ended node lookup
        // that reported no result start over for another key (any key), one step later, with no candidates yet (its
        // requests were cancelled when it ended)
        Step::Continue { query, key } => {
            let qr = s.queries[query];
            &&& s.queries.contains_key(query) && !qr.active && !reported(s, query)
            &&& qr.kind is FindNode
            &&& s2 == Node {
                    queries: s.queries.insert(query, Query {
                        kind: QueryKind::FindNode { key, count: find_count(qr) }, step: qr.step + 1, active: true,
                        required: qr.required, acks: Set::empty(), found: Seq::empty(),
                        cands: Map::empty(), referrer: Map::empty(), replies: Map::empty(), paths: Seq::empty(), owner: Map::empty() }),
                    ..s }
            &&& sent == Set::<Packet>::empty()
        },
        Step::ReportPut { query, success } => {
            &&& s.queries.contains_key(query) && s.queries[query].active
            &&& match s.queries[query].kind {
                QueryKind::Put { record, .. } => {
                let qr = s.queries[query];
                &&& success == (qr.acks.len() >= qr.required)
                &&& s2 == Node {
                        pending: cancel(s.pending, query),
                        queries: s.queries.insert(query, Query { active: false, ..qr }),
                        outputs: s.outputs.push(if success {
                            Output::PutOk { query, key: record.key, value: record.value, required: qr.required, acks: qr.acks }
                        } else {
                            Output::PutErr { query, key: record.key, value: record.value, required: qr.required, acks: qr.acks }
                        }),
                        ..s }
                },
                _ => false,
            }
            &&& sent == Set::<Packet>::empty()
        },
        // ---- providers
        Step::StartProviding { key, addrs } => {
            &&& s2 == Node {
                    provided: s.provided.insert(key, addrs),
                    providers: s.providers.insert((key, s.id), ProviderEntry { expires: None, addrs }),
                    outputs: s.outputs.push(Output::ProvideOk { key }),
                    ..s }
            &&& sent == Set::<Packet>::empty()
        },
        Step::RejectProviding { key } => {
            &&& s2 == Node { outputs: s.outputs.push(Output::ProvideErr { key }), ..s }
            &&& sent == Set::<Packet>::empty()
        },
        // [K3-6, failure-log #18] a lookup may report the record the node itself stores, while it is live
        Step::ReportLocal { query } => {
            let qr = s.queries[query];
            &&& s.queries.contains_key(query) && qr.active
            &&& match qr.kind {
                    QueryKind::Get { key } => s.store.contains_key(key) && live(s.store[key].expires, now)
                        && s2 == Node { outputs: s.outputs.push(Output::FoundLocal { query, record: s.store[key] }), ..s },
                    _ => false,
                }
            &&& sent == Set::<Packet>::empty()
        },
        // [K3-6, failure-log #19] a provider lookup may report providers the node itself keeps for the key (an
        // expired entry is removed by `ExpireProvider`)
        Step::ReportLocalProviders { query, providers } => {
            let qr = s.queries[query];
            &&& s.queries.contains_key(query) && qr.active
            &&& match qr.kind {
                    QueryKind::GetProviders { key } => forall|p: PeerId| #[trigger] providers.contains(p)
                        ==> s.providers.contains_key((key, p)),
                    _ => false,
                }
            &&& s2 == Node { outputs: s.outputs.push(Output::ProvidersLocal { query, providers }), ..s }
            &&& sent == Set::<Packet>::empty()
        },
        Step::StopProviding { key } => {
            &&& s2 == Node { provided: s.provided.remove(key), providers: s.providers.remove((key, s.id)), ..s }
            &&& sent == Set::<Packet>::empty()
        },
        // [K3-6d, failure-log #25] the announced addresses are the node's choice (the addresses it advertises when it
        // announces), not necessarily those `StartProviding` recorded
        Step::SendAddProvider { peer, key, addrs } => {
            &&& s.provided.contains_key(key)
            &&& s2 == Node { next_seq: s.next_seq + 1, ..s }
            &&& sent == set![request(s, peer, Body::AddProvider { key, provider: s.id, addrs }, now)]
        },
        Step::RecvAddProvider { accept, expires } => {
            let pkt = recv.unwrap();
            &&& match pkt.body {
                // [K3-3, failure-log #5, #6] any deadline the receiver chooses, `None` included: how long a
                // node keeps a provider entry is local retention policy (an expired entry is removed by
                // `ExpireProvider` and never served by `ServeGetProviders`)
                Body::AddProvider { key, provider, addrs } => if accept {
                        &&& provider == pkt.src
                        &&& s2 == Node { providers: s.providers.insert((key, pkt.src),
                                ProviderEntry { expires, addrs }), ..s }
                    } else { s2 == s },
                _ => false,
            }
            &&& sent == Set::<Packet>::empty()
        },
        Step::ExpireProvider { key, peer } => {
            &&& s.providers.contains_key((key, peer)) && !live(s.providers[(key, peer)].expires, now)
            &&& s2 == Node { providers: s.providers.remove((key, peer)), ..s }
            &&& sent == Set::<Packet>::empty()
        },
        Step::ServeGetProviders { providers, closer } => {
            let pkt = recv.unwrap();
            &&& match pkt.body {
                Body::GetProviders { key } => closest_reply(c, s, key, closer, pkt.src)
                    && forall|p: PeerId| #[trigger] providers.contains(p) ==>
                        s.providers.contains_key((key, p)) && live(s.providers[(key, p)].expires, now),
                _ => false,
            }
            &&& s2 == s
            &&& sent == set![reply(s, pkt, Body::GetProvidersResp { providers, closer }, now)]
        },
        // ---- lookups
        Step::ServeFindNode { closer } => {
            let pkt = recv.unwrap();
            &&& match pkt.body { Body::FindNode { key } => closest_reply(c, s, key, closer, pkt.src), _ => false }
            &&& s2 == s
            &&& sent == set![reply(s, pkt, Body::FindNodeResp { closer }, now)]
        },
        Step::Seed { query, peer } => {
            let qr = s.queries[query];
            &&& s.queries.contains_key(query) && qr.active
            &&& peer != s.id && in_table(s, peer) && !qr.cands.contains_key(peer)
            &&& s2 == Node { queries: s.queries.insert(query, Query {
                    cands: qr.cands.insert(peer, Cand::NotContacted), referrer: qr.referrer.insert(peer, None),
                    // [K7-2] every path starts from the same peers of the table
                    paths: if is_disjoint(qr) { seed_paths(qr.paths, peer) } else { qr.paths }, ..qr }), ..s }
            &&& sent == Set::<Packet>::empty()
        },
        Step::Timeout { query, peer } => {
            let qr = s.queries[query];
            &&& s.queries.contains_key(query) && qr.active && !is_disjoint(qr) // [K7-2] per path: `TimeoutPath`
            &&& qr.cands.contains_key(peer) && qr.cands[peer] == Cand::Waiting
            &&& s2 == Node { queries: s.queries.insert(query,
                    Query { cands: qr.cands.insert(peer, Cand::Unresponsive), ..qr }), ..s }
            &&& sent == Set::<Packet>::empty()
        },
        Step::ReportClosest { query, peers } => {
            let qr = s.queries[query];
            &&& s.queries.contains_key(query) && qr.active && qr.kind is FindNode && !is_disjoint(qr) // [K7-2]
            &&& ready(qr.cands, find_count(qr), target_key(qr))
            &&& closest_set(qr.cands, find_count(qr), target_key(qr), peers)
            &&& s2 == Node {
                    pending: cancel(s.pending, query),
                    queries: s.queries.insert(query, Query { active: false, ..qr }),
                    outputs: s.outputs.push(Output::Closest { query, peers }),
                    ..s }
            &&& sent == Set::<Packet>::empty()
        },
        // ---- [K7-2] disjoint paths (S/Kademlia; coupling.md §16)
        // a fresh lookup (no candidate yet) runs `n` disjoint paths
        Step::Split { query, n } => {
            let qr = s.queries[query];
            &&& s.queries.contains_key(query) && qr.active && is_lookup(qr) && !is_disjoint(qr) && n >= 1
            &&& qr.cands == Map::<PeerId, Cand>::empty()
            &&& s2 == Node { queries: s.queries.insert(query, Query { paths: Seq::new(n, |i: int| Path {
                    cands: Map::empty(), referrer: Map::empty(), done: false }), owner: Map::empty(), ..qr }), ..s }
            &&& sent == Set::<Packet>::empty()
        },
        // path `path` contacts a candidate no path contacted: the request is as `SendRequest`'s, the path owns the peer
        Step::SendPathRequest { query, path, peer } => {
            let qr = s.queries[query];
            let (req, body) = request_for(s, query, peer, None, c, now);
            &&& s.queries.contains_key(query) && qr.active && is_lookup(qr) && is_disjoint(qr)
            &&& path < qr.paths.len() && !qr.paths[path as int].done
            &&& qr.paths[path as int].cands.contains_key(peer) && qr.paths[path as int].cands[peer] == Cand::NotContacted
            &&& qr.cands.contains_key(peer) && qr.cands[peer] == Cand::NotContacted
            &&& s2 == Node {
                    pending: s.pending.insert(s.next_seq, req),
                    issued: s.issued.insert(s.next_seq, req),
                    next_seq: s.next_seq + 1,
                    queries: s.queries.insert(query, Query {
                        cands: qr.cands.insert(peer, Cand::Waiting),
                        paths: qr.paths.update(path as int, Path {
                            cands: qr.paths[path as int].cands.insert(peer, Cand::Waiting), ..qr.paths[path as int] }),
                        owner: qr.owner.insert(peer, path), ..qr }),
                    ..s }
            &&& sent == set![request(s, peer, body, now)]
        },
        // path `path` reaches a peer another path contacted: it waits for that request, or takes its outcome
        Step::Join { query, path, peer } => {
            let qr = s.queries[query];
            &&& s.queries.contains_key(query) && qr.active && is_disjoint(qr)
            &&& path < qr.paths.len() && !qr.paths[path as int].done
            &&& qr.paths[path as int].cands.contains_key(peer) && qr.paths[path as int].cands[peer] == Cand::NotContacted
            &&& qr.cands.contains_key(peer) && qr.cands[peer] != Cand::NotContacted
            &&& s2 == Node { queries: s.queries.insert(query, Query {
                    paths: qr.paths.update(path as int, Path {
                        cands: qr.paths[path as int].cands.insert(peer, joined(qr.cands[peer])), ..qr.paths[path as int] }),
                    ..qr }), ..s }
            &&& sent == Set::<Packet>::empty()
        },
        Step::TimeoutPath { query, path, peer } => {
            let qr = s.queries[query];
            &&& s.queries.contains_key(query) && qr.active && is_disjoint(qr)
            &&& path < qr.paths.len() && !qr.paths[path as int].done
            &&& qr.paths[path as int].cands.contains_key(peer) && qr.paths[path as int].cands[peer] == Cand::Waiting
            &&& s2 == Node { queries: s.queries.insert(query, Query {
                    paths: qr.paths.update(path as int, Path {
                        cands: qr.paths[path as int].cands.insert(peer, Cand::Unresponsive), ..qr.paths[path as int] }),
                    ..qr }), ..s }
            &&& sent == Set::<Packet>::empty()
        },
        // a path finishes, ready or not (the code finishes paths early, e.g. those that found a record)
        Step::FinishPath { query, path } => {
            let qr = s.queries[query];
            &&& s.queries.contains_key(query) && qr.active && is_disjoint(qr) && path < qr.paths.len()
            &&& s2 == Node { queries: s.queries.insert(query, Query {
                    paths: qr.paths.update(path as int, Path { done: true, ..qr.paths[path as int] }), ..qr }), ..s }
            &&& sent == Set::<Packet>::empty()
        },
        // a node lookup with paths reports the union of the paths' results, every path ready
        Step::ReportPaths { query, peers } => {
            let qr = s.queries[query];
            &&& s.queries.contains_key(query) && qr.active && qr.kind is FindNode && is_disjoint(qr)
            &&& forall|i: int| 0 <= i < qr.paths.len() ==> ready(#[trigger] qr.paths[i].cands, find_count(qr), target_key(qr))
            &&& paths_result(qr, find_count(qr), target_key(qr), peers)
            &&& s2 == Node {
                    pending: cancel(s.pending, query),
                    queries: s.queries.insert(query, Query { active: false, ..qr }),
                    outputs: s.outputs.push(Output::Closest { query, peers }),
                    ..s }
            &&& sent == Set::<Packet>::empty()
        },
        // ---- routing table
        _ => routing_step(c, now, s, s2, step) && sent == Set::<Packet>::empty(),
    }
}

} // verus!
