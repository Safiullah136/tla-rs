//! [K0] Types of the abstract Kademlia node spec (docs/ghost-log/libp2p/roadmap.md §3).
//!
//! Peers are the ranks `0..n`; keys, values and addresses are opaque integers. A deadline is an
//! `Option<nat>` in the model's global time, `None` meaning "never expires". Records carry two ghost
//! fields, the deadline of their original publication (`origin`) and the number of network transfers
//! the copy has been through (`hops`); they exist only to state the lifetime theorems.
use vstd::prelude::*;

verus! {

pub type PeerId = nat;
pub type Key = int;
pub type Value = int;
pub type Addr = int;
pub type QueryId = nat;

/// Constants of a model instance. `granularity` is the resolution of the relative lifetime carried
/// on the wire (whole seconds in rust-libp2p's extension); `delta`, when present, bounds the
/// delivery delay of every packet (the premise of the bounded-lifetime theorem, KG9).
pub struct Config {
    pub n: nat,
    pub replication: nat,
    /// [K3-8, failure-log #8] The capacity of a bucket, a parameter of its own: the libp2p specification
    /// names both `k`, and an implementation may size its buckets apart from its replication factor.
    pub bucket_size: nat,
    pub granularity: nat,
    pub delta: Option<nat>,
    /// The peers that run in server mode; only they may enter a routing table (spec, "Client and
    /// server mode"), unless the application adds a peer itself.
    pub servers: Set<PeerId>,
}

/// The routing-table bucket of `p` at node `me`: the length of the prefix their keys share
/// (spec, "Kademlia routing table": `k` peers per shared prefix length). Left uninterpreted: the
/// routing theorems hold for any assignment of peers to buckets.
pub uninterp spec fn bucket_of(me: PeerId, p: PeerId) -> nat;

/// The XOR distance from key `target` to peer `p`'s key, as a number (spec, "Distance").
/// Left uninterpreted; the lookup theorems state what they need of it as premises.
pub uninterp spec fn dist(target: Key, p: PeerId) -> nat;

/// A candidate waiting to replace a disconnected entry of a full bucket (paper §2.4: the newcomer
/// waits while the least-recently-seen entry is given the chance to answer).
pub struct PendingEntry {
    pub peer: PeerId,
    pub connected: bool,
    pub deadline: nat,
}

/// A bucket: its entries with their connection status, and at most one pending candidate.
pub struct Bucket {
    pub entries: Map<PeerId, bool>,
    pub pending: Option<PendingEntry>,
}

/// `a` ends no later than `b`.
pub open spec fn no_later(a: Option<nat>, b: Option<nat>) -> bool {
    match (a, b) {
        (_, None) => true,
        (None, Some(_)) => false,
        (Some(x), Some(y)) => x <= y,
    }
}

/// A deadline that has not passed at `now`.
pub open spec fn live(d: Option<nat>, now: nat) -> bool {
    match d { None => true, Some(t) => now < t }
}

pub struct Record {
    pub key: Key,
    pub value: Value,
    pub publisher: PeerId,
    pub expires: Option<nat>,
    /// Ghost: the deadline the original publisher gave this record.
    pub origin: Option<nat>,
    /// Ghost: how many network transfers this copy has been through.
    pub hops: nat,
}

/// A record as it travels: the deadline is relative (`ttl`), as on the wire.
pub struct WireRecord {
    pub key: Key,
    pub value: Value,
    pub publisher: PeerId,
    pub ttl: Option<nat>,
    pub origin: Option<nat>,
    pub hops: nat,
}

/// The stream a request opened: requests are numbered by the requesting node, and a response
/// travels on the stream of the request it answers (spec, "RPC messages").
pub struct RpcId {
    pub requester: PeerId,
    pub seq: nat,
}

#[allow(inconsistent_fields)]
pub enum Body {
    GetValue { key: Key },
    GetValueResp { record: Option<WireRecord>, closer: Seq<PeerId> },
    PutValue { record: WireRecord },
    PutValueResp { key: Key, value: Value },
    AddProvider { key: Key, provider: PeerId, addrs: Set<Addr> },
    GetProviders { key: Key },
    GetProvidersResp { providers: Set<PeerId>, closer: Seq<PeerId> },
    FindNode { key: Key },
    FindNodeResp { closer: Seq<PeerId> },
}

pub struct Packet {
    pub src: PeerId,
    pub dst: PeerId,
    pub rpc: RpcId,
    pub body: Body,
    /// Ghost: the global time at which the packet was sent.
    pub sent_at: nat,
}

pub enum RequestKind {
    FindNode { key: Key },
    Get { key: Key },
    Put { key: Key, value: Value },
    GetProviders { key: Key },
}

pub struct Request {
    pub peer: PeerId,
    pub query: QueryId,
    pub step: nat,
    pub kind: RequestKind,
}

pub enum QueryKind {
    /// `count` is the number of closest peers the application asks for, at most the replication parameter
    /// ([K3-6, failure-log #20]: `get_n_closest_peers`).
    FindNode { key: Key, count: nat },
    Get { key: Key },
    /// `targets` is `None` for an ordinary publication (to the closest peers, quorum over the
    /// replication factor) and `Some` for a publication to chosen destinations.
    Put { record: Record, targets: Option<Set<PeerId>> },
    GetProviders { key: Key },
}

/// The state of a lookup candidate (spec, "Peer routing": queried peers, next candidates).
pub enum Cand { NotContacted, Waiting, Succeeded, Failed, Unresponsive }

pub struct Query {
    pub kind: QueryKind,
    pub step: nat,
    pub active: bool,
    pub required: nat,
    pub acks: Set<PeerId>,
    pub found: Seq<Record>,
    /// The lookup's candidates and their state.
    pub cands: Map<PeerId, Cand>,
    /// Ghost: how each candidate was learned, `None` from the routing table, `Some(r)` from `r`'s reply.
    pub referrer: Map<PeerId, Option<PeerId>>,
    /// Ghost: the closer peers each answered candidate replied with.
    pub replies: Map<PeerId, Seq<PeerId>>,
    /// [K7-2] S/Kademlia's disjoint paths, empty for an ordinary lookup. With paths, `cands` is the union of what the
    /// paths know, each peer's state being the outcome of the one request to it.
    pub paths: Seq<Path>,
    /// [K7-2] The path whose request reached each contacted peer: only that path learns from the reply.
    pub owner: Map<PeerId, nat>,
}

/// [K7-2] One disjoint path of a lookup: its candidates, how each was learned (`None` from the routing table,
/// `Some(r)` from the reply of `r`, a peer this path contacted), and whether the path has finished.
pub struct Path {
    pub cands: Map<PeerId, Cand>,
    pub referrer: Map<PeerId, Option<PeerId>>,
    pub done: bool,
}

pub struct ProviderEntry {
    pub expires: Option<nat>,
    pub addrs: Set<Addr>,
}

/// What a node reports to its application, recorded as ghost history.
pub enum Output {
    Found { query: QueryId, from: PeerId, seq: nat, record: Record },
    /// [K3-6, failure-log #18] A lookup's record found in the node's own store.
    FoundLocal { query: QueryId, record: Record },
    /// [K3-6, failure-log #19] A provider lookup's providers found in the node's own store.
    ProvidersLocal { query: QueryId, providers: Set<PeerId> },
    PutOk { query: QueryId, key: Key, value: Value, required: nat, acks: Set<PeerId> },
    PutErr { query: QueryId, key: Key, value: Value, required: nat, acks: Set<PeerId> },
    Providers { query: QueryId, from: PeerId, seq: nat, providers: Set<PeerId> },
    ProvideOk { key: Key },
    ProvideErr { key: Key },
    Closest { query: QueryId, peers: Set<PeerId> },
}

/// The record a wire record decodes to at time `now`: the relative lifetime becomes a deadline,
/// and the copy has been through one more transfer.
pub open spec fn decode(w: WireRecord, now: nat) -> Record {
    Record {
        key: w.key, value: w.value, publisher: w.publisher,
        expires: match w.ttl { None => None, Some(d) => Some(now + d) },
        origin: w.origin, hops: w.hops + 1,
    }
}

/// `w` is a faithful encoding of `r` sent at `now`: `r` has not expired, a record that never
/// expires travels as such, and a finite lifetime travels as a finite one that overstates the
/// remaining lifetime by at most the wire granularity (roadmap §3.2, `SendPut`).
pub open spec fn encodes(c: Config, r: Record, w: WireRecord, now: nat) -> bool {
    &&& live(r.expires, now)
    &&& w.key == r.key && w.value == r.value && w.publisher == r.publisher
    &&& w.origin == r.origin && w.hops == r.hops
    &&& match (r.expires, w.ttl) {
        (None, None) => true,
        (Some(e), Some(d)) => d <= (e - now) + c.granularity,
        _ => false,
    }
}

/// The quorum a publication may require: at least one acknowledgement and never more than the
/// number of distinct destinations it counts over.
pub open spec fn quorum_ok(c: Config, targets: Option<Set<PeerId>>, required: nat) -> bool {
    &&& required >= 1
    &&& match targets {
        None => required <= if c.replication >= 1 { c.replication } else { 1 },
        Some(t) => required <= if t.len() >= 1 { t.len() } else { 1 },
    }
}

pub open spec fn request_matches(kind: RequestKind, body: Body) -> bool {
    match (kind, body) {
        (RequestKind::FindNode { .. }, Body::FindNodeResp { .. }) => true,
        (RequestKind::Get { key }, Body::GetValueResp { record, .. }) => match record {
            None => true,
            Some(w) => w.key == key,
        },
        (RequestKind::Put { key, value }, Body::PutValueResp { key: k, value: v }) => k == key && v == value,
        (RequestKind::GetProviders { .. }, Body::GetProvidersResp { .. }) => true,
        _ => false,
    }
}

pub open spec fn is_response(body: Body) -> bool {
    matches!(body, Body::GetValueResp { .. } | Body::PutValueResp { .. } | Body::GetProvidersResp { .. }
        | Body::FindNodeResp { .. })
}

} // verus!
