//! [port, K3] How the port's values read as the K0 spec's (docs/ghost-log/libp2p/coupling.md §2).
//! Port-owned file, no upstream counterpart.
//!
//! Keys, values, peers and addresses are byte strings in the code and opaque integers in the spec; each
//! is read through an uninterpreted map that is trusted to be injective (KG1: distinct byte strings are
//! distinct protocol objects; for peers this is the injectivity of the identity hash). A deadline is read
//! through the clock's tick count (KG3).
use vstd::prelude::*;
use crate::protocol::Kademlia::types as spec;
use crate::ports::kad::shims::libp2p_identity::{PeerId, peer_bytes};
use crate::ports::kad::shims::libp2p_core::{Multiaddr, addr_bytes};
use crate::ports::kad::shims::web_time::{Instant, ticks};
use crate::ports::kad::record::{self, Record, ProviderRecord};

verus! {

pub uninterp spec fn key_of(b: Seq<u8>) -> spec::Key;
pub uninterp spec fn value_of(b: Seq<u8>) -> spec::Value;
pub uninterp spec fn rank_of(b: Seq<u8>) -> spec::PeerId;
pub uninterp spec fn addr_of(b: Seq<u8>) -> spec::Addr;

/// The publisher a record without one is read as (the spec's records always name a publisher).
pub uninterp spec fn anon_rank() -> spec::PeerId;

/// Trusted (KG1): distinct byte strings are distinct keys, values, peers and addresses.
pub broadcast proof fn axiom_views_injective(a: Seq<u8>, b: Seq<u8>)
    ensures
        #![trigger key_of(a), key_of(b)]
        #![trigger value_of(a), value_of(b)]
        #![trigger rank_of(a), rank_of(b)]
        #![trigger addr_of(a), addr_of(b)]
        key_of(a) == key_of(b) ==> a == b,
        value_of(a) == value_of(b) ==> a == b,
        rank_of(a) == rank_of(b) ==> a == b,
        addr_of(a) == addr_of(b) ==> a == b,
{ admit(); }

/// Trusted (KG3): clock readings are non-negative tick counts from a common epoch.
pub broadcast proof fn axiom_ticks_nonneg(i: Instant)
    ensures #[trigger] ticks(i) >= 0,
{ admit(); }

/// The model instance's constants that a node does not know (K4 fixes them): the number of peers, the
/// servers, and the clock ticks per second (the wire TTL's granularity).
pub uninterp spec fn model_n() -> nat;
pub uninterp spec fn model_servers() -> Set<spec::PeerId>;
pub uninterp spec fn ticks_per_sec() -> nat;

/// Trusted (KG3, the clock's unit): a second is a positive number of ticks (std's and `web_time`'s clocks count
/// nanoseconds). [fix, KAD-05] It replaces `transport::axiom_encoded_with_lifetime` (KG25), a timing assumption.
pub proof fn axiom_ticks_per_sec_pos()
    ensures ticks_per_sec() > 0,
{ admit(); }

pub open spec fn model_config(replication: nat, bucket_size: nat) -> spec::Config {
    spec::Config { n: model_n(), replication, bucket_size, granularity: ticks_per_sec(), delta: None, servers: model_servers() }
}

/// Trusted (KG1): a peer's key bytes belong to that peer.
pub broadcast proof fn axiom_rank_of_peer_kb(p: PeerId)
    ensures #[trigger] crate::ports::kad::kbucket::rank_of_kb(crate::ports::kad::kbucket::kb_of(peer_bytes(p))) == peer_rank(p),
{ admit(); }

/// Trusted (KG1): the spec's bucket of a peer at a node is the integer logarithm of the XOR distance of
/// their key bytes (the bucket the code computes); defined for distinct keys.
pub broadcast proof fn axiom_bucket_coupling(a: crate::ports::kad::kbucket::KeyBytes, b: crate::ports::kad::kbucket::KeyBytes)
    requires a != b,
    ensures #[trigger] spec::bucket_of(crate::ports::kad::kbucket::rank_of_kb(a), crate::ports::kad::kbucket::rank_of_kb(b))
        == crate::ports::kad::kbucket::log2(crate::ports::kad::kbucket::kb_dist(a, b)),
{ admit(); }

/// Trusted (KG1): the spec's distance from a target to a peer is the XOR distance of the target's hashed bytes to
/// the peer's hash (`axiom_dist_coupling` for a target given by its hashed bytes).
pub proof fn axiom_dist_kb(t: crate::ports::kad::kbucket::KeyBytes, p: PeerId)
    ensures spec::dist(key_of_kb(t), peer_rank(p)) == crate::ports::kad::kbucket::kb_dist(t,
        crate::ports::kad::kbucket::kb_of(peer_bytes(p))),
{ admit(); }

/// Trusted (KG1): the spec's distance from a key to a peer is the XOR distance of their hashed keys.
pub broadcast proof fn axiom_dist_coupling(b: Seq<u8>, p: PeerId)
    ensures #[trigger] crate::ports::kad::kbucket::kb_dist(crate::ports::kad::kbucket::kb_of(b),
        crate::ports::kad::kbucket::kb_of(peer_bytes(p))) == spec::dist(key_of(b), rank_of(peer_bytes(p))),
{ admit(); }

pub open spec fn key_view(k: record::Key) -> spec::Key { key_of(k@) }

/// [port, K3] The spec's key a target's hashed bytes stand for (the walk's target).
pub uninterp spec fn key_of_kb(kb: crate::ports::kad::kbucket::KeyBytes) -> spec::Key;

/// [port, K3] Trusted (KG1): the hashed bytes of a key stand for that key.
pub broadcast proof fn axiom_key_of_kb(b: Seq<u8>)
    ensures #[trigger] key_of_kb(crate::ports::kad::kbucket::kb_of(b)) == key_of(b),
{ admit(); }
pub open spec fn peer_rank(p: PeerId) -> spec::PeerId { rank_of(peer_bytes(p)) }
pub open spec fn time_of(i: Instant) -> nat { ticks(i) as nat }

pub open spec fn deadline_view(d: Option<Instant>) -> Option<nat> {
    match d { Some(i) => Some(time_of(i)), None => None }
}

pub open spec fn addrs_view(a: Seq<Multiaddr>) -> Set<spec::Addr> {
    a.map_values(|m: Multiaddr| addr_of(addr_bytes(m))).to_set()
}

/// A stored record, with the ghost fields the code does not keep (`origin`, `hops`).
pub open spec fn record_view(r: Record, g: (Option<nat>, nat)) -> spec::Record {
    spec::Record {
        key: key_view(r.key),
        value: value_of(r.value@),
        publisher: match r.publisher { Some(p) => peer_rank(p), None => anon_rank() },
        expires: deadline_view(r.expires),
        origin: g.0,
        hops: g.1,
    }
}

pub open spec fn provider_view(r: ProviderRecord) -> spec::ProviderEntry {
    spec::ProviderEntry { expires: deadline_view(r.expires), addrs: addrs_view(r.addresses@) }
}

/// A ghost natural number as a field of a type that derives `Debug` (instrumentation of such types).
#[derive(Clone, Copy)]
pub struct GhostNat { pub v: Ghost<nat> }

} // verus!

impl std::fmt::Debug for GhostNat {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { f.write_str("_") }
}
