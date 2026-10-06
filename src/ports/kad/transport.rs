//! [port, K3] The handler boundary's trusted contract (KG2, KG3; docs/ghost-log/libp2p/coupling.md §3, §6).
//! Port-owned file, no upstream counterpart.
//!
//! The handler, its streams and the codec are mechanisms outside the verified region. What the behaviour
//! may rely on about an event the handler delivers is stated here as trusted proof functions; each call
//! site in the instrumentation is a use of KG2 or KG3, and these are the only places where they enter.
use vstd::prelude::*;
use crate::protocol::Kademlia::types as spec;
use crate::ports::kad::shims::libp2p_identity::PeerId;
use crate::ports::kad::shims::web_time::Instant;
use crate::ports::kad::record::Record;
use crate::ports::kad::view::{key_view, peer_rank, value_of, deadline_view, addrs_view, anon_rank, time_of};

verus! {

/// The clock reading at which the handler decoded the packet (the relative TTL became a deadline then).
pub uninterp spec fn decoded_at(pkt: spec::Packet) -> nat;

/// A wire record that decodes, at the handler's reading, to the record the handler delivered.
pub open spec fn delivers_record(pkt: spec::Packet, record: Record) -> bool {
    match pkt.body {
        spec::Body::PutValue { record: w } => {
            &&& w.key == key_view(record.key)
            &&& w.value == value_of(record.value@)
            &&& w.publisher == (match record.publisher { Some(p) => peer_rank(p), None => anon_rank() })
            &&& deadline_view(record.expires) == (match w.ttl { None => None, Some(d) => Some(decoded_at(pkt) + d) })
        },
        _ => false,
    }
}

/// Trusted (KG2): a `HandlerEvent::PutRecord { record, .. }` from `source` is a PUT_VALUE packet from
/// `source` to this node, on a stream `source` opened, whose record decodes to `record` (`record_from_proto`
/// at the handler's reading).
pub proof fn axiom_inbound_put(source: PeerId, me: spec::PeerId, record: Record) -> (pkt: spec::Packet)
    ensures
        pkt.dst == me,
        pkt.src == peer_rank(source),
        pkt.rpc.requester == pkt.src,
        delivers_record(pkt, record),
{
    admit();
    arbitrary()
}

/// Trusted (KG2): a `HandlerEvent::AddProvider { key, provider }` from `source` is an ADD_PROVIDER packet
/// from `source` to this node naming `provider` with its addresses.
pub proof fn axiom_inbound_add_provider(source: PeerId, me: spec::PeerId, key: crate::ports::kad::record::Key,
    provider: PeerId, addrs: Seq<crate::ports::kad::shims::libp2p_core::Multiaddr>) -> (pkt: spec::Packet)
    ensures
        pkt.dst == me,
        pkt.src == peer_rank(source),
        pkt.body == (spec::Body::AddProvider { key: key_view(key), provider: peer_rank(provider), addrs: addrs_view(addrs) }),
{
    admit();
    arbitrary()
}

/// Trusted (KG3, a monotonic clock): a reading the behaviour takes while handling an event is not earlier
/// than the handler's reading when it decoded the event's packet. Called only with a reading taken after
/// the event arrived.
pub proof fn axiom_handled_after(pkt: spec::Packet, now: Instant)
    ensures decoded_at(pkt) <= time_of(now),
{
    admit();
}

} // verus!
