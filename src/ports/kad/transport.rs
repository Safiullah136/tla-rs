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

/// [K3-5] Trusted (KG2): a `HandlerEvent::FindNodeReq { key, .. }` from `source` is a FIND_NODE packet from `source` to
/// this node, on a stream `source` opened, for the key with bytes `key`.
pub proof fn axiom_inbound_find_node(source: PeerId, me: spec::PeerId, key: Seq<u8>) -> (pkt: spec::Packet)
    ensures
        pkt.dst == me, pkt.src == peer_rank(source), pkt.rpc.requester == pkt.src,
        pkt.body == (spec::Body::FindNode { key: crate::ports::kad::view::key_of(key) }),
{ admit(); arbitrary() }

/// [K3-5] Trusted (KG2): a `HandlerEvent::GetRecord { key, .. }` from `source` is a GET_VALUE packet from `source` to this
/// node, on a stream `source` opened, for `key`.
pub proof fn axiom_inbound_get_value(source: PeerId, me: spec::PeerId, key: crate::ports::kad::record::Key) -> (pkt: spec::Packet)
    ensures
        pkt.dst == me, pkt.src == peer_rank(source), pkt.rpc.requester == pkt.src,
        pkt.body == (spec::Body::GetValue { key: key_view(key) }),
{ admit(); arbitrary() }

/// [K3-5] Trusted (KG2): a `HandlerEvent::GetProvidersReq { key, .. }` from `source` is a GET_PROVIDERS packet from
/// `source` to this node, on a stream `source` opened, for `key`.
pub proof fn axiom_inbound_get_providers(source: PeerId, me: spec::PeerId, key: crate::ports::kad::record::Key) -> (pkt: spec::Packet)
    ensures
        pkt.dst == me, pkt.src == peer_rank(source), pkt.rpc.requester == pkt.src,
        pkt.body == (spec::Body::GetProviders { key: key_view(key) }),
{ admit(); arbitrary() }

/// [K3-5, KG20] The clock reading at which the handler encodes the reply the behaviour queued for the request `pkt`
/// (`record_to_proto` reads the clock for a served record's lifetime).
pub uninterp spec fn reply_encoded_at(pkt: spec::Packet) -> nat;

/// [K3-5] Trusted (KG3, KG20): the handler encodes a reply no earlier than a reading the behaviour took while it handled
/// the request.
pub proof fn axiom_reply_encoded_after(pkt: spec::Packet, now: Instant)
    ensures time_of(now) <= reply_encoded_at(pkt),
{ admit(); }

/// [K3-4b] Trusted (KG2): the swarm reports `DialPeerConditionFalse` only with the condition of a dial it refused; the
/// behaviour dials with the default condition (`DisconnectedAndNotDialing`, `poll`), and a condition of `Always` is
/// never refused, so the code's `unreachable!` arm is not reached.
pub proof fn axiom_dial_condition(error: &crate::ports::kad::shims::libp2p_swarm::DialError)
    ensures !(*error matches crate::ports::kad::shims::libp2p_swarm::DialError::DialPeerConditionFalse(
        crate::ports::kad::shims::libp2p_swarm::dial_opts::PeerCondition::Always)),
{ admit(); }

/// [K3-5] A GET_VALUE reply's record, as the handler delivered it: none, or a wire record that decodes, at the handler's
/// reading, to the record delivered (`record_from_proto`, as for an inbound PUT_VALUE).
pub open spec fn delivers_reply_record(pkt: spec::Packet, rec: Option<spec::WireRecord>, record: Option<Record>) -> bool {
    match (rec, record) {
        (None, None) => true,
        (Some(w), Some(r)) => {
            &&& w.key == key_view(r.key)
            &&& w.value == value_of(r.value@)
            &&& w.publisher == (match r.publisher { Some(p) => peer_rank(p), None => anon_rank() })
            &&& deadline_view(r.expires) == (match w.ttl { None => None, Some(d) => Some(decoded_at(pkt) + d) })
        },
        _ => false,
    }
}

/// [K3-5] Trusted (KG2): a response event for query `m` from `source` is a response packet from `source` to this node on
/// the stream of a request the node issued to `source` for `m` (the handler tags every outbound stream with the query's
/// identifier) that has had no outcome before (a stream yields one), its body the event's content (`body`, given up to
/// a GET_VALUE reply's record, which `delivers_reply_record` relates to the record delivered). The spec removes a
/// pending request at its outcome, at its query's step end, and [K3-4b] at a connection's failure (a dial failure, the
/// last connection closed: `RequestFailed`, coupling.md §12 C4), which only lookup requests suffer; so a publication's
/// request is pending while its step lasts, a lookup's need not be (in flight on another connection, or parked in
/// `pending_rpcs` and sent on the next connection to the peer).
pub proof fn axiom_response(v: crate::protocol::Kademlia::node::Node, source: PeerId, m: nat, body: spec::Body,
    record: Option<Record>) -> (pkt: spec::Packet)
    ensures
        pkt.src == peer_rank(source), pkt.dst == v.id, pkt.rpc.requester == v.id,
        v.issued.contains_key(pkt.rpc.seq), v.issued[pkt.rpc.seq].peer == pkt.src, v.issued[pkt.rpc.seq].query == m,
        v.pending.contains_key(pkt.rpc.seq) || v.issued[pkt.rpc.seq].step != v.queries[m].step || !v.queries[m].active
            || crate::protocol::Kademlia::lookup_defs::lookup_kind(v.issued[pkt.rpc.seq].kind), // [K3-4b]
        match body {
            spec::Body::GetValueResp { closer, .. } => pkt.body matches spec::Body::GetValueResp { record: rec, closer: cl }
                && cl == closer && delivers_reply_record(pkt, rec, record),
            _ => pkt.body == body,
        },
{ admit(); arbitrary() }

/// [K3-4b] Gate of a code violation (KG30, KAD-18; failure-log #31): a response for lookup `m` from `source` that the
/// lookup no longer waits for (a connection's failure failed `source` while the request was in flight on another
/// connection, or parked in `pending_rpcs` and sent later) reports neither a record nor providers. The code reports
/// what such a reply carries (`FoundRecord`, `FoundProviders`) although the query counts `source` as failed.
pub proof fn axiom_late_reply_gate(v: crate::protocol::Kademlia::node::Node, source: PeerId, m: nat, body: spec::Body,
    record: Option<Record>)
    ensures
        !(v.queries.contains_key(m) && v.queries[m].cands.contains_key(peer_rank(source))
            && crate::protocol::Kademlia::lookup::awaiting(v.queries[m].cands[peer_rank(source)]))
        ==> !(body is GetProvidersResp) && !(body is GetValueResp && record is Some),
{ admit(); }

/// [K7-1] Gate of a code violation (KG37, KAD-02; failure-log #36): a response for lookup `m` from a peer its current
/// phase waits for answers the request of that phase. The code matches a reply to its query by the query identifier
/// alone, which a bootstrap keeps across its phases (`continue_iter_closest`); the requests of an ended phase are not
/// cancelled, so a reply to one of them, from a peer the next phase contacted too, is taken as that peer's answer for
/// the next phase's target.
pub proof fn axiom_phase_reply_gate(v: crate::protocol::Kademlia::node::Node, seq: nat, m: nat)
    requires v.issued.contains_key(seq), v.issued[seq].query == m, v.queries.contains_key(m),
    ensures v.issued[seq].step == v.queries[m].step,
{ admit(); }

/// [K3-5b] Trusted (KG28, KAD-01; failure-log #27, #28): a response the handler delivers matches the request it
/// answers (pending or not): a reply of the request's kind, a GET_VALUE reply's record for the requested key, a PUT_VALUE echo of the
/// requested key and value (`request_matches`). The code does not check this (`process_kad_response`: "TODO: must
/// check that the response corresponds to the request").
/// Trusted (KG29, KAD-16; failure-log #29): a GET_PROVIDERS reply's providers are among its closer peers or are this
/// node (the code learns the providers as lookup candidates, the spec learns the closer peers only).
pub proof fn axiom_response_gate(v: crate::protocol::Kademlia::node::Node, pkt: spec::Packet)
    ensures
        v.issued.contains_key(pkt.rpc.seq) ==> spec::request_matches(v.issued[pkt.rpc.seq].kind, pkt.body),
        pkt.body matches spec::Body::GetProvidersResp { providers, closer }
            ==> providers.subset_of(closer.to_set().insert(v.id)),
{ admit(); }

/// [K3-5] Gate of a code violation (KG27, KAD-17): a peer that confirms the protocol on a connection the node dialed
/// runs in server mode. The handler does not ensure it: it also confirms on the first inbound stream, so a
/// client-mode peer the node dialed that opens a stream is reported too (failure-log #26).
pub proof fn axiom_confirmed_server(c: spec::Config, source: PeerId)
    ensures c.servers.contains(peer_rank(source)),
{ admit(); }

/// Trusted (KG3, a monotonic clock): a reading the behaviour takes while handling an event is not earlier
/// than the handler's reading when it decoded the event's packet. Called only with a reading taken after
/// the event arrived.
pub proof fn axiom_handled_after(pkt: spec::Packet, now: Instant)
    ensures decoded_at(pkt) <= time_of(now),
{
    admit();
}

/// [K3-6d, KG20] The clock reading at which the handler encodes the request the behaviour issued as number `seq`
/// (`record_to_proto` reads the clock for a published record's lifetime).
pub uninterp spec fn encoded_at(seq: nat) -> nat;

/// Trusted (KG3, KG20): the handler encodes a request no earlier than the poll that handed it over.
pub proof fn axiom_encoded_after(seq: nat, now: Instant)
    ensures time_of(now) <= encoded_at(seq),
{ admit(); }

/// [K3-6d] The lifetime `record_to_proto` writes for a record with deadline `expires`, encoded at reading `t`, as the
/// spec's relative lifetime in ticks: none for a record that does not expire; the time left in whole seconds, where zero
/// means "does not expire" on the wire; one second for a record already due. [fix, KAD-05] The seconds are rounded up
/// and saturate at `u32::MAX` (upstream floored them and wrapped at 2^32).
pub open spec fn proto_ttl(expires: Option<Instant>, t: nat) -> Option<nat> {
    match expires {
        None => None,
        Some(e) => if time_of(e) > t {
                let tps = crate::ports::kad::view::ticks_per_sec();
                let left = (time_of(e) - t) as nat;
                let q = left / tps;
                let secs = if q >= 0xffff_ffff { 0xffff_ffffnat } else if left % tps > 0 { q + 1 } else { q };
                if secs == 0 { None } else { Some(secs * tps) }
            } else { Some(crate::ports::kad::view::ticks_per_sec()) },
    }
}

/// [K3-6d, KG20] What a request the behaviour hands to the handler says on the wire: its body, a published record
/// encoded at reading `t` (`origin`, `hops`: the record's ghost provenance). `None` for messages that are no request.
pub open spec fn request_body(ev: crate::ports::kad::handler::HandlerIn, t: nat, origin: Option<nat>, hops: nat) -> Option<spec::Body> {
    match ev {
        crate::ports::kad::handler::HandlerIn::FindNodeReq { key, .. } =>
            Some(spec::Body::FindNode { key: crate::ports::kad::view::key_of(key@) }),
        crate::ports::kad::handler::HandlerIn::GetRecord { key, .. } => Some(spec::Body::GetValue { key: key_view(key) }),
        crate::ports::kad::handler::HandlerIn::GetProvidersReq { key, .. } => Some(spec::Body::GetProviders { key: key_view(key) }),
        crate::ports::kad::handler::HandlerIn::PutRecord { record, .. } => Some(spec::Body::PutValue { record: spec::WireRecord {
            key: key_view(record.key), value: value_of(record.value@),
            publisher: match record.publisher { Some(p) => peer_rank(p), None => anon_rank() },
            ttl: proto_ttl(record.expires, t), origin, hops } }),
        crate::ports::kad::handler::HandlerIn::AddProvider { key, provider, .. } => Some(spec::Body::AddProvider {
            key: key_view(key), provider: peer_rank(provider.node_id), addrs: addrs_view(provider.multiaddrs@) }),
        _ => None,
    }
}

/// [K3-6d] The lifetime `record_to_proto` writes is no longer than the time left at a reading `t` no later than the
/// encoding, plus a second (when the record expires and the lifetime is written).
pub proof fn lemma_proto_ttl_le(expires: Option<Instant>, t: nat, t_enc: nat)
    requires t <= t_enc,
    ensures match (deadline_view(expires), proto_ttl(expires, t_enc)) {
        (Some(e), Some(d)) => e > t ==> d <= (e - t) + crate::ports::kad::view::ticks_per_sec(),
        _ => true,
    },
{
    let tps = crate::ports::kad::view::ticks_per_sec();
    if let Some(i) = expires {
        let e = time_of(i);
        if e > t_enc {
            crate::ports::kad::view::axiom_ticks_per_sec_pos();
            let left = (e - t_enc) as nat;
            let q = left / tps;
            let secs = if q >= 0xffff_ffff { 0xffff_ffffnat } else if left % tps > 0 { q + 1 } else { q };
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(left as int, tps as int);
            vstd::arithmetic::div_mod::lemma_mod_pos_bound(left as int, tps as int);
            assert(secs <= q + 1);
            assert(secs * tps <= q * tps + tps) by(nonlinear_arith) requires secs <= q + 1 {}
            assert(q * tps <= left) by(nonlinear_arith) requires left == tps * q + left % tps, left % tps >= 0 {}
        }
    }
}

/// [fix, KAD-05] A record whose deadline is still ahead when the handler encodes it is encoded with a lifetime: the
/// seconds left, rounded up, are at least one and saturate below 2^32, so the wire's "does not expire" (0) is never
/// written for it. (Formerly `axiom_encoded_with_lifetime`, KG25: a timing assumption the floored code did not meet.)
pub proof fn lemma_encoded_with_lifetime(expires: Option<Instant>, t_enc: nat)
    ensures (expires matches Some(e) && time_of(e) > t_enc) ==> proto_ttl(expires, t_enc) is Some,
{
    if let Some(i) = expires {
        if time_of(i) > t_enc {
            crate::ports::kad::view::axiom_ticks_per_sec_pos();
            let tps = crate::ports::kad::view::ticks_per_sec();
            let left = (time_of(i) - t_enc) as nat;
            let q = left / tps;
            vstd::arithmetic::div_mod::lemma_fundamental_div_mod(left as int, tps as int);
            if q < 0xffff_ffff && left % tps == 0 {
                assert(q != 0) by(nonlinear_arith) requires left == tps * q + left % tps, left % tps == 0, left > 0 {}
            }
        }
    }
}

/// [K3-6d] The addresses an ADD_PROVIDER request announces.
pub open spec fn announced_addrs(ev: crate::ports::kad::handler::HandlerIn) -> Set<spec::Addr> {
    match ev { crate::ports::kad::handler::HandlerIn::AddProvider { provider, .. } => addrs_view(provider.multiaddrs@), _ => Set::empty() }
}

} // verus!
