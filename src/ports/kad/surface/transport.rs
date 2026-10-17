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
use crate::ports::kad::surface::views::{key_view, peer_rank, value_of, deadline_view, addrs_view, anon_rank, time_of};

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
pub proof fn axiom_inbound_put(source: PeerId, me: spec::PeerId, record: Record, request_id: crate::ports::kad::handler::RequestId) -> (pkt: spec::Packet)
    ensures
        pkt.dst == me,
        pkt.src == peer_rank(source),
        pkt.rpc.requester == pkt.src,
        pkt.rpc == stream_rpc(request_id), // [outputs] the stream the handler's request id names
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
pub proof fn axiom_inbound_find_node(source: PeerId, me: spec::PeerId, key: Seq<u8>, request_id: crate::ports::kad::handler::RequestId) -> (pkt: spec::Packet)
    ensures
        pkt.dst == me, pkt.src == peer_rank(source), pkt.rpc.requester == pkt.src,
        pkt.rpc == stream_rpc(request_id), // [outputs]
        pkt.body == (spec::Body::FindNode { key: crate::ports::kad::surface::views::key_of(key) }),
{ admit(); arbitrary() }

/// [K3-5] Trusted (KG2): a `HandlerEvent::GetRecord { key, .. }` from `source` is a GET_VALUE packet from `source` to this
/// node, on a stream `source` opened, for `key`.
pub proof fn axiom_inbound_get_value(source: PeerId, me: spec::PeerId, key: crate::ports::kad::record::Key, request_id: crate::ports::kad::handler::RequestId) -> (pkt: spec::Packet)
    ensures
        pkt.dst == me, pkt.src == peer_rank(source), pkt.rpc.requester == pkt.src,
        pkt.rpc == stream_rpc(request_id), // [outputs]
        pkt.body == (spec::Body::GetValue { key: key_view(key) }),
{ admit(); arbitrary() }

/// [K3-5] Trusted (KG2): a `HandlerEvent::GetProvidersReq { key, .. }` from `source` is a GET_PROVIDERS packet from
/// `source` to this node, on a stream `source` opened, for `key`.
pub proof fn axiom_inbound_get_providers(source: PeerId, me: spec::PeerId, key: crate::ports::kad::record::Key, request_id: crate::ports::kad::handler::RequestId) -> (pkt: spec::Packet)
    ensures
        pkt.dst == me, pkt.src == peer_rank(source), pkt.rpc.requester == pkt.src,
        pkt.rpc == stream_rpc(request_id), // [outputs]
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
/// [fix, KAD-02] The event carries the token the request was handed to the handler with (`QueryPhaseId`): its phase
/// `phase` is the step of the request it answers. The handler hands back the token it was given (KG2); the behaviour
/// gives a request its query's phase (`to_request(query.request_id())`), which is the spec query's step (`pq_ok`).
pub proof fn axiom_response(v: crate::protocol::Kademlia::node::Node, source: PeerId, m: nat, phase: nat, body: spec::Body,
    record: Option<Record>) -> (pkt: spec::Packet)
    ensures
        pkt.src == peer_rank(source), pkt.dst == v.id, pkt.rpc.requester == v.id,
        v.issued.contains_key(pkt.rpc.seq), v.issued[pkt.rpc.seq].peer == pkt.src, v.issued[pkt.rpc.seq].query == m,
        v.issued[pkt.rpc.seq].step == phase, // [fix, KAD-02]
        v.pending.contains_key(pkt.rpc.seq) || v.issued[pkt.rpc.seq].step != v.queries[m].step || !v.queries[m].active
            || crate::protocol::Kademlia::lookup_defs::lookup_kind(v.issued[pkt.rpc.seq].kind), // [K3-4b]
        match body {
            spec::Body::GetValueResp { closer, .. } => pkt.body matches spec::Body::GetValueResp { record: rec, closer: cl }
                && cl == closer && delivers_reply_record(pkt, rec, record),
            _ => pkt.body == body,
        },
{ admit(); arbitrary() }

/// [K3-5] Trusted (KG27): a peer that confirms the protocol on a connection the node dialed runs in server mode.
/// [fix, KAD-17] The handler confirms only when the remote accepts a Kademlia stream the node opened, or advertises
/// the protocol; a client-mode peer does neither (the kad-dht specification). Before the fix it also confirmed on the
/// first inbound stream, so a client-mode peer the node dialed that opened a stream was reported too (failure-log #26):
/// a code violation then, a trusted fact about the handler and the peers now.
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
                let tps = crate::ports::kad::surface::views::ticks_per_sec();
                let left = (time_of(e) - t) as nat;
                let q = left / tps;
                let secs = if q >= 0xffff_ffff { 0xffff_ffffnat } else if left % tps > 0 { q + 1 } else { q };
                if secs == 0 { None } else { Some(secs * tps) }
            } else { Some(crate::ports::kad::surface::views::ticks_per_sec()) },
    }
}

/// [K3-6d, KG20] What a request the behaviour hands to the handler says on the wire: its body, a published record
/// encoded at reading `t` (`origin`, `hops`: the record's ghost provenance). `None` for messages that are no request.
pub open spec fn request_body(ev: crate::ports::kad::handler::HandlerIn, t: nat, origin: Option<nat>, hops: nat) -> Option<spec::Body> {
    match ev {
        crate::ports::kad::handler::HandlerIn::FindNodeReq { key, .. } =>
            Some(spec::Body::FindNode { key: crate::ports::kad::surface::views::key_of(key@) }),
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
        (Some(e), Some(d)) => e > t ==> d <= (e - t) + crate::ports::kad::surface::views::ticks_per_sec(),
        _ => true,
    },
{
    let tps = crate::ports::kad::surface::views::ticks_per_sec();
    if let Some(i) = expires {
        let e = time_of(i);
        if e > t_enc {
            crate::ports::kad::surface::views::axiom_ticks_per_sec_pos();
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
            crate::ports::kad::surface::views::axiom_ticks_per_sec_pos();
            let tps = crate::ports::kad::surface::views::ticks_per_sec();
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

// ===========================================================================
// [outputs 2026-10-15] The sender's side of §3: what a message the behaviour queues for the handler says on the
// wire, and that the log records it (behaviour.rs `queue_ok_seq`, `poll_k3`). The emission rule of coupling.md
// §3.1 ("every request `HandlerIn` queued for the handler is a copy of a `Send` in the log"), proved, and the
// replies with it. What stays with KG20 is the handler: it encodes the message it was given.
// ===========================================================================

/// [outputs 2026-10-16] Trusted (KG2 (ii)): the stream an inbound request's `request_id` names, as the spec's
/// `RpcId`. The inbound axioms deliver a request's packet on it, and a reply queued with that `request_id`
/// travels on it (`rpc_ok`), so the reply the shell sends is the reply the log records, not just one like it.
pub uninterp spec fn stream_rpc(request_id: crate::ports::kad::handler::RequestId) -> spec::RpcId;

/// A reply's packet is on the stream its `request_id` names; a request's stream is the handler's (KG2: it
/// tags the stream with the query, which `axiom_response` reads back).
pub open spec fn rpc_ok(ev: crate::ports::kad::handler::HandlerIn, pkt: spec::Packet) -> bool {
    match ev {
        crate::ports::kad::handler::HandlerIn::FindNodeRes { request_id, .. }
        | crate::ports::kad::handler::HandlerIn::GetProvidersRes { request_id, .. }
        | crate::ports::kad::handler::HandlerIn::PutRecordRes { request_id, .. }
        | crate::ports::kad::handler::HandlerIn::GetRecordRes { request_id, .. } => pkt.rpc == stream_rpc(request_id),
        _ => true,
    }
}

/// What a reply the behaviour hands the handler says on the wire, as the spec's body: the closer peers by rank,
/// the providers as a set, a served record's key, value and publisher, and a lifetime that is the record's
/// deadline encoded at some reading (`proto_ttl`; the reading is the handler's, KG20).
pub open spec fn reply_body_ok(ev: crate::ports::kad::handler::HandlerIn, body: spec::Body) -> bool {
    match ev {
        crate::ports::kad::handler::HandlerIn::FindNodeRes { closer_peers, .. } =>
            body == spec::Body::FindNodeResp { closer: closer_peers@.map_values(|p: crate::ports::kad::protocol::KadPeer| peer_rank(p.node_id)) },
        crate::ports::kad::handler::HandlerIn::GetProvidersRes { closer_peers, provider_peers, .. } =>
            body == spec::Body::GetProvidersResp {
                providers: provider_peers@.map_values(|p: crate::ports::kad::protocol::KadPeer| peer_rank(p.node_id)).to_set(),
                closer: closer_peers@.map_values(|p: crate::ports::kad::protocol::KadPeer| peer_rank(p.node_id)) },
        crate::ports::kad::handler::HandlerIn::PutRecordRes { key, value, .. } =>
            body == spec::Body::PutValueResp { key: key_view(key), value: value_of(value@) },
        crate::ports::kad::handler::HandlerIn::GetRecordRes { record, closer_peers, .. } =>
            body matches spec::Body::GetValueResp { record: w, closer }
            && closer == closer_peers@.map_values(|p: crate::ports::kad::protocol::KadPeer| peer_rank(p.node_id))
            && (match (record, w) {
                (None, None) => true,
                (Some(r), Some(wr)) => wr.key == key_view(r.key) && wr.value == value_of(r.value@)
                    && wr.publisher == (match r.publisher { Some(p) => peer_rank(p), None => anon_rank() })
                    && (exists|t: nat| wr.ttl == #[trigger] proto_ttl(r.expires, t)),
                _ => false,
            }),
        _ => false,
    }
}

/// A message to the handler that goes on the wire: a stream reset or a mode change does not.
pub open spec fn is_message(ev: crate::ports::kad::handler::HandlerIn) -> bool {
    !(ev is Reset || ev is ReconfigureMode)
}

/// Message `ev` says `body` on the wire: a request's body at some encoding reading with some provenance
/// (`request_body`), or a reply's (`reply_body_ok`).
pub open spec fn says(ev: crate::ports::kad::handler::HandlerIn, body: spec::Body) -> bool {
    match ev {
        crate::ports::kad::handler::HandlerIn::Reset(_) | crate::ports::kad::handler::HandlerIn::ReconfigureMode { .. } => false,
        crate::ports::kad::handler::HandlerIn::FindNodeRes { .. } | crate::ports::kad::handler::HandlerIn::GetProvidersRes { .. }
        | crate::ports::kad::handler::HandlerIn::PutRecordRes { .. } | crate::ports::kad::handler::HandlerIn::GetRecordRes { .. } =>
            reply_body_ok(ev, body),
        _ => exists|t: nat, origin: Option<nat>, hops: nat| #[trigger] request_body(ev, t, origin, hops) == Some(body),
    }
}

/// What a message `ev` to `peer` needs of node `id`'s log: a `Send` from this node to the peer's rank whose body `ev`
/// says, on the stream `ev` names (the library's witness, `ghost_log_bind`).
pub open spec fn send_need(id: spec::PeerId, peer: PeerId, ev: crate::ports::kad::handler::HandlerIn)
    -> spec_fn(crate::protocol::Kademlia::ghost_log::Entry) -> bool
{
    |e: crate::protocol::Kademlia::ghost_log::Entry| e matches crate::protocol::Kademlia::ghost_log::Entry::Send(d, pkt)
        && pkt.src == id && pkt.dst == peer_rank(peer) && says(ev, pkt.body) && rpc_ok(ev, pkt)
}

/// The log of node `id` records a send of message `ev` to `peer`. A message that does not go on the wire needs no
/// record.
pub open spec fn sent_ok(id: spec::PeerId, log: Seq<crate::protocol::Kademlia::ghost_log::Entry>, peer: PeerId,
                         ev: crate::ports::kad::handler::HandlerIn) -> bool {
    !is_message(ev) || crate::protocol::ghost_log_bind::witnessed(log, send_need(id, peer, ev))
}

/// Record `k` of the log is a `Send` from node `id` to `peer` whose body `ev` says.
pub open spec fn send_at(log: Seq<crate::protocol::Kademlia::ghost_log::Entry>, k: int, id: spec::PeerId, peer: PeerId,
                         ev: crate::ports::kad::handler::HandlerIn) -> bool {
    crate::protocol::ghost_log_bind::recorded(log, k, send_need(id, peer, ev))
}

/// The record stays as the log grows.
pub broadcast proof fn lemma_sent_ok_grows(id: spec::PeerId, l0: Seq<crate::protocol::Kademlia::ghost_log::Entry>,
                                           l1: Seq<crate::protocol::Kademlia::ghost_log::Entry>, peer: PeerId,
                                           ev: crate::ports::kad::handler::HandlerIn)
    requires #[trigger] crate::protocol::Kademlia::ghost_log::log_grows(l0, l1), #[trigger] sent_ok(id, l0, peer, ev),
    ensures sent_ok(id, l1, peer, ev),
{
    if is_message(ev) { crate::protocol::ghost_log_bind::lemma_witnessed_grows(l0, l1, send_need(id, peer, ev)); }
}

/// A recorded packet from this node to `peer` whose body `ev` says is a record of `ev`'s send.
pub proof fn lemma_sent_ok_of_recorded(id: spec::PeerId, log: Seq<crate::protocol::Kademlia::ghost_log::Entry>, p: spec::Packet,
                                       peer: PeerId, ev: crate::ports::kad::handler::HandlerIn)
    requires
        crate::protocol::Kademlia::ghost_log::recorded(log, p),
        p.src == id, p.dst == peer_rank(peer), says(ev, p.body), rpc_ok(ev, p),
    ensures sent_ok(id, log, peer, ev),
{
    let k = choose|k: int| 0 <= k < log.len()
        && #[trigger] log[k] == crate::protocol::Kademlia::ghost_log::Entry::Send(p.dst as int, p);
    crate::protocol::ghost_log_bind::lemma_witnessed_at(log, k, send_need(id, peer, ev));
}

/// What an entry of the swarm queue needs of node `id`'s log: a message to the handler, a `Send` record (`send_need`);
/// an event for the application, a write of the outputs field that says the same (`outputs::event_need`, [K3-10]);
/// anything else, nothing.
pub open spec fn entry_need(id: spec::PeerId)
    -> spec_fn(crate::ports::kad::shims::libp2p_swarm::ToSwarm<crate::ports::kad::behaviour::Event, crate::ports::kad::handler::HandlerIn>)
        -> Option<spec_fn(crate::protocol::Kademlia::ghost_log::Entry) -> bool>
{
    |x: crate::ports::kad::shims::libp2p_swarm::ToSwarm<crate::ports::kad::behaviour::Event, crate::ports::kad::handler::HandlerIn>| match x {
        crate::ports::kad::shims::libp2p_swarm::ToSwarm::NotifyHandler { peer_id, event, .. } =>
            if is_message(event) { Some(send_need(id, peer_id, event)) } else { None },
        crate::ports::kad::shims::libp2p_swarm::ToSwarm::GenerateEvent(e) => crate::ports::kad::surface::outputs::event_need(e),
        _ => None,
    }
}

/// One entry of the swarm queue is certified against the log (the library's `out_ok`).
pub open spec fn entry_ok(x: crate::ports::kad::shims::libp2p_swarm::ToSwarm<crate::ports::kad::behaviour::Event, crate::ports::kad::handler::HandlerIn>,
                          id: spec::PeerId, log: Seq<crate::protocol::Kademlia::ghost_log::Entry>) -> bool {
    crate::protocol::ghost_log_bind::out_ok(x, log, entry_need(id))
}

/// Every entry of the queue is certified against the log (the library's `bound`).
pub open spec fn queue_ok_seq(q: Seq<crate::ports::kad::shims::libp2p_swarm::ToSwarm<crate::ports::kad::behaviour::Event, crate::ports::kad::handler::HandlerIn>>,
                              id: spec::PeerId, log: Seq<crate::protocol::Kademlia::ghost_log::Entry>) -> bool {
    crate::protocol::ghost_log_bind::bound(q, log, entry_need(id))
}

/// The queue stays certified as the log grows.
pub broadcast proof fn lemma_queue_ok_grows(q: Seq<crate::ports::kad::shims::libp2p_swarm::ToSwarm<crate::ports::kad::behaviour::Event, crate::ports::kad::handler::HandlerIn>>,
                                            id: spec::PeerId, l0: Seq<crate::protocol::Kademlia::ghost_log::Entry>,
                                            l1: Seq<crate::protocol::Kademlia::ghost_log::Entry>)
    requires #[trigger] queue_ok_seq(q, id, l0), #[trigger] crate::protocol::Kademlia::ghost_log::log_grows(l0, l1),
    ensures queue_ok_seq(q, id, l1),
{
    crate::protocol::ghost_log_bind::lemma_bound_grows(q, l0, l1, entry_need(id));
}

/// An event for the swarm that puts a message on the wire: a `NotifyHandler` whose event is one (`is_message`).
pub open spec fn carries_message<E>(x: crate::ports::kad::shims::libp2p_swarm::ToSwarm<E, crate::ports::kad::handler::HandlerIn>) -> bool {
    x matches crate::ports::kad::shims::libp2p_swarm::ToSwarm::NotifyHandler { event, .. } && is_message(event)
}

} // verus!
