//! [IOMatch-in 2026-11-01] The input half of IOMatch at the handler boundary: the record of the events the host
//! hands the behaviour, and what a packet the log has a segment consume must be against it (the paper's network
//! correspondence: "each `Recv` record in H must have a corresponding message in the input record"; here the
//! consumed packet is in the segment's `Close` label).
//!
//! [A24, KIO] The record is `Behaviour::grecvd`, the library's `IoRec` (`surface/io.rs`): the entry
//! (`on_connection_handler_event_k3`) crosses the event it was handed, with its source, before anything else, and
//! nothing else extends the record (`scripts/io_boundary_lint.py`). So every entry of the record is an event the
//! host handed in, and `recv_ok` in `inv` says every packet consumed in the log is one of them reads as (`reads`).
//! Until A24 the record was a structure of this file, extended with a token the trait shell made per event
//! (`Tracked::assume_new()`), and only by the arms that consumed a packet.
use vstd::prelude::*;
use crate::protocol::Kademlia::types as spec;
use crate::protocol::Kademlia::ghost_log as gl;
use crate::ports::kad::shims::libp2p_identity::PeerId;
use crate::ports::kad::handler::HandlerEvent;
use crate::ports::kad::surface::views::{peer_rank, key_view, key_of, value_of, addrs_view};
use crate::ports::kad::surface::transport::{delivers_record, delivers_reply_record, stream_rpc};
use crate::ports::kad::surface::scope::closer_of;

verus! {

/// One event the host handed in, with the peer it came from.
pub type Input = (PeerId, HandlerEvent);

/// What a packet `p` consumed by node `id` must be for the event `inp` to be its delivery: an inbound request as
/// KG2's contracts state it (`transport.rs`, `axiom_inbound_*`: the source, this node, the stream the request id
/// names, the body); a response as `transport::response_pkt` states its source, destination, stream owner and body.
/// An event that carries no packet (a protocol confirmation, a transport error) reads as none.
pub open spec fn reads(id: spec::PeerId, inp: Input, p: spec::Packet) -> bool {
    &&& p.dst == id
    &&& p.src == peer_rank(inp.0)
    &&& match inp.1 {
        HandlerEvent::FindNodeReq { key, request_id } =>
            p.rpc.requester == p.src && p.rpc == stream_rpc(request_id) && p.body == (spec::Body::FindNode { key: key_of(key@) }),
        HandlerEvent::GetProvidersReq { key, request_id } =>
            p.rpc.requester == p.src && p.rpc == stream_rpc(request_id) && p.body == (spec::Body::GetProviders { key: key_view(key) }),
        HandlerEvent::GetRecord { key, request_id } =>
            p.rpc.requester == p.src && p.rpc == stream_rpc(request_id) && p.body == (spec::Body::GetValue { key: key_view(key) }),
        HandlerEvent::PutRecord { record, request_id } =>
            p.rpc.requester == p.src && p.rpc == stream_rpc(request_id) && delivers_record(p, record),
        HandlerEvent::AddProvider { key, provider } =>
            p.body == (spec::Body::AddProvider { key: key_view(key), provider: peer_rank(provider.node_id),
                addrs: addrs_view(provider.multiaddrs@) }),
        HandlerEvent::FindNodeRes { closer_peers, .. } =>
            p.rpc.requester == id && p.body == (spec::Body::FindNodeResp { closer: closer_of(closer_peers@) }),
        HandlerEvent::GetProvidersRes { closer_peers, provider_peers, .. } =>
            p.rpc.requester == id && p.body == (spec::Body::GetProvidersResp {
                providers: closer_of(provider_peers@).to_set(), closer: closer_of(closer_peers@) }),
        HandlerEvent::GetRecordRes { record, closer_peers, .. } =>
            p.rpc.requester == id && (p.body matches spec::Body::GetValueResp { record: rec, closer }
                && closer == closer_of(closer_peers@) && delivers_reply_record(p, rec, record)),
        HandlerEvent::PutRecordRes { key, value, .. } =>
            p.rpc.requester == id && p.body == (spec::Body::PutValueResp { key: key_view(key), value: value_of(value@) }),
        _ => false,
    }
}

/// Some event of the record reads as `p`.
pub open spec fn reads_in(id: spec::PeerId, hist: Seq<Input>, p: spec::Packet) -> bool {
    exists|j: int| 0 <= j < hist.len() && #[trigger] reads(id, hist[j], p)
}

/// The packet a log record's segment consumed: a `Close` label's.
pub open spec fn close_recv(e: gl::Entry) -> Option<spec::Packet> {
    match e { gl::Entry::Close(l) => l.recv, _ => None }
}

/// [IOMatch, inputs] Every packet the log has a segment consume, an event of the input record reads as.
#[verifier::opaque]
pub open spec fn recv_ok(id: spec::PeerId, hist: Seq<Input>, log: Seq<gl::Entry>) -> bool {
    forall|i: int| 0 <= i < log.len() ==> (#[trigger] close_recv(log[i]) matches Some(p) ==> reads_in(id, hist, p))
}

/// No segment logged between `l0` and `l1` consumed a packet.
#[verifier::opaque]
pub open spec fn quiet(l0: Seq<gl::Entry>, l1: Seq<gl::Entry>) -> bool {
    forall|i: int| l0.len() <= i < l1.len() ==> (#[trigger] close_recv(l1[i])) is None
}

// ---------------------------------------------------------------------------------------------------
// How the clauses follow the log: the instrumentation logs through `gl::local_seg` and `gl::full_seg` (and
// the builders over them, `query_log.rs`, `table_log.rs`), which consume a packet only where `full_seg` is
// given one.
// ---------------------------------------------------------------------------------------------------

proof fn lemma_push_sets_shape(log: Seq<gl::Entry>, fs: Seq<gl::Field>)
    ensures
        gl::push_sets(log, fs).len() == log.len() + fs.len(),
        forall|i: int| 0 <= i < log.len() ==> #[trigger] gl::push_sets(log, fs)[i] == log[i],
        forall|i: int| log.len() <= i < log.len() + fs.len() ==> (#[trigger] close_recv(gl::push_sets(log, fs)[i])) is None,
    decreases fs.len(),
{
    if fs.len() > 0 {
        let l1 = gl::push_sets(log, fs.drop_last());
        lemma_push_sets_shape(log, fs.drop_last());
        assert forall|i: int| log.len() <= i < log.len() + fs.len()
            implies (#[trigger] close_recv(gl::push_sets(log, fs)[i])) is None by {
            if i < l1.len() { assert(gl::push_sets(log, fs)[i] == l1[i]); }
        }
    }
}

proof fn lemma_push_sends_shape(log: Seq<gl::Entry>, ps: Seq<spec::Packet>)
    ensures
        gl::push_sends(log, ps).len() == log.len() + ps.len(),
        forall|i: int| 0 <= i < log.len() ==> #[trigger] gl::push_sends(log, ps)[i] == log[i],
        forall|i: int| log.len() <= i < log.len() + ps.len() ==> (#[trigger] close_recv(gl::push_sends(log, ps)[i])) is None,
    decreases ps.len(),
{
    if ps.len() > 0 {
        let l1 = gl::push_sends(log, ps.drop_last());
        lemma_push_sends_shape(log, ps.drop_last());
        assert forall|i: int| log.len() <= i < log.len() + ps.len()
            implies (#[trigger] close_recv(gl::push_sends(log, ps)[i])) is None by {
            if i < l1.len() { assert(gl::push_sends(log, ps)[i] == l1[i]); }
        }
    }
}

/// The entries `full_seg` appends: none but its `Close` consumed a packet, and that one consumed `recv`.
proof fn lemma_full_seg_shape(log: Seq<gl::Entry>, now: nat, recv: Option<spec::Packet>, fs: Seq<gl::Field>,
    ps: Seq<spec::Packet>, step: crate::protocol::Kademlia::node::Step)
    ensures ({
        let l = gl::full_seg(log, now, recv, fs, ps, step);
        &&& l.len() == log.len() + fs.len() + ps.len() + 2
        &&& forall|i: int| 0 <= i < log.len() ==> #[trigger] l[i] == log[i]
        &&& forall|i: int| log.len() <= i < l.len() - 1 ==> (#[trigger] close_recv(l[i])) is None
        &&& close_recv(l[l.len() - 1]) == recv
    }),
{
    let l1 = log.push(gl::Entry::Tick);
    let l2 = gl::push_sets(l1, fs);
    let l3 = gl::push_sends(l2, ps);
    lemma_push_sets_shape(l1, fs);
    lemma_push_sends_shape(l2, ps);
    let l = gl::full_seg(log, now, recv, fs, ps, step);
    assert(l == l3.push(gl::Entry::Close(gl::KadLabel { step, now, recv })));
    assert forall|i: int| 0 <= i < log.len() implies #[trigger] l[i] == log[i] by {
        assert(l3[i] == l2[i]);
        assert(l2[i] == l1[i]);
    }
    assert forall|i: int| log.len() <= i < l.len() - 1 implies (#[trigger] close_recv(l[i])) is None by {
        assert(l[i] == l3[i]);
        if i >= l2.len() {
        } else if i >= l1.len() {
            assert(l3[i] == l2[i]);
        } else {
            assert(l3[i] == l2[i]);
            assert(l2[i] == l1[i]);
        }
    }
}

/// A local segment consumes nothing.
pub broadcast proof fn lemma_local_seg_quiet(log: Seq<gl::Entry>, now: nat, fs: Seq<gl::Field>,
    step: crate::protocol::Kademlia::node::Step)
    ensures quiet(log, #[trigger] gl::local_seg(log, now, fs, step)),
{
    reveal(quiet);
    let l1 = log.push(gl::Entry::Tick);
    let l2 = gl::push_sets(l1, fs);
    lemma_push_sets_shape(l1, fs);
    let l = gl::local_seg(log, now, fs, step);
    assert forall|i: int| log.len() <= i < l.len() implies (#[trigger] close_recv(l[i])) is None by {
        if i < l2.len() {
            assert(l[i] == l2[i]);
            if i < l1.len() { assert(l2[i] == l1[i]); }
        }
    }
}

/// A general segment that consumes nothing is quiet.
pub broadcast proof fn lemma_full_seg_quiet(log: Seq<gl::Entry>, now: nat, fs: Seq<gl::Field>, ps: Seq<spec::Packet>,
    step: crate::protocol::Kademlia::node::Step)
    ensures quiet(log, #[trigger] gl::full_seg(log, now, None, fs, ps, step)),
{
    reveal(quiet);
    lemma_full_seg_shape(log, now, None, fs, ps, step);
}

/// A general segment that consumes a packet some event of the record reads as keeps `recv_ok`.
pub broadcast proof fn lemma_full_seg_recv_ok(id: spec::PeerId, hist: Seq<Input>, log: Seq<gl::Entry>, now: nat,
    p: spec::Packet, fs: Seq<gl::Field>, ps: Seq<spec::Packet>, step: crate::protocol::Kademlia::node::Step)
    requires recv_ok(id, hist, log), reads_in(id, hist, p),
    ensures #[trigger] recv_ok(id, hist, gl::full_seg(log, now, Some(p), fs, ps, step)),
{
    reveal(recv_ok);
    lemma_full_seg_shape(log, now, Some(p), fs, ps, step);
    let l = gl::full_seg(log, now, Some(p), fs, ps, step);
    assert forall|i: int| 0 <= i < l.len() implies (#[trigger] close_recv(l[i]) matches Some(q) ==> reads_in(id, hist, q)) by {
        if i < log.len() { assert(l[i] == log[i]); }
    }
}

/// `recv_ok` follows the log through quiet growth.
pub broadcast proof fn lemma_recv_ok_quiet(id: spec::PeerId, hist: Seq<Input>, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>)
    requires recv_ok(id, hist, l0), quiet(l0, l1), gl::log_grows(l0, l1),
    ensures #![trigger recv_ok(id, hist, l1), quiet(l0, l1)] recv_ok(id, hist, l1),
{
    reveal(recv_ok);
    reveal(quiet);
    assert forall|i: int| 0 <= i < l1.len() implies (#[trigger] close_recv(l1[i]) matches Some(q) ==> reads_in(id, hist, q)) by {
        if i < l0.len() { assert(l1[i] == l0[i]); }
    }
}

/// A longer record keeps `recv_ok`.
pub broadcast proof fn lemma_recv_ok_more(id: spec::PeerId, hist: Seq<Input>, x: Input, log: Seq<gl::Entry>)
    requires recv_ok(id, hist, log),
    ensures #[trigger] recv_ok(id, hist.push(x), log),
{
    reveal(recv_ok);
    assert forall|i: int| 0 <= i < log.len() implies (#[trigger] close_recv(log[i]) matches Some(q) ==> reads_in(id, hist.push(x), q)) by {
        if let Some(q) = close_recv(log[i]) {
            let j = choose|j: int| 0 <= j < hist.len() && #[trigger] reads(id, hist[j], q);
            assert(hist.push(x)[j] == hist[j]);
        }
    }
}

/// An empty log consumed nothing.
pub proof fn lemma_recv_ok_empty(id: spec::PeerId, hist: Seq<Input>)
    ensures recv_ok(id, hist, Seq::<gl::Entry>::empty()),
{
    reveal(recv_ok);
}

/// The log did not change.
pub proof fn lemma_quiet_refl(l: Seq<gl::Entry>)
    ensures quiet(l, l),
{
    reveal(quiet);
}

/// Two quiet growths make one.
pub proof fn lemma_quiet_trans(l0: Seq<gl::Entry>, l1: Seq<gl::Entry>, l2: Seq<gl::Entry>)
    requires quiet(l0, l1), quiet(l1, l2), gl::log_grows(l0, l1), gl::log_grows(l1, l2),
    ensures quiet(l0, l2), gl::log_grows(l0, l2),
{
    reveal(quiet);
    assert forall|i: int| l0.len() <= i < l2.len() implies (#[trigger] close_recv(l2[i])) is None by {
        if i < l1.len() { assert(l2[i] == l1[i]); }
    }
}

/// `quiet` is reflexive (for the builders that may log nothing).
pub broadcast proof fn lemma_quiet_refl_b(l: Seq<gl::Entry>)
    ensures #[trigger] quiet(l, l),
{
    reveal(quiet);
}

/// `quiet` chains along growth (for the builders and lemmas that log one segment after another).
pub broadcast proof fn lemma_quiet_trans_b(l0: Seq<gl::Entry>, l1: Seq<gl::Entry>, l2: Seq<gl::Entry>)
    requires quiet(l0, l1), quiet(l1, l2), gl::log_grows(l0, l1), gl::log_grows(l1, l2),
    ensures #![trigger quiet(l0, l1), quiet(l1, l2)] quiet(l0, l2),
{
    lemma_quiet_trans(l0, l1, l2);
}

/// What the producers of logs use: a local segment, and a general one that consumes nothing, are quiet, and quiet
/// growth chains.
pub broadcast group group_quiet {
    lemma_local_seg_quiet,
    lemma_full_seg_quiet,
    lemma_quiet_refl_b,
    lemma_quiet_trans_b,
    gl::lemma_local_seg_grows,
    gl::lemma_full_seg_grows,
}

/// The last event of the record reads as `p`: `p` is read in the record.
pub proof fn lemma_reads_last(id: spec::PeerId, hist: Seq<Input>, p: spec::Packet)
    requires hist.len() > 0, reads(id, hist.last(), p),
    ensures reads_in(id, hist, p),
{
    assert(reads(id, hist[hist.len() - 1], p));
}

// ---------------------------------------------------------------------------------------------------
// [IOMatch at a step, receive half, against the log; theory/contract-framework.md §8.6] What one call of the
// handler entry adds: the packets its segments consume, the event it was handed reads as.
// ---------------------------------------------------------------------------------------------------

/// Every packet a segment logged between `l0` and `l1` consumed, the event `tok` reads as.
#[verifier::opaque]
pub open spec fn rx_new(id: spec::PeerId, tok: Input, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>) -> bool {
    forall|i: int| l0.len() <= i < l1.len() ==> (#[trigger] close_recv(l1[i]) matches Some(p) ==> reads(id, tok, p))
}

/// Quiet growth consumed nothing, so nothing to read.
pub broadcast proof fn lemma_rx_new_quiet(id: spec::PeerId, tok: Input, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>)
    requires quiet(l0, l1),
    ensures #[trigger] rx_new(id, tok, l0, l1),
{
    reveal(rx_new);
    reveal(quiet);
}

/// A general segment that consumes a packet the event reads as.
pub broadcast proof fn lemma_rx_new_full_seg(id: spec::PeerId, tok: Input, log: Seq<gl::Entry>, now: nat,
    p: spec::Packet, fs: Seq<gl::Field>, ps: Seq<spec::Packet>, step: crate::protocol::Kademlia::node::Step)
    requires reads(id, tok, p),
    ensures #[trigger] rx_new(id, tok, log, gl::full_seg(log, now, Some(p), fs, ps, step)),
{
    reveal(rx_new);
    lemma_full_seg_shape(log, now, Some(p), fs, ps, step);
}

/// Two growths in a row.
pub proof fn lemma_rx_new_trans(id: spec::PeerId, tok: Input, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>, l2: Seq<gl::Entry>)
    requires rx_new(id, tok, l0, l1), rx_new(id, tok, l1, l2), gl::log_grows(l1, l2),
    ensures rx_new(id, tok, l0, l2),
{
    reveal(rx_new);
    assert forall|i: int| l0.len() <= i < l2.len() implies (#[trigger] close_recv(l2[i]) matches Some(p) ==> reads(id, tok, p)) by {
        if i < l1.len() { assert(l2[i] == l1[i]); }
    }
}

/// Quiet growth, then growth whose consumptions the event reads.
pub broadcast proof fn lemma_rx_new_after_quiet(id: spec::PeerId, tok: Input, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>, l2: Seq<gl::Entry>)
    requires quiet(l0, l1), rx_new(id, tok, l1, l2), gl::log_grows(l1, l2),
    ensures #![trigger quiet(l0, l1), rx_new(id, tok, l1, l2)] rx_new(id, tok, l0, l2),
{
    lemma_rx_new_quiet(id, tok, l0, l1);
    lemma_rx_new_trans(id, tok, l0, l1, l2);
}

/// Growth whose consumptions the event reads, then quiet growth.
pub broadcast proof fn lemma_rx_new_then_quiet(id: spec::PeerId, tok: Input, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>, l2: Seq<gl::Entry>)
    requires rx_new(id, tok, l0, l1), quiet(l1, l2), gl::log_grows(l1, l2),
    ensures #![trigger rx_new(id, tok, l0, l1), quiet(l1, l2)] rx_new(id, tok, l0, l2),
{
    lemma_rx_new_quiet(id, tok, l1, l2);
    lemma_rx_new_trans(id, tok, l0, l1, l2);
}

/// What a step that is handed an event uses: quiet growth chains with the one segment that consumes its packet.
pub broadcast group group_rx {
    lemma_rx_new_quiet,
    lemma_rx_new_full_seg,
    lemma_rx_new_after_quiet,
    lemma_rx_new_then_quiet,
    lemma_quiet_refl_b,
    lemma_quiet_trans_b,
}

/// How the log reads a handed-in event: an entry is a receipt when its segment consumed a packet (`None`), and it
/// reads the event `x` when `x` reads as that packet.
pub open spec fn rx_reads(id: spec::PeerId) -> spec_fn(gl::Entry, Option<Input>) -> bool {
    |e: gl::Entry, m: Option<Input>| close_recv(e) is Some && (m matches Some(x) ==> reads(id, x, close_recv(e)->Some_0))
}

/// [IOMatch at a step, receive half, against the log] The library's *among*: the receive record only grew, and
/// every packet the log has a segment consume from `l0` on, an event the record gained in this call reads as.
/// (Among, not equal: an event may be handed in and no packet consumed, where the spec has no step for it.)
#[verifier::opaque]
pub open spec fn rx_step(id: spec::PeerId, r0: Seq<Input>, r1: Seq<Input>, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>) -> bool {
    crate::protocol::ghost_log_io::recvd_among(r0, r1, l0.len() as int, l1, rx_reads(id))
}

/// The step's statement: the record gained the event, and what the log consumed since, the event reads as.
pub proof fn lemma_rx_step(id: spec::PeerId, tok: Input, r0: Seq<Input>, r1: Seq<Input>, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>)
    requires crate::protocol::ghost_log_io::recvd_gains(r0, r1, seq![tok]), rx_new(id, tok, l0, l1),
    ensures rx_step(id, r0, r1, l0, l1),
{
    reveal(rx_step);
    reveal(rx_new);
    crate::protocol::ghost_log_io::lemma_gain_of(r0, r1, seq![tok]);
    let g = crate::protocol::ghost_log_io::gain(r0, r1);
    assert forall|q: int| l0.len() <= q < l1.len() && rx_reads(id)(#[trigger] l1[q], None) implies
        exists|t: int| 0 <= t < g.len() && rx_reads(id)(l1[q], Some(#[trigger] g[t])) by {
        assert(close_recv(l1[q]) is Some);
        assert(g[0] == tok);
        assert(rx_reads(id)(l1[q], Some(g[0])));
    }
}

} // verus!
