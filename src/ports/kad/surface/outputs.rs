//! [port, K3-10 2026-10-16] The application events against the spec's outputs: the output binding on the
//! application side (`docs/ghost-log/theory/contract-framework.md` §1.2, obligation 2; the wire side is
//! `transport::sent_ok`). An `OutboundQueryProgressed` the behaviour hands the application whose result the spec
//! reports (a record found, providers found, the closest peers, a publication's outcome) names a query and a payload;
//! `event_ok` says what it must agree with: an output the log recorded, a `Set` of the `outputs` field whose last
//! element says the same (under `log_inv` a step pushes at most one output, so that element is the step's, and the
//! spec's outputs only grow, so it stays in `replay(log).outputs`). Events the spec has no output for (a bootstrap's,
//! a lookup that ends with nothing further, a timed-out lookup, a provider announcement's outcome) bind to nothing.
//! Port-owned file, no upstream counterpart.
use vstd::prelude::*;
use crate::protocol::Kademlia::{types as spec, ghost_log as gl};
use crate::protocol::ghost_log_bind as bind;
use crate::ports::kad::behaviour::{Event, InboundRequest, QueryResult, GetRecordOk, GetProvidersOk, GetClosestPeersOk, PutRecordOk, PutRecordError, PeerInfo};
use crate::ports::kad::protocol::KadPeer;
use crate::ports::kad::record::Record;
use crate::ports::kad::shims::libp2p_identity::PeerId;
use crate::ports::kad::surface::views::{key_view, peer_rank, value_of, anon_rank};

verus! {

/// The output a record writes, if it writes the outputs: the last element written.
pub open spec fn recorded_output(e: gl::Entry) -> Option<spec::Output> {
    match e {
        gl::Entry::Set(gl::Field::Outputs(s), _) => if s.len() > 0 { Some(s.last()) } else { None },
        _ => None,
    }
}

/// The output record `k` of the log writes, if it writes the outputs.
pub open spec fn recorded(log: Seq<gl::Entry>, k: int) -> Option<spec::Output> {
    if 0 <= k < log.len() { recorded_output(log[k]) } else { None }
}

/// What an output predicate asks of a record: that it writes an output the predicate holds of (the library's witness).
pub open spec fn out_need(p: spec_fn(spec::Output) -> bool) -> spec_fn(gl::Entry) -> bool {
    |e: gl::Entry| recorded_output(e) matches Some(o) && p(o)
}

/// What event `e` needs of the log, as the library's `bound` takes it: nothing, or a record of an output that says the same.
pub open spec fn event_need(e: Event) -> Option<spec_fn(gl::Entry) -> bool> {
    match e {
        Event::InboundRequest { request } => Some(inbound_need(request)), // [KCH] a peer's request served
        _ => match event_pred(e) {
            None => None,
            Some(p) => Some(out_need(p)),
        },
    }
}

/// [KCH, A26's kinds] What an `InboundRequest` event needs of the log: the record of the request it reports, served.
/// A lookup's or a retrieval's report names the reply the node sent: a `Send` of the reply's kind whose closer peers
/// are as many as the event says. A stored record's report names the echo sent to the peer the event names. A
/// provider announcement has no reply: its report names the segment that received it (`RecvAddProvider`, closed over
/// an `AddProvider` packet).
pub open spec fn inbound_need(r: InboundRequest) -> spec_fn(gl::Entry) -> bool {
    |e: gl::Entry| match r {
        InboundRequest::FindNode { num_closer_peers } =>
            e matches gl::Entry::Send(_, pkt) && pkt.body matches spec::Body::FindNodeResp { closer } && closer.len() == num_closer_peers,
        InboundRequest::GetProvider { num_closer_peers, .. } =>
            e matches gl::Entry::Send(_, pkt) && pkt.body matches spec::Body::GetProvidersResp { closer, .. } && closer.len() == num_closer_peers,
        InboundRequest::GetRecord { num_closer_peers, .. } =>
            e matches gl::Entry::Send(_, pkt) && pkt.body matches spec::Body::GetValueResp { closer, .. } && closer.len() == num_closer_peers,
        InboundRequest::PutRecord { source, .. } =>
            e matches gl::Entry::Send(_, pkt) && pkt.dst == peer_rank(source) && pkt.body is PutValueResp,
        InboundRequest::AddProvider { .. } =>
            match e { gl::Entry::Close(l) => l.step is RecvAddProvider && (match l.recv { Some(p) => p.body is AddProvider, None => false }), _ => false },
    }
}

/// The spec's record `w` is the port's `r`: key, value and publisher (the deadline is the clock's reading, the
/// provenance is ghost).
pub open spec fn record_agrees(w: spec::Record, r: Record) -> bool {
    &&& w.key == key_view(r.key)
    &&& w.value == value_of(r.value@)
    &&& w.publisher == (match r.publisher { Some(p) => peer_rank(p), None => anon_rank() })
}

/// Output `o` reports record `r` for query `q`, found at a peer or in the node's own store.
pub open spec fn found_output(o: spec::Output, q: spec::QueryId, r: Record) -> bool {
    match o {
        spec::Output::Found { query, record, .. } => query == q && record_agrees(record, r),
        spec::Output::FoundLocal { query, record } => query == q && record_agrees(record, r),
        _ => false,
    }
}

/// Output `o` reports providers `ps` for query `q`, from a peer or from the node's own store.
pub open spec fn providers_output(o: spec::Output, q: spec::QueryId, ps: Set<PeerId>) -> bool {
    match o {
        spec::Output::Providers { query, providers, .. } => query == q && providers == ps.map(|p: PeerId| peer_rank(p)),
        spec::Output::ProvidersLocal { query, providers } => query == q && providers == ps.map(|p: PeerId| peer_rank(p)),
        _ => false,
    }
}

/// The key a publication's result names.
pub open spec fn put_key(r: Result<PutRecordOk, PutRecordError>) -> crate::ports::kad::record::Key {
    match r {
        Ok(PutRecordOk { key }) => key,
        Err(PutRecordError::QuorumFailed { key, .. }) => key,
        Err(PutRecordError::Timeout { key, .. }) => key,
    }
}

/// Output `o` reports publication `q`'s outcome `r`: `PutOk` for a success, `PutErr` for a failure, of the key named.
pub open spec fn put_output_matches(o: spec::Output, q: spec::QueryId, r: Result<PutRecordOk, PutRecordError>) -> bool {
    match o {
        spec::Output::PutOk { query, key, .. } => r is Ok && query == q && key == key_view(put_key(r)),
        spec::Output::PutErr { query, key, .. } => r is Err && query == q && key == key_view(put_key(r)),
        _ => false,
    }
}

/// The closest peers reported, as the spec's.
pub open spec fn ranks_of(peers: Seq<PeerInfo>) -> Set<spec::PeerId> {
    peers.map_values(|pi: PeerInfo| peer_rank(pi.peer_id)).to_set()
}

/// What the spec's output must say for event `e`, if the spec reports anything for it.
pub open spec fn event_pred(e: Event) -> Option<spec_fn(spec::Output) -> bool> {
    match e {
        Event::OutboundQueryProgressed { id, result, .. } => match result {
            QueryResult::GetRecord(Ok(GetRecordOk::FoundRecord(pr))) => Some(|o: spec::Output| found_output(o, id.idx(), pr.record)),
            QueryResult::GetProviders(Ok(GetProvidersOk::FoundProviders { providers, .. })) => Some(|o: spec::Output| providers_output(o, id.idx(), providers@)),
            QueryResult::GetClosestPeers(Ok(GetClosestPeersOk { peers, .. })) => Some(|o: spec::Output| o == (spec::Output::Closest { query: id.idx(), peers: ranks_of(peers@) })),
            QueryResult::PutRecord(r) => Some(|o: spec::Output| put_output_matches(o, id.idx(), r)),
            QueryResult::RepublishRecord(r) => Some(|o: spec::Output| put_output_matches(o, id.idx(), r)),
            _ => None,
        },
        _ => None,
    }
}

/// Record `k` of the log writes an output `p` holds of (the library's `recorded`, with `out_need(p)`).
pub open spec fn output_recorded(log: Seq<gl::Entry>, k: int, p: spec_fn(spec::Output) -> bool) -> bool {
    bind::recorded(log, k, out_need(p))
}

/// Event `e` is bound: the spec reports nothing for it, or the log records an output that says what it says (the
/// library's `out_ok` with `event_need`).
pub open spec fn event_ok(e: Event, log: Seq<gl::Entry>) -> bool {
    match event_need(e) {
        None => true,
        Some(n) => bind::witnessed(log, n),
    }
}

/// [KCH] A reply recorded in the log that is what an `InboundRequest` event reports binds the event.
pub proof fn lemma_inbound_ok_reply(e: Event, log: Seq<gl::Entry>, p: spec::Packet)
    requires e matches Event::InboundRequest { request } && inbound_need(request)(gl::Entry::Send(p.dst as int, p)), gl::recorded(log, p),
    ensures event_ok(e, log),
{
    let k = choose|k: int| 0 <= k < log.len() && #[trigger] log[k] == gl::Entry::Send(p.dst as int, p);
    bind::lemma_witnessed_at(log, k, inbound_need(e->InboundRequest_request));
}

/// [KCH] A segment just closed that is what an `InboundRequest` event reports binds the event.
pub proof fn lemma_inbound_ok_last(e: Event, log: Seq<gl::Entry>)
    requires e matches Event::InboundRequest { request } && log.len() > 0 && inbound_need(request)(log[log.len() - 1]),
    ensures event_ok(e, log),
{
    bind::lemma_witnessed_at(log, log.len() - 1, inbound_need(e->InboundRequest_request));
}

/// The binding stays as the log grows.
pub proof fn lemma_event_ok_grows(e: Event, l0: Seq<gl::Entry>, l1: Seq<gl::Entry>)
    requires event_ok(e, l0), gl::log_grows(l0, l1),
    ensures event_ok(e, l1),
{
    if let Some(n) = event_need(e) { bind::lemma_witnessed_grows(l0, l1, n); }
}

/// The output recorded at `k` says what event `e` says: the event is bound.
pub proof fn lemma_event_ok_witness(e: Event, log: Seq<gl::Entry>, k: int, o: spec::Output)
    requires 0 <= k < log.len(), recorded(log, k) == Some(o), event_pred(e) matches Some(p) && p(o),
    ensures event_ok(e, log),
{
    let p = event_pred(e).unwrap();
    bind::lemma_witnessed_at(log, k, out_need(p));
}

/// The writes of a segment sit after its opener: `push_sets` appends one `Set` per field, in order.
pub proof fn lemma_push_sets_len(log: Seq<gl::Entry>, fs: Seq<gl::Field>)
    ensures gl::push_sets(log, fs).len() == log.len() + fs.len(),
    decreases fs.len(),
{
    if fs.len() > 0 { lemma_push_sets_len(log, fs.drop_last()); }
}

pub proof fn lemma_push_sets_index(log: Seq<gl::Entry>, fs: Seq<gl::Field>, i: int)
    requires 0 <= i < fs.len(),
    ensures gl::push_sets(log, fs).len() == log.len() + fs.len(), gl::push_sets(log, fs)[log.len() + i] == gl::Entry::Set(fs[i], ()),
    decreases fs.len(),
{
    lemma_push_sets_len(log, fs);
    if i == fs.len() - 1 {
        lemma_push_sets_len(log, fs.drop_last());
    } else {
        lemma_push_sets_index(log, fs.drop_last(), i);
        assert(fs.drop_last()[i] == fs[i]);
    }
}

/// The sends of a segment follow its writes, which stay where they are.
pub proof fn lemma_push_sends_keeps(log: Seq<gl::Entry>, ps: Seq<spec::Packet>, k: int)
    requires 0 <= k < log.len(),
    ensures gl::push_sends(log, ps).len() == log.len() + ps.len(), gl::push_sends(log, ps)[k] == log[k],
    decreases ps.len(),
{
    if ps.len() > 0 { lemma_push_sends_keeps(log, ps.drop_last(), k); }
}

/// Write `i` of a local segment, at its record.
pub proof fn lemma_local_seg_write(log: Seq<gl::Entry>, now: nat, fs: Seq<gl::Field>, step: crate::protocol::Kademlia::node::Step, i: int)
    requires 0 <= i < fs.len(),
    ensures
        gl::local_seg(log, now, fs, step).len() == log.len() + 2 + fs.len(),
        gl::local_seg(log, now, fs, step)[log.len() + 1 + i] == gl::Entry::Set(fs[i], ()),
{
    lemma_push_sets_index(log.push(gl::Entry::Tick), fs, i);
}

/// Write `i` of a full segment, at its record.
pub proof fn lemma_full_seg_write(log: Seq<gl::Entry>, now: nat, recv: Option<spec::Packet>, fs: Seq<gl::Field>, ps: Seq<spec::Packet>,
                                  step: crate::protocol::Kademlia::node::Step, i: int)
    requires 0 <= i < fs.len(),
    ensures
        gl::full_seg(log, now, recv, fs, ps, step).len() == log.len() + 2 + fs.len() + ps.len(),
        gl::full_seg(log, now, recv, fs, ps, step)[log.len() + 1 + i] == gl::Entry::Set(fs[i], ()),
{
    let l1 = gl::push_sets(log.push(gl::Entry::Tick), fs);
    lemma_push_sets_index(log.push(gl::Entry::Tick), fs, i);
    lemma_push_sends_keeps(l1, ps, log.len() + 1 + i);
}

/// The providers' identities collected into a set, read as the spec's providers: the ranks of the peers reported.
pub proof fn lemma_ids_ranks(v: Seq<KadPeer>)
    ensures v.map_values(|p: KadPeer| p.node_id).to_set().map(|p: PeerId| peer_rank(p))
        == v.map_values(|p: KadPeer| peer_rank(p.node_id)).to_set(),
{
    let ids = v.map_values(|p: KadPeer| p.node_id);
    let rs = v.map_values(|p: KadPeer| peer_rank(p.node_id));
    let f = |p: PeerId| peer_rank(p);
    let a = ids.to_set().map(f);
    let b = rs.to_set();
    ids.to_set_ensures();
    rs.to_set_ensures();
    assert forall|x: spec::PeerId| a.contains(x) implies b.contains(x) by {
        ids.to_set().lemma_map_contains(f, x);
        let p = choose|p: PeerId| ids.to_set().contains(p) && x == f(p);
        let i = choose|i: int| 0 <= i < ids.len() && ids[i] == p;
        assert(rs[i] == x);
    }
    assert forall|x: spec::PeerId| b.contains(x) implies a.contains(x) by {
        let i = choose|i: int| 0 <= i < rs.len() && rs[i] == x;
        assert(ids.to_set().contains(ids[i]));
        ids.to_set().lemma_map_contains(f, x);
    }
    assert(a =~= b);
}

} // verus!
