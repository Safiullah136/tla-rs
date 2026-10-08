//! [K0] Response binding, the PUT quorum and provider intent (docs/ghost-log/libp2p/roadmap.md §3.4).
//!
//! - Binding: every record a node reports for a query has the query's key and arrived, in the
//!   network, as the reply of the peer that query asked, on the stream of that request.
//! - Quorum: a reported PUT success is backed by at least the required number (at least one) of
//!   distinct peers, each of which echoed exactly this key and value on a request of this query; for
//!   a publication to chosen destinations, every one of them is a destination. An echo is not proof
//!   of storage, and nothing here says it is.
//! - Provider intent: a node advertises itself as a provider of a key only while it intends to
//!   provide that key, and only with the addresses it intends to advertise.
use vstd::prelude::*;
use super::types::*;
use super::node::*;
use super::dist::*;
use super::lookup_defs::*;

verus! {

// ---------------------------------------------------------------- structure of requests and queries

pub open spec fn issue_consistent(qr: Query, req: Request) -> bool {
    match (qr.kind, req.kind) {
        // [K7-1] a node lookup's earlier steps looked up other keys (`Continue`)
        (QueryKind::FindNode { key, .. }, RequestKind::FindNode { key: k }) => req.step < qr.step || k == key,
        (QueryKind::Put { record, targets }, RequestKind::FindNode { key }) => key == record.key && targets.is_none(),
        (QueryKind::Get { key }, RequestKind::Get { key: k }) => k == key,
        (QueryKind::Put { record, targets }, RequestKind::Put { key, value }) =>
            key == record.key && value == record.value
            && match targets { Some(t) => t.contains(req.peer), None => true },
        (QueryKind::GetProviders { key }, RequestKind::GetProviders { key: k }) => k == key,
        _ => false,
    }
}

pub open spec fn query_struct_ok(qr: Query) -> bool {
    &&& match qr.kind {
        QueryKind::Put { targets, .. } => qr.required >= 1 && match targets {
            Some(t) => forall|p: PeerId| #[trigger] qr.acks.contains(p) ==> t.contains(p),
            None => true,
        },
        _ => true,
    }
}

pub open spec fn node_struct_ok(s: Node) -> bool {
    &&& forall|seq: nat| #[trigger] s.pending.contains_key(seq)
            ==> s.issued.contains_key(seq) && s.issued[seq] == s.pending[seq]
    &&& forall|seq: nat| #[trigger] s.issued.contains_key(seq) ==> seq < s.next_seq
            && s.queries.contains_key(s.issued[seq].query)
            && issue_consistent(s.queries[s.issued[seq].query], s.issued[seq])
            && s.issued[seq].step <= s.queries[s.issued[seq].query].step // [K7-1]
    &&& forall|q: QueryId| #[trigger] s.queries.contains_key(q) ==> q < s.next_query && query_struct_ok(s.queries[q])
}

// ---------------------------------------------------------------- evidence in the network

pub open spec fn echo_in(net: Set<Packet>, n: PeerId, seq: nat, p: PeerId, key: Key, value: Value) -> bool {
    exists|t: nat| #[trigger] net.contains(Packet { src: p, dst: n, rpc: RpcId { requester: n, seq },
        body: Body::PutValueResp { key, value }, sent_at: t })
}

pub open spec fn echo_backed(net: Set<Packet>, s: Node, q: QueryId, key: Key, value: Value, p: PeerId) -> bool {
    exists|seq: nat| #[trigger] s.issued.contains_key(seq) && s.issued[seq].query == q && s.issued[seq].peer == p
        && echo_in(net, s.id, seq, p, key, value)
}

pub open spec fn reply_in(net: Set<Packet>, n: PeerId, seq: nat, from: PeerId, w: WireRecord) -> bool {
    exists|t: nat, cl: Seq<PeerId>| #[trigger] net.contains(Packet { src: from, dst: n, rpc: RpcId { requester: n, seq },
        body: Body::GetValueResp { record: Some(w), closer: cl }, sent_at: t })
}

pub open spec fn output_net_ok(net: Set<Packet>, s: Node, o: Output) -> bool {
    match o {
        Output::Found { query, from, seq, record } => {
            &&& s.issued.contains_key(seq) && s.issued[seq].query == query && s.issued[seq].peer == from
            &&& s.queries.contains_key(query) && s.queries[query].kind == (QueryKind::Get { key: record.key })
            &&& exists|w: WireRecord| #[trigger] reply_in(net, s.id, seq, from, w)
                    && w.key == record.key && w.value == record.value && w.publisher == record.publisher
        },
        Output::PutOk { query, key, value, required, acks } => {
            &&& required >= 1 && acks.len() >= required
            &&& s.queries.contains_key(query)
            &&& match s.queries[query].kind {
                    QueryKind::Put { record, targets } => record.key == key && record.value == value
                        && match targets {
                            Some(t) => forall|p: PeerId| #[trigger] acks.contains(p) ==> t.contains(p),
                            None => true,
                        },
                    _ => false,
                }
            &&& forall|p: PeerId| #[trigger] acks.contains(p) ==> echo_backed(net, s, query, key, value, p)
        },
        _ => true,
    }
}

pub open spec fn acks_backed(net: Set<Packet>, s: Node, q: QueryId) -> bool {
    match s.queries[q].kind {
        QueryKind::Put { record, .. } => forall|p: PeerId| #[trigger] s.queries[q].acks.contains(p)
            ==> echo_backed(net, s, q, record.key, record.value, p),
        _ => true,
    }
}

pub open spec fn node_net_ok(net: Set<Packet>, s: Node) -> bool {
    &&& forall|q: QueryId| #[trigger] s.queries.contains_key(q) ==> acks_backed(net, s, q)
    &&& forall|j: int| 0 <= j < s.outputs.len() ==> output_net_ok(net, s, #[trigger] s.outputs[j])
}

pub open spec fn binding_inv(c: Config, s: DState) -> bool {
    &&& s.nodes.len() == c.n
    &&& forall|i: int| 0 <= i < s.nodes.len() ==> {
            &&& (#[trigger] s.nodes[i]).id == i
            &&& node_struct_ok(s.nodes[i])
            &&& node_net_ok(s.net, s.nodes[i])
        }
}

// ---------------------------------------------------------------- monotonicity

/// `s2` keeps everything of `s` that evidence refers to: its identity, every issued request, and
/// the kind of every query.
pub open spec fn grows(s: Node, s2: Node) -> bool {
    &&& s2.id == s.id
    &&& forall|seq: nat| #[trigger] s.issued.contains_key(seq)
            ==> s2.issued.contains_key(seq) && s2.issued[seq] == s.issued[seq]
    &&& forall|q: QueryId| #[trigger] s.queries.contains_key(q)
            ==> s2.queries.contains_key(q) && (s2.queries[q].kind == s.queries[q].kind
                // [K7-1] a node lookup may continue for another key
                || (s.queries[q].kind is FindNode && s2.queries[q].kind is FindNode))
}

pub proof fn lemma_echo_mono(net: Set<Packet>, net2: Set<Packet>, s: Node, s2: Node, q: QueryId, key: Key,
    value: Value, p: PeerId)
    requires echo_backed(net, s, q, key, value, p), grows(s, s2), net.subset_of(net2),
    ensures echo_backed(net2, s2, q, key, value, p),
{
    let seq = choose|seq: nat| #[trigger] s.issued.contains_key(seq) && s.issued[seq].query == q
        && s.issued[seq].peer == p && echo_in(net, s.id, seq, p, key, value);
    let t = choose|t: nat| #[trigger] net.contains(Packet { src: p, dst: s.id, rpc: RpcId { requester: s.id, seq },
        body: Body::PutValueResp { key, value }, sent_at: t });
    assert(net2.contains(Packet { src: p, dst: s2.id, rpc: RpcId { requester: s2.id, seq },
        body: Body::PutValueResp { key, value }, sent_at: t }));
    assert(s2.issued.contains_key(seq));
}

pub proof fn lemma_output_mono(net: Set<Packet>, net2: Set<Packet>, s: Node, s2: Node, o: Output)
    requires output_net_ok(net, s, o), grows(s, s2), net.subset_of(net2),
    ensures output_net_ok(net2, s2, o),
{
    match o {
        Output::Found { query, from, seq, record } => {
            let w = choose|w: WireRecord| #[trigger] reply_in(net, s.id, seq, from, w)
                && w.key == record.key && w.value == record.value && w.publisher == record.publisher;
            let (t, cl) = choose|t: nat, cl: Seq<PeerId>| #[trigger] net.contains(Packet { src: from, dst: s.id,
                rpc: RpcId { requester: s.id, seq }, body: Body::GetValueResp { record: Some(w), closer: cl }, sent_at: t });
            assert(net2.contains(Packet { src: from, dst: s2.id,
                rpc: RpcId { requester: s2.id, seq }, body: Body::GetValueResp { record: Some(w), closer: cl }, sent_at: t }));
            assert(reply_in(net2, s2.id, seq, from, w));
        },
        Output::PutOk { query, key, value, required, acks } => {
            assert forall|p: PeerId| #[trigger] acks.contains(p) implies echo_backed(net2, s2, query, key, value, p) by {
                lemma_echo_mono(net, net2, s, s2, query, key, value, p);
            }
        },
        _ => {},
    }
}

pub proof fn lemma_outputs_mono(net: Set<Packet>, net2: Set<Packet>, s: Node, s2: Node)
    requires
        forall|j: int| 0 <= j < s.outputs.len() ==> output_net_ok(net, s, #[trigger] s.outputs[j]),
        grows(s, s2), net.subset_of(net2),
    ensures forall|j: int| 0 <= j < s.outputs.len() ==> output_net_ok(net2, s2, #[trigger] s.outputs[j]),
{
    assert forall|j: int| 0 <= j < s.outputs.len() implies output_net_ok(net2, s2, #[trigger] s.outputs[j]) by {
        lemma_output_mono(net, net2, s, s2, s.outputs[j]);
    }
}

/// Acks of a query that did not change stay backed.
pub proof fn lemma_acks_mono(net: Set<Packet>, net2: Set<Packet>, s: Node, s2: Node, q: QueryId)
    requires s.queries.contains_key(q), acks_backed(net, s, q), grows(s, s2), net.subset_of(net2),
        s2.queries[q] == s.queries[q],
    ensures acks_backed(net2, s2, q),
{
    if let QueryKind::Put { record, .. } = s.queries[q].kind {
        assert forall|p: PeerId| #[trigger] s2.queries[q].acks.contains(p)
            implies echo_backed(net2, s2, q, record.key, record.value, p) by {
            lemma_echo_mono(net, net2, s, s2, q, record.key, record.value, p);
        }
    }
}

/// A node that did not change (or changed only in ways evidence does not see) keeps its invariant
/// as the network grows.
pub proof fn lemma_net_ok_frame(net: Set<Packet>, net2: Set<Packet>, s: Node, s2: Node)
    requires node_net_ok(net, s), grows(s, s2), net.subset_of(net2),
        s2.queries == s.queries, s2.outputs == s.outputs,
    ensures node_net_ok(net2, s2),
{
    assert forall|q: QueryId| #[trigger] s2.queries.contains_key(q) implies acks_backed(net2, s2, q) by {
        lemma_acks_mono(net, net2, s, s2, q);
    }
    lemma_outputs_mono(net, net2, s, s2);
}

// ---------------------------------------------------------------- one node step

proof fn lemma_query_set(s: Node, s2: Node, q: QueryId, net: Set<Packet>, net2: Set<Packet>)
    requires
        node_struct_ok(s), node_net_ok(net, s), grows(s, s2), net.subset_of(net2),
        s.queries.contains_key(q), s2.queries.dom() == s.queries.dom(),
        forall|q2: QueryId| q2 != q && #[trigger] s.queries.contains_key(q2) ==> s2.queries[q2] == s.queries[q2],
        acks_backed(net2, s2, q),
        s2.outputs == s.outputs,
    ensures node_net_ok(net2, s2),
{
    assert forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) implies acks_backed(net2, s2, q2) by {
        if q2 != q { lemma_acks_mono(net, net2, s, s2, q2); }
    }
    lemma_outputs_mono(net, net2, s, s2);
}

/// A query changed only outside its kind, quorum and acknowledgements (its candidates, step,
/// activity or found records): the structure and the evidence stay.
proof fn lemma_query_change(s: Node, s2: Node, q: QueryId, qr2: Query, net: Set<Packet>, net2: Set<Packet>)
    requires
        node_struct_ok(s), node_net_ok(net, s), net.subset_of(net2),
        s.queries.contains_key(q),
        qr2.kind == s.queries[q].kind, qr2.required == s.queries[q].required, qr2.acks == s.queries[q].acks,
        s.queries[q].step <= qr2.step, // [K7-1]
        s2.queries == s.queries.insert(q, qr2),
        s2.id == s.id, s2.issued == s.issued, s2.next_seq == s.next_seq, s2.next_query == s.next_query,
        s2.outputs == s.outputs,
        forall|seq: nat| #[trigger] s2.pending.contains_key(seq) ==> s.pending.contains_key(seq) && s2.pending[seq] == s.pending[seq],
    ensures node_struct_ok(s2), node_net_ok(net2, s2), grows(s, s2),
{
    assert(s2.queries.dom() =~= s.queries.dom());
    assert(query_struct_ok(qr2)) by { assert(query_struct_ok(s.queries[q])); }
    assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies seq < s2.next_seq
        && s2.queries.contains_key(s2.issued[seq].query)
        && issue_consistent(s2.queries[s2.issued[seq].query], s2.issued[seq]) by {
        assert(s.issued.contains_key(seq));
    }
    assert(grows(s, s2));
    lemma_acks_mono_kind(net, net2, s, s2, q);
    lemma_query_set(s, s2, q, net, net2);
}

proof fn lemma_send_request(c: Config, now: nat, s: Node, s2: Node, sent: Set<Packet>, q: QueryId, peer: PeerId,
    ttl: Option<nat>, net: Set<Packet>)
    requires node_struct_ok(s), node_net_ok(net, s),
        node_step(c, now, s, s2, None, sent, Step::SendRequest { query: q, peer, ttl }),
    ensures node_struct_ok(s2), node_net_ok(net + sent, s2), grows(s, s2),
{
    let (req, body) = request_for(s, q, peer, ttl, c, now);
    assert(issue_consistent(s.queries[q], req));
    assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies seq < s2.next_seq
        && s2.queries.contains_key(s2.issued[seq].query)
        && issue_consistent(s2.queries[s2.issued[seq].query], s2.issued[seq]) by {
        if seq != s.next_seq { assert(s.issued.contains_key(seq)); }
    }
    assert(grows(s, s2)) by {
        assert forall|seq: nat| #[trigger] s.issued.contains_key(seq)
            implies s2.issued.contains_key(seq) && s2.issued[seq] == s.issued[seq] by {
            assert(seq < s.next_seq);
        }
    }
    if is_lookup(s.queries[q]) {
        let qr2 = contact(s.queries[q], peer);
        assert(s2.queries.dom() =~= s.queries.dom());
        assert(query_struct_ok(qr2)) by { assert(query_struct_ok(s.queries[q])); }
        lemma_acks_mono_kind(net, net + sent, s, s2, q);
        lemma_query_set(s, s2, q, net, net + sent);
    } else {
        lemma_net_ok_frame(net, net + sent, s, s2);
    }
}

/// [K7-2] A path's request: as a lookup's `SendRequest`.
proof fn lemma_send_path_request(c: Config, now: nat, s: Node, s2: Node, sent: Set<Packet>, q: QueryId, path: nat,
    peer: PeerId, net: Set<Packet>)
    requires node_struct_ok(s), node_net_ok(net, s),
        node_step(c, now, s, s2, None, sent, Step::SendPathRequest { query: q, path, peer }),
    ensures node_struct_ok(s2), node_net_ok(net + sent, s2), grows(s, s2),
{
    let (req, body) = request_for(s, q, peer, None, c, now);
    assert(issue_consistent(s.queries[q], req));
    assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies seq < s2.next_seq
        && s2.queries.contains_key(s2.issued[seq].query)
        && issue_consistent(s2.queries[s2.issued[seq].query], s2.issued[seq])
        && s2.issued[seq].step <= s2.queries[s2.issued[seq].query].step by {
        if seq != s.next_seq { assert(s.issued.contains_key(seq)); }
    }
    assert(grows(s, s2)) by {
        assert forall|seq: nat| #[trigger] s.issued.contains_key(seq)
            implies s2.issued.contains_key(seq) && s2.issued[seq] == s.issued[seq] by {
            assert(seq < s.next_seq);
        }
    }
    assert(s2.queries.dom() =~= s.queries.dom());
    assert(query_struct_ok(s2.queries[q])) by { assert(query_struct_ok(s.queries[q])); }
    lemma_acks_mono_kind(net, net + sent, s, s2, q);
    lemma_query_set(s, s2, q, net, net + sent);
}

proof fn lemma_start_query(c: Config, now: nat, s: Node, s2: Node, sent: Set<Packet>, kind: QueryKind,
    required: nat, net: Set<Packet>)
    requires node_struct_ok(s), node_net_ok(net, s),
        node_step(c, now, s, s2, None, sent, Step::StartQuery { kind, required }),
    ensures node_struct_ok(s2), node_net_ok(net + sent, s2), grows(s, s2),
{
    let qn = s.next_query;
    let qr = Query { kind, step: 0, active: true, required, acks: Set::empty(), found: Seq::empty(),
            cands: Map::empty(), referrer: Map::empty(), replies: Map::empty(), paths: Seq::empty(), owner: Map::empty() };
    assert(!s.queries.contains_key(qn));
    assert(query_struct_ok(qr));
    assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies seq < s2.next_seq
        && s2.queries.contains_key(s2.issued[seq].query)
        && issue_consistent(s2.queries[s2.issued[seq].query], s2.issued[seq]) by {
        assert(s.issued.contains_key(seq));
        assert(s.issued[seq].query != qn);
    }
    assert(grows(s, s2));
    assert forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) implies acks_backed(net + sent, s2, q2) by {
        if q2 != qn { lemma_acks_mono(net, net + sent, s, s2, q2); }
    }
    lemma_outputs_mono(net, net + sent, s, s2);
}

proof fn lemma_end_step(c: Config, now: nat, s: Node, s2: Node, sent: Set<Packet>, q: QueryId, finish: bool,
    net: Set<Packet>)
    requires node_struct_ok(s), node_net_ok(net, s),
        node_step(c, now, s, s2, None, sent, Step::EndStep { query: q, finish }),
    ensures node_struct_ok(s2), node_net_ok(net + sent, s2), grows(s, s2),
{
    assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq)
        implies s2.issued.contains_key(seq) && s2.issued[seq] == s2.pending[seq] by {
        assert(s.pending.contains_key(seq));
    }
    assert(grows(s, s2));
    assert(acks_backed(net + sent, s2, q)) by { lemma_acks_mono_kind(net, net + sent, s, s2, q); }
    assert(s2.queries.dom() =~= s.queries.dom());
    lemma_query_set(s, s2, q, net, net + sent);
}

/// A query whose acks did not change (only its step or activity did) keeps its acks backed.
proof fn lemma_acks_mono_kind(net: Set<Packet>, net2: Set<Packet>, s: Node, s2: Node, q: QueryId)
    requires s.queries.contains_key(q), acks_backed(net, s, q), grows(s, s2), net.subset_of(net2),
        s2.queries[q].acks == s.queries[q].acks,
    ensures acks_backed(net2, s2, q),
{
    if let QueryKind::Put { record, .. } = s.queries[q].kind {
        assert forall|p: PeerId| #[trigger] s2.queries[q].acks.contains(p)
            implies echo_backed(net2, s2, q, record.key, record.value, p) by {
            lemma_echo_mono(net, net2, s, s2, q, record.key, record.value, p);
        }
    }
}

proof fn lemma_report_put(c: Config, now: nat, s: Node, s2: Node, sent: Set<Packet>, q: QueryId, success: bool,
    net: Set<Packet>)
    requires node_struct_ok(s), node_net_ok(net, s),
        node_step(c, now, s, s2, None, sent, Step::ReportPut { query: q, success }),
    ensures node_struct_ok(s2), node_net_ok(net + sent, s2), grows(s, s2),
{
    let net2 = net + sent;
    let qr = s.queries[q];
    assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq)
        implies s2.issued.contains_key(seq) && s2.issued[seq] == s2.pending[seq] by {
        assert(s.pending.contains_key(seq));
    }
    assert(grows(s, s2));
    lemma_acks_mono_kind(net, net2, s, s2, q);
    assert forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) implies acks_backed(net2, s2, q2) by {
        if q2 != q { lemma_acks_mono(net, net2, s, s2, q2); }
    }
    lemma_outputs_mono(net, net2, s, s2);
    if let QueryKind::Put { record, targets } = qr.kind {
        let o = if success {
            Output::PutOk { query: q, key: record.key, value: record.value, required: qr.required, acks: qr.acks }
        } else {
            Output::PutErr { query: q, key: record.key, value: record.value, required: qr.required, acks: qr.acks }
        };
        assert(output_net_ok(net2, s2, o)) by {
            if success {
                assert(acks_backed(net, s, q));
                assert forall|p: PeerId| #[trigger] qr.acks.contains(p)
                    implies echo_backed(net2, s2, q, record.key, record.value, p) by {
                    lemma_echo_mono(net, net2, s, s2, q, record.key, record.value, p);
                }
            }
        }
        assert forall|j: int| 0 <= j < s2.outputs.len() implies output_net_ok(net2, s2, #[trigger] s2.outputs[j]) by {
            if j < s.outputs.len() { assert(s2.outputs[j] == s.outputs[j]); }
        }
    }
}

proof fn lemma_answered(c: Config, now: nat, s: Node, s2: Node, sent: Set<Packet>, pkt: Packet, net: Set<Packet>)
    requires node_struct_ok(s), node_net_ok(net, s), net.contains(pkt),
        node_step(c, now, s, s2, Some(pkt), sent, Step::RecvResponse),
    ensures node_struct_ok(s2), node_net_ok(net + sent, s2), grows(s, s2),
{
    let net2 = net + sent;
    let seq = pkt.rpc.seq;
    let req = s.pending[seq];
    let q = req.query;
    let qr = s.queries[q];
    assert(s.issued.contains_key(seq) && s.issued[seq] == req);
    assert(issue_consistent(qr, req));
    assert(pkt.rpc == (RpcId { requester: s.id, seq }));
    assert forall|seq2: nat| #[trigger] s2.pending.contains_key(seq2)
        implies s2.issued.contains_key(seq2) && s2.issued[seq2] == s2.pending[seq2] by {
        assert(s.pending.contains_key(seq2));
    }
    assert(grows(s, s2));
    assert(s2.queries.dom() =~= s.queries.dom());
    match pkt.body {
        Body::GetValueResp { record, closer } => {
            if let Some(w) = record {
                let r = decode(w, now);
                assert(pkt == (Packet { src: pkt.src, dst: s.id, rpc: RpcId { requester: s.id, seq },
                    body: Body::GetValueResp { record: Some(w), closer }, sent_at: pkt.sent_at }));
                assert(net2.contains(pkt));
                assert(reply_in(net2, s2.id, seq, pkt.src, w));
                let o = Output::Found { query: q, from: pkt.src, seq, record: r };
                assert(output_net_ok(net2, s2, o));
                lemma_acks_mono_kind(net, net2, s, s2, q);
                lemma_query_set_outputs(s, s2, q, net, net2, o);
            } else {
                lemma_acks_mono_kind(net, net2, s, s2, q);
                lemma_query_set(s, s2, q, net, net2);
            }
        },
        Body::PutValueResp { key, value } => {
            if let QueryKind::Put { record, targets } = qr.kind {
                assert(pkt == (Packet { src: pkt.src, dst: s.id, rpc: RpcId { requester: s.id, seq },
                    body: Body::PutValueResp { key: record.key, value: record.value }, sent_at: pkt.sent_at }));
                assert(net2.contains(pkt));
                assert(echo_in(net2, s.id, seq, pkt.src, record.key, record.value));
                assert(echo_backed(net2, s2, q, record.key, record.value, pkt.src));
                assert(acks_backed(net, s, q));
                assert forall|p: PeerId| #[trigger] s2.queries[q].acks.contains(p)
                    implies echo_backed(net2, s2, q, record.key, record.value, p) by {
                    if p != pkt.src { lemma_echo_mono(net, net2, s, s2, q, record.key, record.value, p); }
                }
                assert(acks_backed(net2, s2, q));
                lemma_query_set(s, s2, q, net, net2);
            }
        },
        Body::GetProvidersResp { providers, closer } => {
            lemma_acks_mono_kind(net, net2, s, s2, q);
            let o = Output::Providers { query: q, from: pkt.src, seq, providers };
            lemma_query_set_outputs(s, s2, q, net, net2, o);
        },
        Body::FindNodeResp { closer } => {
            lemma_acks_mono_kind(net, net2, s, s2, q);
            lemma_query_set(s, s2, q, net, net2);
        },
        _ => {},
    }
}

proof fn lemma_query_set_outputs(s: Node, s2: Node, q: QueryId, net: Set<Packet>, net2: Set<Packet>, o: Output)
    requires
        node_struct_ok(s), node_net_ok(net, s), grows(s, s2), net.subset_of(net2),
        s.queries.contains_key(q), s2.queries.dom() == s.queries.dom(),
        forall|q2: QueryId| q2 != q && #[trigger] s.queries.contains_key(q2) ==> s2.queries[q2] == s.queries[q2],
        acks_backed(net2, s2, q),
        s2.outputs == s.outputs.push(o), output_net_ok(net2, s2, o),
    ensures node_net_ok(net2, s2),
{
    assert forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) implies acks_backed(net2, s2, q2) by {
        if q2 != q { lemma_acks_mono(net, net2, s, s2, q2); }
    }
    lemma_outputs_mono(net, net2, s, s2);
    assert forall|j: int| 0 <= j < s2.outputs.len() implies output_net_ok(net2, s2, #[trigger] s2.outputs[j]) by {
        if j < s.outputs.len() { assert(s2.outputs[j] == s.outputs[j]); }
    }
}

proof fn lemma_push_output_frame(s: Node, s2: Node, net: Set<Packet>, net2: Set<Packet>, o: Output)
    requires node_net_ok(net, s), grows(s, s2), net.subset_of(net2), s2.queries == s.queries,
        s2.outputs == s.outputs.push(o), output_net_ok(net2, s2, o),
    ensures node_net_ok(net2, s2),
{
    assert forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) implies acks_backed(net2, s2, q2) by {
        lemma_acks_mono(net, net2, s, s2, q2);
    }
    lemma_outputs_mono(net, net2, s, s2);
    assert forall|j: int| 0 <= j < s2.outputs.len() implies output_net_ok(net2, s2, #[trigger] s2.outputs[j]) by {
        if j < s.outputs.len() { assert(s2.outputs[j] == s.outputs[j]); }
    }
}

/// [K7-1] A node lookup continues for another key: its issued requests are of earlier steps, it carries no
/// acknowledgements, and the outputs that read a query's kind (records, acknowledgements) cannot name a node lookup.
proof fn lemma_continue(c: Config, now: nat, s: Node, s2: Node, sent: Set<Packet>, q: QueryId, key: Key,
    net: Set<Packet>)
    requires node_struct_ok(s), node_net_ok(net, s),
        node_step(c, now, s, s2, None, sent, Step::Continue { query: q, key }),
    ensures node_struct_ok(s2), node_net_ok(net + sent, s2), grows(s, s2),
{
    let net2 = net + sent;
    assert(s2.queries.dom() =~= s.queries.dom());
    assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies seq < s2.next_seq
        && s2.queries.contains_key(s2.issued[seq].query)
        && issue_consistent(s2.queries[s2.issued[seq].query], s2.issued[seq])
        && s2.issued[seq].step <= s2.queries[s2.issued[seq].query].step by {
        assert(s.issued.contains_key(seq));
    }
    assert(grows(s, s2));
    assert forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) implies acks_backed(net2, s2, q2) by {
        if q2 != q { lemma_acks_mono(net, net2, s, s2, q2); }
    }
    assert forall|j: int| 0 <= j < s2.outputs.len() implies output_net_ok(net2, s2, #[trigger] s2.outputs[j]) by {
        assert(output_net_ok(net, s, s.outputs[j]));
        lemma_output_mono(net, net2, s, s2, s.outputs[j]);
    }
}

pub proof fn lemma_node_binding(c: Config, now: nat, s: Node, s2: Node, recv: Option<Packet>, sent: Set<Packet>,
    step: Step, net: Set<Packet>)
    requires
        node_struct_ok(s), node_net_ok(net, s),
        node_step(c, now, s, s2, recv, sent, step),
        match recv { Some(pkt) => net.contains(pkt), None => true },
    ensures node_struct_ok(s2), node_net_ok(net + sent, s2), grows(s, s2),
{
    let net2 = net + sent;
    match step {
        Step::SendRequest { query, peer, ttl } => lemma_send_request(c, now, s, s2, sent, query, peer, ttl, net),
        Step::StartQuery { kind, required } => lemma_start_query(c, now, s, s2, sent, kind, required, net),
        Step::EndStep { query, finish } => lemma_end_step(c, now, s, s2, sent, query, finish, net),
        Step::Continue { query, key } => lemma_continue(c, now, s, s2, sent, query, key, net),
        Step::ReportPut { query, success } => lemma_report_put(c, now, s, s2, sent, query, success, net),
        Step::RecvResponse => lemma_answered(c, now, s, s2, sent, recv.unwrap(), net),
        Step::RequestFailed { seq } => {
            let q = s.pending[seq].query;
            assert forall|seq2: nat| #[trigger] s2.pending.contains_key(seq2)
                implies s2.issued.contains_key(seq2) && s2.issued[seq2] == s2.pending[seq2] by {
                assert(s.pending.contains_key(seq2));
            }
            if s.queries.contains_key(q) && lookup_kind(s.pending[seq].kind) {
                lemma_query_change(s, s2, q, failed(s.queries[q], s.pending[seq].peer), net, net2);
            } else {
                assert(grows(s, s2));
                lemma_net_ok_frame(net, net2, s, s2);
            }
        },
        Step::RecvMismatch => {
            let pkt = recv.unwrap();
            let seq = pkt.rpc.seq;
            let q = s.pending[seq].query;
            assert forall|seq2: nat| #[trigger] s2.pending.contains_key(seq2)
                implies s2.issued.contains_key(seq2) && s2.issued[seq2] == s2.pending[seq2] by {
                assert(s.pending.contains_key(seq2));
            }
            if s.queries.contains_key(q) && lookup_kind(s.pending[seq].kind) {
                lemma_query_change(s, s2, q, failed(s.queries[q], pkt.src), net, net2);
            } else {
                assert(grows(s, s2));
                lemma_net_ok_frame(net, net2, s, s2);
            }
        },
        Step::Seed { query, peer } => {
            let qr = s.queries[query];
            lemma_query_change(s, s2, query, Query { cands: qr.cands.insert(peer, Cand::NotContacted),
                referrer: qr.referrer.insert(peer, None),
                paths: if is_disjoint(qr) { seed_paths(qr.paths, peer) } else { qr.paths }, ..qr }, net, net2);
        },
        Step::Timeout { query, peer } => {
            let qr = s.queries[query];
            lemma_query_change(s, s2, query, Query { cands: qr.cands.insert(peer, Cand::Unresponsive), ..qr }, net, net2);
        },
        Step::ReportClosest { query, peers } => {
            let qr = s.queries[query];
            let mid = Node { pending: cancel(s.pending, query), queries: s.queries.insert(query, Query { active: false, ..qr }), ..s };
            lemma_query_change(s, mid, query, Query { active: false, ..qr }, net, net2);
            assert(grows(s, s2));
            lemma_push_output_frame(mid, s2, net2, net2, Output::Closest { query, peers });
            assert(node_struct_ok(s2));
        },
        // [K7-2] the disjoint-path steps change one query's lookup state only (`SendPathRequest` issues a lookup
        // request, as `SendRequest`); `ReportPaths` ends a query as `ReportClosest`
        Step::SendPathRequest { query, path, peer } => lemma_send_path_request(c, now, s, s2, sent, query, path, peer, net),
        Step::Split { query, n } => { lemma_query_change(s, s2, query, s2.queries[query], net, net2); },
        Step::Join { query, path, peer } => { lemma_query_change(s, s2, query, s2.queries[query], net, net2); },
        Step::TimeoutPath { query, path, peer } => { lemma_query_change(s, s2, query, s2.queries[query], net, net2); },
        Step::FinishPath { query, path } => { lemma_query_change(s, s2, query, s2.queries[query], net, net2); },
        Step::ReportPaths { query, peers } => {
            let qr = s.queries[query];
            let mid = Node { pending: cancel(s.pending, query), queries: s.queries.insert(query, Query { active: false, ..qr }), ..s };
            lemma_query_change(s, mid, query, Query { active: false, ..qr }, net, net2);
            assert(grows(s, s2));
            lemma_push_output_frame(mid, s2, net2, net2, Output::Closest { query, peers });
            assert(node_struct_ok(s2));
        },
        Step::SendAddProvider { peer, key, addrs } => {
            assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies seq < s2.next_seq
                && s2.queries.contains_key(s2.issued[seq].query)
                && issue_consistent(s2.queries[s2.issued[seq].query], s2.issued[seq]) by {
                assert(s.issued.contains_key(seq));
            }
            assert(grows(s, s2));
            lemma_net_ok_frame(net, net2, s, s2);
        },
        Step::StartProviding { key, addrs } => {
            assert(grows(s, s2));
            lemma_push_output_frame(s, s2, net, net2, Output::ProvideOk { key });
        },
        Step::RejectProviding { key } => {
            assert(grows(s, s2));
            lemma_push_output_frame(s, s2, net, net2, Output::ProvideErr { key });
        },
        Step::ReportLocalProviders { query, providers } => {
            assert(grows(s, s2));
            lemma_push_output_frame(s, s2, net, net2, Output::ProvidersLocal { query, providers });
        },
        Step::ReportLocal { query } => {
            assert(grows(s, s2));
            if let QueryKind::Get { key } = s.queries[query].kind {
                lemma_push_output_frame(s, s2, net, net2, Output::FoundLocal { query, record: s.store[key] });
            }
        },
        _ => {
            assert(grows(s, s2));
            lemma_net_ok_frame(net, net2, s, s2);
        },
    }
}

// ---------------------------------------------------------------- the distributed invariant

pub proof fn lemma_binding_init(c: Config, s: DState)
    requires init(c, s),
    ensures binding_inv(c, s),
{
    assert forall|i: int| 0 <= i < s.nodes.len() implies {
        &&& (#[trigger] s.nodes[i]).id == i
        &&& node_struct_ok(s.nodes[i])
        &&& node_net_ok(s.net, s.nodes[i])
    } by {
        assert(s.nodes[i] == init_node(i as nat));
    }
}

pub proof fn lemma_binding_next(c: Config, s: DState, s2: DState, ds: DStep)
    requires binding_inv(c, s), next(c, s, s2, ds),
    ensures binding_inv(c, s2),
{
    match ds {
        DStep::Tick { t } => {},
        DStep::Node { p, step, recv, sent } => {
            let n = s.nodes[p as int];
            lemma_node_binding(c, s.now, n, s2.nodes[p as int], recv, sent, step, s.net);
            assert forall|i: int| 0 <= i < s2.nodes.len() implies {
                &&& (#[trigger] s2.nodes[i]).id == i
                &&& node_struct_ok(s2.nodes[i])
                &&& node_net_ok(s2.net, s2.nodes[i])
            } by {
                if i != p {
                    assert(s2.nodes[i] == s.nodes[i]);
                    lemma_net_ok_frame(s.net, s2.net, s.nodes[i], s.nodes[i]);
                }
            }
        },
    }
}

pub proof fn lemma_binding_behavior(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int)
    requires is_behavior(c, b, steps), 0 <= i < b.len(),
    ensures binding_inv(c, b[i]),
    decreases i,
{
    if i == 0 { lemma_binding_init(c, b[0]); }
    else {
        lemma_binding_behavior(c, b, steps, i - 1);
        assert(next(c, b[i - 1], b[(i - 1) + 1], steps[i - 1]));
        lemma_binding_next(c, b[i - 1], b[i], steps[i - 1]);
    }
}

// ---------------------------------------------------------------- the theorems

/// Every record node `n` reports for a query has that query's key, and arrived in the network as
/// the reply of the peer the query asked, on the stream of that request.
pub proof fn theorem_response_binding(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int, n: int, j: int)
    requires is_behavior(c, b, steps), 0 <= i < b.len(), 0 <= n < c.n,
        0 <= j < b[i].nodes[n].outputs.len(), b[i].nodes[n].outputs[j] is Found,
    ensures ({
        let s = b[i].nodes[n];
        let o = s.outputs[j];
        match o {
            Output::Found { query, from, seq, record } => {
                &&& s.queries.contains_key(query) && s.queries[query].kind == (QueryKind::Get { key: record.key })
                &&& s.issued.contains_key(seq) && s.issued[seq].query == query && s.issued[seq].peer == from
                &&& exists|w: WireRecord, cl: Seq<PeerId>, t: nat| #[trigger] b[i].net.contains(Packet { src: from,
                        dst: n as nat, rpc: RpcId { requester: n as nat, seq },
                        body: Body::GetValueResp { record: Some(w), closer: cl }, sent_at: t })
                        && w.key == record.key && w.value == record.value
            },
            _ => false,
        }
    }),
{
    lemma_binding_behavior(c, b, steps, i);
    let s = b[i].nodes[n];
    assert(s.id == n);
    assert(node_net_ok(b[i].net, s));
    assert(output_net_ok(b[i].net, s, s.outputs[j]));
    if let Output::Found { query, from, seq, record } = s.outputs[j] {
        let w = choose|w: WireRecord| #[trigger] reply_in(b[i].net, s.id, seq, from, w)
            && w.key == record.key && w.value == record.value && w.publisher == record.publisher;
        let (t, cl) = choose|t: nat, cl: Seq<PeerId>| #[trigger] b[i].net.contains(Packet { src: from, dst: s.id,
            rpc: RpcId { requester: s.id, seq }, body: Body::GetValueResp { record: Some(w), closer: cl }, sent_at: t });
        assert(b[i].net.contains(Packet { src: from, dst: n as nat,
            rpc: RpcId { requester: n as nat, seq }, body: Body::GetValueResp { record: Some(w), closer: cl }, sent_at: t }));
    }
}

/// A PUT success node `n` reports is backed by at least `required >= 1` distinct peers, each of
/// which echoed exactly this key and value on a request of this query; with chosen destinations,
/// each of them is a destination.
pub proof fn theorem_put_quorum(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int, n: int, j: int)
    requires is_behavior(c, b, steps), 0 <= i < b.len(), 0 <= n < c.n,
        0 <= j < b[i].nodes[n].outputs.len(), b[i].nodes[n].outputs[j] is PutOk,
    ensures ({
        let s = b[i].nodes[n];
        match s.outputs[j] {
            Output::PutOk { query, key, value, required, acks } => {
                &&& required >= 1 && acks.len() >= required
                &&& s.queries.contains_key(query)
                &&& match s.queries[query].kind {
                        QueryKind::Put { record, targets } => record.key == key && record.value == value
                            && match targets {
                                Some(t) => forall|p: PeerId| #[trigger] acks.contains(p) ==> t.contains(p),
                                None => true,
                            },
                        _ => false,
                    }
                &&& forall|p: PeerId| #[trigger] acks.contains(p) ==> exists|seq: nat, t: nat|
                        s.issued.contains_key(seq) && s.issued[seq].query == query && s.issued[seq].peer == p
                        && #[trigger] b[i].net.contains(Packet { src: p, dst: n as nat, rpc: RpcId { requester: n as nat, seq },
                            body: Body::PutValueResp { key, value }, sent_at: t })
            },
            _ => false,
        }
    }),
{
    lemma_binding_behavior(c, b, steps, i);
    let s = b[i].nodes[n];
    assert(s.id == n);
    assert(node_net_ok(b[i].net, s));
    assert(output_net_ok(b[i].net, s, s.outputs[j]));
    if let Output::PutOk { query, key, value, required, acks } = s.outputs[j] {
        assert forall|p: PeerId| #[trigger] acks.contains(p) implies exists|seq: nat, t: nat|
            s.issued.contains_key(seq) && s.issued[seq].query == query && s.issued[seq].peer == p
            && #[trigger] b[i].net.contains(Packet { src: p, dst: n as nat, rpc: RpcId { requester: n as nat, seq },
                body: Body::PutValueResp { key, value }, sent_at: t }) by {
            assert(echo_backed(b[i].net, s, query, key, value, p));
            let seq = choose|seq: nat| #[trigger] s.issued.contains_key(seq) && s.issued[seq].query == query
                && s.issued[seq].peer == p && echo_in(b[i].net, s.id, seq, p, key, value);
            let t = choose|t: nat| #[trigger] b[i].net.contains(Packet { src: p, dst: s.id,
                rpc: RpcId { requester: s.id, seq }, body: Body::PutValueResp { key, value }, sent_at: t });
            assert(b[i].net.contains(Packet { src: p, dst: n as nat, rpc: RpcId { requester: n as nat, seq },
                body: Body::PutValueResp { key, value }, sent_at: t }));
        }
    }
}

/// A node sends an ADD_PROVIDER only for a key it intends to provide at that moment, naming itself.
/// In particular, after `StopProviding(key)` and until a new `StartProviding(key)`, it sends none for
/// that key. [K3-6d, failure-log #25] The addresses it announces are its choice at the announcement.
pub proof fn theorem_provider_intent(c: Config, s: DState, s2: DState, ds: DStep, pkt: Packet)
    requires next(c, s, s2, ds), s2.net.contains(pkt), !s.net.contains(pkt), pkt.body is AddProvider,
        binding_inv(c, s),
    ensures ({
        match pkt.body {
            Body::AddProvider { key, provider, addrs } => {
                &&& pkt.src < s.nodes.len() && provider == pkt.src
                &&& s.nodes[pkt.src as int].provided.contains_key(key)
            },
            _ => false,
        }
    }),
{
    if let DStep::Node { p, step, recv, sent } = ds {
        assert(sent.contains(pkt));
        assert(s.nodes[p as int].id == p);
        match step {
            Step::SendAddProvider { peer, key, addrs } => {},
            Step::RecvPut { .. } => { if let Body::PutValue { record: w } = recv.unwrap().body {} }
            Step::ServeGet { .. } => { if let Body::GetValue { key } = recv.unwrap().body {} }
            _ => {},
        }
    }
}

} // verus!
