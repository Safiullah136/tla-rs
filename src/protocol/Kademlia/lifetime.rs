//! [K0] Record lifetime (docs/ghost-log/libp2p/roadmap.md §3.4).
//!
//! Every copy of a record, wherever it is (a store, a query's record, a query's found records, an
//! output) and every record in flight satisfies two conditions relative to its original
//! publication: a finite original deadline stays finite, and, when delivery takes at most `delta`,
//! a copy that went through `hops` transfers expires no later than the original deadline plus
//! `hops * (granularity + delta)`; in flight, the deadline the receiver can derive is bounded the
//! same way. Kademlia paper §2.5: records expire after their original publication; cached copies
//! expire no later. [K3-6d, failure-log #22] A publication that sends a record past its deadline
//! re-originates it (origin the send, no transfer, a lifetime of at most a granularity): "original
//! publication" is the latest such origination.
use vstd::prelude::*;
use super::types::*;
use super::node::*;
use super::dist::*;
use super::lookup_defs::*;

verus! {

pub open spec fn rec_ok(c: Config, r: Record) -> bool {
    &&& (r.origin.is_some() ==> r.expires.is_some())
    &&& match (c.delta, r.origin, r.expires) {
        (Some(d), Some(o), Some(e)) => e <= o + r.hops * (c.granularity + d),
        _ => true,
    }
}

pub open spec fn wire_ok(c: Config, w: WireRecord, sent_at: nat) -> bool {
    &&& (w.origin.is_some() ==> w.ttl.is_some())
    &&& match (c.delta, w.origin, w.ttl) {
        (Some(d), Some(o), Some(t)) => sent_at + t <= o + w.hops * (c.granularity + d) + c.granularity,
        _ => true,
    }
}

pub open spec fn packet_ok(c: Config, pkt: Packet) -> bool {
    match pkt.body {
        Body::PutValue { record } => wire_ok(c, record, pkt.sent_at),
        Body::GetValueResp { record, .. } => match record { Some(w) => wire_ok(c, w, pkt.sent_at), None => true },
        _ => true,
    }
}

pub open spec fn query_life_ok(c: Config, q: Query) -> bool {
    &&& match q.kind { QueryKind::Put { record, .. } => rec_ok(c, record), _ => true }
    &&& forall|i: int| 0 <= i < q.found.len() ==> rec_ok(c, #[trigger] q.found[i])
}

pub open spec fn output_life_ok(c: Config, o: Output) -> bool {
    match o { Output::Found { record, .. } => rec_ok(c, record), Output::FoundLocal { record, .. } => rec_ok(c, record), _ => true }
}

pub open spec fn node_life_ok(c: Config, s: Node) -> bool {
    &&& forall|k: Key| #[trigger] s.store.contains_key(k) ==> rec_ok(c, s.store[k])
    &&& forall|q: QueryId| #[trigger] s.queries.contains_key(q) ==> query_life_ok(c, s.queries[q])
    &&& forall|j: int| 0 <= j < s.outputs.len() ==> output_life_ok(c, #[trigger] s.outputs[j])
}

pub open spec fn life_inv(c: Config, s: DState) -> bool {
    &&& forall|i: int| 0 <= i < s.nodes.len() ==> node_life_ok(c, #[trigger] s.nodes[i])
    &&& forall|pkt: Packet| #[trigger] s.net.contains(pkt) ==> packet_ok(c, pkt)
}

// ---------------------------------------------------------------- arithmetic of one hop

/// Sending: a live copy within its bound goes on the wire within the bound plus the granularity.
pub proof fn lemma_send_bound(c: Config, r: Record, w: WireRecord, now: nat)
    requires rec_ok(c, r), encodes(c, r, w, now),
    ensures wire_ok(c, w, now),
{
}

/// Receiving: a timely packet within its bound decodes to a copy within the bound of one more hop.
pub proof fn lemma_receive_bound(c: Config, w: WireRecord, sent_at: nat, now: nat, expires: Option<nat>)
    requires
        wire_ok(c, w, sent_at),
        match c.delta { Some(d) => now <= sent_at + d, None => true },
        no_later(expires, decode(w, now).expires),
    ensures rec_ok(c, Record { expires, ..decode(w, now) }),
{
    if let (Some(d), Some(o), Some(t)) = (c.delta, w.origin, w.ttl) {
        let x = c.granularity + d;
        assert((w.hops + 1) * x == w.hops * x + x) by(nonlinear_arith);
    }
}

// ---------------------------------------------------------------- one node step

proof fn lemma_found_push(c: Config, q: Query, r: Record)
    requires query_life_ok(c, q), rec_ok(c, r),
    ensures query_life_ok(c, Query { found: q.found.push(r), ..q }),
{
    let f = q.found.push(r);
    assert forall|i: int| 0 <= i < f.len() implies rec_ok(c, #[trigger] f[i]) by {
        if i < q.found.len() { assert(f[i] == q.found[i]); }
    }
}

proof fn lemma_output_push(c: Config, outs: Seq<Output>, o: Output)
    requires forall|j: int| 0 <= j < outs.len() ==> output_life_ok(c, #[trigger] outs[j]), output_life_ok(c, o),
    ensures forall|j: int| 0 <= j < outs.push(o).len() ==> output_life_ok(c, #[trigger] outs.push(o)[j]),
{
    assert forall|j: int| 0 <= j < outs.push(o).len() implies output_life_ok(c, #[trigger] outs.push(o)[j]) by {
        if j < outs.len() { assert(outs.push(o)[j] == outs[j]); }
    }
}

/// Only a query's record and found records matter for lifetime.
proof fn lemma_query_same(c: Config, q1: Query, q2: Query)
    requires query_life_ok(c, q1), q2.kind == q1.kind, q2.found == q1.found,
    ensures query_life_ok(c, q2),
{
}

proof fn lemma_query_update(c: Config, s: Node, q: QueryId, qr: Query)
    requires node_life_ok(c, s), query_life_ok(c, qr),
    ensures forall|k: QueryId| #[trigger] s.queries.insert(q, qr).contains_key(k)
        ==> query_life_ok(c, s.queries.insert(q, qr)[k]),
{
}

proof fn lemma_answered_life(c: Config, now: nat, s: Node, pkt: Packet)
    requires node_life_ok(c, s), accepted_response(s, pkt), packet_ok(c, pkt),
        match c.delta { Some(d) => now <= pkt.sent_at + d, None => true },
    ensures node_life_ok(c, answered(s, pkt, now)),
{
    let seq = pkt.rpc.seq;
    let q = s.pending[seq].query;
    let query = s.queries[q];
    assert(query_life_ok(c, query));
    match pkt.body {
        Body::GetValueResp { record, closer } => {
            let q1 = learn(query, pkt.src, closer, s.id);
            lemma_query_same(c, query, q1);
            if let Some(w) = record {
                lemma_receive_bound(c, w, pkt.sent_at, now, decode(w, now).expires);
                assert(Record { expires: decode(w, now).expires, ..decode(w, now) } == decode(w, now));
                lemma_found_push(c, q1, decode(w, now));
                lemma_query_update(c, s, q, Query { found: q1.found.push(decode(w, now)), ..q1 });
                lemma_output_push(c, s.outputs,
                    Output::Found { query: q, from: pkt.src, seq, record: decode(w, now) });
            } else {
                lemma_query_update(c, s, q, q1);
            }
        },
        Body::PutValueResp { .. } => {
            lemma_query_update(c, s, q, Query { acks: query.acks.insert(pkt.src), ..query });
        },
        Body::GetProvidersResp { providers, closer } => {
            let q1 = learn(query, pkt.src, closer, s.id);
            lemma_query_same(c, query, q1);
            lemma_query_update(c, s, q, q1);
            lemma_output_push(c, s.outputs, Output::Providers { query: q, from: pkt.src, seq, providers });
        },
        Body::FindNodeResp { closer } => {
            let q1 = learn(query, pkt.src, closer, s.id);
            lemma_query_same(c, query, q1);
            lemma_query_update(c, s, q, q1);
        },
        _ => {},
    }
}

pub proof fn lemma_node_life(c: Config, now: nat, s: Node, s2: Node, recv: Option<Packet>, sent: Set<Packet>,
    step: Step)
    requires
        node_life_ok(c, s),
        node_step(c, now, s, s2, recv, sent, step),
        match recv { Some(pkt) => packet_ok(c, pkt) && timely(c, now, pkt), None => true },
    ensures
        node_life_ok(c, s2),
        forall|pkt: Packet| #[trigger] sent.contains(pkt) ==> packet_ok(c, pkt),
{
    match step {
        Step::PublishLocal { key, value, expires } => {
            let r = Record { key, value, publisher: s.id, expires, origin: expires, hops: 0 };
            assert(rec_ok(c, r));
        },
        Step::RecvPut { stored, expires } => {
            let pkt = recv.unwrap();
            if let Body::PutValue { record: w } = pkt.body {
                if stored { lemma_receive_bound(c, w, pkt.sent_at, now, expires); }
                assert forall|p: Packet| #[trigger] sent.contains(p) implies packet_ok(c, p) by {
                    assert(p == reply(s, pkt, Body::PutValueResp { key: w.key, value: w.value }, now));
                }
            }
        },
        Step::ServeGet { ttl, .. } => {
            let pkt = recv.unwrap();
            if let Body::GetValue { key } = pkt.body {
                if s.store.contains_key(key) && live(s.store[key].expires, now) {
                    lemma_send_bound(c, s.store[key], wire_of(s.store[key], ttl), now);
                }
                assert forall|p: Packet| #[trigger] sent.contains(p) implies packet_ok(c, p) by {}
            }
        },
        Step::StartQuery { kind, required } => {
            if let QueryKind::Put { record, .. } = kind {
                if s.store.contains_key(record.key) && record == (Record { expires: record.expires, ..s.store[record.key] })
                    && no_later(record.expires, s.store[record.key].expires) {
                    assert(rec_ok(c, s.store[record.key]));
                } else if !(record.origin == record.expires && record.hops == 0) {
                    let q0 = choose|q0: QueryId| #[trigger] s.queries.contains_key(q0) && s.queries[q0].found.contains(record);
                    let i = choose|i: int| 0 <= i < s.queries[q0].found.len() && s.queries[q0].found[i] == record;
                    assert(rec_ok(c, s.queries[q0].found[i]));
                }
            }
            let qr = Query { kind, step: 0, active: true, required, acks: Set::empty(), found: Seq::empty(),
            cands: Map::empty(), referrer: Map::empty(), replies: Map::empty() };
            assert(query_life_ok(c, qr));
            lemma_query_update(c, s, s.next_query, qr);
        },
        Step::SendRequest { query, peer, ttl } => {
            let qr = s.queries[query];
            if let QueryKind::Put { record, .. } = qr.kind {
                if !is_lookup(qr) && live(record.expires, now) { lemma_send_bound(c, record, wire_of(record, ttl), now); }
            }
            if is_lookup(qr) {
                lemma_query_same(c, qr, contact(qr, peer));
                lemma_query_update(c, s, query, contact(qr, peer));
            }
            assert forall|p: Packet| #[trigger] sent.contains(p) implies packet_ok(c, p) by {}
        },
        Step::RecvMismatch => {
            let pkt = recv.unwrap();
            let q = s.pending[pkt.rpc.seq].query;
            if s.queries.contains_key(q) && lookup_kind(s.pending[pkt.rpc.seq].kind) {
                lemma_query_same(c, s.queries[q], failed(s.queries[q], pkt.src));
                lemma_query_update(c, s, q, failed(s.queries[q], pkt.src));
            }
        },
        Step::RequestFailed { seq } => {
            let req = s.pending[seq];
            if s.queries.contains_key(req.query) && lookup_kind(req.kind) {
                lemma_query_same(c, s.queries[req.query], failed(s.queries[req.query], req.peer));
                lemma_query_update(c, s, req.query, failed(s.queries[req.query], req.peer));
            }
        },
        Step::Seed { query, peer } => {
            let qr = s.queries[query];
            let q2 = Query { cands: qr.cands.insert(peer, Cand::NotContacted), referrer: qr.referrer.insert(peer, None), ..qr };
            lemma_query_same(c, qr, q2);
            lemma_query_update(c, s, query, q2);
        },
        Step::Timeout { query, peer } => {
            let qr = s.queries[query];
            let q2 = Query { cands: qr.cands.insert(peer, Cand::Unresponsive), ..qr };
            lemma_query_same(c, qr, q2);
            lemma_query_update(c, s, query, q2);
        },
        Step::ReportClosest { query, peers } => {
            let qr = s.queries[query];
            lemma_query_same(c, qr, Query { active: false, ..qr });
            lemma_query_update(c, s, query, Query { active: false, ..qr });
            lemma_output_push(c, s.outputs, Output::Closest { query, peers });
        },
        Step::ServeFindNode { .. } => {
            assert forall|p: Packet| #[trigger] sent.contains(p) implies packet_ok(c, p) by {}
        },
        Step::RecvResponse => {
            lemma_answered_life(c, now, s, recv.unwrap());
        },
        Step::RecvLate => {
            let pkt = recv.unwrap();
            let seq = pkt.rpc.seq;
            let q = s.issued[seq].query;
            let query = s.queries[q];
            assert(query_life_ok(c, query));
            match pkt.body {
                Body::GetValueResp { record: Some(w), .. } => {
                    lemma_receive_bound(c, w, pkt.sent_at, now, decode(w, now).expires);
                    assert(Record { expires: decode(w, now).expires, ..decode(w, now) } == decode(w, now));
                    lemma_found_push(c, query, decode(w, now));
                    lemma_query_update(c, s, q, Query { found: query.found.push(decode(w, now)), ..query });
                    lemma_output_push(c, s.outputs,
                        Output::Found { query: q, from: pkt.src, seq, record: decode(w, now) });
                },
                Body::GetProvidersResp { providers, .. } => {
                    lemma_output_push(c, s.outputs, Output::Providers { query: q, from: pkt.src, seq, providers });
                },
                _ => {},
            }
        },
        Step::EndStep { query, finish } => {
            let qr = s.queries[query];
            let qr2 = if finish { Query { active: false, ..qr } } else { Query { step: qr.step + 1, ..qr } };
            assert(query_life_ok(c, qr2));
            lemma_query_update(c, s, query, qr2);
        },
        Step::ReportPut { query, success } => {
            let qr = s.queries[query];
            assert(query_life_ok(c, Query { active: false, ..qr }));
            lemma_query_update(c, s, query, Query { active: false, ..qr });
            if let QueryKind::Put { record, .. } = qr.kind {
                let o = if success {
                    Output::PutOk { query, key: record.key, value: record.value, required: qr.required, acks: qr.acks }
                } else {
                    Output::PutErr { query, key: record.key, value: record.value, required: qr.required, acks: qr.acks }
                };
                lemma_output_push(c, s.outputs, o);
            }
        },
        Step::StartProviding { key, addrs } => {
            lemma_output_push(c, s.outputs, Output::ProvideOk { key });
        },
        Step::RejectProviding { key } => {
            lemma_output_push(c, s.outputs, Output::ProvideErr { key });
        },
        Step::ReportLocalProviders { query, providers } => {
            lemma_output_push(c, s.outputs, Output::ProvidersLocal { query, providers });
        },
        Step::ReportLocal { query } => {
            if let QueryKind::Get { key } = s.queries[query].kind {
                assert(rec_ok(c, s.store[key]));
                lemma_output_push(c, s.outputs, Output::FoundLocal { query, record: s.store[key] });
            }
        },
        Step::SendAddProvider { peer, key, addrs } => {
            assert forall|p: Packet| #[trigger] sent.contains(p) implies packet_ok(c, p) by {}
        },
        Step::ServeGetProviders { .. } => {
            assert forall|p: Packet| #[trigger] sent.contains(p) implies packet_ok(c, p) by {}
        },
        _ => {},
    }
}

// ---------------------------------------------------------------- the distributed invariant

pub proof fn lemma_life_init(c: Config, s: DState)
    requires init(c, s),
    ensures life_inv(c, s),
{
    assert forall|i: int| 0 <= i < s.nodes.len() implies node_life_ok(c, #[trigger] s.nodes[i]) by {
        assert(s.nodes[i] == init_node(i as nat));
    }
}

pub proof fn lemma_life_next(c: Config, s: DState, s2: DState, ds: DStep)
    requires life_inv(c, s), next(c, s, s2, ds),
    ensures life_inv(c, s2),
{
    match ds {
        DStep::Tick { t } => {},
        DStep::Node { p, step, recv, sent } => {
            if let Some(pkt) = recv { assert(s.net.contains(pkt)); }
            lemma_node_life(c, s.now, s.nodes[p as int], s2.nodes[p as int], recv, sent, step);
            assert forall|i: int| 0 <= i < s2.nodes.len() implies node_life_ok(c, #[trigger] s2.nodes[i]) by {
                if i != p { assert(s2.nodes[i] == s.nodes[i]); }
            }
        },
    }
}

pub proof fn lemma_life_behavior(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int)
    requires is_behavior(c, b, steps), 0 <= i < b.len(),
    ensures life_inv(c, b[i]),
    decreases i,
{
    if i == 0 { lemma_life_init(c, b[0]); }
    else {
        lemma_life_behavior(c, b, steps, i - 1);
        assert(next(c, b[i - 1], b[(i - 1) + 1], steps[i - 1]));
        lemma_life_next(c, b[i - 1], b[i], steps[i - 1]);
    }
}

// ---------------------------------------------------------------- the theorems

/// A record whose original publication had a finite deadline never has an unbounded deadline,
/// in any store or in flight, in any reachable state.
pub proof fn theorem_finite_stays_finite(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int)
    requires is_behavior(c, b, steps), 0 <= i < b.len(),
    ensures
        forall|n: int, k: Key| 0 <= n < b[i].nodes.len() && #[trigger] b[i].nodes[n].store.contains_key(k)
            && b[i].nodes[n].store[k].origin.is_some() ==> b[i].nodes[n].store[k].expires.is_some(),
        forall|pkt: Packet| #[trigger] b[i].net.contains(pkt) ==> match pkt.body {
            Body::PutValue { record } => record.origin.is_some() ==> record.ttl.is_some(),
            Body::GetValueResp { record, .. } => match record {
                Some(w) => w.origin.is_some() ==> w.ttl.is_some(), None => true },
            _ => true,
        },
{
    lemma_life_behavior(c, b, steps, i);
    assert forall|n: int, k: Key| 0 <= n < b[i].nodes.len() && #[trigger] b[i].nodes[n].store.contains_key(k)
        && b[i].nodes[n].store[k].origin.is_some() implies b[i].nodes[n].store[k].expires.is_some() by {
        assert(node_life_ok(c, b[i].nodes[n]));
    }
}

/// When every packet is delivered within `d`, a stored copy that went through `hops` transfers
/// expires no later than its original deadline plus `hops * (granularity + d)`.
pub proof fn theorem_bounded_lifetime(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int, d: nat)
    requires is_behavior(c, b, steps), 0 <= i < b.len(), c.delta == Some(d),
    ensures
        forall|n: int, k: Key| 0 <= n < b[i].nodes.len() && #[trigger] b[i].nodes[n].store.contains_key(k)
            && b[i].nodes[n].store[k].origin.is_some() ==> {
                let r = b[i].nodes[n].store[k];
                r.expires.is_some() && r.expires.unwrap() <= r.origin.unwrap() + r.hops * (c.granularity + d)
            },
{
    lemma_life_behavior(c, b, steps, i);
    assert forall|n: int, k: Key| 0 <= n < b[i].nodes.len() && #[trigger] b[i].nodes[n].store.contains_key(k)
        && b[i].nodes[n].store[k].origin.is_some() implies {
            let r = b[i].nodes[n].store[k];
            r.expires.is_some() && r.expires.unwrap() <= r.origin.unwrap() + r.hops * (c.granularity + d)
        } by {
        assert(node_life_ok(c, b[i].nodes[n]));
    }
}

} // verus!
