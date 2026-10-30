//! [K0b] Lookup safety (docs/ghost-log/libp2p/roadmap.md §3.4, `survey.md` §3 L1–L3).
//!
//! - No recontact: a query never sends two lookup requests to the same peer.
//! - Provenance: every candidate came from the routing table or was referred by a candidate that
//!   answered.
//! - Result: when a FIND_NODE query reports its closest peers, the lookup was ready to finish
//!   (every candidate resolved, or every candidate within some distance resolved with at least `k`
//!   of them answered), and the reported set is `min(count, answered)` answered peers (`count`, at most `k`, the
//!   number the query asked for) none farther than
//!   an answered peer left out; the query's candidates never change afterwards.
use vstd::prelude::*;
use super::types::*;
use super::node::*;
use super::dist::*;
use super::binding::*;
use super::lookup_defs::*;

verus! {

pub open spec fn awaiting(x: Cand) -> bool { x == Cand::Waiting || x == Cand::Unresponsive }

/// Every closer peer an answered candidate replied with (other than the node itself) is a candidate.
pub open spec fn replies_closed(s: Node, qr: Query) -> bool {
    forall|p: PeerId| #[trigger] qr.cands.contains_key(p) && qr.cands[p] == Cand::Succeeded ==> qr.replies.contains_key(p)
        && forall|i: int| 0 <= i < qr.replies[p].len() && qr.replies[p][i] != s.id
            ==> qr.cands.contains_key(#[trigger] qr.replies[p][i])
}

pub open spec fn query_lookup_ok(s: Node, qr: Query) -> bool {
    &&& qr.cands.dom() == qr.referrer.dom()
    &&& !qr.cands.contains_key(s.id)
    &&& replies_closed(s, qr)
    &&& forall|p: PeerId| #[trigger] qr.referrer.contains_key(p) ==> match qr.referrer[p] {
            Some(r) => qr.cands.contains_key(r) && qr.cands[r] == Cand::Succeeded,
            None => true,
        }
}

pub open spec fn closest_ok(c: Config, s: Node, o: Output) -> bool {
    match o {
        Output::Closest { query, peers } => {
            &&& s.queries.contains_key(query) && !s.queries[query].active && s.queries[query].kind is FindNode
            &&& result_ok(s.queries[query], peers)
        },
        _ => true,
    }
}

/// A node lookup's reported result: ready and the closest answered peers; [K7-2] with disjoint paths, every path
/// ready and the union of the paths' results.
pub open spec fn result_ok(qr: Query, peers: Set<PeerId>) -> bool {
    if is_disjoint(qr) {
        &&& forall|i: int| 0 <= i < qr.paths.len() ==> ready(#[trigger] qr.paths[i].cands, find_count(qr), target_key(qr))
        &&& paths_result(qr, find_count(qr), target_key(qr), peers)
    } else {
        &&& ready(qr.cands, find_count(qr), target_key(qr))
        &&& closest_set(qr.cands, find_count(qr), target_key(qr), peers)
    }
}

pub open spec fn pending_ok(s: Node, seq: nat) -> bool {
    let req = s.pending[seq];
    &&& s.queries.contains_key(req.query) && s.queries[req.query].active
    &&& req.step == s.queries[req.query].step // [K7-1] a pending request is of its query's current step
    &&& lookup_kind(req.kind) ==> s.queries[req.query].cands.contains_key(req.peer)
            && awaiting(s.queries[req.query].cands[req.peer])
}

/// [K7-1] A lookup request of its query's current step went to a contacted candidate (an earlier step's, to a candidate
/// of that step's lookup, which `Continue` replaced).
pub open spec fn issued_ok(s: Node, seq: nat) -> bool {
    let req = s.issued[seq];
    &&& req.step <= s.queries[req.query].step
    &&& lookup_kind(req.kind) && req.step == s.queries[req.query].step ==> s.queries[req.query].cands.contains_key(req.peer)
        && s.queries[req.query].cands[req.peer] != Cand::NotContacted
}

pub open spec fn node_lookup_ok(c: Config, s: Node) -> bool {
    &&& forall|q: QueryId| #[trigger] s.queries.contains_key(q) ==> query_lookup_ok(s, s.queries[q])
    &&& forall|seq: nat| #[trigger] s.pending.contains_key(seq) ==> pending_ok(s, seq)
    &&& forall|seq: nat| #[trigger] s.issued.contains_key(seq) ==> issued_ok(s, seq)
    &&& forall|seq1: nat, seq2: nat| #[trigger] s.issued.contains_key(seq1) && #[trigger] s.issued.contains_key(seq2)
            && seq1 != seq2 && lookup_kind(s.issued[seq1].kind) && lookup_kind(s.issued[seq2].kind)
            && s.issued[seq1].query == s.issued[seq2].query && s.issued[seq1].step == s.issued[seq2].step // [K7-1] per step
            ==> s.issued[seq1].peer != s.issued[seq2].peer
    &&& forall|j: int| 0 <= j < s.outputs.len() ==> closest_ok(c, s, #[trigger] s.outputs[j])
}

pub open spec fn lookup_inv(c: Config, s: DState) -> bool {
    &&& binding_inv(c, s)
    &&& forall|i: int| 0 <= i < s.nodes.len() ==> node_lookup_ok(c, #[trigger] s.nodes[i])
}

// ---------------------------------------------------------------- frames

/// Queries that are inactive stay as they are, and old outputs stay: then old closest outputs stay valid.
proof fn lemma_outputs_keep(c: Config, s: Node, s2: Node)
    requires
        forall|j: int| 0 <= j < s.outputs.len() ==> closest_ok(c, s, #[trigger] s.outputs[j]),
        forall|q: QueryId| #[trigger] s.queries.contains_key(q) && !s.queries[q].active
            ==> s2.queries.contains_key(q) && s2.queries[q] == s.queries[q],
        s.outputs.len() <= s2.outputs.len(),
        forall|j: int| 0 <= j < s.outputs.len() ==> s2.outputs[j] == s.outputs[j],
    ensures forall|j: int| 0 <= j < s.outputs.len() ==> closest_ok(c, s2, #[trigger] s2.outputs[j]),
{
    assert forall|j: int| 0 <= j < s.outputs.len() implies closest_ok(c, s2, #[trigger] s2.outputs[j]) by {
        assert(s2.outputs[j] == s.outputs[j]);
        assert(closest_ok(c, s, s.outputs[j]));
    }
}

proof fn lemma_push_closest(c: Config, s2: Node, outs: Seq<Output>, o: Output)
    requires
        forall|j: int| 0 <= j < outs.len() ==> closest_ok(c, s2, #[trigger] outs[j]),
        closest_ok(c, s2, o), s2.outputs == outs.push(o),
    ensures forall|j: int| 0 <= j < s2.outputs.len() ==> closest_ok(c, s2, #[trigger] s2.outputs[j]),
{
    assert forall|j: int| 0 <= j < s2.outputs.len() implies closest_ok(c, s2, #[trigger] s2.outputs[j]) by {
        if j < outs.len() { assert(s2.outputs[j] == outs[j]); }
    }
}

/// A step that leaves queries, pending and issued requests, and outputs alone.
proof fn lemma_lookup_frame(c: Config, s: Node, s2: Node)
    requires node_lookup_ok(c, s), s2.id == s.id, s2.queries == s.queries, s2.pending == s.pending,
        s2.issued == s.issued, s2.outputs == s.outputs,
    ensures node_lookup_ok(c, s2),
{
    assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq) implies pending_ok(s2, seq) by {
        assert(pending_ok(s, seq));
    }
    assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies issued_ok(s2, seq) by {
        assert(issued_ok(s, seq));
    }
    assert forall|j: int| 0 <= j < s2.outputs.len() implies closest_ok(c, s2, #[trigger] s2.outputs[j]) by {
        assert(closest_ok(c, s, s.outputs[j]));
    }
}

// ---------------------------------------------------------------- the steps that touch lookups

proof fn lemma_lookup_send(c: Config, now: nat, s: Node, s2: Node, sent: Set<Packet>, q: QueryId, peer: PeerId,
    ttl: Option<nat>)
    requires node_struct_ok(s), node_lookup_ok(c, s),
        node_step(c, now, s, s2, None, sent, Step::SendRequest { query: q, peer, ttl }),
    ensures node_lookup_ok(c, s2),
{
    let qr = s.queries[q];
    let (req, body) = request_for(s, q, peer, ttl, c, now);
    let ns = s.next_seq;
    assert(!s.issued.contains_key(ns));
    assert(!s.pending.contains_key(ns)) by { if s.pending.contains_key(ns) { assert(s.issued.contains_key(ns)); } }
    assert(lookup_kind(req.kind) == is_lookup(qr));
    if is_lookup(qr) {
        let qr2 = contact(qr, peer);
        assert(query_lookup_ok(s2, qr2)) by {
            assert(qr2.cands.dom() =~= qr.cands.dom().insert(peer));
            assert(qr.cands.dom().insert(peer) =~= qr.cands.dom());
            assert forall|p: PeerId| #[trigger] qr2.referrer.contains_key(p) implies match qr2.referrer[p] {
                Some(r) => qr2.cands.contains_key(r) && qr2.cands[r] == Cand::Succeeded, None => true } by {
                assert(query_lookup_ok(s, qr));
                if let Some(r) = qr.referrer[p] { assert(r != peer); }
            }
        }
        assert forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) implies query_lookup_ok(s2, s2.queries[q2]) by {
            if q2 != q { assert(query_lookup_ok(s, s.queries[q2])); }
        }
        assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq) implies pending_ok(s2, seq) by {
            if seq != ns {
                assert(pending_ok(s, seq));
                let r = s.pending[seq];
                if r.query == q && lookup_kind(r.kind) {
                    assert(s.issued.contains_key(seq) && s.issued[seq] == r);
                    assert(issued_ok(s, seq));
                    assert(r.peer != peer);
                }
            }
        }
        assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies issued_ok(s2, seq) by {
            if seq != ns {
                assert(issued_ok(s, seq));
                let r = s.issued[seq];
                if r.query == q && lookup_kind(r.kind) && r.step == qr.step { assert(r.peer != peer); }
            }
        }
        assert forall|seq1: nat, seq2: nat| #[trigger] s2.issued.contains_key(seq1) && #[trigger] s2.issued.contains_key(seq2)
            && seq1 != seq2 && lookup_kind(s2.issued[seq1].kind) && lookup_kind(s2.issued[seq2].kind)
            && s2.issued[seq1].query == s2.issued[seq2].query && s2.issued[seq1].step == s2.issued[seq2].step implies s2.issued[seq1].peer != s2.issued[seq2].peer by {
            if seq1 == ns { assert(issued_ok(s, seq2)); }
            else if seq2 == ns { assert(issued_ok(s, seq1)); }
        }
        lemma_outputs_keep(c, s, s2);
    } else {
        assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq) implies pending_ok(s2, seq) by {
            if seq != ns { assert(pending_ok(s, seq)); }
        }
        assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies issued_ok(s2, seq) by {
            if seq != ns { assert(issued_ok(s, seq)); }
        }
        assert forall|seq1: nat, seq2: nat| #[trigger] s2.issued.contains_key(seq1) && #[trigger] s2.issued.contains_key(seq2)
            && seq1 != seq2 && lookup_kind(s2.issued[seq1].kind) && lookup_kind(s2.issued[seq2].kind)
            && s2.issued[seq1].query == s2.issued[seq2].query && s2.issued[seq1].step == s2.issued[seq2].step implies s2.issued[seq1].peer != s2.issued[seq2].peer by {
        }
        assert forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) implies query_lookup_ok(s2, s2.queries[q2]) by {
            assert(query_lookup_ok(s, s.queries[q2]));
        }
        lemma_outputs_keep(c, s, s2);
    }
}

proof fn lemma_learn_ok(s: Node, qr: Query, src: PeerId, closer: Seq<PeerId>)
    requires query_lookup_ok(s, qr), qr.cands.contains_key(src), awaiting(qr.cands[src]),
    ensures ({
        let q2 = learn(qr, src, closer, s.id);
        &&& query_lookup_ok(s, q2)
        &&& q2.cands.contains_key(src) && q2.cands[src] == Cand::Succeeded
        &&& forall|p: PeerId| #[trigger] qr.cands.contains_key(p) && p != src
                ==> q2.cands.contains_key(p) && q2.cands[p] == qr.cands[p]
        &&& forall|p: PeerId| #[trigger] q2.cands.contains_key(p) && !qr.cands.contains_key(p)
                ==> q2.cands[p] == Cand::NotContacted
    }),
{
    let q2 = learn(qr, src, closer, s.id);
    let dom = qr.cands.dom().union(closer.to_set().remove(s.id));
    assert(q2.cands.dom() =~= dom);
    assert(q2.referrer.dom() =~= dom);
    assert forall|p: PeerId| #[trigger] q2.referrer.contains_key(p) implies match q2.referrer[p] {
        Some(r) => q2.cands.contains_key(r) && q2.cands[r] == Cand::Succeeded, None => true } by {
        if qr.referrer.contains_key(p) {
            if let Some(r) = qr.referrer[p] { assert(r != src); }
        }
    }
}

proof fn lemma_lookup_answered(c: Config, now: nat, s: Node, s2: Node, sent: Set<Packet>, pkt: Packet)
    requires node_struct_ok(s), node_lookup_ok(c, s),
        node_step(c, now, s, s2, Some(pkt), sent, Step::RecvResponse),
    ensures node_lookup_ok(c, s2),
{
    let seq = pkt.rpc.seq;
    let req = s.pending[seq];
    let q = req.query;
    let qr = s.queries[q];
    assert(pending_ok(s, seq));
    assert(s.issued.contains_key(seq) && s.issued[seq] == req);
    let lk = lookup_kind(req.kind);
    let qr2 = s2.queries[q];
    // the query after the response
    assert(s2.queries =~= s.queries.insert(q, qr2));
    if lk {
        let closer = match pkt.body {
            Body::GetValueResp { closer, .. } => closer,
            Body::GetProvidersResp { closer, .. } => closer,
            Body::FindNodeResp { closer } => closer,
            _ => Seq::empty(),
        };
        lemma_learn_ok(s, qr, pkt.src, closer);
        assert(qr2.cands == learn(qr, pkt.src, closer, s.id).cands);
        assert(qr2.referrer == learn(qr, pkt.src, closer, s.id).referrer);
    } else {
        assert(qr2.cands == qr.cands && qr2.referrer == qr.referrer);
    }
    assert(qr2.active == qr.active && qr2.kind == qr.kind);
    assert forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) implies query_lookup_ok(s2, s2.queries[q2]) by {
        if q2 != q { assert(query_lookup_ok(s, s.queries[q2])); }
    }
    assert forall|seq2: nat| #[trigger] s2.pending.contains_key(seq2) implies pending_ok(s2, seq2) by {
        assert(s.pending.contains_key(seq2) && seq2 != seq);
        assert(pending_ok(s, seq2));
        let r = s.pending[seq2];
        if r.query == q && lookup_kind(r.kind) && lk {
            assert(s.issued.contains_key(seq2) && s.issued[seq2] == r);
            assert(r.peer != pkt.src);
        }
    }
    assert forall|seq2: nat| #[trigger] s2.issued.contains_key(seq2) implies issued_ok(s2, seq2) by {
        assert(issued_ok(s, seq2));
    }
    assert forall|seq1: nat, seq2: nat| #[trigger] s2.issued.contains_key(seq1) && #[trigger] s2.issued.contains_key(seq2)
        && seq1 != seq2 && lookup_kind(s2.issued[seq1].kind) && lookup_kind(s2.issued[seq2].kind)
        && s2.issued[seq1].query == s2.issued[seq2].query && s2.issued[seq1].step == s2.issued[seq2].step implies s2.issued[seq1].peer != s2.issued[seq2].peer by {
    }
    lemma_outputs_keep(c, s, s2);
}

proof fn lemma_lookup_mismatch(c: Config, now: nat, s: Node, s2: Node, sent: Set<Packet>, pkt: Packet)
    requires node_struct_ok(s), node_lookup_ok(c, s),
        node_step(c, now, s, s2, Some(pkt), sent, Step::RecvMismatch),
    ensures node_lookup_ok(c, s2),
{
    let seq = pkt.rpc.seq;
    let req = s.pending[seq];
    let q = req.query;
    let qr = s.queries[q];
    assert(pending_ok(s, seq));
    assert(s.issued.contains_key(seq) && s.issued[seq] == req);
    let lk = lookup_kind(req.kind);
    if lk {
        let qr2 = failed(qr, pkt.src);
        assert(query_lookup_ok(s2, qr2)) by {
            assert(qr2.cands.dom() =~= qr.cands.dom());
            assert forall|p: PeerId| #[trigger] qr2.referrer.contains_key(p) implies match qr2.referrer[p] {
                Some(r) => qr2.cands.contains_key(r) && qr2.cands[r] == Cand::Succeeded, None => true } by {
                if let Some(r) = qr.referrer[p] { assert(r != pkt.src); }
            }
        }
    }
    assert forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) implies query_lookup_ok(s2, s2.queries[q2]) by {
        if q2 != q || !lk { assert(query_lookup_ok(s, s.queries[q2])); }
    }
    assert forall|seq2: nat| #[trigger] s2.pending.contains_key(seq2) implies pending_ok(s2, seq2) by {
        assert(pending_ok(s, seq2));
        let r = s.pending[seq2];
        if r.query == q && lookup_kind(r.kind) && lk {
            assert(s.issued.contains_key(seq2) && s.issued[seq2] == r);
            assert(r.peer != pkt.src);
        }
    }
    assert forall|seq2: nat| #[trigger] s2.issued.contains_key(seq2) implies issued_ok(s2, seq2) by {
        assert(issued_ok(s, seq2));
    }
    assert forall|seq1: nat, seq2: nat| #[trigger] s2.issued.contains_key(seq1) && #[trigger] s2.issued.contains_key(seq2)
        && seq1 != seq2 && lookup_kind(s2.issued[seq1].kind) && lookup_kind(s2.issued[seq2].kind)
        && s2.issued[seq1].query == s2.issued[seq2].query && s2.issued[seq1].step == s2.issued[seq2].step implies s2.issued[seq1].peer != s2.issued[seq2].peer by {
    }
    lemma_outputs_keep(c, s, s2);
}

/// [K3-5] A request that fails without a response: as a mismatched reply.
proof fn lemma_lookup_failed(c: Config, now: nat, s: Node, s2: Node, sent: Set<Packet>, seq: nat)
    requires node_struct_ok(s), node_lookup_ok(c, s),
        node_step(c, now, s, s2, None, sent, Step::RequestFailed { seq }),
    ensures node_lookup_ok(c, s2),
{
    let req = s.pending[seq];
    let q = req.query;
    let qr = s.queries[q];
    assert(pending_ok(s, seq));
    assert(s.issued.contains_key(seq) && s.issued[seq] == req);
    let lk = lookup_kind(req.kind);
    if lk {
        let qr2 = failed(qr, req.peer);
        assert(query_lookup_ok(s2, qr2)) by {
            assert(qr2.cands.dom() =~= qr.cands.dom());
            assert forall|p: PeerId| #[trigger] qr2.referrer.contains_key(p) implies match qr2.referrer[p] {
                Some(r) => qr2.cands.contains_key(r) && qr2.cands[r] == Cand::Succeeded, None => true } by {
                if let Some(r) = qr.referrer[p] { assert(r != req.peer); }
            }
        }
    }
    assert forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) implies query_lookup_ok(s2, s2.queries[q2]) by {
        if q2 != q || !lk { assert(query_lookup_ok(s, s.queries[q2])); }
    }
    assert forall|seq2: nat| #[trigger] s2.pending.contains_key(seq2) implies pending_ok(s2, seq2) by {
        assert(pending_ok(s, seq2));
        let r = s.pending[seq2];
        if r.query == q && lookup_kind(r.kind) && lk {
            assert(s.issued.contains_key(seq2) && s.issued[seq2] == r);
            assert(r.peer != req.peer);
        }
    }
    assert forall|seq2: nat| #[trigger] s2.issued.contains_key(seq2) implies issued_ok(s2, seq2) by {
        assert(issued_ok(s, seq2));
    }
    assert forall|seq1: nat, seq2: nat| #[trigger] s2.issued.contains_key(seq1) && #[trigger] s2.issued.contains_key(seq2)
        && seq1 != seq2 && lookup_kind(s2.issued[seq1].kind) && lookup_kind(s2.issued[seq2].kind)
        && s2.issued[seq1].query == s2.issued[seq2].query && s2.issued[seq1].step == s2.issued[seq2].step implies s2.issued[seq1].peer != s2.issued[seq2].peer by {
    }
    lemma_outputs_keep(c, s, s2);
}

/// A step that changes one active query's state in a way that keeps the lookup facts.
proof fn lemma_lookup_query_change(c: Config, s: Node, s2: Node, q: QueryId, qr2: Query)
    requires node_struct_ok(s), node_lookup_ok(c, s), s.queries.contains_key(q), s.queries[q].active,
        query_lookup_ok(s2, qr2),
        s2.queries == s.queries.insert(q, qr2), s2.id == s.id, s2.issued == s.issued,
        forall|seq: nat| #[trigger] s2.pending.contains_key(seq) ==> s.pending.contains_key(seq)
            && s2.pending[seq] == s.pending[seq]
            && (s.pending[seq].query != q || (qr2.active && qr2.step == s.queries[q].step)), // [K7-1]
        s.queries[q].step <= qr2.step, // [K7-1]
        qr2.step == s.queries[q].step ==> forall|p: PeerId| #[trigger] s.queries[q].cands.contains_key(p)
            && s.queries[q].cands[p] != Cand::NotContacted ==> qr2.cands.contains_key(p) && qr2.cands[p] != Cand::NotContacted,
        forall|p: PeerId| #[trigger] s.queries[q].cands.contains_key(p) && awaiting(s.queries[q].cands[p])
            && qr2.active ==> qr2.cands.contains_key(p) && awaiting(qr2.cands[p]),
        s.outputs.len() <= s2.outputs.len(),
        forall|j: int| 0 <= j < s.outputs.len() ==> s2.outputs[j] == s.outputs[j],
    ensures
        forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) ==> query_lookup_ok(s2, s2.queries[q2]),
        forall|seq: nat| #[trigger] s2.pending.contains_key(seq) ==> pending_ok(s2, seq),
        forall|seq: nat| #[trigger] s2.issued.contains_key(seq) ==> issued_ok(s2, seq),
        forall|seq1: nat, seq2: nat| #[trigger] s2.issued.contains_key(seq1) && #[trigger] s2.issued.contains_key(seq2)
            && seq1 != seq2 && lookup_kind(s2.issued[seq1].kind) && lookup_kind(s2.issued[seq2].kind)
            && s2.issued[seq1].query == s2.issued[seq2].query && s2.issued[seq1].step == s2.issued[seq2].step ==> s2.issued[seq1].peer != s2.issued[seq2].peer,
        forall|j: int| 0 <= j < s.outputs.len() ==> closest_ok(c, s2, #[trigger] s2.outputs[j]),
{
    assert forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) implies query_lookup_ok(s2, s2.queries[q2]) by {
        if q2 != q { assert(query_lookup_ok(s, s.queries[q2])); }
    }
    assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq) implies pending_ok(s2, seq) by {
        assert(pending_ok(s, seq));
    }
    assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies issued_ok(s2, seq) by {
        assert(issued_ok(s, seq));
        assert(s.queries.contains_key(s.issued[seq].query));
    }
    lemma_outputs_keep(c, s, s2);
}

pub proof fn lemma_node_lookup(c: Config, now: nat, s: Node, s2: Node, recv: Option<Packet>, sent: Set<Packet>,
    step: Step)
    requires node_struct_ok(s), node_lookup_ok(c, s), node_step(c, now, s, s2, recv, sent, step),
    ensures node_lookup_ok(c, s2),
{
    match step {
        Step::SendRequest { query, peer, ttl } => lemma_lookup_send(c, now, s, s2, sent, query, peer, ttl),
        Step::RecvResponse => lemma_lookup_answered(c, now, s, s2, sent, recv.unwrap()),
        Step::RecvMismatch => lemma_lookup_mismatch(c, now, s, s2, sent, recv.unwrap()),
        Step::RequestFailed { seq } => lemma_lookup_failed(c, now, s, s2, sent, seq),
        Step::StartQuery { kind, required } => {
            let qn = s.next_query;
            assert(!s.queries.contains_key(qn));
            let qr2 = s2.queries[qn];
            assert(qr2.cands.dom() =~= qr2.referrer.dom());
            assert forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) implies query_lookup_ok(s2, s2.queries[q2]) by {
                if q2 != qn { assert(query_lookup_ok(s, s.queries[q2])); }
            }
            assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq) implies pending_ok(s2, seq) by {
                assert(pending_ok(s, seq));
            }
            assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies issued_ok(s2, seq) by {
                assert(issued_ok(s, seq));
                assert(s.queries.contains_key(s.issued[seq].query));
            }
            lemma_outputs_keep(c, s, s2);
        },
        Step::EndStep { query, finish } => {
            let qr = s.queries[query];
            let qr2 = s2.queries[query];
            lemma_lookup_query_change(c, s, s2, query, qr2);
        },
        // [K7-1] the continued query has no pending request (it was not active) and its issued ones are of earlier
        // steps; no result reports it
        Step::Continue { query, key } => {
            let qr = s.queries[query];
            let qr2 = s2.queries[query];
            assert(qr2.cands.dom() =~= qr2.referrer.dom());
            assert forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) implies query_lookup_ok(s2, s2.queries[q2]) by {
                if q2 != query { assert(query_lookup_ok(s, s.queries[q2])); }
            }
            assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq) implies pending_ok(s2, seq) by {
                assert(pending_ok(s, seq));
            }
            assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies issued_ok(s2, seq) by {
                assert(issued_ok(s, seq));
                assert(s.queries.contains_key(s.issued[seq].query));
            }
            assert forall|j: int| 0 <= j < s2.outputs.len() implies closest_ok(c, s2, #[trigger] s2.outputs[j]) by {
                assert(closest_ok(c, s, s.outputs[j]));
                if let Output::Closest { query: q2, .. } = s.outputs[j] {
                    if q2 == query { assert(closest_of(s.outputs[j], query)); }
                }
            }
        },
        Step::ReportPut { query, success } => {
            let qr = s.queries[query];
            lemma_lookup_query_change(c, s, s2, query, s2.queries[query]);
            let o = s2.outputs.last();
            assert(closest_ok(c, s2, o));
            lemma_push_closest(c, s2, s.outputs, o);
        },
        Step::Seed { query, peer } => {
            let qr = s.queries[query];
            let qr2 = s2.queries[query];
            assert(query_lookup_ok(s2, qr2)) by {
                assert(qr2.cands.dom() =~= qr2.referrer.dom());
                assert(query_lookup_ok(s, qr));
                assert forall|p: PeerId| #[trigger] qr2.referrer.contains_key(p) implies match qr2.referrer[p] {
                    Some(r) => qr2.cands.contains_key(r) && qr2.cands[r] == Cand::Succeeded, None => true } by {
                    if p != peer { if let Some(r) = qr.referrer[p] { assert(r != peer); } }
                }
            }
            lemma_lookup_query_change(c, s, s2, query, qr2);
        },
        Step::Timeout { query, peer } => {
            let qr = s.queries[query];
            let qr2 = s2.queries[query];
            assert(query_lookup_ok(s2, qr2)) by {
                assert(qr2.cands.dom() =~= qr.cands.dom());
                assert(query_lookup_ok(s, qr));
                assert forall|p: PeerId| #[trigger] qr2.referrer.contains_key(p) implies match qr2.referrer[p] {
                    Some(r) => qr2.cands.contains_key(r) && qr2.cands[r] == Cand::Succeeded, None => true } by {
                    if let Some(r) = qr.referrer[p] { assert(r != peer); }
                }
            }
            lemma_lookup_query_change(c, s, s2, query, qr2);
        },
        Step::ReportClosest { query, peers } => {
            let qr = s.queries[query];
            let qr2 = s2.queries[query];
            assert(query_lookup_ok(s, qr));
            lemma_lookup_query_change(c, s, s2, query, qr2);
            assert(closest_ok(c, s2, Output::Closest { query, peers }));
            lemma_push_closest(c, s2, s.outputs, Output::Closest { query, peers });
        },
        Step::StartProviding { key, addrs } => {
            assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq) implies pending_ok(s2, seq) by {
                assert(pending_ok(s, seq));
            }
            assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies issued_ok(s2, seq) by {
                assert(issued_ok(s, seq));
            }
            lemma_outputs_keep(c, s, s2);
            lemma_push_closest(c, s2, s.outputs, Output::ProvideOk { key });
        },
        Step::RejectProviding { key } => {
            assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq) implies pending_ok(s2, seq) by {
                assert(pending_ok(s, seq));
            }
            assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies issued_ok(s2, seq) by {
                assert(issued_ok(s, seq));
            }
            lemma_outputs_keep(c, s, s2);
            lemma_push_closest(c, s2, s.outputs, Output::ProvideErr { key });
        },
        Step::ReportLocalProviders { query, providers } => {
            assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq) implies pending_ok(s2, seq) by {
                assert(pending_ok(s, seq));
            }
            assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies issued_ok(s2, seq) by {
                assert(issued_ok(s, seq));
            }
            lemma_outputs_keep(c, s, s2);
            lemma_push_closest(c, s2, s.outputs, Output::ProvidersLocal { query, providers });
        },
        Step::ReportLocal { query } => {
            assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq) implies pending_ok(s2, seq) by {
                assert(pending_ok(s, seq));
            }
            assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies issued_ok(s2, seq) by {
                assert(issued_ok(s, seq));
            }
            lemma_outputs_keep(c, s, s2);
            if let QueryKind::Get { key } = s.queries[query].kind {
                lemma_push_closest(c, s2, s.outputs, Output::FoundLocal { query, record: s.store[key] });
            }
        },
        // [K7-2] the disjoint-path steps: the candidates (the union view) change only by a path's request, as a contact
        Step::SendPathRequest { query, path, peer } => lemma_lookup_send_path(c, now, s, s2, sent, query, path, peer),
        Step::Split { query, n } => { lemma_lookup_query_change(c, s, s2, query, s2.queries[query]); },
        Step::Join { query, path, peer } => { lemma_lookup_query_change(c, s, s2, query, s2.queries[query]); },
        Step::TimeoutPath { query, path, peer } => { lemma_lookup_query_change(c, s, s2, query, s2.queries[query]); },
        Step::FinishPath { query, path } => { lemma_lookup_query_change(c, s, s2, query, s2.queries[query]); },
        Step::ReportPaths { query, peers } => {
            let qr = s.queries[query];
            let qr2 = s2.queries[query];
            assert(query_lookup_ok(s, qr));
            lemma_lookup_query_change(c, s, s2, query, qr2);
            assert(closest_ok(c, s2, Output::Closest { query, peers }));
            lemma_push_closest(c, s2, s.outputs, Output::Closest { query, peers });
        },
        _ => lemma_lookup_frame(c, s, s2),
    }
}

/// [K7-2] A path's request, for the lookup facts: the union view's candidate is contacted, as by `SendRequest`.
proof fn lemma_lookup_send_path(c: Config, now: nat, s: Node, s2: Node, sent: Set<Packet>, q: QueryId, path: nat,
    peer: PeerId)
    requires node_struct_ok(s), node_lookup_ok(c, s),
        node_step(c, now, s, s2, None, sent, Step::SendPathRequest { query: q, path, peer }),
    ensures node_lookup_ok(c, s2),
{
    let qr = s.queries[q];
    let (req, body) = request_for(s, q, peer, None, c, now);
    let ns = s.next_seq;
    assert(!s.issued.contains_key(ns));
    assert(!s.pending.contains_key(ns)) by { if s.pending.contains_key(ns) { assert(s.issued.contains_key(ns)); } }
    assert(lookup_kind(req.kind) == is_lookup(qr));
    let qr2 = s2.queries[q];
    assert(query_lookup_ok(s2, qr2)) by {
        assert(qr2.cands.dom() =~= qr.cands.dom().insert(peer));
        assert(qr.cands.dom().insert(peer) =~= qr.cands.dom());
        assert forall|p: PeerId| #[trigger] qr2.referrer.contains_key(p) implies match qr2.referrer[p] {
            Some(r) => qr2.cands.contains_key(r) && qr2.cands[r] == Cand::Succeeded, None => true } by {
            assert(query_lookup_ok(s, qr));
            if let Some(r) = qr.referrer[p] { assert(r != peer); }
        }
    }
    assert forall|q2: QueryId| #[trigger] s2.queries.contains_key(q2) implies query_lookup_ok(s2, s2.queries[q2]) by {
        if q2 != q { assert(query_lookup_ok(s, s.queries[q2])); }
    }
    assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq) implies pending_ok(s2, seq) by {
        if seq != ns {
            assert(pending_ok(s, seq));
            let r = s.pending[seq];
            if r.query == q && lookup_kind(r.kind) {
                assert(s.issued.contains_key(seq) && s.issued[seq] == r);
                assert(issued_ok(s, seq));
                assert(r.peer != peer);
            }
        }
    }
    assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) implies issued_ok(s2, seq) by {
        if seq != ns {
            assert(issued_ok(s, seq));
            let r = s.issued[seq];
            if r.query == q && lookup_kind(r.kind) && r.step == qr.step { assert(r.peer != peer); }
        }
    }
    assert forall|seq1: nat, seq2: nat| #[trigger] s2.issued.contains_key(seq1) && #[trigger] s2.issued.contains_key(seq2)
        && seq1 != seq2 && lookup_kind(s2.issued[seq1].kind) && lookup_kind(s2.issued[seq2].kind)
        && s2.issued[seq1].query == s2.issued[seq2].query && s2.issued[seq1].step == s2.issued[seq2].step
        implies s2.issued[seq1].peer != s2.issued[seq2].peer by {
        if seq1 == ns { assert(issued_ok(s, seq2)); }
        else if seq2 == ns { assert(issued_ok(s, seq1)); }
    }
    lemma_outputs_keep(c, s, s2);
}

// ---------------------------------------------------------------- the distributed invariant

pub proof fn lemma_lookup_init(c: Config, s: DState)
    requires init(c, s),
    ensures lookup_inv(c, s),
{
    lemma_binding_init(c, s);
    assert forall|i: int| 0 <= i < s.nodes.len() implies node_lookup_ok(c, #[trigger] s.nodes[i]) by {
        assert(s.nodes[i] == init_node(i as nat));
    }
}

pub proof fn lemma_lookup_next(c: Config, s: DState, s2: DState, ds: DStep)
    requires lookup_inv(c, s), next(c, s, s2, ds),
    ensures lookup_inv(c, s2),
{
    lemma_binding_next(c, s, s2, ds);
    if let DStep::Node { p, now, step, recv, sent } = ds {
        assert(node_struct_ok(s.nodes[p as int]));
        lemma_node_lookup(c, now, s.nodes[p as int], s2.nodes[p as int], recv, sent, step);
        assert forall|i: int| 0 <= i < s2.nodes.len() implies node_lookup_ok(c, #[trigger] s2.nodes[i]) by {
            if i != p { assert(s2.nodes[i] == s.nodes[i]); }
        }
    }
}

pub proof fn lemma_lookup_behavior(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int)
    requires is_behavior(c, b, steps), 0 <= i < b.len(),
    ensures lookup_inv(c, b[i]),
    decreases i,
{
    if i == 0 { lemma_lookup_init(c, b[0]); }
    else {
        lemma_lookup_behavior(c, b, steps, i - 1);
        assert(next(c, b[i - 1], b[(i - 1) + 1], steps[i - 1]));
        lemma_lookup_next(c, b[i - 1], b[i], steps[i - 1]);
    }
}

// ---------------------------------------------------------------- the theorems

/// No recontact: node `n` never sends two lookup requests of the same query step to the same peer.
pub proof fn theorem_no_recontact(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int, n: int, seq1: nat, seq2: nat)
    requires is_behavior(c, b, steps), 0 <= i < b.len(), 0 <= n < b[i].nodes.len(),
        b[i].nodes[n].issued.contains_key(seq1), b[i].nodes[n].issued.contains_key(seq2), seq1 != seq2,
        lookup_kind(b[i].nodes[n].issued[seq1].kind), lookup_kind(b[i].nodes[n].issued[seq2].kind),
        b[i].nodes[n].issued[seq1].query == b[i].nodes[n].issued[seq2].query,
        // [K7-1] within one step: a continued lookup (bootstrap's next target) may contact a peer again
        b[i].nodes[n].issued[seq1].step == b[i].nodes[n].issued[seq2].step,
    ensures b[i].nodes[n].issued[seq1].peer != b[i].nodes[n].issued[seq2].peer,
{
    lemma_lookup_behavior(c, b, steps, i);
    assert(node_lookup_ok(c, b[i].nodes[n]));
}

/// Provenance: every candidate of every query of node `n` is not `n` itself, and was either taken
/// from the routing table or referred by a candidate that answered.
pub proof fn theorem_candidate_provenance(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int, n: int, q: QueryId,
    p: PeerId)
    requires is_behavior(c, b, steps), 0 <= i < b.len(), 0 <= n < b[i].nodes.len(),
        b[i].nodes[n].queries.contains_key(q), b[i].nodes[n].queries[q].cands.contains_key(p),
    ensures ({
        let qr = b[i].nodes[n].queries[q];
        &&& p != b[i].nodes[n].id
        &&& qr.referrer.contains_key(p)
        &&& match qr.referrer[p] {
                Some(r) => qr.cands.contains_key(r) && qr.cands[r] == Cand::Succeeded,
                None => true,
            }
    }),
{
    lemma_lookup_behavior(c, b, steps, i);
    assert(node_lookup_ok(c, b[i].nodes[n]));
    assert(query_lookup_ok(b[i].nodes[n], b[i].nodes[n].queries[q]));
}

/// Result: a closest-peers result node `n` reports belongs to a query that has ended, whose lookup was
/// ready to finish, and is `min(count, answered)` answered peers none farther than an answered peer left out, where
/// `count` is the number of peers the query asked for (at most `k`, `StartQuery`'s guard).
/// [K3-6, failure-log #20] was `k` for every query.
pub proof fn theorem_lookup_result(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int, n: int, j: int)
    requires is_behavior(c, b, steps), 0 <= i < b.len(), 0 <= n < b[i].nodes.len(),
        0 <= j < b[i].nodes[n].outputs.len(), b[i].nodes[n].outputs[j] is Closest,
    ensures ({
        let s = b[i].nodes[n];
        match s.outputs[j] {
            Output::Closest { query, peers } => {
                &&& s.queries.contains_key(query) && !s.queries[query].active && s.queries[query].kind is FindNode
                &&& result_ok(s.queries[query], peers) // [K7-2] per path with disjoint paths
            },
            _ => false,
        }
    }),
{
    lemma_lookup_behavior(c, b, steps, i);
    assert(node_lookup_ok(c, b[i].nodes[n]));
    assert(closest_ok(c, b[i].nodes[n], b[i].nodes[n].outputs[j]));
}

} // verus!
