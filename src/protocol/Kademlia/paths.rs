//! [K7-2] Disjoint paths (S/Kademlia; docs/ghost-log/libp2p/coupling.md §16).
//!
//! - Path disjointness: a candidate of a path came from the routing table or was referred by a peer that this path
//!   contacted itself (it owns the request) and that answered. Peers other paths contacted teach it outcomes only.
//! - One request per peer: a contacted peer has exactly one owning path, which knows the peer as contacted.
use vstd::prelude::*;
use super::types::*;
use super::node::*;
use super::dist::*;
use super::binding::*;
use super::lookup_defs::*;
use super::lookup::*;

verus! {

/// Path `i` of query `qr`: its candidates are candidates of the lookup, each learned from the table or from the reply
/// of a peer this path owns and that answered.
pub open spec fn path_ok(qr: Query, i: int) -> bool {
    let pa = qr.paths[i];
    &&& pa.cands.dom().subset_of(qr.cands.dom())
    &&& pa.cands.dom() == pa.referrer.dom()
    &&& forall|p: PeerId| #[trigger] pa.referrer.contains_key(p) ==> match pa.referrer[p] {
            Some(r) => qr.owner.contains_key(r) && qr.owner[r] == i && pa.cands.contains_key(r)
                && pa.cands[r] == Cand::Succeeded,
            None => true,
        }
}

pub open spec fn query_paths_ok(qr: Query) -> bool {
    &&& !is_disjoint(qr) ==> qr.owner == Map::<PeerId, nat>::empty()
    // every owned peer was contacted, by a path that knows it as contacted
    &&& forall|p: PeerId| #[trigger] qr.owner.contains_key(p) ==> qr.cands.contains_key(p) && qr.cands[p] != Cand::NotContacted
            && qr.owner[p] < qr.paths.len() && qr.paths[qr.owner[p] as int].cands.contains_key(p)
            && qr.paths[qr.owner[p] as int].cands[p] != Cand::NotContacted
    // with paths, every contacted peer has an owner
    &&& is_disjoint(qr) ==> forall|p: PeerId| #[trigger] qr.cands.contains_key(p) && qr.cands[p] != Cand::NotContacted
            ==> qr.owner.contains_key(p)
    &&& forall|i: int| 0 <= i < qr.paths.len() ==> #[trigger] path_ok(qr, i)
}

pub open spec fn node_paths_ok(s: Node) -> bool {
    forall|q: QueryId| #[trigger] s.queries.contains_key(q) ==> query_paths_ok(s.queries[q])
}

pub open spec fn paths_inv(c: Config, s: DState) -> bool {
    &&& lookup_inv(c, s)
    &&& forall|i: int| 0 <= i < s.nodes.len() ==> node_paths_ok(#[trigger] s.nodes[i])
}

// ---------------------------------------------------------------- the updates

/// A reply from `src`, a contacted peer: the paths stay disjoint.
proof fn lemma_learn_paths(qr: Query, src: PeerId, closer: Seq<PeerId>, me: PeerId)
    requires query_paths_ok(qr), qr.cands.contains_key(src), awaiting(qr.cands[src]),
    ensures query_paths_ok(learn(qr, src, closer, me)),
{
    let q2 = learn(qr, src, closer, me);
    let dom = qr.cands.dom().union(closer.to_set().remove(me));
    assert(q2.cands.dom() =~= dom);
    if is_disjoint(qr) {
        assert(qr.owner.contains_key(src));
        let o = qr.owner[src] as int;
        assert forall|p: PeerId| #[trigger] q2.owner.contains_key(p) implies q2.cands.contains_key(p)
            && q2.cands[p] != Cand::NotContacted && q2.owner[p] < q2.paths.len()
            && q2.paths[q2.owner[p] as int].cands.contains_key(p) && q2.paths[q2.owner[p] as int].cands[p] != Cand::NotContacted by {
            let j = qr.owner[p] as int;
            assert(qr.paths[j].cands.contains_key(p));
            assert(path_ok(qr, j));
            if j == o { assert(q2.paths[j] == path_learn(qr.paths[j], src, closer, me)); }
            else { assert(q2.paths[j] == path_outcome(qr.paths[j], src, Cand::Succeeded)); }
        }
        assert forall|i: int| 0 <= i < q2.paths.len() implies #[trigger] path_ok(q2, i) by {
            lemma_learn_path_ok(qr, src, closer, me, i);
        }
    }
}

/// [K7-2] One path after a reply from `src`.
proof fn lemma_learn_path_ok(qr: Query, src: PeerId, closer: Seq<PeerId>, me: PeerId, i: int)
    requires query_paths_ok(qr), is_disjoint(qr), qr.cands.contains_key(src), awaiting(qr.cands[src]), 0 <= i < qr.paths.len(),
    ensures path_ok(learn(qr, src, closer, me), i),
{
    let q2 = learn(qr, src, closer, me);
    assert(qr.owner.contains_key(src));
    let o = qr.owner[src] as int;
    assert(qr.paths[o].cands.contains_key(src));
    assert(path_ok(qr, i));
    let pa = qr.paths[i];
    let pb = q2.paths[i];
    assert(q2.owner == qr.owner);
    assert(q2.cands.dom() =~= qr.cands.dom().union(closer.to_set().remove(me)));
    if i == o && !pa.done {
        assert(pb == path_learn(pa, src, closer, me));
        assert(pb.cands.dom() =~= pa.cands.dom().union(closer.to_set().remove(me)));
        assert(pb.referrer.dom() =~= pb.cands.dom());
        assert(pb.cands.dom().subset_of(q2.cands.dom()));
        assert(pb.cands[src] == Cand::Succeeded);
        assert forall|p: PeerId| #[trigger] pb.referrer.contains_key(p) implies match pb.referrer[p] {
            Some(r) => q2.owner.contains_key(r) && q2.owner[r] == i && pb.cands.contains_key(r)
                && pb.cands[r] == Cand::Succeeded, None => true } by {
            if pa.referrer.contains_key(p) {
                if let Some(r) = pa.referrer[p] {
                    if r != src { assert(pb.cands[r] == pa.cands[r]); }
                }
            } else {
                assert(pb.referrer[p] == Some(src));
            }
        }
    } else {
        if i == o { assert(pb == pa); } else { assert(pb == path_outcome(pa, src, Cand::Succeeded)); }
        assert(pb.cands.dom() =~= pa.cands.dom());
        assert(pb.referrer == pa.referrer);
        assert forall|p: PeerId| #[trigger] pb.referrer.contains_key(p) implies match pb.referrer[p] {
            Some(r) => q2.owner.contains_key(r) && q2.owner[r] == i && pb.cands.contains_key(r)
                && pb.cands[r] == Cand::Succeeded, None => true } by {
            if let Some(r) = pa.referrer[p] {
                assert(pa.cands[r] == Cand::Succeeded);
                assert(r != src || !awaiting_cand(pa.cands[r]));
            }
        }
    }
}

/// A failed request to `src`: the paths stay disjoint.
proof fn lemma_failed_paths(qr: Query, src: PeerId)
    requires query_paths_ok(qr), qr.cands.contains_key(src) ==> qr.cands[src] != Cand::NotContacted,
    ensures query_paths_ok(failed(qr, src)),
{
    let q2 = failed(qr, src);
    if qr.cands.contains_key(src) && is_disjoint(qr) {
        assert forall|p: PeerId| #[trigger] q2.owner.contains_key(p) implies q2.cands.contains_key(p)
            && q2.cands[p] != Cand::NotContacted && q2.owner[p] < q2.paths.len()
            && q2.paths[q2.owner[p] as int].cands.contains_key(p) && q2.paths[q2.owner[p] as int].cands[p] != Cand::NotContacted by {
            let j = qr.owner[p] as int;
            assert(qr.paths[j].cands.contains_key(p));
            assert(q2.paths[j] == path_outcome(qr.paths[j], src, Cand::Failed));
        }
        assert forall|p: PeerId| #[trigger] q2.cands.contains_key(p) && q2.cands[p] != Cand::NotContacted
            implies q2.owner.contains_key(p) by {
            if p != src { assert(qr.cands[p] == q2.cands[p]); }
        }
        assert forall|i: int| 0 <= i < q2.paths.len() implies #[trigger] path_ok(q2, i) by {
            assert(path_ok(qr, i));
            let pa = qr.paths[i];
            let pb = q2.paths[i];
            assert(pb == path_outcome(pa, src, Cand::Failed));
            assert(pb.cands.dom() =~= pa.cands.dom());
            assert forall|p: PeerId| #[trigger] pb.referrer.contains_key(p) implies match pb.referrer[p] {
                Some(r) => q2.owner.contains_key(r) && q2.owner[r] == i && pb.cands.contains_key(r)
                    && pb.cands[r] == Cand::Succeeded, None => true } by {
                if let Some(r) = pa.referrer[p] { assert(pa.cands[r] == Cand::Succeeded); }
            }
        }
    }
}

/// One node step keeps the paths disjoint.
pub proof fn lemma_node_paths(c: Config, now: nat, s: Node, s2: Node, recv: Option<Packet>, sent: Set<Packet>, step: Step)
    requires node_struct_ok(s), node_lookup_ok(c, s), node_paths_ok(s), node_step(c, now, s, s2, recv, sent, step),
    ensures node_paths_ok(s2),
{
    assert forall|q: QueryId| #[trigger] s2.queries.contains_key(q) implies query_paths_ok(s2.queries[q]) by {
        if s.queries.contains_key(q) { assert(query_paths_ok(s.queries[q])); }
        lemma_query_paths_step(c, now, s, s2, recv, sent, step, q);
    }
}

proof fn lemma_query_paths_step(c: Config, now: nat, s: Node, s2: Node, recv: Option<Packet>, sent: Set<Packet>, step: Step,
    q: QueryId)
    requires node_struct_ok(s), node_lookup_ok(c, s), node_paths_ok(s), node_step(c, now, s, s2, recv, sent, step),
        s2.queries.contains_key(q),
    ensures query_paths_ok(s2.queries[q]),
{
    if s.queries.contains_key(q) { assert(query_paths_ok(s.queries[q])); }
    if step is RecvResponse || step is RecvMismatch || step is RequestFailed { lemma_paths_reply(c, now, s, s2, recv, sent, step, q); }
    else if step is SendPathRequest || step is Join || step is TimeoutPath { lemma_paths_path(c, now, s, s2, recv, sent, step, q); }
    else if step is FinishPath || step is Seed { lemma_paths_local(c, now, s, s2, recv, sent, step, q); }
    else { lemma_paths_rest(c, now, s, s2, recv, sent, step, q); }
}

#[verifier::spinoff_prover]
proof fn lemma_paths_reply(c: Config, now: nat, s: Node, s2: Node, recv: Option<Packet>, sent: Set<Packet>, step: Step,
    q: QueryId)
    requires node_struct_ok(s), node_lookup_ok(c, s), node_paths_ok(s), node_step(c, now, s, s2, recv, sent, step),
        s2.queries.contains_key(q), step is RecvResponse || step is RecvMismatch || step is RequestFailed,
    ensures query_paths_ok(s2.queries[q]),
{
    if s.queries.contains_key(q) { assert(query_paths_ok(s.queries[q])); }
    match step {
        Step::RecvResponse => {
            let pkt = recv.unwrap();
            let seq = pkt.rpc.seq;
            let req = s.pending[seq];
            if req.query == q {
                assert(pending_ok(s, seq));
                assert(accepted_response(s, pkt));
                assert(s2 == answered(s, pkt, now));
                assert(req.peer == pkt.src);
                let qr = s.queries[q];
                match pkt.body {
                    Body::GetValueResp { record, closer } => {
                        assert(lookup_kind(req.kind));
                        lemma_learn_paths(qr, pkt.src, closer, s.id);
                        let q1 = learn(qr, pkt.src, closer, s.id);
                        if let Some(w) = record {
                            assert(s2.queries[q] == (Query { found: q1.found.push(decode(w, now)), ..q1 }));
                            assert(query_paths_ok(q1));
                            assert(query_paths_ok(s2.queries[q])) by {
                                let q3 = s2.queries[q];
                                assert(q3.cands == q1.cands && q3.paths == q1.paths && q3.owner == q1.owner);
                                assert forall|i: int| 0 <= i < q3.paths.len() implies #[trigger] path_ok(q3, i) by {
                                    assert(path_ok(q1, i));
                                }
                            }
                        } else {
                            assert(s2.queries[q] == q1);
                        }
                    },
                    Body::GetProvidersResp { closer, .. } => {
                        assert(lookup_kind(req.kind));
                        lemma_learn_paths(qr, pkt.src, closer, s.id);
                        assert(s2.queries[q] == learn(qr, pkt.src, closer, s.id));
                    },
                    Body::FindNodeResp { closer } => {
                        assert(lookup_kind(req.kind));
                        lemma_learn_paths(qr, pkt.src, closer, s.id);
                        assert(s2.queries[q] == learn(qr, pkt.src, closer, s.id));
                    },
                    Body::PutValueResp { .. } => {
                        let q3 = s2.queries[q];
                        assert(q3 == (Query { acks: qr.acks.insert(pkt.src), ..qr }));
                        assert forall|i: int| 0 <= i < q3.paths.len() implies #[trigger] path_ok(q3, i) by {
                            assert(path_ok(qr, i));
                        }
                    },
                    _ => {},
                }
                assert(query_paths_ok(s2.queries[q]));
            }
        },
        Step::RecvMismatch => {
            let pkt = recv.unwrap();
            let req = s.pending[pkt.rpc.seq];
            if req.query == q && lookup_kind(req.kind) {
                assert(pending_ok(s, pkt.rpc.seq));
                lemma_failed_paths(s.queries[q], pkt.src);
            }
        },
        Step::RequestFailed { seq } => {
            let req = s.pending[seq];
            if req.query == q && lookup_kind(req.kind) {
                assert(pending_ok(s, seq));
                lemma_failed_paths(s.queries[q], req.peer);
            }
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_paths_path(c: Config, now: nat, s: Node, s2: Node, recv: Option<Packet>, sent: Set<Packet>, step: Step,
    q: QueryId)
    requires node_struct_ok(s), node_lookup_ok(c, s), node_paths_ok(s), node_step(c, now, s, s2, recv, sent, step),
        s2.queries.contains_key(q), step is SendPathRequest || step is Join || step is TimeoutPath,
    ensures query_paths_ok(s2.queries[q]),
{
    if s.queries.contains_key(q) { assert(query_paths_ok(s.queries[q])); }
    match step {
        Step::SendPathRequest { query, path, peer } => {
            if query == q {
                let qr = s.queries[q];
                let q2 = s2.queries[q];
                assert(!qr.owner.contains_key(peer));
                assert forall|p: PeerId| #[trigger] q2.owner.contains_key(p) implies q2.cands.contains_key(p)
                    && q2.cands[p] != Cand::NotContacted && q2.owner[p] < q2.paths.len()
                    && q2.paths[q2.owner[p] as int].cands.contains_key(p) && q2.paths[q2.owner[p] as int].cands[p] != Cand::NotContacted by {
                    if p != peer { let j = qr.owner[p] as int; assert(qr.paths[j].cands.contains_key(p)); }
                }
                assert forall|i: int| 0 <= i < q2.paths.len() implies #[trigger] path_ok(q2, i) by {
                    assert(path_ok(qr, i));
                    let pa = qr.paths[i];
                    let pb = q2.paths[i];
                    if i == path as int {
                        assert(pb.cands.dom() =~= pa.cands.dom());
                        assert forall|p: PeerId| #[trigger] pb.referrer.contains_key(p) implies match pb.referrer[p] {
                            Some(r) => q2.owner.contains_key(r) && q2.owner[r] == i && pb.cands.contains_key(r)
                                && pb.cands[r] == Cand::Succeeded, None => true } by {
                            if let Some(r) = pa.referrer[p] { assert(r != peer); }
                        }
                    } else {
                        assert forall|p: PeerId| #[trigger] pb.referrer.contains_key(p) implies match pb.referrer[p] {
                            Some(r) => q2.owner.contains_key(r) && q2.owner[r] == i && pb.cands.contains_key(r)
                                && pb.cands[r] == Cand::Succeeded, None => true } by {
                            if let Some(r) = pa.referrer[p] { assert(r != peer); }
                        }
                    }
                }
            }
        },
        Step::Join { query, path, peer } => {
            if query == q {
                let qr = s.queries[q];
                let q2 = s2.queries[q];
                assert forall|p: PeerId| #[trigger] q2.owner.contains_key(p) implies q2.cands.contains_key(p)
                    && q2.cands[p] != Cand::NotContacted && q2.owner[p] < q2.paths.len()
                    && q2.paths[q2.owner[p] as int].cands.contains_key(p) && q2.paths[q2.owner[p] as int].cands[p] != Cand::NotContacted by {
                    let j = qr.owner[p] as int;
                    assert(qr.paths[j].cands.contains_key(p));
                    if j == path as int { assert(p != peer); }
                }
                assert forall|i: int| 0 <= i < q2.paths.len() implies #[trigger] path_ok(q2, i) by {
                    assert(path_ok(qr, i));
                    let pa = qr.paths[i];
                    let pb = q2.paths[i];
                    if i == path as int {
                        assert(pb.cands.dom() =~= pa.cands.dom());
                        assert forall|p: PeerId| #[trigger] pb.referrer.contains_key(p) implies match pb.referrer[p] {
                            Some(r) => q2.owner.contains_key(r) && q2.owner[r] == i && pb.cands.contains_key(r)
                                && pb.cands[r] == Cand::Succeeded, None => true } by {
                            if let Some(r) = pa.referrer[p] { assert(r != peer); }
                        }
                    }
                }
            }
        },
        Step::TimeoutPath { query, path, peer } => {
            if query == q {
                let qr = s.queries[q];
                let q2 = s2.queries[q];
                assert forall|p: PeerId| #[trigger] q2.owner.contains_key(p) implies q2.cands.contains_key(p)
                    && q2.cands[p] != Cand::NotContacted && q2.owner[p] < q2.paths.len()
                    && q2.paths[q2.owner[p] as int].cands.contains_key(p) && q2.paths[q2.owner[p] as int].cands[p] != Cand::NotContacted by {
                    let j = qr.owner[p] as int;
                    assert(qr.paths[j].cands.contains_key(p));
                }
                assert forall|i: int| 0 <= i < q2.paths.len() implies #[trigger] path_ok(q2, i) by {
                    assert(path_ok(qr, i));
                    let pa = qr.paths[i];
                    let pb = q2.paths[i];
                    if i == path as int {
                        assert(pb.cands.dom() =~= pa.cands.dom());
                        assert forall|p: PeerId| #[trigger] pb.referrer.contains_key(p) implies match pb.referrer[p] {
                            Some(r) => q2.owner.contains_key(r) && q2.owner[r] == i && pb.cands.contains_key(r)
                                && pb.cands[r] == Cand::Succeeded, None => true } by {
                            if let Some(r) = pa.referrer[p] { assert(r != peer); }
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_paths_local(c: Config, now: nat, s: Node, s2: Node, recv: Option<Packet>, sent: Set<Packet>, step: Step,
    q: QueryId)
    requires node_struct_ok(s), node_lookup_ok(c, s), node_paths_ok(s), node_step(c, now, s, s2, recv, sent, step),
        s2.queries.contains_key(q), step is FinishPath || step is Seed,
    ensures query_paths_ok(s2.queries[q]),
{
    if s.queries.contains_key(q) { assert(query_paths_ok(s.queries[q])); }
    match step {
        Step::FinishPath { query, path } => {
            if query == q {
                let qr = s.queries[q];
                let q2 = s2.queries[q];
                assert forall|p: PeerId| #[trigger] q2.owner.contains_key(p) implies q2.cands.contains_key(p)
                    && q2.cands[p] != Cand::NotContacted && q2.owner[p] < q2.paths.len()
                    && q2.paths[q2.owner[p] as int].cands.contains_key(p) && q2.paths[q2.owner[p] as int].cands[p] != Cand::NotContacted by {
                    let j = qr.owner[p] as int;
                    assert(qr.paths[j].cands.contains_key(p));
                }
                assert forall|i: int| 0 <= i < q2.paths.len() implies #[trigger] path_ok(q2, i) by {
                    assert(path_ok(qr, i));
                }
            }
        },
        Step::Seed { query, peer } => {
            if query == q {
                let qr = s.queries[q];
                let q2 = s2.queries[q];
                assert forall|p: PeerId| #[trigger] q2.owner.contains_key(p) implies q2.cands.contains_key(p)
                    && q2.cands[p] != Cand::NotContacted && q2.owner[p] < q2.paths.len()
                    && q2.paths[q2.owner[p] as int].cands.contains_key(p) && q2.paths[q2.owner[p] as int].cands[p] != Cand::NotContacted by {
                    let j = qr.owner[p] as int;
                    assert(qr.paths[j].cands.contains_key(p));
                }
                assert forall|i: int| 0 <= i < q2.paths.len() implies #[trigger] path_ok(q2, i) by {
                    assert(path_ok(qr, i));
                    let pa = qr.paths[i];
                    let pb = q2.paths[i];
                    if !pa.done && !pa.cands.contains_key(peer) {
                        assert(pb.cands.dom() =~= pa.cands.dom().insert(peer));
                        assert(pb.referrer.dom() =~= pa.referrer.dom().insert(peer));
                        assert forall|p: PeerId| #[trigger] pb.referrer.contains_key(p) implies match pb.referrer[p] {
                            Some(r) => q2.owner.contains_key(r) && q2.owner[r] == i && pb.cands.contains_key(r)
                                && pb.cands[r] == Cand::Succeeded, None => true } by {
                            if p != peer { if let Some(r) = pa.referrer[p] { assert(r != peer); } }
                        }
                    }
                }
            }
        },
        _ => {},
    }
}

#[verifier::spinoff_prover]
proof fn lemma_paths_rest(c: Config, now: nat, s: Node, s2: Node, recv: Option<Packet>, sent: Set<Packet>, step: Step,
    q: QueryId)
    requires node_struct_ok(s), node_lookup_ok(c, s), node_paths_ok(s), node_step(c, now, s, s2, recv, sent, step),
        s2.queries.contains_key(q),
        !(step is RecvResponse || step is RecvMismatch || step is RequestFailed || step is SendPathRequest || step is Join
            || step is TimeoutPath || step is FinishPath || step is Seed),
    ensures query_paths_ok(s2.queries[q]),
{
    if s.queries.contains_key(q) { assert(query_paths_ok(s.queries[q])); }
    match step {
        Step::SendRequest { query, peer, ttl } => {
            if query == q && is_lookup(s.queries[q]) {
                let qr = s.queries[q];
                let q2 = s2.queries[q];
                assert(qr.paths.len() == 0);
                assert(qr.owner == Map::<PeerId, nat>::empty());
                assert(q2 == contact(qr, peer));
                assert(q2.owner == qr.owner && q2.paths == qr.paths);
            }
            assert(query_paths_ok(s2.queries[q])); // SendRequest
        },
        Step::Timeout { query, peer } => {
            if query == q {
                assert(s.queries[q].owner == Map::<PeerId, nat>::empty());
            }
        },
        Step::StartQuery { kind, required } => { assert(query_paths_ok(s2.queries[q])); },
        Step::Split { query, n } => {
            if query == q {
                let q2 = s2.queries[q];
                assert forall|i: int| 0 <= i < q2.paths.len() implies #[trigger] path_ok(q2, i) by {
                    assert(q2.paths[i].cands.dom() =~= Set::<PeerId>::empty());
                    assert(q2.paths[i].referrer.dom() =~= Set::<PeerId>::empty());
                }
            }
            assert(query_paths_ok(s2.queries[q])); // Split
        },
        Step::Continue { query, key } => { assert(query_paths_ok(s2.queries[q])); },
        Step::ReportPaths { query, peers } => {
            if query == q {
                let qr = s.queries[q];
                let q2 = s2.queries[q];
                assert forall|i: int| 0 <= i < q2.paths.len() implies #[trigger] path_ok(q2, i) by { assert(path_ok(qr, i)); }
            }
            assert(query_paths_ok(s2.queries[q])); // ReportPaths
        },
        Step::ReportClosest { query, peers } => {
            if query == q {
                let qr = s.queries[q];
                let q2 = s2.queries[q];
                assert forall|i: int| 0 <= i < q2.paths.len() implies #[trigger] path_ok(q2, i) by { assert(path_ok(qr, i)); }
            }
        },
        Step::EndStep { query, finish } => {
            if query == q {
                let qr = s.queries[q];
                let q2 = s2.queries[q];
                assert forall|i: int| 0 <= i < q2.paths.len() implies #[trigger] path_ok(q2, i) by { assert(path_ok(qr, i)); }
            }
            assert(query_paths_ok(s2.queries[q])); // EndStep
        },
        Step::ReportPut { query, success } => {
            if query == q {
                let qr = s.queries[q];
                let q2 = s2.queries[q];
                assert forall|i: int| 0 <= i < q2.paths.len() implies #[trigger] path_ok(q2, i) by { assert(path_ok(qr, i)); }
            }
        },
        _ => { assert(query_paths_ok(s2.queries[q])); },
    }
}

// ---------------------------------------------------------------- the distributed invariant

pub proof fn lemma_paths_init(c: Config, s: DState)
    requires init(c, s),
    ensures paths_inv(c, s),
{
    lemma_lookup_init(c, s);
    assert forall|i: int| 0 <= i < s.nodes.len() implies node_paths_ok(#[trigger] s.nodes[i]) by {
        assert(s.nodes[i] == init_node(i as nat));
    }
}

pub proof fn lemma_paths_next(c: Config, s: DState, s2: DState, ds: DStep)
    requires paths_inv(c, s), next(c, s, s2, ds),
    ensures paths_inv(c, s2),
{
    lemma_lookup_next(c, s, s2, ds);
    if let DStep::Node { p, now, step, recv, sent } = ds {
        assert(node_struct_ok(s.nodes[p as int]));
        assert(node_lookup_ok(c, s.nodes[p as int]));
        lemma_node_paths(c, now, s.nodes[p as int], s2.nodes[p as int], recv, sent, step);
        assert forall|i: int| 0 <= i < s2.nodes.len() implies node_paths_ok(#[trigger] s2.nodes[i]) by {
            if i != p { assert(s2.nodes[i] == s.nodes[i]); }
        }
    }
}

pub proof fn lemma_paths_behavior(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int)
    requires is_behavior(c, b, steps), 0 <= i < b.len(),
    ensures paths_inv(c, b[i]),
    decreases i,
{
    if i == 0 { lemma_paths_init(c, b[0]); }
    else {
        lemma_paths_behavior(c, b, steps, i - 1);
        assert(next(c, b[i - 1], b[(i - 1) + 1], steps[i - 1]));
        lemma_paths_next(c, b[i - 1], b[i], steps[i - 1]);
    }
}

// ---------------------------------------------------------------- the theorem

/// Path disjointness (S/Kademlia): a candidate of path `pi` of query `q` at node `n` was taken from the routing table
/// (no referrer) or referred by a peer that path `pi` itself contacted (it owns that request) and that answered.
pub proof fn theorem_disjoint_paths(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int, n: int, q: QueryId, pi: int,
    p: PeerId)
    requires is_behavior(c, b, steps), 0 <= i < b.len(), 0 <= n < b[i].nodes.len(),
        b[i].nodes[n].queries.contains_key(q), 0 <= pi < b[i].nodes[n].queries[q].paths.len(),
        b[i].nodes[n].queries[q].paths[pi].cands.contains_key(p),
    ensures ({
        let qr = b[i].nodes[n].queries[q];
        &&& qr.paths[pi].referrer.contains_key(p)
        &&& match qr.paths[pi].referrer[p] {
                Some(r) => qr.owner.contains_key(r) && qr.owner[r] == pi && qr.paths[pi].cands[r] == Cand::Succeeded,
                None => true,
            }
    }),
{
    lemma_paths_behavior(c, b, steps, i);
    assert(node_paths_ok(b[i].nodes[n]));
    assert(query_paths_ok(b[i].nodes[n].queries[q]));
    assert(path_ok(b[i].nodes[n].queries[q], pi));
}

} // verus!
