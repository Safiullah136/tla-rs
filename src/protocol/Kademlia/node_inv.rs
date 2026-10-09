//! [K3-5] What every state a node's log reaches satisfies (docs/ghost-log/libp2p/coupling.md §11 F3).
//!
//! The global theorems carry the node-local invariants of `binding.rs` and `lookup.rs` along a behaviour. The
//! port's instrumentation needs them at one node, for the state its ghost log replays to: a response the handler
//! delivers answers a request the node issued, and the response arms read the spec's pending requests through
//! the code's candidates. This module adds the steps of a node's requests (`step_ok`: a pending request belongs
//! to its query's current step; a request was issued at a step no later than its query's; a publication request
//! belongs to a query that no longer looks up) and proves that a log with `log_inv` replays to a state with all
//! of them (`lemma_log_node_ok`), by induction over its segments.
use vstd::prelude::*;
use super::types::*;
use super::node::*;
use super::binding::*;
use super::lookup_defs::*;
use super::lookup::*;
use super::ghost_log::*;

verus! {

/// The steps of a node's requests.
pub open spec fn step_ok(s: Node) -> bool {
    &&& forall|seq: nat| #[trigger] s.pending.contains_key(seq)
            ==> s.pending[seq].step == s.queries[s.pending[seq].query].step
    &&& forall|seq: nat| #[trigger] s.issued.contains_key(seq)
            ==> s.issued[seq].step <= s.queries[s.issued[seq].query].step
                && (!lookup_kind(s.issued[seq].kind) ==> !is_lookup(s.queries[s.issued[seq].query]))
                // [K3-5b] a publication request was issued at a step that does not look up
                && (!lookup_kind(s.issued[seq].kind)
                    ==> !is_lookup(Query { step: s.issued[seq].step, ..s.queries[s.issued[seq].query] }))
    // [fix, KAD-01] a request of its query's current step has the kind the query sends at that step
    &&& forall|seq: nat| #[trigger] s.issued.contains_key(seq) && s.issued[seq].step == s.queries[s.issued[seq].query].step
            ==> s.issued[seq].kind == step_kind(s.queries[s.issued[seq].query])
}

/// [fix, KAD-01] The kind of the requests a query sends at its current step (`request_for`'s).
pub open spec fn step_kind(qr: Query) -> RequestKind {
    match qr.kind {
        QueryKind::FindNode { key, .. } => RequestKind::FindNode { key },
        QueryKind::Get { key } => RequestKind::Get { key },
        QueryKind::GetProviders { key } => RequestKind::GetProviders { key },
        QueryKind::Put { record, .. } => if is_lookup(qr) { RequestKind::FindNode { key: record.key } }
            else { RequestKind::Put { key: record.key, value: record.value } },
    }
}

/// The node-local invariants: the structure of requests and queries (`binding.rs`), the evidence for outputs
/// (against some network: the clauses the evidence carries about the node itself), the lookup facts
/// (`lookup.rs`), and the steps of requests.
pub open spec fn node_ok(c: Config, s: Node) -> bool {
    &&& node_struct_ok(s)
    &&& exists|net: Set<Packet>| #[trigger] node_net_ok(net, s)
    &&& node_lookup_ok(c, s)
    &&& step_ok(s)
}

/// A step that keeps every issued request, keeps or drops pending ones of queries whose step it keeps, and
/// changes no query's kind, lowers no step, and makes no query look up again.
proof fn lemma_step_frame(s: Node, s2: Node)
    requires
        node_struct_ok(s), step_ok(s), s2.issued == s.issued,
        forall|q: QueryId| #[trigger] s.queries.contains_key(q) ==> s2.queries.contains_key(q)
            && s2.queries[q].kind == s.queries[q].kind && s2.queries[q].step >= s.queries[q].step
            && (!is_lookup(s.queries[q]) ==> !is_lookup(s2.queries[q])),
        forall|seq: nat| #[trigger] s2.pending.contains_key(seq) ==> s.pending.contains_key(seq)
            && s2.pending[seq] == s.pending[seq]
            && s2.queries[s.pending[seq].query].step == s.queries[s.pending[seq].query].step,
    ensures step_ok(s2),
{
    assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq)
        implies s2.pending[seq].step == s2.queries[s2.pending[seq].query].step by {
        assert(s.pending.contains_key(seq));
    }
    assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) && s2.issued[seq].step == s2.queries[s2.issued[seq].query].step
        implies s2.issued[seq].kind == step_kind(s2.queries[s2.issued[seq].query]) by { // [fix, KAD-01]
        assert(s.issued.contains_key(seq));
        assert(s.queries.contains_key(s.issued[seq].query));
    }
    assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq)
        implies s2.issued[seq].step <= s2.queries[s2.issued[seq].query].step
            && (!lookup_kind(s2.issued[seq].kind) ==> !is_lookup(s2.queries[s2.issued[seq].query]))
            && (!lookup_kind(s2.issued[seq].kind)
                ==> !is_lookup(Query { step: s2.issued[seq].step, ..s2.queries[s2.issued[seq].query] })) by {
        assert(s.issued.contains_key(seq));
        assert(s.queries.contains_key(s.issued[seq].query));
    }
}

/// One node step keeps `step_ok`.
proof fn lemma_node_steps(c: Config, now: nat, s: Node, s2: Node, recv: Option<Packet>, sent: Set<Packet>, step: Step)
    requires node_struct_ok(s), step_ok(s), node_lookup_ok(c, s), node_step(c, now, s, s2, recv, sent, step), // [K7-1] lookup facts
    ensures step_ok(s2),
{
    match step {
        Step::StartQuery { kind, required } => {
            let q = s.next_query;
            assert(!s.queries.contains_key(q));
            assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) && s2.issued[seq].step == s2.queries[s2.issued[seq].query].step
                implies s2.issued[seq].kind == step_kind(s2.queries[s2.issued[seq].query]) by { // [fix, KAD-01]
                assert(s.queries.contains_key(s.issued[seq].query));
            }
            assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq)
                implies s2.issued[seq].step <= s2.queries[s2.issued[seq].query].step
                    && (!lookup_kind(s2.issued[seq].kind) ==> !is_lookup(s2.queries[s2.issued[seq].query]))
                    && (!lookup_kind(s2.issued[seq].kind)
                        ==> !is_lookup(Query { step: s2.issued[seq].step, ..s2.queries[s2.issued[seq].query] })) by {
                assert(s.queries.contains_key(s.issued[seq].query));
            }
            assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq)
                implies s2.pending[seq].step == s2.queries[s2.pending[seq].query].step by {
                assert(s.issued.contains_key(seq));
                assert(s.queries.contains_key(s.issued[seq].query));
            }
        },
        Step::SendRequest { query, peer, ttl } => {
            let qr = s.queries[query];
            let (req, body) = request_for(s, query, peer, ttl, c, now);
            let ns = s.next_seq;
            assert(!s.issued.contains_key(ns));
            assert(!s.pending.contains_key(ns)) by { if s.pending.contains_key(ns) { assert(s.issued.contains_key(ns)); } }
            assert(lookup_kind(req.kind) == is_lookup(qr));
            assert(req.step == qr.step && req.query == query);
            let qr2 = s2.queries[query];
            assert(qr2.step == qr.step && qr2.kind == qr.kind);
            assert(req.kind == step_kind(qr)); // [fix, KAD-01]
            assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) && s2.issued[seq].step == s2.queries[s2.issued[seq].query].step
                implies s2.issued[seq].kind == step_kind(s2.queries[s2.issued[seq].query]) by {
                if seq != ns { assert(s.issued.contains_key(seq)); assert(s.queries.contains_key(s.issued[seq].query)); }
            }
            assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq)
                implies s2.pending[seq].step == s2.queries[s2.pending[seq].query].step by {
                if seq != ns { assert(s.pending.contains_key(seq)); }
            }
            assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq)
                implies s2.issued[seq].step <= s2.queries[s2.issued[seq].query].step
                    && (!lookup_kind(s2.issued[seq].kind) ==> !is_lookup(s2.queries[s2.issued[seq].query]))
                    && (!lookup_kind(s2.issued[seq].kind)
                        ==> !is_lookup(Query { step: s2.issued[seq].step, ..s2.queries[s2.issued[seq].query] })) by {
                if seq != ns { assert(s.issued.contains_key(seq)); assert(s.queries.contains_key(s.issued[seq].query)); }
            }
        },
        Step::RecvResponse => {
            let pkt = recv.unwrap();
            let q = s.pending[pkt.rpc.seq].query;
            assert(s2.queries[q].step == s.queries[q].step && s2.queries[q].kind == s.queries[q].kind);
            lemma_step_frame(s, s2);
        },
        Step::RecvMismatch => lemma_step_frame(s, s2),
        Step::RequestFailed { seq } => lemma_step_frame(s, s2),
        Step::EndStep { query, finish } => {
            assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq) implies s.pending.contains_key(seq)
                && s2.pending[seq] == s.pending[seq]
                && s2.queries[s.pending[seq].query].step == s.queries[s.pending[seq].query].step by {
                assert(s2.pending.dom().contains(seq));
            }
            lemma_step_frame(s, s2);
        },
        Step::ReportPut { query, success } => {
            assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq) implies s.pending.contains_key(seq)
                && s2.pending[seq] == s.pending[seq]
                && s2.queries[s.pending[seq].query].step == s.queries[s.pending[seq].query].step by {
                assert(s2.pending.dom().contains(seq));
            }
            lemma_step_frame(s, s2);
        },
        Step::ReportClosest { query, peers } => {
            assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq) implies s.pending.contains_key(seq)
                && s2.pending[seq] == s.pending[seq]
                && s2.queries[s.pending[seq].query].step == s.queries[s.pending[seq].query].step by {
                assert(s2.pending.dom().contains(seq));
            }
            lemma_step_frame(s, s2);
        },
        Step::Seed { query, peer } => lemma_step_frame(s, s2),
        Step::Timeout { query, peer } => lemma_step_frame(s, s2),
        // [K7-1] the continued query is not active: no pending request of it (`pending_ok`); its issued requests are
        // lookup requests (it is a node lookup) of earlier steps
        Step::Continue { query, key } => {
            assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq)
                implies s2.pending[seq].step == s2.queries[s2.pending[seq].query].step by {
                assert(pending_ok(s, seq));
            }
            // [fix, KAD-01] the continued query's requests are of earlier steps
            assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) && s2.issued[seq].step == s2.queries[s2.issued[seq].query].step
                implies s2.issued[seq].kind == step_kind(s2.queries[s2.issued[seq].query]) by {
                assert(s.issued.contains_key(seq));
                assert(s.queries.contains_key(s.issued[seq].query));
            }
            assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq)
                implies s2.issued[seq].step <= s2.queries[s2.issued[seq].query].step
                    && (!lookup_kind(s2.issued[seq].kind) ==> !is_lookup(s2.queries[s2.issued[seq].query]))
                    && (!lookup_kind(s2.issued[seq].kind)
                        ==> !is_lookup(Query { step: s2.issued[seq].step, ..s2.queries[s2.issued[seq].query] })) by {
                assert(s.issued.contains_key(seq));
                assert(s.queries.contains_key(s.issued[seq].query));
            }
        },
        // [K7-2] the disjoint-path steps keep every query's step and kind; a path's request is of the current step
        Step::SendPathRequest { query, path, peer } => {
            let qr = s.queries[query];
            let (req, body) = request_for(s, query, peer, None, c, now);
            let ns = s.next_seq;
            assert(!s.issued.contains_key(ns));
            assert(!s.pending.contains_key(ns)) by { if s.pending.contains_key(ns) { assert(s.issued.contains_key(ns)); } }
            assert(lookup_kind(req.kind) == is_lookup(qr));
            assert(req.step == qr.step && req.query == query);
            let qr2 = s2.queries[query];
            assert(qr2.step == qr.step && qr2.kind == qr.kind);
            assert(req.kind == step_kind(qr)); // [fix, KAD-01]
            assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq) && s2.issued[seq].step == s2.queries[s2.issued[seq].query].step
                implies s2.issued[seq].kind == step_kind(s2.queries[s2.issued[seq].query]) by {
                if seq != ns { assert(s.issued.contains_key(seq)); assert(s.queries.contains_key(s.issued[seq].query)); }
            }
            assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq)
                implies s2.pending[seq].step == s2.queries[s2.pending[seq].query].step by {
                if seq != ns { assert(s.pending.contains_key(seq)); }
            }
            assert forall|seq: nat| #[trigger] s2.issued.contains_key(seq)
                implies s2.issued[seq].step <= s2.queries[s2.issued[seq].query].step
                    && (!lookup_kind(s2.issued[seq].kind) ==> !is_lookup(s2.queries[s2.issued[seq].query]))
                    && (!lookup_kind(s2.issued[seq].kind)
                        ==> !is_lookup(Query { step: s2.issued[seq].step, ..s2.queries[s2.issued[seq].query] })) by {
                if seq != ns { assert(s.issued.contains_key(seq)); assert(s.queries.contains_key(s.issued[seq].query)); }
            }
        },
        Step::Split { query, n } => lemma_step_frame(s, s2),
        Step::Join { query, path, peer } => lemma_step_frame(s, s2),
        Step::TimeoutPath { query, path, peer } => lemma_step_frame(s, s2),
        Step::FinishPath { query, path } => lemma_step_frame(s, s2),
        Step::ReportPaths { query, peers } => {
            assert forall|seq: nat| #[trigger] s2.pending.contains_key(seq) implies s.pending.contains_key(seq)
                && s2.pending[seq] == s.pending[seq]
                && s2.queries[s.pending[seq].query].step == s.queries[s.pending[seq].query].step by {
                assert(s2.pending.dom().contains(seq));
            }
            lemma_step_frame(s, s2);
        },
        _ => {
            assert(s2.queries == s.queries && s2.pending == s.pending && s2.issued == s.issued);
        },
    }
}

/// One node step keeps `node_ok`.
pub proof fn lemma_node_ok_step(c: Config, now: nat, s: Node, s2: Node, recv: Option<Packet>, sent: Set<Packet>, step: Step)
    requires node_ok(c, s), node_step(c, now, s, s2, recv, sent, step),
    ensures node_ok(c, s2),
{
    let net = choose|net: Set<Packet>| #[trigger] node_net_ok(net, s);
    let net1 = match recv { Some(pkt) => net.insert(pkt), None => net };
    lemma_net_ok_frame(net, net1, s, s);
    lemma_node_binding(c, now, s, s2, recv, sent, step, net1);
    assert(node_net_ok(net1 + sent, s2));
    lemma_node_lookup(c, now, s, s2, recv, sent, step);
    lemma_node_steps(c, now, s, s2, recv, sent, step);
}

/// The `Open` of the segment that a `Close` at `j` ends: searched backwards from `k`.
proof fn lemma_find_open(log: Seq<Entry>, j: int, k: int) -> (i: int)
    requires
        wf(log), 0 <= k < j < log.len(), log[j] is Close, !(log[k] is Close),
        forall|m: int| k < m < j ==> !((#[trigger] log[m]) is Open) && !(log[m] is Close),
    ensures seg(log, i, j),
    decreases k,
{
    if log[k] is Open {
        k
    } else {
        assert(k > 0);
        assert(!(log[k - 1] is Close));
        lemma_find_open(log, j, k - 1)
    }
}

/// A prefix that ends before an `Open` keeps `log_inv`, and is fully closed.
proof fn lemma_prefix(c: Config, id: PeerId, log: Seq<Entry>, i: int)
    requires log_inv(c, id, log), 0 <= i < log.len(), log[i] is Open,
    ensures log_inv(c, id, log.take(i)), fully_closed(log.take(i)),
{
    let p = log.take(i);
    assert forall|k: int| 0 < k < p.len() implies ((#[trigger] p[k]) is Open <==> p[k - 1] is Close) by {
        assert(p[k] == log[k] && p[k - 1] == log[k - 1]);
    }
    if i > 0 { assert(log[i - 1] is Close); assert(p.last() == log[i - 1]); }
    assert forall|a: int, b: int| #[trigger] seg(p, a, b) implies seg_ok(c, id, p, a, b) by {
        assert forall|k: int| a < k < b implies !((#[trigger] log[k]) is Open) && !(log[k] is Close) by {
            assert(p[k] == log[k]);
        }
        assert(p[a] == log[a] && p[b] == log[b]);
        assert(seg(log, a, b));
        assert(p.take(a) =~= log.take(a));
        assert(p.take(b) =~= log.take(b));
        assert(p.subrange(a + 1, b) =~= log.subrange(a + 1, b));
    }
}

/// A fully closed log with `log_inv` replays to a state with the node-local invariants.
pub proof fn lemma_log_node_ok(c: Config, id: PeerId, log: Seq<Entry>)
    requires log_inv(c, id, log), fully_closed(log),
    ensures node_ok(c, replay(id, log)),
    decreases log.len(),
{
    if log.len() == 0 {
        let s = init_node(id);
        assert(node_net_ok(Set::<Packet>::empty(), s));
    } else {
        let j = log.len() - 1;
        assert(log[j] is Close);
        assert(j > 0) by { assert(log[0] is Open); }
        assert(!(log[j - 1] is Close)) by { assert(!(log[j] is Open)); }
        let i = lemma_find_open(log, j, j - 1);
        lemma_prefix(c, id, log, i);
        lemma_log_node_ok(c, id, log.take(i));
        assert(seg_ok(c, id, log, i, j));
        assert(log.take(j) =~= log.drop_last());
        if let Entry::Open { now, recv } = log[i] {
            if let Entry::Close(step) = log[j] {
                lemma_node_ok_step(c, now, replay(id, log.take(i)), replay(id, log.take(j)), recv, sends(log, i, j), step);
            }
        }
    }
}

} // verus!
