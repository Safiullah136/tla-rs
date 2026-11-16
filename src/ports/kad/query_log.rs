//! [port, K3] The queries' segments (docs/ghost-log/libp2p/coupling.md §9). Port-owned file, no upstream counterpart.
//!
//! A lookup starts with `StartQuery` and one `Seed` per peer the routing table gives it; this file turns those into
//! the log's segments, proved once for every site that starts a query.
use vstd::prelude::*;
use crate::protocol::Kademlia::types as spec;
use crate::protocol::Kademlia::node as snode;
use crate::protocol::Kademlia::routing as sr;
use crate::protocol::Kademlia::ghost_log as gl;

verus! {

broadcast use gl::lemma_local_seg_grows, gl::lemma_full_seg_grows; // [H] every segment extends the log

/// A query as `StartQuery` creates it.
pub open spec fn fresh_query(kind: spec::QueryKind, required: nat) -> spec::Query {
    spec::Query { kind, step: 0, active: true, required, acks: Set::empty(), found: Seq::empty(),
        cands: Map::empty(), referrer: Map::empty(), replies: Map::empty(), paths: Seq::empty(), owner: Map::empty() }
}

/// The log after `StartQuery { kind, required }` at `now`.
pub open spec fn start_log(id: spec::PeerId, log: Seq<gl::Entry>, kind: spec::QueryKind, required: nat, now: nat)
    -> Seq<gl::Entry>
{
    let s = gl::replay(id, log);
    gl::local_seg(log, now, seq![gl::Field::Queries(s.queries.insert(s.next_query, fresh_query(kind, required))),
        gl::Field::NextQuery(s.next_query + 1)], snode::Step::StartQuery { kind, required })
}

pub proof fn lemma_start_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, kind: spec::QueryKind, required: nat,
    now: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        match kind {
            spec::QueryKind::Put { record, targets } => spec::quorum_ok(c, targets, required)
                && snode::query_record_source(gl::replay(id, log), record),
            spec::QueryKind::FindNode { count, .. } => required == 0 && 1 <= count <= c.replication,
            _ => required == 0,
        },
    ensures ({
        let s = gl::replay(id, log);
        let l = start_log(id, log, kind, required, now);
        &&& gl::log_inv(c, id, l) && gl::fully_closed(l)
        &&& gl::replay(id, l) == (snode::Node { queries: s.queries.insert(s.next_query, fresh_query(kind, required)),
                next_query: s.next_query + 1, ..s })
    }),
{
    let s = gl::replay(id, log);
    let fs = seq![gl::Field::Queries(s.queries.insert(s.next_query, fresh_query(kind, required))),
        gl::Field::NextQuery(s.next_query + 1)];
    assert(fs.drop_last().drop_last() =~= Seq::<gl::Field>::empty());
    assert(fs.drop_last() =~= seq![fs[0]]);
    assert(gl::apply_sets(s, fs.drop_last().drop_last()) == s);
    assert(gl::apply_sets(s, fs.drop_last()) == gl::apply_set(s, fs[0]));
    assert(gl::apply_sets(s, fs) == gl::apply_set(gl::apply_set(s, fs[0]), fs[1]));
    gl::lemma_local_seg(c, id, log, now, fs, snode::Step::StartQuery { kind, required });
}

/// Query `q` after seeding peer `p`; [K7-2] every unfinished path that does not know `p` learns it too (`Seed`).
pub open spec fn seeded(qr: spec::Query, p: spec::PeerId) -> spec::Query {
    spec::Query { cands: qr.cands.insert(p, spec::Cand::NotContacted), referrer: qr.referrer.insert(p, None),
        paths: if crate::protocol::Kademlia::lookup_defs::is_disjoint(qr) { snode::seed_paths(qr.paths, p) } else { qr.paths },
        ..qr }
}

/// [K7-2] Every path of the query knows what the query knows, and none has finished (a lookup split, then seeded).
pub open spec fn paths_fresh(qr: spec::Query) -> bool {
    forall|i: int| 0 <= i < qr.paths.len() ==> #[trigger] qr.paths[i]
        == (spec::Path { cands: qr.cands, referrer: qr.referrer, done: false })
}

/// [K7-2] Seeding a fresh split lookup with peers it does not know keeps its paths fresh.
pub proof fn lemma_seeded_fresh(qr: spec::Query, ps: Seq<spec::PeerId>)
    requires paths_fresh(qr), ps.no_duplicates(), forall|i: int| 0 <= i < ps.len() ==> !qr.cands.contains_key(#[trigger] ps[i]),
    ensures paths_fresh(seeded_all(qr, ps)),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let p0 = ps.drop_last();
        assert(p0.no_duplicates()) by {
            assert forall|a: int, b: int| 0 <= a < p0.len() && 0 <= b < p0.len() && a != b implies p0[a] != p0[b] by {
                assert(p0[a] == ps[a] && p0[b] == ps[b]);
            }
        }
        assert forall|i: int| 0 <= i < p0.len() implies !qr.cands.contains_key(#[trigger] p0[i]) by { assert(p0[i] == ps[i]); }
        lemma_seeded_fresh(qr, p0);
        let q0 = seeded_all(qr, p0);
        let p = ps.last();
        lemma_seeded_all(qr, p0, p);
        assert(!p0.contains(p)) by {
            if p0.contains(p) {
                let k = choose|k: int| 0 <= k < p0.len() && p0[k] == p;
                assert(ps[k] == ps[ps.len() - 1]);
            }
        }
        assert(!q0.cands.contains_key(p)) by { assert(!qr.cands.contains_key(ps[ps.len() - 1])); }
        let q1 = seeded(q0, p);
        assert forall|i: int| 0 <= i < q1.paths.len() implies #[trigger] q1.paths[i]
            == (spec::Path { cands: q1.cands, referrer: q1.referrer, done: false }) by {
            assert(q0.paths[i] == (spec::Path { cands: q0.cands, referrer: q0.referrer, done: false }));
        }
    }
}

/// [K7-2] A lookup split into `n` disjoint paths, none knowing a peer yet.
pub open spec fn split_query(qr: spec::Query, n: nat) -> spec::Query {
    spec::Query { paths: Seq::new(n, |i: int| spec::Path { cands: Map::empty(), referrer: Map::empty(), done: false }),
        owner: Map::empty(), ..qr }
}

/// [K7-2] The log after query `q` splits into `n` paths (`Split`) at `now`.
pub open spec fn split_log(id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, n: nat, now: nat) -> Seq<gl::Entry> {
    let s = gl::replay(id, log);
    gl::local_seg(log, now, seq![gl::Field::Queries(s.queries.insert(q, split_query(s.queries[q], n)))],
        snode::Step::Split { query: q, n })
}

pub proof fn lemma_split_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, n: nat, now: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log), n >= 1,
        gl::replay(id, log).queries.contains_key(q), gl::replay(id, log).queries[q].active,
        crate::protocol::Kademlia::lookup_defs::is_lookup(gl::replay(id, log).queries[q]),
        gl::replay(id, log).queries[q].paths.len() == 0,
        gl::replay(id, log).queries[q].cands == Map::<spec::PeerId, spec::Cand>::empty(),
    ensures ({
        let s = gl::replay(id, log);
        let l = split_log(id, log, q, n, now);
        &&& gl::log_inv(c, id, l) && gl::fully_closed(l)
        &&& gl::replay(id, l) == (snode::Node { queries: s.queries.insert(q, split_query(s.queries[q], n)), ..s })
    }),
{
    let s = gl::replay(id, log);
    assert(snode::node_step(c, now, s, snode::Node { queries: s.queries.insert(q, split_query(s.queries[q], n)), ..s }, None,
        Set::<spec::Packet>::empty(), snode::Step::Split { query: q, n }));
    lemma_query_seg(c, id, log, q, split_query(s.queries[q], n), snode::Step::Split { query: q, n }, now);
}

/// [K7-2] A split lookup's paths are fresh.
pub proof fn lemma_split_fresh(qr: spec::Query, n: nat)
    requires qr.cands == Map::<spec::PeerId, spec::Cand>::empty(), qr.referrer == Map::<spec::PeerId, Option<spec::PeerId>>::empty(),
    ensures paths_fresh(split_query(qr, n)), split_query(qr, n).paths.len() == n,
{
}

/// The log after seeding query `q` with the peers `ps`, in order.
pub open spec fn seeds_log(id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, ps: Seq<spec::PeerId>, now: nat)
    -> Seq<gl::Entry>
    decreases ps.len(),
{
    if ps.len() == 0 { log } else {
        let l = seeds_log(id, log, q, ps.drop_last(), now);
        let s = gl::replay(id, l);
        gl::local_seg(l, now, seq![gl::Field::Queries(s.queries.insert(q, seeded(s.queries[q], ps.last())))],
            snode::Step::Seed { query: q, peer: ps.last() })
    }
}

/// The query after seeding the peers `ps`: each a candidate not contacted, learnt from the table.
pub open spec fn seeded_all(qr: spec::Query, ps: Seq<spec::PeerId>) -> spec::Query
    decreases ps.len(),
{
    if ps.len() == 0 { qr } else { seeded(seeded_all(qr, ps.drop_last()), ps.last()) }
}

pub proof fn lemma_seeded_all(qr: spec::Query, ps: Seq<spec::PeerId>, x: spec::PeerId)
    ensures
        seeded_all(qr, ps).cands.contains_key(x) <==> (qr.cands.contains_key(x) || ps.contains(x)),
        seeded_all(qr, ps).cands.contains_key(x) && !qr.cands.contains_key(x) ==> seeded_all(qr, ps).cands[x] == spec::Cand::NotContacted,
        seeded_all(qr, ps).kind == qr.kind && seeded_all(qr, ps).active == qr.active,
        seeded_all(qr, ps) == (spec::Query { cands: seeded_all(qr, ps).cands, referrer: seeded_all(qr, ps).referrer,
            paths: seeded_all(qr, ps).paths, ..qr }),
        seeded_all(qr, ps).paths.len() == qr.paths.len(), // [K7-2]
    decreases ps.len(),
{
    if ps.len() > 0 {
        lemma_seeded_all(qr, ps.drop_last(), x);
        if ps.drop_last().contains(x) {
            let k = choose|k: int| 0 <= k < ps.drop_last().len() && ps.drop_last()[k] == x;
            assert(ps[k] == x);
        }
        if ps.contains(x) && x != ps.last() {
            let k = choose|k: int| 0 <= k < ps.len() && ps[k] == x;
            assert(ps.drop_last()[k] == x);
        }
    }
}

/// Seeding a query, logged: every peer is in the table, not the node, and not a candidate yet.
pub proof fn lemma_seeds_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId,
    ps: Seq<spec::PeerId>, now: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        gl::replay(id, log).queries.contains_key(q), gl::replay(id, log).queries[q].active,
        ps.no_duplicates(),
        forall|i: int| 0 <= i < ps.len() ==> #[trigger] ps[i] != gl::replay(id, log).id && sr::in_table(gl::replay(id, log), ps[i])
            && !gl::replay(id, log).queries[q].cands.contains_key(ps[i]),
    ensures ({
        let s = gl::replay(id, log);
        let l = seeds_log(id, log, q, ps, now);
        &&& gl::log_inv(c, id, l) && gl::fully_closed(l) && gl::log_grows(log, l)
        &&& gl::replay(id, l) == (snode::Node { queries: s.queries.insert(q, seeded_all(s.queries[q], ps)), ..s })
        &&& crate::ports::kad::surface::inputs::quiet(log, l) // [IOMatch-in] seeding consumes no packet
    }),
    decreases ps.len(),
{
    let s = gl::replay(id, log);
    if ps.len() == 0 {
        assert(s.queries.insert(q, seeded_all(s.queries[q], ps)) =~= s.queries);
        crate::ports::kad::surface::inputs::lemma_quiet_refl(log);
    } else {
        let p0 = ps.drop_last();
        assert(p0.no_duplicates()) by {
            assert forall|a: int, b: int| 0 <= a < p0.len() && 0 <= b < p0.len() && a != b implies p0[a] != p0[b] by {
                assert(p0[a] == ps[a] && p0[b] == ps[b]);
            }
        }
        assert forall|i: int| 0 <= i < p0.len() implies #[trigger] p0[i] != s.id && sr::in_table(s, p0[i])
            && !s.queries[q].cands.contains_key(p0[i]) by {
            assert(p0[i] == ps[i]);
        }
        lemma_seeds_log(c, id, log, q, p0, now);
        let l = seeds_log(id, log, q, p0, now);
        let s1 = gl::replay(id, l);
        let p = ps.last();
        lemma_seeded_all(s.queries[q], p0, p);
        assert(!p0.contains(p)) by {
            if p0.contains(p) {
                let k = choose|k: int| 0 <= k < p0.len() && p0[k] == p;
                assert(ps[k] == ps[ps.len() - 1]);
            }
        }
        assert(ps[ps.len() - 1] == p);
        let fs = seq![gl::Field::Queries(s1.queries.insert(q, seeded(s1.queries[q], p)))];
        assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
        assert(gl::apply_sets(s1, fs.drop_last()) == s1);
        assert(gl::apply_sets(s1, fs) == gl::apply_set(s1, fs.last()));
        assert(s1.queries.contains_key(q) && s1.queries[q] == seeded_all(s.queries[q], p0));
        assert(s1.queries[q].active);
        assert(!s1.queries[q].cands.contains_key(p));
        assert(s1.table == s.table && s1.id == s.id);
        assert(sr::in_table(s1, p));
        assert(p != s1.id);
        assert(gl::apply_sets(s1, fs) == (snode::Node { queries: s1.queries.insert(q, seeded(s1.queries[q], p)), ..s1 }));
        assert(snode::node_step(c, now, s1, gl::apply_sets(s1, fs), None, Set::<spec::Packet>::empty(),
            snode::Step::Seed { query: q, peer: p }));
        gl::lemma_local_seg(c, id, l, now, fs, snode::Step::Seed { query: q, peer: p });
        assert(s1.queries.insert(q, seeded(s1.queries[q], p)) =~= s.queries.insert(q, seeded_all(s.queries[q], ps)));
        crate::ports::kad::surface::inputs::lemma_local_seg_quiet(l, now, fs, snode::Step::Seed { query: q, peer: p }); // [IOMatch-in]
        gl::lemma_local_seg_grows(l, now, fs, snode::Step::Seed { query: q, peer: p });
        crate::ports::kad::surface::inputs::lemma_quiet_trans(log, l, seeds_log(id, log, q, ps, now));
    }
}

/// Candidates `c2` are `c1` with some waited-on candidates timed out (`Query::next`).
pub open spec fn timed_out(c1: Map<spec::PeerId, spec::Cand>, c2: Map<spec::PeerId, spec::Cand>) -> bool {
    &&& c2.dom() == c1.dom()
    &&& forall|x: spec::PeerId| #[trigger] c2.contains_key(x) ==> c2[x] == c1[x]
            || (c1[x] == spec::Cand::Waiting && c2[x] == spec::Cand::Unresponsive)
}

/// The candidates that differ.
pub open spec fn changed(c1: Map<spec::PeerId, spec::Cand>, c2: Map<spec::PeerId, spec::Cand>) -> Set<spec::PeerId> {
    c1.dom().filter(|x: spec::PeerId| c2[x] != c1[x])
}

/// Timing out some of query `q`'s waited-on candidates, logged: one `Timeout` per candidate.
pub proof fn lemma_query_timeouts(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId,
    c2: Map<spec::PeerId, spec::Cand>, now: nat) -> (l: Seq<gl::Entry>)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        gl::replay(id, log).queries.contains_key(q),
        timed_out(gl::replay(id, log).queries[q].cands, c2),
        changed(gl::replay(id, log).queries[q].cands, c2).len() > 0 ==> gl::replay(id, log).queries[q].active
            && gl::replay(id, log).queries[q].paths.len() == 0, // [K7-2] no disjoint paths
    ensures
        gl::log_inv(c, id, l), gl::fully_closed(l), gl::log_grows(log, l),
        crate::ports::kad::surface::inputs::quiet(log, l), // [IOMatch-in]
        gl::replay(id, l) == (snode::Node { queries: gl::replay(id, log).queries.insert(q,
            spec::Query { cands: c2, ..gl::replay(id, log).queries[q] }), ..gl::replay(id, log) }),
    decreases changed(gl::replay(id, log).queries[q].cands, c2).len(),
{
    broadcast use crate::ports::kad::surface::inputs::group_quiet; // [IOMatch-in] what follows logs no packet consumed
    let s = gl::replay(id, log);
    let qr = s.queries[q];
    let ch = changed(qr.cands, c2);
    if ch.len() == 0 {
        assert(c2 =~= qr.cands) by {
            assert forall|x: spec::PeerId| #[trigger] c2.contains_key(x) implies c2[x] == qr.cands[x] by {
                if c2[x] != qr.cands[x] { assert(ch.contains(x)); }
            }
        }
        assert(s.queries.insert(q, spec::Query { cands: c2, ..qr }) =~= s.queries);
        assert(gl::replay(id, log) == (snode::Node { queries: s.queries.insert(q, spec::Query { cands: c2, ..qr }), ..s }));
        log
    } else {
        let x = ch.choose();
        assert(ch.contains(x));
        let q1 = spec::Query { cands: qr.cands.insert(x, spec::Cand::Unresponsive), ..qr };
        let fs = seq![gl::Field::Queries(s.queries.insert(q, q1))];
        assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
        assert(gl::apply_sets(s, fs.drop_last()) == s);
        assert(gl::apply_sets(s, fs) == gl::apply_set(s, fs.last()));
        gl::lemma_local_seg(c, id, log, now, fs, snode::Step::Timeout { query: q, peer: x });
        let l1 = gl::local_seg(log, now, fs, snode::Step::Timeout { query: q, peer: x });
        let s1 = gl::replay(id, l1);
        assert(s1.queries[q] == q1);
        assert(changed(q1.cands, c2) =~= ch.remove(x)) by {
            assert forall|y: spec::PeerId| #[trigger] changed(q1.cands, c2).contains(y) <==> ch.remove(x).contains(y) by {}
        }
        assert(timed_out(q1.cands, c2)) by {
            assert(q1.cands.dom() =~= c2.dom());
            assert forall|y: spec::PeerId| #[trigger] c2.contains_key(y) implies c2[y] == q1.cands[y]
                || (q1.cands[y] == spec::Cand::Waiting && c2[y] == spec::Cand::Unresponsive) by {
                if y == x { assert(c2[x] != qr.cands[x]); }
            }
        }
        let l = lemma_query_timeouts(c, id, l1, q, c2, now);
        assert(s1.queries.insert(q, spec::Query { cands: c2, ..s1.queries[q] }) =~= s.queries.insert(q, spec::Query { cands: c2, ..qr }));
        assert(gl::replay(id, l) == (snode::Node { queries: s.queries.insert(q, spec::Query { cands: c2, ..qr }), ..s }));
        l
    }
}

// ---------------------------------------------------------------- [K7-2] disjoint paths across `next` (coupling.md §16)

/// [K7-2] One candidate of a path across `next`: as before, timed out, joined to another path's contact (its
/// recorded outcome, or waiting for it, then perhaps timed out), or contacted by this path (`mine`, not contacted before).
pub open spec fn step_cand(a: spec::Cand, b: spec::Cand, contacted: bool, cached: spec::Cand, mine: bool) -> bool {
    b == a || (a == spec::Cand::Waiting && b == spec::Cand::Unresponsive)
    || (a == spec::Cand::NotContacted && contacted && (b == snode::joined(cached)
        || (cached == spec::Cand::Waiting && b == spec::Cand::Unresponsive)))
    || (a == spec::Cand::NotContacted && mine && !contacted && b == spec::Cand::Waiting)
}

/// [K7-2] The union view `u` counts `y` as contacted.
pub open spec fn ucontacted(u: Map<spec::PeerId, spec::Cand>, y: spec::PeerId) -> bool {
    u.contains_key(y) && u[y] != spec::Cand::NotContacted
}

/// [K7-2] A path's candidates `nc` (finished: `nd`) after `next` from `oc` (`od`), the union view before it being `u`
/// (`x`: the peer this path contacted, if any).
pub open spec fn moved(oc: Map<spec::PeerId, spec::Cand>, od: bool, nc: Map<spec::PeerId, spec::Cand>, nd: bool,
    u: Map<spec::PeerId, spec::Cand>, x: Option<spec::PeerId>) -> bool
{
    &&& nc.dom() == oc.dom()
    &&& od ==> nd && nc == oc
    &&& forall|y: spec::PeerId| #[trigger] nc.contains_key(y) ==> step_cand(oc[y], nc[y], ucontacted(u, y), u[y], x == Some(y))
}

/// [K7-2] Path `b` is path `a` after a `next` that contacted no peer for it.
pub open spec fn path_moved(u: Map<spec::PeerId, spec::Cand>, a: spec::Path, b: spec::Path) -> bool {
    moved(a.cands, a.done, b.cands, b.done, u, None) && b.referrer == a.referrer
}

/// Query `b` is query `a` after a `Query::next` that contacted no peer for it: some waited-on candidates timed out;
/// [K7-2] with disjoint paths, every path moved (the union view, the outcomes of the requests, unchanged).
pub open spec fn query_moved(a: spec::Query, b: spec::Query) -> bool {
    &&& b != a ==> a.active
    &&& if crate::protocol::Kademlia::lookup_defs::is_disjoint(a) {
            &&& b == spec::Query { paths: b.paths, ..a }
            &&& b.paths.len() == a.paths.len()
            &&& forall|i: int| 0 <= i < a.paths.len() ==> #[trigger] path_moved(a.cands, a.paths[i], b.paths[i])
        } else {
            b == spec::Query { cands: b.cands, ..a } && timed_out(a.cands, b.cands)
        }
}

pub proof fn lemma_query_moved_refl(a: spec::Query)
    ensures query_moved(a, a),
{
    assert(a.cands =~= a.cands);
    assert forall|i: int| 0 <= i < a.paths.len() implies #[trigger] path_moved(a.cands, a.paths[i], a.paths[i]) by {
        assert forall|y: spec::PeerId| #[trigger] a.paths[i].cands.contains_key(y) implies step_cand(a.paths[i].cands[y],
            a.paths[i].cands[y], ucontacted(a.cands, y), a.cands[y], None::<spec::PeerId> == Some(y)) by {}
    }
}

/// [K7-2] A local step that changes query `q` only, logged.
proof fn lemma_query_seg(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, q1: spec::Query,
    step: snode::Step, now: nat) -> (l: Seq<gl::Entry>)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        snode::node_step(c, now, gl::replay(id, log), snode::Node { queries: gl::replay(id, log).queries.insert(q, q1),
            ..gl::replay(id, log) }, None, Set::<spec::Packet>::empty(), step),
    ensures
        gl::log_inv(c, id, l), gl::fully_closed(l),
        gl::replay(id, l) == (snode::Node { queries: gl::replay(id, log).queries.insert(q, q1), ..gl::replay(id, log) }),
        l == gl::local_seg(log, now, seq![gl::Field::Queries(gl::replay(id, log).queries.insert(q, q1))], step),
{
    let s = gl::replay(id, log);
    let fs = seq![gl::Field::Queries(s.queries.insert(q, q1))];
    assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
    assert(gl::apply_sets(s, fs.drop_last()) == s);
    assert(gl::apply_sets(s, fs) == gl::apply_set(s, fs.last()));
    gl::lemma_local_seg(c, id, log, now, fs, step);
    gl::local_seg(log, now, fs, step)
}

/// [K7-2] Moving path `j` of the disjoint query `q`, logged: a `Join` per peer it reached that another path contacted
/// (and a `TimeoutPath` if it timed out waiting), a `TimeoutPath` per peer it timed out, a `FinishPath` if it finished.
pub proof fn lemma_path_moves(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, j: int,
    pb: spec::Path, now: nat) -> (l: Seq<gl::Entry>)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        gl::replay(id, log).queries.contains_key(q), gl::replay(id, log).queries[q].active,
        crate::protocol::Kademlia::lookup_defs::is_disjoint(gl::replay(id, log).queries[q]),
        0 <= j < gl::replay(id, log).queries[q].paths.len(),
        path_moved(gl::replay(id, log).queries[q].cands, gl::replay(id, log).queries[q].paths[j], pb),
    ensures
        gl::log_inv(c, id, l), gl::fully_closed(l), gl::log_grows(log, l),
        crate::ports::kad::surface::inputs::quiet(log, l), // [IOMatch-in]
        gl::replay(id, l) == (snode::Node { queries: gl::replay(id, log).queries.insert(q, spec::Query {
            paths: gl::replay(id, log).queries[q].paths.update(j, pb), ..gl::replay(id, log).queries[q] }),
            ..gl::replay(id, log) }),
    decreases changed(gl::replay(id, log).queries[q].paths[j].cands, pb.cands).len(),
{
    broadcast use crate::ports::kad::surface::inputs::group_quiet; // [IOMatch-in] what follows logs no packet consumed
    let s = gl::replay(id, log);
    let qr = s.queries[q];
    let pa = qr.paths[j];
    let u = qr.cands;
    let ch = changed(pa.cands, pb.cands);
    let target = spec::Query { paths: qr.paths.update(j, pb), ..qr };
    if ch.len() > 0 {
        let y = ch.choose();
        assert(ch.contains(y));
        assert(pb.cands.contains_key(y));
        assert(!pa.done);
        assert(step_cand(pa.cands[y], pb.cands[y], ucontacted(u, y), u[y], None::<spec::PeerId> == Some(y)));
        // the path after the steps for `y`: `y` as in `pb`
        let pa2 = spec::Path { cands: pa.cands.insert(y, pb.cands[y]), ..pa };
        let qr2 = spec::Query { paths: qr.paths.update(j, pa2), ..qr };
        let l2 = if pa.cands[y] == spec::Cand::Waiting && pb.cands[y] == spec::Cand::Unresponsive {
            let st = snode::Step::TimeoutPath { query: q, path: j as nat, peer: y };
            assert(snode::node_step(c, now, s, snode::Node { queries: s.queries.insert(q, qr2), ..s }, None,
                Set::<spec::Packet>::empty(), st));
            lemma_query_seg(c, id, log, q, qr2, st, now)
        } else {
            assert(pa.cands[y] == spec::Cand::NotContacted && ucontacted(u, y));
            let pa1 = spec::Path { cands: pa.cands.insert(y, snode::joined(u[y])), ..pa };
            let qr1 = spec::Query { paths: qr.paths.update(j, pa1), ..qr };
            let st = snode::Step::Join { query: q, path: j as nat, peer: y };
            assert(snode::node_step(c, now, s, snode::Node { queries: s.queries.insert(q, qr1), ..s }, None,
                Set::<spec::Packet>::empty(), st));
            let l1 = lemma_query_seg(c, id, log, q, qr1, st, now);
            if pb.cands[y] == snode::joined(u[y]) {
                assert(pa1 == pa2);
                l1
            } else {
                let s1 = gl::replay(id, l1);
                assert(s1.queries[q] == qr1);
                assert(u[y] == spec::Cand::Waiting && pb.cands[y] == spec::Cand::Unresponsive);
                let st2 = snode::Step::TimeoutPath { query: q, path: j as nat, peer: y };
                assert(qr1.paths[j] == pa1);
                assert(qr1.paths.update(j, pa2) =~= qr2.paths);
                assert(spec::Query { paths: qr1.paths.update(j, spec::Path { cands: pa1.cands.insert(y, spec::Cand::Unresponsive),
                    ..pa1 }), ..qr1 } == qr2) by {
                    assert(pa1.cands.insert(y, spec::Cand::Unresponsive) =~= pa2.cands);
                }
                assert(snode::node_step(c, now, s1, snode::Node { queries: s1.queries.insert(q, qr2), ..s1 }, None,
                    Set::<spec::Packet>::empty(), st2));
                let l2 = lemma_query_seg(c, id, l1, q, qr2, st2, now);
                assert(s1.queries.insert(q, qr2) =~= s.queries.insert(q, qr2));
                l2
            }
        };
        let s2 = gl::replay(id, l2);
        assert(s2 == (snode::Node { queries: s.queries.insert(q, qr2), ..s }));
        assert(s2.queries[q] == qr2);
        assert(qr2.paths[j] == pa2);
        assert(changed(pa2.cands, pb.cands) =~= ch.remove(y)) by {
            assert forall|z: spec::PeerId| #[trigger] changed(pa2.cands, pb.cands).contains(z) <==> ch.remove(y).contains(z) by {}
        }
        assert(path_moved(u, pa2, pb)) by {
            assert(pa2.cands.dom() =~= pa.cands.dom());
            assert forall|z: spec::PeerId| #[trigger] pb.cands.contains_key(z) implies step_cand(pa2.cands[z], pb.cands[z],
                ucontacted(u, z), u[z], None::<spec::PeerId> == Some(z)) by {
                if z != y { assert(step_cand(pa.cands[z], pb.cands[z], ucontacted(u, z), u[z], None::<spec::PeerId> == Some(z))); }
            }
        }
        let l = lemma_path_moves(c, id, l2, q, j, pb, now);
        assert(qr2.paths.update(j, pb) =~= qr.paths.update(j, pb));
        assert(s2.queries.insert(q, spec::Query { paths: qr2.paths.update(j, pb), ..qr2 }) =~= s.queries.insert(q, target));
        l
    } else {
        assert(pb.cands =~= pa.cands) by {
            assert forall|z: spec::PeerId| #[trigger] pb.cands.contains_key(z) implies pb.cands[z] == pa.cands[z] by {
                if pb.cands[z] != pa.cands[z] { assert(ch.contains(z)); }
            }
        }
        if pa.done != pb.done {
            let st = snode::Step::FinishPath { query: q, path: j as nat };
            assert(pb == (spec::Path { done: true, ..pa }));
            assert(snode::node_step(c, now, s, snode::Node { queries: s.queries.insert(q, target), ..s }, None,
                Set::<spec::Packet>::empty(), st));
            lemma_query_seg(c, id, log, q, target, st, now)
        } else {
            assert(pb == pa);
            assert(qr.paths.update(j, pb) =~= qr.paths);
            assert(target == qr);
            assert(s.queries.insert(q, target) =~= s.queries);
            log
        }
    }
}

/// [K7-2] Moving the paths `j..` of the disjoint query `q` to those of `b`, logged path by path.
proof fn lemma_paths_moves_from(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, b: spec::Query,
    j: int, now: nat) -> (l: Seq<gl::Entry>)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        gl::replay(id, log).queries.contains_key(q), gl::replay(id, log).queries[q].active,
        crate::protocol::Kademlia::lookup_defs::is_disjoint(gl::replay(id, log).queries[q]),
        b.paths.len() == gl::replay(id, log).queries[q].paths.len(), 0 <= j <= b.paths.len(),
        b == (spec::Query { paths: b.paths, ..gl::replay(id, log).queries[q] }),
        forall|i: int| j <= i < b.paths.len() ==> #[trigger] path_moved(gl::replay(id, log).queries[q].cands,
            gl::replay(id, log).queries[q].paths[i], b.paths[i]),
        forall|i: int| 0 <= i < j ==> #[trigger] gl::replay(id, log).queries[q].paths[i] == b.paths[i],
    ensures
        gl::log_inv(c, id, l), gl::fully_closed(l), gl::log_grows(log, l),
        crate::ports::kad::surface::inputs::quiet(log, l), // [IOMatch-in]
        gl::replay(id, l) == (snode::Node { queries: gl::replay(id, log).queries.insert(q, b), ..gl::replay(id, log) }),
    decreases b.paths.len() - j,
{
    broadcast use crate::ports::kad::surface::inputs::group_quiet; // [IOMatch-in] what follows logs no packet consumed
    let s = gl::replay(id, log);
    let qr = s.queries[q];
    if j == b.paths.len() {
        assert(b.paths =~= qr.paths);
        assert(b == qr);
        assert(s.queries.insert(q, b) =~= s.queries);
        log
    } else {
        let l1 = lemma_path_moves(c, id, log, q, j, b.paths[j], now);
        let s1 = gl::replay(id, l1);
        let qr1 = spec::Query { paths: qr.paths.update(j, b.paths[j]), ..qr };
        assert(s1.queries[q] == qr1);
        assert forall|i: int| j + 1 <= i < b.paths.len() implies #[trigger] path_moved(s1.queries[q].cands,
            s1.queries[q].paths[i], b.paths[i]) by {
            assert(path_moved(qr.cands, qr.paths[i], b.paths[i]));
        }
        assert forall|i: int| 0 <= i < j + 1 implies #[trigger] s1.queries[q].paths[i] == b.paths[i] by {
            if i < j { assert(qr.paths[i] == b.paths[i]); }
        }
        let l = lemma_paths_moves_from(c, id, l1, q, b, j + 1, now);
        assert(s1.queries.insert(q, b) =~= s.queries.insert(q, b));
        l
    }
}

/// Queries `q2` are `q1` after `QueryPool::poll` advanced them: each query moved.
pub open spec fn queries_timed_out(q1: Map<spec::QueryId, spec::Query>, q2: Map<spec::QueryId, spec::Query>) -> bool {
    &&& q2.dom() == q1.dom()
    &&& forall|m: spec::QueryId| #[trigger] q2.contains_key(m) ==> query_moved(q1[m], q2[m])
}

/// Advancing several queries, logged: one `Timeout` per timed-out candidate; [K7-2] with paths, the paths' steps.
pub proof fn lemma_timeouts(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q2: Map<spec::QueryId, spec::Query>, now: nat)
    -> (l: Seq<gl::Entry>)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        queries_timed_out(gl::replay(id, log).queries, q2),
    ensures
        gl::log_inv(c, id, l), gl::fully_closed(l), gl::log_grows(log, l),
        crate::ports::kad::surface::inputs::quiet(log, l), // [IOMatch-in]
        gl::replay(id, l) == (snode::Node { queries: q2, ..gl::replay(id, log) }),
    decreases gl::replay(id, log).queries.dom().filter(|m: spec::QueryId| q2[m] != gl::replay(id, log).queries[m]).len(),
{
    broadcast use crate::ports::kad::surface::inputs::group_quiet; // [IOMatch-in] what follows logs no packet consumed
    let s = gl::replay(id, log);
    let chq = s.queries.dom().filter(|m: spec::QueryId| q2[m] != s.queries[m]);
    if chq.len() == 0 {
        assert(q2 =~= s.queries) by {
            assert forall|m: spec::QueryId| #[trigger] q2.contains_key(m) implies q2[m] == s.queries[m] by {
                if q2[m] != s.queries[m] { assert(chq.contains(m)); }
            }
        }
        assert(gl::replay(id, log) == (snode::Node { queries: q2, ..s }));
        log
    } else {
        let m = chq.choose();
        assert(chq.contains(m));
        assert(q2.contains_key(m) && query_moved(s.queries[m], q2[m]));
        let l1 = if crate::protocol::Kademlia::lookup_defs::is_disjoint(s.queries[m]) {
            lemma_paths_moves_from(c, id, log, m, q2[m], 0, now)
        } else {
            if changed(s.queries[m].cands, q2[m].cands).len() > 0 {
                assert(q2[m] != s.queries[m]);
            }
            lemma_query_timeouts(c, id, log, m, q2[m].cands, now)
        };
        let s1 = gl::replay(id, l1);
        assert(s1 == (snode::Node { queries: s.queries.insert(m, q2[m]), ..s }));
        assert(s1.queries[m] == q2[m]);
        assert(s1.queries.dom().filter(|m2: spec::QueryId| q2[m2] != s1.queries[m2]) =~= chq.remove(m));
        assert(queries_timed_out(s1.queries, q2)) by {
            assert(q2.dom() =~= s1.queries.dom());
            assert forall|m2: spec::QueryId| #[trigger] q2.contains_key(m2) implies query_moved(s1.queries[m2], q2[m2]) by {
                if m2 == m {
                    lemma_query_moved_refl(q2[m]);
                } else {
                    assert(s1.queries[m2] == s.queries[m2]);
                }
            }
        }
        let l = lemma_timeouts(c, id, l1, q2, now);
        assert(gl::replay(id, l) == (snode::Node { queries: q2, ..s }));
        l
    }
}

/// Applying four field updates in order.
pub proof fn lemma_apply4(s: snode::Node, f0: gl::Field, f1: gl::Field, f2: gl::Field, f3: gl::Field)
    ensures gl::apply_sets(s, seq![f0, f1, f2, f3]) == gl::apply_set(gl::apply_set(gl::apply_set(gl::apply_set(s, f0), f1), f2), f3),
{
    let fs = seq![f0, f1, f2, f3];
    assert(fs.drop_last() =~= seq![f0, f1, f2]);
    assert(fs.drop_last().drop_last() =~= seq![f0, f1]);
    assert(fs.drop_last().drop_last().drop_last() =~= seq![f0]);
    assert(fs.drop_last().drop_last().drop_last().drop_last() =~= Seq::<gl::Field>::empty());
    assert(gl::apply_sets(s, fs.drop_last().drop_last().drop_last().drop_last()) == s);
    assert(gl::apply_sets(s, fs.drop_last().drop_last().drop_last()) == gl::apply_set(s, f0));
    assert(gl::apply_sets(s, fs.drop_last().drop_last()) == gl::apply_set(gl::apply_set(s, f0), f1));
    assert(gl::apply_sets(s, fs.drop_last()) == gl::apply_set(gl::apply_set(gl::apply_set(s, f0), f1), f2));
}

/// The node after `SendRequest { query: q, peer, ttl }`.
pub open spec fn after_send(c: spec::Config, s: snode::Node, q: spec::QueryId, peer: spec::PeerId, ttl: Option<nat>, now: nat)
    -> snode::Node
{
    let req = snode::request_for(s, q, peer, ttl, c, now).0;
    snode::Node {
        pending: s.pending.insert(s.next_seq, req),
        issued: s.issued.insert(s.next_seq, req),
        next_seq: s.next_seq + 1,
        queries: if crate::protocol::Kademlia::lookup_defs::is_lookup(s.queries[q]) {
                s.queries.insert(q, crate::protocol::Kademlia::lookup_defs::contact(s.queries[q], peer))
            } else { s.queries },
        ..s
    }
}

/// The log after `SendRequest { query: q, peer, ttl }` at `now`: the request is pending and issued, and its packet
/// is sent.
pub open spec fn send_request_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId,
    peer: spec::PeerId, ttl: Option<nat>, now: nat) -> Seq<gl::Entry>
{
    let s = gl::replay(id, log);
    let s2 = after_send(c, s, q, peer, ttl, now);
    let body = snode::request_for(s, q, peer, ttl, c, now).1;
    gl::full_seg(log, now, None, seq![gl::Field::Pending(s2.pending), gl::Field::Issued(s2.issued),
        gl::Field::NextSeq(s2.next_seq), gl::Field::Queries(s2.queries)],
        seq![snode::request(s, peer, body, now)], snode::Step::SendRequest { query: q, peer, ttl })
}

pub proof fn lemma_send_request_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId,
    peer: spec::PeerId, ttl: Option<nat>, now: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        snode::send_request_ok(c, now, gl::replay(id, log), q, peer, ttl),
    ensures
        gl::log_inv(c, id, send_request_log(c, id, log, q, peer, ttl, now)),
        gl::fully_closed(send_request_log(c, id, log, q, peer, ttl, now)),
        gl::replay(id, send_request_log(c, id, log, q, peer, ttl, now)) == after_send(c, gl::replay(id, log), q, peer, ttl, now),
{
    let s = gl::replay(id, log);
    let s2 = after_send(c, s, q, peer, ttl, now);
    let body = snode::request_for(s, q, peer, ttl, c, now).1;
    let fs = seq![gl::Field::Pending(s2.pending), gl::Field::Issued(s2.issued), gl::Field::NextSeq(s2.next_seq),
        gl::Field::Queries(s2.queries)];
    lemma_apply4(s, fs[0], fs[1], fs[2], fs[3]);
    assert(fs =~= seq![fs[0], fs[1], fs[2], fs[3]]);
    assert(gl::apply_sets(s, fs) == s2);
    let ps = seq![snode::request(s, peer, body, now)];
    assert(ps.to_set() =~= set![ps[0]]);
    gl::lemma_full_seg(c, id, log, now, None, fs, ps, snode::Step::SendRequest { query: q, peer, ttl });
}

/// [K7-2] The node after path `path` of lookup `q` contacts `peer` (`SendPathRequest`): the request is pending and
/// issued, the union view and the path wait for the peer, the path owns it.
pub open spec fn after_path_send(c: spec::Config, s: snode::Node, q: spec::QueryId, path: nat, peer: spec::PeerId, now: nat)
    -> snode::Node
{
    let req = snode::request_for(s, q, peer, None, c, now).0;
    let qr = s.queries[q];
    snode::Node {
        pending: s.pending.insert(s.next_seq, req),
        issued: s.issued.insert(s.next_seq, req),
        next_seq: s.next_seq + 1,
        queries: s.queries.insert(q, spec::Query {
            cands: qr.cands.insert(peer, spec::Cand::Waiting),
            paths: qr.paths.update(path as int, spec::Path {
                cands: qr.paths[path as int].cands.insert(peer, spec::Cand::Waiting), ..qr.paths[path as int] }),
            owner: qr.owner.insert(peer, path), ..qr }),
        ..s
    }
}

/// [K7-2] The log after `SendPathRequest { query: q, path, peer }` at `now`.
pub open spec fn send_path_request_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, path: nat,
    peer: spec::PeerId, now: nat) -> Seq<gl::Entry>
{
    let s = gl::replay(id, log);
    let s2 = after_path_send(c, s, q, path, peer, now);
    let body = snode::request_for(s, q, peer, None, c, now).1;
    gl::full_seg(log, now, None, seq![gl::Field::Pending(s2.pending), gl::Field::Issued(s2.issued),
        gl::Field::NextSeq(s2.next_seq), gl::Field::Queries(s2.queries)],
        seq![snode::request(s, peer, body, now)], snode::Step::SendPathRequest { query: q, path, peer })
}

pub proof fn lemma_send_path_request_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, path: nat,
    peer: spec::PeerId, now: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        ({
            let qr = gl::replay(id, log).queries[q];
            &&& gl::replay(id, log).queries.contains_key(q) && qr.active
            &&& crate::protocol::Kademlia::lookup_defs::is_lookup(qr) && crate::protocol::Kademlia::lookup_defs::is_disjoint(qr)
            &&& path < qr.paths.len() && !qr.paths[path as int].done
            &&& qr.paths[path as int].cands.contains_key(peer) && qr.paths[path as int].cands[peer] == spec::Cand::NotContacted
            &&& qr.cands.contains_key(peer) && qr.cands[peer] == spec::Cand::NotContacted
        }),
    ensures
        gl::log_inv(c, id, send_path_request_log(c, id, log, q, path, peer, now)),
        gl::fully_closed(send_path_request_log(c, id, log, q, path, peer, now)),
        gl::replay(id, send_path_request_log(c, id, log, q, path, peer, now)) == after_path_send(c, gl::replay(id, log), q, path, peer, now),
{
    let s = gl::replay(id, log);
    let s2 = after_path_send(c, s, q, path, peer, now);
    let body = snode::request_for(s, q, peer, None, c, now).1;
    let fs = seq![gl::Field::Pending(s2.pending), gl::Field::Issued(s2.issued), gl::Field::NextSeq(s2.next_seq),
        gl::Field::Queries(s2.queries)];
    lemma_apply4(s, fs[0], fs[1], fs[2], fs[3]);
    assert(fs =~= seq![fs[0], fs[1], fs[2], fs[3]]);
    assert(gl::apply_sets(s, fs) == s2);
    let ps = seq![snode::request(s, peer, body, now)];
    assert(ps.to_set() =~= set![ps[0]]);
    gl::lemma_full_seg(c, id, log, now, None, fs, ps, snode::Step::SendPathRequest { query: q, path, peer });
}

/// The log after `SendAddProvider { peer, key, addrs }` at `now`: the node announces itself as a provider for `key`
/// at the addresses `addrs`.
pub open spec fn send_add_provider_log(id: spec::PeerId, log: Seq<gl::Entry>, peer: spec::PeerId, key: spec::Key,
    addrs: Set<spec::Addr>, now: nat) -> Seq<gl::Entry>
{
    let s = gl::replay(id, log);
    gl::full_seg(log, now, None, seq![gl::Field::NextSeq(s.next_seq + 1)],
        seq![snode::request(s, peer, spec::Body::AddProvider { key, provider: s.id, addrs }, now)],
        snode::Step::SendAddProvider { peer, key, addrs })
}

pub proof fn lemma_send_add_provider_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, peer: spec::PeerId,
    key: spec::Key, addrs: Set<spec::Addr>, now: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        gl::replay(id, log).provided.contains_key(key),
    ensures
        gl::log_inv(c, id, send_add_provider_log(id, log, peer, key, addrs, now)),
        gl::fully_closed(send_add_provider_log(id, log, peer, key, addrs, now)),
        gl::replay(id, send_add_provider_log(id, log, peer, key, addrs, now))
            == (snode::Node { next_seq: gl::replay(id, log).next_seq + 1, ..gl::replay(id, log) }),
{
    let s = gl::replay(id, log);
    let fs = seq![gl::Field::NextSeq(s.next_seq + 1)];
    assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
    assert(gl::apply_sets(s, fs.drop_last()) == s);
    assert(gl::apply_sets(s, fs) == gl::apply_set(s, fs.last()));
    let pkt = snode::request(s, peer, spec::Body::AddProvider { key, provider: s.id, addrs }, now);
    let ps = seq![pkt];
    assert(ps.to_set() =~= set![ps[0]]);
    gl::lemma_full_seg(c, id, log, now, None, fs, seq![pkt], snode::Step::SendAddProvider { peer, key, addrs });
}

/// The log after query `q` ends its step (`EndStep { finish }`) at `now`: `finish` ends the query.
pub open spec fn end_step_log(id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, finish: bool, now: nat) -> Seq<gl::Entry> {
    let s = gl::replay(id, log);
    let qr = s.queries[q];
    gl::local_seg(log, now, seq![gl::Field::Pending(snode::cancel(s.pending, q)),
        gl::Field::Queries(s.queries.insert(q, if finish { spec::Query { active: false, ..qr } } else { spec::Query { step: qr.step + 1, ..qr } }))],
        snode::Step::EndStep { query: q, finish })
}

pub proof fn lemma_end_step_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, finish: bool, now: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        gl::replay(id, log).queries.contains_key(q), gl::replay(id, log).queries[q].active,
    ensures ({
        let s = gl::replay(id, log);
        let qr = s.queries[q];
        let l = end_step_log(id, log, q, finish, now);
        &&& gl::log_inv(c, id, l) && gl::fully_closed(l)
        &&& gl::replay(id, l) == (snode::Node { pending: snode::cancel(s.pending, q),
                queries: s.queries.insert(q, if finish { spec::Query { active: false, ..qr } } else { spec::Query { step: qr.step + 1, ..qr } }),
                ..s })
    }),
{
    let s = gl::replay(id, log);
    let qr = s.queries[q];
    let fs = seq![gl::Field::Pending(snode::cancel(s.pending, q)),
        gl::Field::Queries(s.queries.insert(q, if finish { spec::Query { active: false, ..qr } } else { spec::Query { step: qr.step + 1, ..qr } }))];
    assert(fs.drop_last().drop_last() =~= Seq::<gl::Field>::empty());
    assert(fs.drop_last() =~= seq![fs[0]]);
    assert(gl::apply_sets(s, fs.drop_last().drop_last()) == s);
    assert(gl::apply_sets(s, fs.drop_last()) == gl::apply_set(s, fs[0]));
    assert(gl::apply_sets(s, fs) == gl::apply_set(gl::apply_set(s, fs[0]), fs[1]));
    gl::lemma_local_seg(c, id, log, now, fs, snode::Step::EndStep { query: q, finish });
}

/// [K7-1] Query `qr` continued for `key` (`Continue`): a node lookup one step later, active, without candidates.
pub open spec fn continued_query(qr: spec::Query, key: spec::Key) -> spec::Query {
    spec::Query { kind: spec::QueryKind::FindNode { key, count: crate::protocol::Kademlia::lookup_defs::find_count(qr) },
        step: qr.step + 1, active: true, required: qr.required, acks: Set::empty(), found: Seq::empty(),
        cands: Map::empty(), referrer: Map::empty(), replies: Map::empty(), paths: Seq::empty(), owner: Map::empty() }
}

/// [K7-1] The log after the ended node lookup `q` continues for `key` (`Continue`) at `now`.
pub open spec fn continue_log(id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, key: spec::Key, now: nat) -> Seq<gl::Entry> {
    let s = gl::replay(id, log);
    gl::local_seg(log, now, seq![gl::Field::Queries(s.queries.insert(q, continued_query(s.queries[q], key)))],
        snode::Step::Continue { query: q, key })
}

pub proof fn lemma_continue_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, key: spec::Key, now: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        gl::replay(id, log).queries.contains_key(q), !gl::replay(id, log).queries[q].active,
        gl::replay(id, log).queries[q].kind is FindNode, !snode::reported(gl::replay(id, log), q),
    ensures ({
        let s = gl::replay(id, log);
        let l = continue_log(id, log, q, key, now);
        &&& gl::log_inv(c, id, l) && gl::fully_closed(l)
        &&& gl::replay(id, l) == (snode::Node { queries: s.queries.insert(q, continued_query(s.queries[q], key)), ..s })
    }),
{
    let s = gl::replay(id, log);
    let fs = seq![gl::Field::Queries(s.queries.insert(q, continued_query(s.queries[q], key)))];
    assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
    assert(gl::apply_sets(s, fs.drop_last()) == s);
    assert(gl::apply_sets(s, fs) == gl::apply_set(s, fs[0]));
    gl::lemma_local_seg(c, id, log, now, fs, snode::Step::Continue { query: q, key });
}

/// The log after lookup `q` reports its closest peers `ps` (`ReportClosest`) at `now`.
pub open spec fn report_closest_log(id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, ps: Set<spec::PeerId>, now: nat)
    -> Seq<gl::Entry>
{
    let s = gl::replay(id, log);
    gl::local_seg(log, now, seq![gl::Field::Pending(snode::cancel(s.pending, q)),
        gl::Field::Queries(s.queries.insert(q, spec::Query { active: false, ..s.queries[q] })),
        gl::Field::Outputs(s.outputs.push(spec::Output::Closest { query: q, peers: ps }))],
        snode::Step::ReportClosest { query: q, peers: ps })
}

pub proof fn lemma_report_closest_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId,
    ps: Set<spec::PeerId>, now: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        ({
            let qr = gl::replay(id, log).queries[q];
            &&& gl::replay(id, log).queries.contains_key(q) && qr.active && qr.kind is FindNode && qr.paths.len() == 0 // [K7-2]
            &&& crate::protocol::Kademlia::lookup_defs::ready(qr.cands, crate::protocol::Kademlia::lookup_defs::find_count(qr),
                    crate::protocol::Kademlia::lookup_defs::target_key(qr))
            &&& crate::protocol::Kademlia::lookup_defs::closest_set(qr.cands, crate::protocol::Kademlia::lookup_defs::find_count(qr),
                    crate::protocol::Kademlia::lookup_defs::target_key(qr), ps)
        }),
    ensures ({
        let s = gl::replay(id, log);
        let l = report_closest_log(id, log, q, ps, now);
        &&& gl::log_inv(c, id, l) && gl::fully_closed(l)
        &&& gl::replay(id, l) == (snode::Node { pending: snode::cancel(s.pending, q),
                queries: s.queries.insert(q, spec::Query { active: false, ..s.queries[q] }),
                outputs: s.outputs.push(spec::Output::Closest { query: q, peers: ps }), ..s })
    }),
{
    let s = gl::replay(id, log);
    let fs = seq![gl::Field::Pending(snode::cancel(s.pending, q)),
        gl::Field::Queries(s.queries.insert(q, spec::Query { active: false, ..s.queries[q] })),
        gl::Field::Outputs(s.outputs.push(spec::Output::Closest { query: q, peers: ps }))];
    assert(fs.drop_last().drop_last().drop_last() =~= Seq::<gl::Field>::empty());
    assert(fs.drop_last().drop_last() =~= seq![fs[0]]);
    assert(fs.drop_last() =~= seq![fs[0], fs[1]]);
    assert(gl::apply_sets(s, fs.drop_last().drop_last().drop_last()) == s);
    assert(gl::apply_sets(s, fs.drop_last().drop_last()) == gl::apply_set(s, fs[0]));
    assert(gl::apply_sets(s, fs.drop_last()) == gl::apply_set(gl::apply_set(s, fs[0]), fs[1]));
    assert(gl::apply_sets(s, fs) == gl::apply_set(gl::apply_set(gl::apply_set(s, fs[0]), fs[1]), fs[2]));
    gl::lemma_local_seg(c, id, log, now, fs, snode::Step::ReportClosest { query: q, peers: ps });
}

/// [K7-2] The log after the disjoint node lookup `q` reports the union of its paths' results `ps` (`ReportPaths`).
pub open spec fn report_paths_log(id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, ps: Set<spec::PeerId>, now: nat)
    -> Seq<gl::Entry>
{
    let s = gl::replay(id, log);
    gl::local_seg(log, now, seq![gl::Field::Pending(snode::cancel(s.pending, q)),
        gl::Field::Queries(s.queries.insert(q, spec::Query { active: false, ..s.queries[q] })),
        gl::Field::Outputs(s.outputs.push(spec::Output::Closest { query: q, peers: ps }))],
        snode::Step::ReportPaths { query: q, peers: ps })
}

pub proof fn lemma_report_paths_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId,
    ps: Set<spec::PeerId>, now: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        ({
            let qr = gl::replay(id, log).queries[q];
            &&& gl::replay(id, log).queries.contains_key(q) && qr.active && qr.kind is FindNode
            &&& crate::protocol::Kademlia::lookup_defs::is_disjoint(qr)
            &&& forall|i: int| 0 <= i < qr.paths.len() ==> crate::protocol::Kademlia::lookup_defs::ready(#[trigger] qr.paths[i].cands,
                    crate::protocol::Kademlia::lookup_defs::find_count(qr), crate::protocol::Kademlia::lookup_defs::target_key(qr))
            &&& crate::protocol::Kademlia::lookup_defs::paths_result(qr, crate::protocol::Kademlia::lookup_defs::find_count(qr),
                    crate::protocol::Kademlia::lookup_defs::target_key(qr), ps)
        }),
    ensures ({
        let s = gl::replay(id, log);
        let l = report_paths_log(id, log, q, ps, now);
        &&& gl::log_inv(c, id, l) && gl::fully_closed(l)
        &&& gl::replay(id, l) == (snode::Node { pending: snode::cancel(s.pending, q),
                queries: s.queries.insert(q, spec::Query { active: false, ..s.queries[q] }),
                outputs: s.outputs.push(spec::Output::Closest { query: q, peers: ps }), ..s })
    }),
{
    let s = gl::replay(id, log);
    let fs = seq![gl::Field::Pending(snode::cancel(s.pending, q)),
        gl::Field::Queries(s.queries.insert(q, spec::Query { active: false, ..s.queries[q] })),
        gl::Field::Outputs(s.outputs.push(spec::Output::Closest { query: q, peers: ps }))];
    assert(fs.drop_last().drop_last().drop_last() =~= Seq::<gl::Field>::empty());
    assert(fs.drop_last().drop_last() =~= seq![fs[0]]);
    assert(fs.drop_last() =~= seq![fs[0], fs[1]]);
    assert(gl::apply_sets(s, fs.drop_last().drop_last().drop_last()) == s);
    assert(gl::apply_sets(s, fs.drop_last().drop_last()) == gl::apply_set(s, fs[0]));
    assert(gl::apply_sets(s, fs.drop_last()) == gl::apply_set(gl::apply_set(s, fs[0]), fs[1]));
    assert(gl::apply_sets(s, fs) == gl::apply_set(gl::apply_set(gl::apply_set(s, fs[0]), fs[1]), fs[2]));
    gl::lemma_local_seg(c, id, log, now, fs, snode::Step::ReportPaths { query: q, peers: ps });
}

/// The output `ReportPut` adds for query `qr`.
pub open spec fn put_output(q: spec::QueryId, qr: spec::Query, success: bool) -> spec::Output {
    match qr.kind {
        spec::QueryKind::Put { record, .. } => if success {
            spec::Output::PutOk { query: q, key: record.key, value: record.value, required: qr.required, acks: qr.acks }
        } else {
            spec::Output::PutErr { query: q, key: record.key, value: record.value, required: qr.required, acks: qr.acks }
        },
        _ => arbitrary(),
    }
}

/// The log after publication `q` reports its outcome (`ReportPut { success }`) at `now`.
pub open spec fn report_put_log(id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, success: bool, now: nat) -> Seq<gl::Entry> {
    let s = gl::replay(id, log);
    gl::local_seg(log, now, seq![gl::Field::Pending(snode::cancel(s.pending, q)),
        gl::Field::Queries(s.queries.insert(q, spec::Query { active: false, ..s.queries[q] })),
        gl::Field::Outputs(s.outputs.push(put_output(q, s.queries[q], success)))],
        snode::Step::ReportPut { query: q, success })
}

pub proof fn lemma_report_put_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, success: bool,
    now: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        gl::replay(id, log).queries.contains_key(q), gl::replay(id, log).queries[q].active,
        gl::replay(id, log).queries[q].kind is Put,
        success == (gl::replay(id, log).queries[q].acks.len() >= gl::replay(id, log).queries[q].required),
    ensures ({
        let s = gl::replay(id, log);
        let l = report_put_log(id, log, q, success, now);
        &&& gl::log_inv(c, id, l) && gl::fully_closed(l)
        &&& gl::replay(id, l) == (snode::Node { pending: snode::cancel(s.pending, q),
                queries: s.queries.insert(q, spec::Query { active: false, ..s.queries[q] }),
                outputs: s.outputs.push(put_output(q, s.queries[q], success)), ..s })
    }),
{
    let s = gl::replay(id, log);
    let fs = seq![gl::Field::Pending(snode::cancel(s.pending, q)),
        gl::Field::Queries(s.queries.insert(q, spec::Query { active: false, ..s.queries[q] })),
        gl::Field::Outputs(s.outputs.push(put_output(q, s.queries[q], success)))];
    assert(fs.drop_last().drop_last().drop_last() =~= Seq::<gl::Field>::empty());
    assert(fs.drop_last().drop_last() =~= seq![fs[0]]);
    assert(fs.drop_last() =~= seq![fs[0], fs[1]]);
    assert(gl::apply_sets(s, fs.drop_last().drop_last().drop_last()) == s);
    assert(gl::apply_sets(s, fs.drop_last().drop_last()) == gl::apply_set(s, fs[0]));
    assert(gl::apply_sets(s, fs.drop_last()) == gl::apply_set(gl::apply_set(s, fs[0]), fs[1]));
    assert(gl::apply_sets(s, fs) == gl::apply_set(gl::apply_set(gl::apply_set(s, fs[0]), fs[1]), fs[2]));
    gl::lemma_local_seg(c, id, log, now, fs, snode::Step::ReportPut { query: q, success });
}

/// The log after a lookup `q` for `key` reports the node's own record for it (`ReportLocal`) at `now`.
pub open spec fn local_hit_log(id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, key: spec::Key, now: nat)
    -> Seq<gl::Entry>
{
    let s = gl::replay(id, log);
    gl::local_seg(log, now, seq![gl::Field::Outputs(s.outputs.push(spec::Output::FoundLocal { query: q, record: s.store[key] }))],
        snode::Step::ReportLocal { query: q })
}

pub proof fn lemma_local_hit_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, key: spec::Key,
    now: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        gl::replay(id, log).queries.contains_key(q), gl::replay(id, log).queries[q].active,
        gl::replay(id, log).queries[q].kind == (spec::QueryKind::Get { key }),
        gl::replay(id, log).store.contains_key(key), spec::live(gl::replay(id, log).store[key].expires, now),
    ensures ({
        let s = gl::replay(id, log);
        let l = local_hit_log(id, log, q, key, now);
        &&& gl::log_inv(c, id, l) && gl::fully_closed(l)
        &&& gl::replay(id, l) == (snode::Node {
                outputs: s.outputs.push(spec::Output::FoundLocal { query: q, record: s.store[key] }), ..s })
    }),
{
    let s = gl::replay(id, log);
    let fs = seq![gl::Field::Outputs(s.outputs.push(spec::Output::FoundLocal { query: q, record: s.store[key] }))];
    assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
    assert(gl::apply_sets(s, fs.drop_last()) == s);
    assert(gl::apply_sets(s, fs) == gl::apply_set(s, fs.last()));
    gl::lemma_local_seg(c, id, log, now, fs, snode::Step::ReportLocal { query: q });
}

/// The log after a provider lookup `q` for `key` reports providers the node keeps (`ReportLocalProviders`).
pub open spec fn local_providers_log(id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId, ps: Set<spec::PeerId>,
    now: nat) -> Seq<gl::Entry>
{
    let s = gl::replay(id, log);
    gl::local_seg(log, now, seq![gl::Field::Outputs(s.outputs.push(spec::Output::ProvidersLocal { query: q, providers: ps }))],
        snode::Step::ReportLocalProviders { query: q, providers: ps })
}

pub proof fn lemma_local_providers_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, q: spec::QueryId,
    key: spec::Key, ps: Set<spec::PeerId>, now: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        gl::replay(id, log).queries.contains_key(q), gl::replay(id, log).queries[q].active,
        gl::replay(id, log).queries[q].kind == (spec::QueryKind::GetProviders { key }),
        forall|p: spec::PeerId| #[trigger] ps.contains(p) ==> gl::replay(id, log).providers.contains_key((key, p)),
    ensures ({
        let s = gl::replay(id, log);
        let l = local_providers_log(id, log, q, ps, now);
        &&& gl::log_inv(c, id, l) && gl::fully_closed(l)
        &&& gl::replay(id, l) == (snode::Node {
                outputs: s.outputs.push(spec::Output::ProvidersLocal { query: q, providers: ps }), ..s })
    }),
{
    let s = gl::replay(id, log);
    let fs = seq![gl::Field::Outputs(s.outputs.push(spec::Output::ProvidersLocal { query: q, providers: ps }))];
    assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
    assert(gl::apply_sets(s, fs.drop_last()) == s);
    assert(gl::apply_sets(s, fs) == gl::apply_set(s, fs.last()));
    gl::lemma_local_seg(c, id, log, now, fs, snode::Step::ReportLocalProviders { query: q, providers: ps });
}

/// The log after the node drops provider `peer`'s entry for `key`, expired at `now` (`ExpireProvider`).
pub open spec fn expire_provider_log(id: spec::PeerId, log: Seq<gl::Entry>, key: spec::Key, peer: spec::PeerId, now: nat)
    -> Seq<gl::Entry>
{
    let s = gl::replay(id, log);
    gl::local_seg(log, now, seq![gl::Field::Providers(s.providers.remove((key, peer)))], snode::Step::ExpireProvider { key, peer })
}

pub proof fn lemma_expire_provider_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, key: spec::Key,
    peer: spec::PeerId, now: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        gl::replay(id, log).providers.contains_key((key, peer)), !spec::live(gl::replay(id, log).providers[(key, peer)].expires, now),
    ensures ({
        let s = gl::replay(id, log);
        let l = expire_provider_log(id, log, key, peer, now);
        &&& gl::log_inv(c, id, l) && gl::fully_closed(l)
        &&& gl::replay(id, l) == (snode::Node { providers: s.providers.remove((key, peer)), ..s })
    }),
{
    let s = gl::replay(id, log);
    let fs = seq![gl::Field::Providers(s.providers.remove((key, peer)))];
    assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
    assert(gl::apply_sets(s, fs.drop_last()) == s);
    assert(gl::apply_sets(s, fs) == gl::apply_set(s, fs.last()));
    gl::lemma_local_seg(c, id, log, now, fs, snode::Step::ExpireProvider { key, peer });
}

/// The log after the node drops its record for `key`, expired at `now` (`Expire`).
pub open spec fn expire_log(id: spec::PeerId, log: Seq<gl::Entry>, key: spec::Key, now: nat) -> Seq<gl::Entry> {
    let s = gl::replay(id, log);
    gl::local_seg(log, now, seq![gl::Field::Store(s.store.remove(key))], snode::Step::Expire { key })
}

pub proof fn lemma_expire_log(c: spec::Config, id: spec::PeerId, log: Seq<gl::Entry>, key: spec::Key, now: nat)
    requires
        gl::log_inv(c, id, log), gl::fully_closed(log),
        gl::replay(id, log).store.contains_key(key), !spec::live(gl::replay(id, log).store[key].expires, now),
    ensures ({
        let s = gl::replay(id, log);
        let l = expire_log(id, log, key, now);
        &&& gl::log_inv(c, id, l) && gl::fully_closed(l)
        &&& gl::replay(id, l) == (snode::Node { store: s.store.remove(key), ..s })
    }),
{
    let s = gl::replay(id, log);
    let fs = seq![gl::Field::Store(s.store.remove(key))];
    assert(fs.drop_last() =~= Seq::<gl::Field>::empty());
    assert(gl::apply_sets(s, fs.drop_last()) == s);
    assert(gl::apply_sets(s, fs) == gl::apply_set(s, fs.last()));
    gl::lemma_local_seg(c, id, log, now, fs, snode::Step::Expire { key });
}

} // verus!
