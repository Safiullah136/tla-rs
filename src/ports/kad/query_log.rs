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

/// A query as `StartQuery` creates it.
pub open spec fn fresh_query(kind: spec::QueryKind, required: nat) -> spec::Query {
    spec::Query { kind, step: 0, active: true, required, acks: Set::empty(), found: Seq::empty(),
        cands: Map::empty(), referrer: Map::empty(), replies: Map::empty() }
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

/// Query `q` after seeding peer `p`.
pub open spec fn seeded(qr: spec::Query, p: spec::PeerId) -> spec::Query {
    spec::Query { cands: qr.cands.insert(p, spec::Cand::NotContacted), referrer: qr.referrer.insert(p, None), ..qr }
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
        seeded_all(qr, ps) == (spec::Query { cands: seeded_all(qr, ps).cands, referrer: seeded_all(qr, ps).referrer, ..qr }),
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
        &&& gl::log_inv(c, id, l) && gl::fully_closed(l)
        &&& gl::replay(id, l) == (snode::Node { queries: s.queries.insert(q, seeded_all(s.queries[q], ps)), ..s })
    }),
    decreases ps.len(),
{
    let s = gl::replay(id, log);
    if ps.len() == 0 {
        assert(s.queries.insert(q, seeded_all(s.queries[q], ps)) =~= s.queries);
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
    }
}

} // verus!
