//! [K0b] Exact global results, under stated premises (the first cut's `composition_lookup.rs`,
//! restated over the abstract lookup state; docs/ghost-log/libp2p/roadmap.md §3.4).
//!
//! When a FIND_NODE query reports its closest peers, the reported set is exactly the `k` closest
//! members of the live world `w`, provided that: the candidates lie in `w`; no candidate failed or
//! timed out; every reply was the peer's complete referral list `refs`; distances to the target are
//! distinct (as XOR distances of distinct keys are); and the referral graph is `k`-navigable: every
//! known set containing the seeds that misses one of the `k` closest members of `w` has, among its own
//! `k` closest, a member whose referrals leave it. Navigability is a premise about the topology, not a
//! consequence of bucket capacity or connectivity; without it no lookup can promise global results.
use vstd::prelude::*;
use vstd::set_lib::lemma_len_subset;
use super::types::*;
use super::node::*;
use super::dist::*;
use super::lookup_defs::*;
use super::lookup::*;

verus! {

pub open spec fn distinct_dist(w: Set<PeerId>, key: Key) -> bool {
    forall|a: PeerId, b: PeerId| #[trigger] w.contains(a) && #[trigger] w.contains(b) && a != b
        ==> dist(key, a) != dist(key, b)
}

/// The members of `w` with fewer than `k` members closer: with distinct distances, its `k` closest.
pub open spec fn top(w: Set<PeerId>, k: nat, key: Key) -> Set<PeerId> {
    w.filter(|p: PeerId| rank(w, key, p) < k)
}

pub open spec fn escapes(refs: Map<PeerId, Seq<PeerId>>, x: PeerId, me: PeerId, known: Set<PeerId>) -> bool {
    &&& refs.contains_key(x)
    &&& exists|i: int| 0 <= i < refs[x].len() && refs[x][i] != me && !known.contains(#[trigger] refs[x][i])
}

pub open spec fn nav_cut(w: Set<PeerId>, seeds: Set<PeerId>, refs: Map<PeerId, Seq<PeerId>>, k: nat, key: Key,
    me: PeerId, known: Set<PeerId>) -> bool
{
    (known.subset_of(w) && seeds.subset_of(known) && known.len() > 0 && !top(w, k, key).subset_of(known))
        ==> exists|x: PeerId| #[trigger] known.contains(x) && rank(known, key, x) < k && escapes(refs, x, me, known)
}

pub open spec fn k_navigable(w: Set<PeerId>, seeds: Set<PeerId>, refs: Map<PeerId, Seq<PeerId>>, k: nat, key: Key,
    me: PeerId) -> bool
{
    forall|known: Set<PeerId>| #[trigger] nav_cut(w, seeds, refs, k, key, me, known)
}

pub open spec fn seeds(qr: Query) -> Set<PeerId> {
    qr.cands.dom().filter(|p: PeerId| qr.referrer[p] == None::<PeerId>)
}

// ---------------------------------------------------------------- counting

/// A finite nonempty set has a member no closer than any other.
proof fn lemma_farthest(w: Set<PeerId>, key: Key) -> (y: PeerId)
    requires w.len() > 0,
    ensures w.contains(y), forall|x: PeerId| #[trigger] w.contains(x) ==> dist(key, x) <= dist(key, y),
    decreases w.len(),
{
    let z = w.choose();
    assert(w.contains(z)) by { vstd::set::lemma_set_choose_len(w); }
    let w2 = w.remove(z);
    if w2.len() == 0 {
        assert forall|x: PeerId| #[trigger] w.contains(x) implies dist(key, x) <= dist(key, z) by {
            if x != z { assert(w2.contains(x)); }
        }
        z
    } else {
        let y2 = lemma_farthest(w2, key);
        if dist(key, z) > dist(key, y2) {
            assert forall|x: PeerId| #[trigger] w.contains(x) implies dist(key, x) <= dist(key, z) by {
                if x != z { assert(w2.contains(x)); }
            }
            z
        } else {
            assert forall|x: PeerId| #[trigger] w.contains(x) implies dist(key, x) <= dist(key, y2) by {
                if x != z { assert(w2.contains(x)); }
            }
            y2
        }
    }
}

/// With distinct distances, at least `min(k, |w|)` members of `w` have fewer than `k` members closer.
pub proof fn lemma_top_len(w: Set<PeerId>, k: nat, key: Key)
    requires distinct_dist(w, key),
    ensures top(w, k, key).len() >= if w.len() < k { w.len() } else { k },
    decreases w.len(),
{
    if w.len() == 0 { return; }
    let y = lemma_farthest(w, key);
    let w2 = w.remove(y);
    assert(distinct_dist(w2, key)) by {
        assert forall|a: PeerId, b: PeerId| #[trigger] w2.contains(a) && #[trigger] w2.contains(b) && a != b
            implies dist(key, a) != dist(key, b) by { assert(w.contains(a) && w.contains(b)); }
    }
    lemma_top_len(w2, k, key);
    // every other member keeps its rank: the farthest is closer than none of them
    assert forall|x: PeerId| #[trigger] w2.contains(x) implies rank(w, key, x) == rank(w2, key, x) by {
        assert(w.contains(x) && x != y);
        assert(dist(key, x) < dist(key, y));
        assert(w.filter(|q: PeerId| dist(key, q) < dist(key, x)) =~= w2.filter(|q: PeerId| dist(key, q) < dist(key, x)));
    }
    assert(top(w2, k, key).subset_of(top(w, k, key)));
    lemma_len_subset(top(w2, k, key), top(w, k, key));
    if w.len() <= k {
        assert(w.filter(|q: PeerId| dist(key, q) < dist(key, y)) =~= w2) by {
            assert forall|q: PeerId| #[trigger] w2.contains(q) implies dist(key, q) < dist(key, y) by {
                assert(w.contains(q) && q != y);
            }
        }
        assert(rank(w, key, y) == w2.len());
        assert(top(w, k, key).contains(y));
        assert(!top(w2, k, key).contains(y));
        assert(top(w2, k, key).insert(y).subset_of(top(w, k, key)));
        lemma_len_subset(top(w2, k, key).insert(y), top(w, k, key));
    }
}

proof fn lemma_rank_subset(a: Set<PeerId>, b: Set<PeerId>, key: Key, p: PeerId)
    requires a.subset_of(b),
    ensures rank(a, key, p) <= rank(b, key, p),
{
    lemma_len_subset(a.filter(|q: PeerId| dist(key, q) < dist(key, p)), b.filter(|q: PeerId| dist(key, q) < dist(key, p)));
}

// ---------------------------------------------------------------- the theorem, on a state

pub proof fn lemma_global_closest(k: nat, me: PeerId, qr: Query, peers: Set<PeerId>, w: Set<PeerId>,
    refs: Map<PeerId, Seq<PeerId>>)
    requires
        forall|p: PeerId| #[trigger] qr.cands.contains_key(p)
            && qr.cands[p] == Cand::Succeeded ==> qr.replies.contains_key(p)
            && forall|i: int| 0 <= i < qr.replies[p].len() && qr.replies[p][i] != me
                ==> qr.cands.contains_key(#[trigger] qr.replies[p][i]),
        ready(qr.cands, k, target_key(qr)),
        closest_set(qr.cands, k, target_key(qr), peers),
        qr.cands.dom().subset_of(w), qr.cands.dom().len() > 0,
        forall|p: PeerId| #[trigger] qr.cands.contains_key(p) ==> qr.cands[p] != Cand::Failed && qr.cands[p] != Cand::Unresponsive,
        forall|p: PeerId| #[trigger] qr.replies.contains_key(p) ==> refs.contains_key(p) && qr.replies[p] == refs[p],
        distinct_dist(w, target_key(qr)),
        k_navigable(w, seeds(qr), refs, k, target_key(qr), me),
    ensures peers == top(w, k, target_key(qr)),
{
    let key = target_key(qr);
    let cands = qr.cands;
    let kn = cands.dom();
    let succ = succeeded(cands);
    let closure = forall|p: PeerId| #[trigger] qr.cands.contains_key(p)
        && qr.cands[p] == Cand::Succeeded ==> qr.replies.contains_key(p)
        && forall|i: int| 0 <= i < qr.replies[p].len() && qr.replies[p][i] != me
            ==> qr.cands.contains_key(#[trigger] qr.replies[p][i]);
    assert(closure);
    // step 1: the k closest candidates answered
    assert forall|x: PeerId| #[trigger] kn.contains(x) && rank(kn, key, x) < k implies cands[x] == Cand::Succeeded by {
        if !(forall|p: PeerId| #[trigger] cands.contains_key(p) ==> resolved(cands[p])) {
            let d = choose|d: nat| #[trigger] succeeded_within(cands, key, d).len() >= k
                && forall|p: PeerId| #[trigger] cands.contains_key(p) && dist(key, p) <= d ==> resolved(cands[p]);
            if dist(key, x) > d {
                assert(succeeded_within(cands, key, d).subset_of(kn.filter(|q: PeerId| dist(key, q) < dist(key, x))));
                lemma_len_subset(succeeded_within(cands, key, d), kn.filter(|q: PeerId| dist(key, q) < dist(key, x)));
            }
        }
    }
    // step 2: the known set holds the k closest of the world
    assert(top(w, k, key).subset_of(kn)) by {
        if !top(w, k, key).subset_of(kn) {
            assert(seeds(qr).subset_of(kn));
            assert(nav_cut(w, seeds(qr), refs, k, key, me, kn));
            let x = choose|x: PeerId| #[trigger] kn.contains(x) && rank(kn, key, x) < k && escapes(refs, x, me, kn);
            assert(cands[x] == Cand::Succeeded);
            let i = choose|i: int| 0 <= i < refs[x].len() && refs[x][i] != me && !kn.contains(#[trigger] refs[x][i]);
            assert(qr.replies[x] == refs[x]);
            assert(kn.contains(qr.replies[x][i]));
        }
    }
    // step 3: every top member answered and is reported
    assert forall|m: PeerId| #[trigger] top(w, k, key).contains(m) implies succ.contains(m) && peers.contains(m) by {
        lemma_rank_subset(kn, w, key, m);
        assert(cands[m] == Cand::Succeeded);
        assert(succ.subset_of(kn));
        lemma_rank_subset(succ, kn, key, m);
    }
    // step 4: every reported peer is a top member
    assert forall|p: PeerId| #[trigger] peers.contains(p) implies top(w, k, key).contains(p) by {
        assert(succ.contains(p) && rank(succ, key, p) < k);
        assert(w.contains(p));
        if rank(w, key, p) >= k {
            lemma_top_len(w, k, key);
            if w.len() < k {
                assert(w.filter(|q: PeerId| dist(key, q) < dist(key, p)).subset_of(w.remove(p)));
                lemma_len_subset(w.filter(|q: PeerId| dist(key, q) < dist(key, p)), w.remove(p));
            } else {
                assert forall|m: PeerId| #[trigger] top(w, k, key).contains(m)
                    implies succ.filter(|q: PeerId| dist(key, q) < dist(key, p)).contains(m) by {
                    assert(succ.contains(m));
                    if m != p && dist(key, m) > dist(key, p) {
                        let fp = w.filter(|q: PeerId| dist(key, q) < dist(key, p));
                        let fm = w.filter(|q: PeerId| dist(key, q) < dist(key, m));
                        assert(fp.subset_of(fm.remove(p)));
                        lemma_len_subset(fp, fm.remove(p));
                    }
                }
                lemma_len_subset(top(w, k, key), succ.filter(|q: PeerId| dist(key, q) < dist(key, p)));
            }
        }
    }
    assert(peers =~= top(w, k, key));
}

// ---------------------------------------------------------------- the theorem, on a behavior

/// When node `n` reports the closest peers of a FIND_NODE query, they are exactly the `count` closest
/// members of the live world `w` (`count`: the number the query asked for, at most `k`), under the premises stated in
/// the module comment, navigability taken for that number. [K3-6, failure-log #20] was `k` for every query.
pub proof fn theorem_global_closest(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int, n: int, j: int,
    w: Set<PeerId>, refs: Map<PeerId, Seq<PeerId>>)
    requires is_behavior(c, b, steps), 0 <= i < b.len(), 0 <= n < b[i].nodes.len(),
        0 <= j < b[i].nodes[n].outputs.len(), b[i].nodes[n].outputs[j] is Closest,
        ({
            let s = b[i].nodes[n];
            let qr = s.queries[s.outputs[j]->Closest_query];
            &&& !is_disjoint(qr) // [K7-2] a lookup of one path (with disjoint paths, each path's result: `theorem_paths_*`)
            &&& qr.cands.dom().subset_of(w) && qr.cands.dom().len() > 0
            &&& forall|p: PeerId| #[trigger] qr.cands.contains_key(p)
                    ==> qr.cands[p] != Cand::Failed && qr.cands[p] != Cand::Unresponsive
            &&& forall|p: PeerId| #[trigger] qr.replies.contains_key(p) ==> refs.contains_key(p) && qr.replies[p] == refs[p]
            &&& distinct_dist(w, target_key(qr))
            &&& k_navigable(w, seeds(qr), refs, find_count(qr), target_key(qr), s.id)
        }),
    ensures ({
        let s = b[i].nodes[n];
        let qr = s.queries[s.outputs[j]->Closest_query];
        s.outputs[j]->Closest_peers == top(w, find_count(qr), target_key(qr))
    }),
{
    theorem_lookup_result(c, b, steps, i, n, j);
    lemma_lookup_behavior(c, b, steps, i);
    let s = b[i].nodes[n];
    assert(node_lookup_ok(c, s));
    let q = s.outputs[j]->Closest_query;
    assert(query_lookup_ok(s, s.queries[q]));
    lemma_global_closest(find_count(s.queries[q]), s.id, s.queries[q], s.outputs[j]->Closest_peers, w, refs);
}

} // verus!
