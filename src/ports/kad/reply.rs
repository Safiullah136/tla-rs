//! [port, K3] The closest-peers reply (docs/ghost-log/libp2p/coupling.md §5, K3-3). Port-owned file, no upstream
//! counterpart.
//!
//! `find_closest_local_peers` walks the routing table's buckets in the schedule `kbucket::sched` (verified against
//! `ClosestBucketsIter`), reads each bucket's entries sorted by distance to the target (`ClosestIter`, trusted), drops
//! the requester and keeps the first `n`. This file states that walk over the spec's buckets and proves what the
//! reply is: distinct peers of the table, sorted by distance, nothing closer left out unless the reply is full.
use vstd::prelude::*;
use crate::protocol::Kademlia::types as spec;

verus! {

/// A bucket's entries in the order the walk reads them: sorted by distance to `key` (the `sort_by` of `ClosestIter`).
pub uninterp spec fn bucket_order(b: spec::Bucket, key: spec::Key) -> Seq<spec::PeerId>;

/// Trusted (`ClosestIter` sorts a bucket's entries by their distance to the target): the order lists each entry once,
/// nearer first.
pub proof fn axiom_bucket_order(b: spec::Bucket, key: spec::Key)
    ensures
        bucket_order(b, key).no_duplicates(),
        forall|x: spec::PeerId| #[trigger] bucket_order(b, key).contains(x) <==> b.entries.contains_key(x),
        forall|i: int, j: int| 0 <= i < j < bucket_order(b, key).len() ==>
            spec::dist(key, #[trigger] bucket_order(b, key)[i]) <= spec::dist(key, #[trigger] bucket_order(b, key)[j]),
{ admit(); }

/// The walk: the buckets the schedule `sch` names, in order, each read in `bucket_order`.
pub open spec fn walk(sch: Seq<nat>, tv: spec_fn(nat) -> spec::Bucket, key: spec::Key) -> Seq<spec::PeerId>
    decreases sch.len(),
{
    if sch.len() == 0 { Seq::empty() } else { walk(sch.drop_last(), tv, key) + bucket_order(tv(sch.last()), key) }
}

/// `s` without `x` (the requester), in order.
pub open spec fn without(s: Seq<spec::PeerId>, x: spec::PeerId) -> Seq<spec::PeerId>
    decreases s.len(),
{
    if s.len() == 0 { Seq::empty() }
    else if s.last() == x { without(s.drop_last(), x) }
    else { without(s.drop_last(), x).push(s.last()) }
}

/// The reply: the walk without the requester, its first `n`.
pub open spec fn reply(sch: Seq<nat>, tv: spec_fn(nat) -> spec::Bucket, key: spec::Key, src: spec::PeerId, n: nat)
    -> Seq<spec::PeerId>
{
    let f = without(walk(sch, tv, key), src);
    if f.len() <= n { f } else { f.take(n as int) }
}

/// Non-decreasing distance to `key`.
pub open spec fn sorted_by(s: Seq<spec::PeerId>, key: spec::Key) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> spec::dist(key, #[trigger] s[i]) <= spec::dist(key, #[trigger] s[j])
}

/// The schedule's order is the distance order: an entry of an earlier bucket is strictly nearer than an entry of a
/// later, different bucket; and a bucket the schedule names twice is empty (KG15 for bucket 0).
pub open spec fn walk_ok(sch: Seq<nat>, tv: spec_fn(nat) -> spec::Bucket, key: spec::Key) -> bool {
    &&& forall|a: int, b: int, p: spec::PeerId, q: spec::PeerId|
            0 <= a < b < sch.len() && sch[a] != sch[b] && #[trigger] tv(sch[a]).entries.contains_key(p)
            && #[trigger] tv(sch[b]).entries.contains_key(q) ==> spec::dist(key, p) < spec::dist(key, q)
    &&& forall|a: int, b: int| 0 <= a < b < sch.len() && #[trigger] sch[a] == #[trigger] sch[b]
            ==> tv(sch[a]).entries == Map::<spec::PeerId, bool>::empty()
}

proof fn lemma_walk_ok_prefix(sch: Seq<nat>, tv: spec_fn(nat) -> spec::Bucket, key: spec::Key)
    requires walk_ok(sch, tv, key), sch.len() > 0,
    ensures walk_ok(sch.drop_last(), tv, key),
{
    let s2 = sch.drop_last();
    assert forall|a: int, b: int, p: spec::PeerId, q: spec::PeerId|
        0 <= a < b < s2.len() && s2[a] != s2[b] && #[trigger] tv(s2[a]).entries.contains_key(p)
        && #[trigger] tv(s2[b]).entries.contains_key(q) implies spec::dist(key, p) < spec::dist(key, q) by {
        assert(sch[a] == s2[a] && sch[b] == s2[b]);
    }
    assert forall|a: int, b: int| 0 <= a < b < s2.len() && #[trigger] s2[a] == #[trigger] s2[b]
        implies tv(s2[a]).entries == Map::<spec::PeerId, bool>::empty() by {
        assert(sch[a] == s2[a] && sch[b] == s2[b]);
    }
}

/// The walk lists each entry of the buckets it reads, once, nearer first.
pub proof fn lemma_walk(sch: Seq<nat>, tv: spec_fn(nat) -> spec::Bucket, key: spec::Key)
    requires walk_ok(sch, tv, key),
    ensures
        walk(sch, tv, key).no_duplicates(),
        sorted_by(walk(sch, tv, key), key),
        forall|x: spec::PeerId| #[trigger] walk(sch, tv, key).contains(x) <==>
            exists|a: int| 0 <= a < sch.len() && #[trigger] tv(sch[a]).entries.contains_key(x),
    decreases sch.len(),
{
    if sch.len() > 0 {
        let s2 = sch.drop_last();
        let w = walk(s2, tv, key);
        let last = sch.last();
        let o = bucket_order(tv(last), key);
        lemma_walk_ok_prefix(sch, tv, key);
        lemma_walk(s2, tv, key);
        axiom_bucket_order(tv(last), key);
        let ws = w + o;
        assert(walk(sch, tv, key) == ws);
        // every entry already walked is strictly nearer than every entry of the last bucket
        assert forall|x: spec::PeerId, y: spec::PeerId| #[trigger] w.contains(x) && #[trigger] o.contains(y)
            implies spec::dist(key, x) < spec::dist(key, y) by {
            let a = choose|a: int| 0 <= a < s2.len() && #[trigger] tv(s2[a]).entries.contains_key(x);
            assert(sch[a] == s2[a]);
            assert(tv(sch[sch.len() - 1]).entries.contains_key(y));
            if sch[a] == sch[sch.len() - 1] {
                assert(tv(sch[a]).entries == Map::<spec::PeerId, bool>::empty());
            }
        }
        assert forall|i: int, j: int| 0 <= i < j < ws.len() implies
            spec::dist(key, #[trigger] ws[i]) <= spec::dist(key, #[trigger] ws[j]) by {
            if j < w.len() {
                assert(ws[i] == w[i] && ws[j] == w[j]);
            } else if i >= w.len() {
                assert(ws[i] == o[i - w.len()] && ws[j] == o[j - w.len()]);
            } else {
                assert(w.contains(ws[i]));
                assert(o.contains(ws[j])) by { assert(o[j - w.len()] == ws[j]); }
            }
        }
        assert forall|i: int, j: int| 0 <= i < ws.len() && 0 <= j < ws.len() && i != j implies ws[i] != ws[j] by {
            if i < w.len() && j < w.len() {
                assert(ws[i] == w[i] && ws[j] == w[j]);
            } else if i >= w.len() && j >= w.len() {
                assert(ws[i] == o[i - w.len()] && ws[j] == o[j - w.len()]);
            } else if i < w.len() {
                assert(w.contains(ws[i]));
                assert(o.contains(ws[j])) by { assert(o[j - w.len()] == ws[j]); }
            } else {
                assert(w.contains(ws[j]));
                assert(o.contains(ws[i])) by { assert(o[i - w.len()] == ws[i]); }
            }
        }
        assert forall|x: spec::PeerId| #[trigger] ws.contains(x) <==>
            exists|a: int| 0 <= a < sch.len() && #[trigger] tv(sch[a]).entries.contains_key(x) by {
            if ws.contains(x) {
                let k = choose|k: int| 0 <= k < ws.len() && ws[k] == x;
                if k < w.len() {
                    assert(w[k] == x);
                    assert(w.contains(x));
                    let a = choose|a: int| 0 <= a < s2.len() && #[trigger] tv(s2[a]).entries.contains_key(x);
                    assert(sch[a] == s2[a]);
                    assert(tv(sch[a]).entries.contains_key(x));
                } else {
                    assert(o[k - w.len()] == x);
                    assert(o.contains(x));
                    assert(tv(sch[sch.len() - 1]).entries.contains_key(x));
                }
            }
            if exists|a: int| 0 <= a < sch.len() && #[trigger] tv(sch[a]).entries.contains_key(x) {
                let a = choose|a: int| 0 <= a < sch.len() && #[trigger] tv(sch[a]).entries.contains_key(x);
                if a < s2.len() {
                    assert(s2[a] == sch[a]);
                    assert(w.contains(x));
                    let k = choose|k: int| 0 <= k < w.len() && w[k] == x;
                    assert(ws[k] == x);
                } else {
                    assert(o.contains(x));
                    let k = choose|k: int| 0 <= k < o.len() && o[k] == x;
                    assert(ws[w.len() + k] == x);
                }
            }
        }
    }
}

/// Dropping the requester keeps the order and the distinctness, and drops exactly the requester.
pub proof fn lemma_without(s: Seq<spec::PeerId>, x: spec::PeerId, key: spec::Key)
    requires s.no_duplicates(), sorted_by(s, key),
    ensures
        without(s, x).no_duplicates(),
        sorted_by(without(s, x), key),
        forall|y: spec::PeerId| #[trigger] without(s, x).contains(y) <==> (s.contains(y) && y != x),
    decreases s.len(),
{
    if s.len() > 0 {
        let s2 = s.drop_last();
        assert(s2.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < s2.len() && 0 <= j < s2.len() && i != j implies s2[i] != s2[j] by {
                assert(s2[i] == s[i] && s2[j] == s[j]);
            }
        }
        assert(sorted_by(s2, key)) by {
            assert forall|i: int, j: int| 0 <= i < j < s2.len() implies
                spec::dist(key, #[trigger] s2[i]) <= spec::dist(key, #[trigger] s2[j]) by {
                assert(s2[i] == s[i] && s2[j] == s[j]);
            }
        }
        lemma_without(s2, x, key);
        let w = without(s2, x);
        assert forall|y: spec::PeerId| #[trigger] s2.contains(y) implies s.contains(y) by {
            let k = choose|k: int| 0 <= k < s2.len() && s2[k] == y;
            assert(s[k] == y);
        }
        assert forall|y: spec::PeerId| #[trigger] s.contains(y) && y != s.last() implies s2.contains(y) by {
            let k = choose|k: int| 0 <= k < s.len() && s[k] == y;
            assert(k != s.len() - 1);
            assert(s2[k] == y);
        }
        if s.last() != x {
            let l = s.last();
            assert(!s2.contains(l)) by {
                if s2.contains(l) {
                    let k = choose|k: int| 0 <= k < s2.len() && s2[k] == l;
                    assert(s[k] == s[s.len() - 1]);
                }
            }
            let wp = w.push(l);
            assert forall|y: spec::PeerId| #[trigger] w.contains(y) implies spec::dist(key, y) <= spec::dist(key, l) by {
                let k = choose|k: int| 0 <= k < s2.len() && s2[k] == y;
                assert(s[k] == y);
            }
            assert(sorted_by(wp, key)) by {
                assert forall|i: int, j: int| 0 <= i < j < wp.len() implies
                    spec::dist(key, #[trigger] wp[i]) <= spec::dist(key, #[trigger] wp[j]) by {
                    if j < w.len() { assert(wp[i] == w[i] && wp[j] == w[j]); }
                    else { assert(wp[i] == w[i]); assert(w.contains(w[i])); }
                }
            }
            assert(wp.no_duplicates()) by {
                assert forall|i: int, j: int| 0 <= i < wp.len() && 0 <= j < wp.len() && i != j implies wp[i] != wp[j] by {
                    if i < w.len() && j < w.len() { assert(wp[i] == w[i] && wp[j] == w[j]); }
                    else if i < w.len() { assert(w.contains(wp[i])); }
                    else { assert(w.contains(wp[j])); }
                }
            }
            assert forall|y: spec::PeerId| #[trigger] wp.contains(y) <==> (s.contains(y) && y != x) by {
                if y == l {
                    assert(wp[w.len() as int] == l);
                    assert(s[s.len() - 1] == l);
                } else {
                    if wp.contains(y) {
                        let k = choose|k: int| 0 <= k < wp.len() && wp[k] == y;
                        assert(k < w.len());
                        assert(w[k] == y);
                        assert(w.contains(y));
                        assert(s2.contains(y));
                    }
                    if s.contains(y) && y != x {
                        assert(s2.contains(y));
                        assert(w.contains(y));
                        let k = choose|k: int| 0 <= k < w.len() && w[k] == y;
                        assert(wp[k] == y);
                    }
                }
            }
        }
    }
}

/// What the reply is: distinct peers of the walked buckets, not the requester, at most `n`, nearer first; and a peer
/// of a walked bucket that is not the requester and not in the reply is at least as far as every peer in it, which
/// then holds `n`.
pub proof fn lemma_reply(sch: Seq<nat>, tv: spec_fn(nat) -> spec::Bucket, key: spec::Key, src: spec::PeerId, n: nat)
    requires walk_ok(sch, tv, key),
    ensures ({
        let r = reply(sch, tv, key, src, n);
        &&& r.no_duplicates()
        &&& r.len() <= n
        &&& sorted_by(r, key)
        &&& forall|i: int| 0 <= i < r.len() ==> #[trigger] r[i] != src
                && exists|a: int| 0 <= a < sch.len() && #[trigger] tv(sch[a]).entries.contains_key(r[i])
        &&& forall|a: int, q: spec::PeerId| 0 <= a < sch.len() && #[trigger] tv(sch[a]).entries.contains_key(q) && q != src
                && !r.contains(q) ==> r.len() == n
                    && forall|i: int| 0 <= i < r.len() ==> spec::dist(key, #[trigger] r[i]) <= spec::dist(key, q)
    }),
{
    let w = walk(sch, tv, key);
    lemma_walk(sch, tv, key);
    lemma_without(w, src, key);
    let f = without(w, src);
    let r = reply(sch, tv, key, src, n);
    if f.len() > n {
        assert(r == f.take(n as int));
        assert forall|i: int| 0 <= i < r.len() implies r[i] == f[i] by {}
        assert(r.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < r.len() && 0 <= j < r.len() && i != j implies r[i] != r[j] by {
                assert(r[i] == f[i] && r[j] == f[j]);
            }
        }
        assert(sorted_by(r, key)) by {
            assert forall|i: int, j: int| 0 <= i < j < r.len() implies
                spec::dist(key, #[trigger] r[i]) <= spec::dist(key, #[trigger] r[j]) by {
                assert(r[i] == f[i] && r[j] == f[j]);
            }
        }
    }
    assert forall|i: int| 0 <= i < r.len() implies #[trigger] r[i] != src
        && exists|a: int| 0 <= a < sch.len() && #[trigger] tv(sch[a]).entries.contains_key(r[i]) by {
        assert(r[i] == f[i]);
        assert(f.contains(f[i]));
        assert(w.contains(r[i]));
    }
    assert forall|a: int, q: spec::PeerId| 0 <= a < sch.len() && #[trigger] tv(sch[a]).entries.contains_key(q) && q != src
        && !r.contains(q) implies r.len() == n
            && forall|i: int| 0 <= i < r.len() ==> spec::dist(key, #[trigger] r[i]) <= spec::dist(key, q) by {
        assert(w.contains(q));
        assert(f.contains(q));
        let k = choose|k: int| 0 <= k < f.len() && f[k] == q;
        if f.len() <= n {
            assert(r.contains(q)) by { assert(r[k] == q); }
        } else {
            if k < n { assert(r[k] == q); assert(r.contains(q)); }
            assert forall|i: int| 0 <= i < r.len() implies spec::dist(key, #[trigger] r[i]) <= spec::dist(key, q) by {
                assert(r[i] == f[i]);
                assert(i < k);
            }
        }
    }
}

/// [port, K3] The distance of the target's key from the node's (the `Distance` the walk's schedule follows).
pub uninterp spec fn sched_dist(me: spec::PeerId, key: spec::Key) -> crate::ports::kad::kbucket::Distance;

/// Trusted (KG1, the XOR metric): the schedule orders buckets by distance to the target. An entry of a bucket the
/// schedule names earlier is strictly nearer than an entry of a different bucket it names later.
pub proof fn axiom_xor_geometry(me: spec::PeerId, key: spec::Key, a: int, b: int, p: spec::PeerId, q: spec::PeerId)
    requires
        0 <= a < b < crate::ports::kad::kbucket::sched(sched_dist(me, key)).len(),
        crate::ports::kad::kbucket::sched(sched_dist(me, key))[a] != crate::ports::kad::kbucket::sched(sched_dist(me, key))[b],
        spec::bucket_of(me, p) == crate::ports::kad::kbucket::sched(sched_dist(me, key))[a],
        spec::bucket_of(me, q) == crate::ports::kad::kbucket::sched(sched_dist(me, key))[b],
        p != me, q != me,
    ensures spec::dist(key, p) < spec::dist(key, q),
{ admit(); }

/// A table whose buckets hold their own peers, with bucket 0 empty (KG15), is walked in distance order.
pub proof fn lemma_walk_ok(me: spec::PeerId, key: spec::Key, tv: spec_fn(nat) -> spec::Bucket)
    requires
        forall|b: nat| b < 256 ==> crate::ports::kad::kbucket::placed(#[trigger] tv(b), me, b),
        tv(0).entries == Map::<spec::PeerId, bool>::empty(),
    ensures walk_ok(crate::ports::kad::kbucket::sched(sched_dist(me, key)), tv, key),
{
    let d = sched_dist(me, key);
    let sch = crate::ports::kad::kbucket::sched(d);
    crate::ports::kad::kbucket::lemma_sched_range(d);
    crate::ports::kad::kbucket::lemma_sched_repeats(d);
    assert forall|a: int, b: int, p: spec::PeerId, q: spec::PeerId|
        0 <= a < b < sch.len() && sch[a] != sch[b] && #[trigger] tv(sch[a]).entries.contains_key(p)
        && #[trigger] tv(sch[b]).entries.contains_key(q) implies spec::dist(key, p) < spec::dist(key, q) by {
        assert(sch[a] < 256 && sch[b] < 256);
        assert(crate::ports::kad::kbucket::placed(tv(sch[a]), me, sch[a]));
        assert(crate::ports::kad::kbucket::placed(tv(sch[b]), me, sch[b]));
        axiom_xor_geometry(me, key, a, b, p, q);
    }
    assert forall|a: int, b: int| 0 <= a < b < sch.len() && #[trigger] sch[a] == #[trigger] sch[b]
        implies tv(sch[a]).entries == Map::<spec::PeerId, bool>::empty() by {
        assert(sch[a] == 0);
    }
}

/// [port, K3] The obligation of the serving arms (`FIND_NODE`, `GET_VALUE`, `GET_PROVIDERS`): the code's reply, the
/// walk without the requester cut at `K_VALUE` (20), is a valid list of closer peers for the spec, given the gate KG16
/// (the configured replication factor is `K_VALUE`: failure-log #13) and KG15 (bucket 0 empty).
pub proof fn lemma_code_reply(c: spec::Config, s: crate::protocol::Kademlia::node::Node, key: spec::Key, src: spec::PeerId,
    tv: spec_fn(nat) -> spec::Bucket)
    requires
        forall|b: nat| b < 256 ==> #[trigger] crate::protocol::Kademlia::routing::bkt(s, b) == tv(b),
        forall|b: nat| b >= 256 ==> #[trigger] crate::protocol::Kademlia::routing::bkt(s, b)
            == crate::protocol::Kademlia::routing::empty_bucket(),
        forall|b: nat| b < 256 ==> crate::ports::kad::kbucket::placed(#[trigger] tv(b), s.id, b),
        tv(0).entries == Map::<spec::PeerId, bool>::empty(),
        c.replication == 20, // KG16
    ensures
        crate::protocol::Kademlia::routing::closest_reply(c, s, key,
            reply(crate::ports::kad::kbucket::sched(sched_dist(s.id, key)), tv, key, src, 20), src),
{
    let sch = crate::ports::kad::kbucket::sched(sched_dist(s.id, key));
    let r = reply(sch, tv, key, src, 20);
    lemma_walk_ok(s.id, key, tv);
    lemma_reply(sch, tv, key, src, 20);
    crate::ports::kad::kbucket::lemma_sched_range(sched_dist(s.id, key));
    // every reply peer is in the table
    assert forall|i: int| 0 <= i < r.len() implies crate::protocol::Kademlia::routing::in_table(s, #[trigger] r[i]) by {
        let a = choose|a: int| 0 <= a < sch.len() && #[trigger] tv(sch[a]).entries.contains_key(r[i]);
        assert(sch[a] < 256);
        assert(crate::ports::kad::kbucket::placed(tv(sch[a]), s.id, sch[a]));
    }
    // a table peer left out
    assert forall|q: spec::PeerId| #[trigger] crate::protocol::Kademlia::routing::in_table(s, q) && !r.contains(q) && q != src
        implies r.len() == c.replication && forall|i: int| 0 <= i < r.len() ==> spec::dist(key, #[trigger] r[i]) <= spec::dist(key, q) by {
        let b = spec::bucket_of(s.id, q);
        assert(b < 256);
        crate::ports::kad::kbucket::lemma_sched_covers(sched_dist(s.id, key), b);
        let a = choose|a: int| 0 <= a < sch.len() && sch[a] == b;
        assert(tv(sch[a]).entries.contains_key(q));
    }
}

} // verus!
