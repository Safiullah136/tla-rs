//! [O4-Q] `VecProgress`'s quorum soundness (coupling.md §5 O4-Q).
//!
//! `VecProgress` keeps one progress value per node and the greatest value a quorum of the voters has reached
//! (`quorum_accepted`); the candidate's tally and the leader's commit read it. Its invariant:
//!
//! - sorted: a voter above `quorum_accepted` has only voters at least as high before it (the voters above it form
//!   a prefix, in descending order; the rest of the voters are unsorted);
//! - sound: the voters at or above `quorum_accepted` form a quorum of the quorum set, or `quorum_accepted` is the
//!   bottom of the order (the initial value, which claims nothing).
//!
//! `update_at` keeps it: the updated voter bubbles up into the sorted prefix (`move_up`), and the scan sets a new
//! value only for a prefix the quorum set accepts. The quorum test itself is the trusted `is_quorum` contract
//! (majority of every config); "a superset of a quorum is a quorum" is proved per quorum set.

use vstd::prelude::*;
use crate::ports::openraft::quorum_set::{VecProgress, VecProgressEntry, QuorumSet};
use crate::ports::openraft::shims::verus_glue::total_order;

verus! {

pub open spec fn p_ge<P: PartialOrd>(a: P, b: P) -> bool {
    <P as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) matches Some(core::cmp::Ordering::Greater | core::cmp::Ordering::Equal)
}

pub open spec fn p_gt<P: PartialOrd>(a: P, b: P) -> bool {
    <P as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) == Some(core::cmp::Ordering::Greater)
}

/// `p_ge` is reflexive and transitive, and `p_gt` implies it and composes with it (a total order).
pub proof fn lemma_order<P: PartialOrd>(a: P, b: P, c: P)
    requires total_order::<P>(),
    ensures
        p_ge(a, a),
        p_ge(a, b) && p_ge(b, c) ==> p_ge(a, c),
        p_gt(a, b) && p_ge(b, c) ==> p_gt(a, c),
        p_ge(a, b) && p_gt(b, c) ==> p_gt(a, c),
        p_gt(a, b) ==> p_ge(a, b) && !p_ge(b, a),
        !p_gt(a, b) <==> p_ge(b, a),
{
    assert(<P as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &a) is Some);
    assert(<P as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &b) is Some);
    assert(<P as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &a) is Some);
    assert(<P as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&b, &c) is Some);
    assert(<P as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&a, &c) is Some);
    assert(<P as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c, &b) is Some);
    assert(<P as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&c, &a) is Some);
}

/// The sequence with the element at `index` moved to `m <= index`, the elements in between shifted up by one.
pub open spec fn rotated<E>(s: Seq<E>, m: int, index: int) -> Seq<E> {
    Seq::new(s.len(), |t: int| if t < m || t > index { s[t] } else if t == m { s[index] } else { s[t - 1] })
}

impl<Entry: VecProgressEntry, QS: QuorumSet<Id = Entry::Id>> VecProgress<Entry, QS> {
    /// The progress at `j`, with entry `index`'s read as `prev` (`index == -1`: none overridden).
    pub open spec fn pw(&self, index: int, prev: Entry::Progress, j: int) -> Entry::Progress {
        if j == index { prev } else { self.entries[j].progress_spec() }
    }

    pub open spec fn sorted_with(&self, index: int, prev: Entry::Progress) -> bool {
        forall|j: int, k: int| #![trigger self.pw(index, prev, j), self.pw(index, prev, k)]
            0 <= j < k < self.voter_count && p_gt(self.pw(index, prev, k), self.quorum_accepted)
            ==> p_ge(self.pw(index, prev, j), self.pw(index, prev, k))
    }

    /// The ids of the voters at or above `q`.
    pub open spec fn voters_ge_with(&self, index: int, prev: Entry::Progress, q: Entry::Progress) -> Set<Entry::Id> {
        Set::<int>::range(0, self.voter_count as int).filter(|j: int| p_ge(self.pw(index, prev, j), q)).map(|j: int| self.entries[j].id_spec())
    }

    pub open spec fn sound_with(&self, index: int, prev: Entry::Progress) -> bool {
        ||| self.quorum_set.is_quorum_spec(self.voters_ge_with(index, prev, self.quorum_accepted))
        ||| forall|p: Entry::Progress| #[trigger] p_ge(p, self.quorum_accepted)
    }

    /// The invariant, with entry `index`'s progress read as `prev`.
    pub open spec fn inv_with(&self, index: int, prev: Entry::Progress) -> bool {
        &&& self.voter_count <= self.entries.len()
        &&& self.sorted_with(index, prev)
        &&& self.sound_with(index, prev)
    }

    pub open spec fn inv(&self) -> bool {
        self.inv_with(-1, self.quorum_accepted)
    }

    /// The ids of the first `n` entries.
    pub open spec fn prefix_ids(&self, n: int) -> Set<Entry::Id> {
        Set::<int>::range(0, n).map(|j: int| self.entries[j].id_spec())
    }
}

/// A voter whose progress went up keeps the invariant at a value it does not pass (`update_at`'s cases with no
/// move: the updated voter is at or below `quorum_accepted`, or a learner).
pub proof fn lemma_raise_in_place<Entry: VecProgressEntry, QS: QuorumSet<Id = Entry::Id>>(vp: VecProgress<Entry, QS>, index: int, prev: Entry::Progress)
    requires
        total_order::<Entry::Progress>(),
        vp.inv_with(index, prev),
        0 <= index < vp.entries.len(),
        p_ge(vp.entries[index].progress_spec(), prev),
        index >= vp.voter_count || !p_gt(vp.entries[index].progress_spec(), vp.quorum_accepted),
    ensures
        vp.inv(),
{
    let cur = vp.entries[index].progress_spec();
    let qa = vp.quorum_accepted;
    assert forall|j: int, k: int| #![trigger vp.pw(-1, qa, j), vp.pw(-1, qa, k)]
        0 <= j < k < vp.voter_count && p_gt(vp.pw(-1, qa, k), qa) implies p_ge(vp.pw(-1, qa, j), vp.pw(-1, qa, k)) by {
        assert(vp.pw(index, prev, j) == vp.pw(-1, qa, j) || j == index);
        assert(vp.pw(index, prev, k) == vp.pw(-1, qa, k) || k == index);
        if j == index {
            assert(p_ge(vp.pw(index, prev, j), vp.pw(index, prev, k)));
            lemma_order(cur, prev, vp.pw(-1, qa, k));
        }
    }
    if vp.quorum_set.is_quorum_spec(vp.voters_ge_with(index, prev, qa)) {
        assert(vp.voters_ge_with(index, prev, qa).subset_of(vp.voters_ge_with(-1, qa, qa))) by {
            broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
            let f1 = |j: int| p_ge(vp.pw(index, prev, j), qa);
            let f2 = |j: int| p_ge(vp.pw(-1, qa, j), qa);
            let g = |j: int| vp.entries[j].id_spec();
            assert forall|id: Entry::Id| #[trigger] vp.voters_ge_with(index, prev, qa).contains(id) implies vp.voters_ge_with(-1, qa, qa).contains(id) by {
                let j = choose|j: int| #[trigger] Set::<int>::range(0, vp.voter_count as int).filter(f1).contains(j) && g(j) == id;
                if j == index { lemma_order(cur, prev, qa); }
                assert(Set::<int>::range(0, vp.voter_count as int).filter(f2).contains(j));
            }
        }
        vp.quorum_set.lemma_quorum_monotone(vp.voters_ge_with(index, prev, qa), vp.voters_ge_with(-1, qa, qa));
    }
}


/// The invariant reads only the entries, the voter count, the accepted value and the quorum set.
pub proof fn lemma_inv_frame<Entry: VecProgressEntry, QS: QuorumSet<Id = Entry::Id>>(pre: VecProgress<Entry, QS>, post: VecProgress<Entry, QS>, index: int, prev: Entry::Progress)
    requires
        pre.inv_with(index, prev),
        post.entries@ == pre.entries@, post.voter_count == pre.voter_count,
        post.quorum_accepted == pre.quorum_accepted, post.quorum_set == pre.quorum_set,
    ensures
        post.inv_with(index, prev),
{
    let qa = pre.quorum_accepted;
    assert forall|j: int| 0 <= j < post.entries.len() implies #[trigger] post.pw(index, prev, j) == pre.pw(index, prev, j) by {}
    assert(Set::<int>::range(0, pre.voter_count as int).filter(|j: int| p_ge(post.pw(index, prev, j), qa))
        =~= Set::<int>::range(0, pre.voter_count as int).filter(|j: int| p_ge(pre.pw(index, prev, j), qa)));
    assert(post.voters_ge_with(index, prev, qa) =~= pre.voters_ge_with(index, prev, qa)) by {
        broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
        let fs = Set::<int>::range(0, pre.voter_count as int).filter(|j: int| p_ge(pre.pw(index, prev, j), qa));
        assert forall|id: Entry::Id| #[trigger] post.voters_ge_with(index, prev, qa).contains(id) == pre.voters_ge_with(index, prev, qa).contains(id) by {
            if post.voters_ge_with(index, prev, qa).contains(id) {
                let t = choose|t: int| #[trigger] fs.contains(t) && post.entries[t].id_spec() == id;
                assert(pre.entries[t] == post.entries[t]);
            }
            if pre.voters_ge_with(index, prev, qa).contains(id) {
                let t = choose|t: int| #[trigger] fs.contains(t) && pre.entries[t].id_spec() == id;
                assert(pre.entries[t] == post.entries[t]);
            }
        }
    }
    assert forall|j: int, k: int| #![trigger post.pw(index, prev, j), post.pw(index, prev, k)]
        0 <= j < k < post.voter_count && p_gt(post.pw(index, prev, k), post.quorum_accepted) implies p_ge(post.pw(index, prev, j), post.pw(index, prev, k)) by {
        assert(post.pw(index, prev, j) == pre.pw(index, prev, j));
        assert(post.pw(index, prev, k) == pre.pw(index, prev, k));
    }
}

/// An entry read at its own progress is no override.
pub proof fn lemma_inv_same<Entry: VecProgressEntry, QS: QuorumSet<Id = Entry::Id>>(vp: VecProgress<Entry, QS>, index: int)
    requires
        vp.inv_with(index, vp.entries[index].progress_spec()),
        0 <= index < vp.entries.len(),
    ensures
        vp.inv(),
{
    let prev = vp.entries[index].progress_spec();
    let qa = vp.quorum_accepted;
    assert forall|j: int| 0 <= j < vp.entries.len() implies vp.pw(index, prev, j) == vp.pw(-1, qa, j) by {}
    assert(vp.voters_ge_with(index, prev, qa) =~= vp.voters_ge_with(-1, qa, qa)) by {
        assert(Set::<int>::range(0, vp.voter_count as int).filter(|j: int| p_ge(vp.pw(index, prev, j), qa))
            =~= Set::<int>::range(0, vp.voter_count as int).filter(|j: int| p_ge(vp.pw(-1, qa, j), qa)));
    }
    assert forall|j: int, k: int| #![trigger vp.pw(-1, qa, j), vp.pw(-1, qa, k)]
        0 <= j < k < vp.voter_count && p_gt(vp.pw(-1, qa, k), qa) implies p_ge(vp.pw(-1, qa, j), vp.pw(-1, qa, k)) by {
        assert(vp.pw(index, prev, j) == vp.pw(-1, qa, j));
        assert(vp.pw(index, prev, k) == vp.pw(-1, qa, k));
    }
}

/// After the updated voter (now above `quorum_accepted`) moved up to `r`, the invariant holds.
pub proof fn lemma_move_up_inv<Entry: VecProgressEntry, QS: QuorumSet<Id = Entry::Id>>(pre: VecProgress<Entry, QS>, post: VecProgress<Entry, QS>, index: int, prev: Entry::Progress, r: int)
    requires
        total_order::<Entry::Progress>(),
        pre.inv_with(index, prev),
        0 <= r <= index < pre.voter_count,
        p_ge(pre.entries[index].progress_spec(), prev),
        p_gt(pre.entries[index].progress_spec(), pre.quorum_accepted),
        post.entries@ == rotated(pre.entries@, r, index),
        post.voter_count == pre.voter_count, post.quorum_accepted == pre.quorum_accepted, post.quorum_set == pre.quorum_set,
        forall|t: int| #![trigger pre.entries[t]] r <= t < index ==>
            <Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&pre.entries[t].progress_spec(), &pre.entries[index].progress_spec()) == Some(core::cmp::Ordering::Less),
        r > 0 ==> !(<Entry::Progress as vstd::std_specs::cmp::PartialOrdSpec>::partial_cmp_spec(&pre.entries[r - 1].progress_spec(), &pre.entries[index].progress_spec()) == Some(core::cmp::Ordering::Less)),
    ensures
        post.inv(),
{
    let cur = pre.entries[index].progress_spec();
    let qa = pre.quorum_accepted;
    let vc = pre.voter_count as int;
    // where a post position's entry was
    let src = |t: int| if t < r || t > index { t } else if t == r { index } else { t - 1 };
    assert forall|t: int| 0 <= t < post.entries.len() implies #[trigger] post.entries[t] == pre.entries[src(t)] by {}
    // the pre-state's order facts, at the actual progress
    assert forall|j: int, k: int| #![trigger pre.entries[j], pre.entries[k]] 0 <= j < k < vc && j != index && k != index && p_gt(pre.entries[k].progress_spec(), qa)
        implies p_ge(pre.entries[j].progress_spec(), pre.entries[k].progress_spec()) by {
        assert(pre.pw(index, prev, j) == pre.entries[j].progress_spec());
        assert(pre.pw(index, prev, k) == pre.entries[k].progress_spec());
    }
    assert forall|k: int| #![trigger pre.entries[k]] index < k < vc && p_gt(pre.entries[k].progress_spec(), qa) implies p_ge(cur, pre.entries[k].progress_spec()) by {
        assert(pre.pw(index, prev, index) == prev);
        assert(pre.pw(index, prev, k) == pre.entries[k].progress_spec());
        lemma_order(cur, prev, pre.entries[k].progress_spec());
    }
    if r > 0 {
        lemma_order(pre.entries[r - 1].progress_spec(), cur, qa);
        lemma_order(cur, pre.entries[r - 1].progress_spec(), qa);
    }
    // sorted
    assert forall|j: int, k: int| #![trigger post.pw(-1, qa, j), post.pw(-1, qa, k)]
        0 <= j < k < vc && p_gt(post.pw(-1, qa, k), qa) implies p_ge(post.pw(-1, qa, j), post.pw(-1, qa, k)) by {
        let pj = pre.entries[src(j)].progress_spec();
        let pk = pre.entries[src(k)].progress_spec();
        assert(post.pw(-1, qa, j) == pj);
        assert(post.pw(-1, qa, k) == pk);
        if k == r {
            lemma_order(pre.entries[r - 1].progress_spec(), cur, qa);
            if j < r - 1 {
                lemma_order(pj, pre.entries[r - 1].progress_spec(), cur);
            }
        } else if j == r {
            if k <= index {
                lemma_order(pk, cur, qa);
            }
        } else {
            assert(src(j) < src(k));
            assert(src(j) != index && src(k) != index);
        }
    }
    // sound: the voters at or above `quorum_accepted` only grew
    if pre.quorum_set.is_quorum_spec(pre.voters_ge_with(index, prev, qa)) {
        assert(pre.voters_ge_with(index, prev, qa).subset_of(post.voters_ge_with(-1, qa, qa))) by {
            broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
            let f1 = |j: int| p_ge(pre.pw(index, prev, j), qa);
            let f2 = |j: int| p_ge(post.pw(-1, qa, j), qa);
            let g1 = |j: int| pre.entries[j].id_spec();
            let g2 = |j: int| post.entries[j].id_spec();
            assert forall|id: Entry::Id| #[trigger] pre.voters_ge_with(index, prev, qa).contains(id) implies post.voters_ge_with(-1, qa, qa).contains(id) by {
                let tp = choose|t: int| #[trigger] Set::<int>::range(0, vc).filter(f1).contains(t) && g1(t) == id;
                let t = if tp < r || tp > index { tp } else if tp == index { r } else { tp + 1 };
                assert(src(t) == tp);
                if tp == index { lemma_order(cur, prev, qa); }
                assert(Set::<int>::range(0, vc).filter(f2).contains(t));
                assert(g2(t) == id);
            }
        }
        pre.quorum_set.lemma_quorum_monotone(pre.voters_ge_with(index, prev, qa), post.voters_ge_with(-1, qa, qa));
    }
}

/// A scan hit: the prefix up to `i` is a quorum, so `i`'s progress is accepted by a quorum, and the order above the
/// new value is the order above the old one.
pub proof fn lemma_scan_quorum<Entry: VecProgressEntry, QS: QuorumSet<Id = Entry::Id>>(pre: VecProgress<Entry, QS>, post: VecProgress<Entry, QS>, i: int)
    requires
        total_order::<Entry::Progress>(),
        pre.inv(),
        0 <= i < pre.voter_count,
        p_gt(pre.entries[i].progress_spec(), pre.quorum_accepted),
        pre.quorum_set.is_quorum_spec(pre.prefix_ids(i + 1)),
        post.entries@ == pre.entries@, post.voter_count == pre.voter_count, post.quorum_set == pre.quorum_set,
        post.quorum_accepted == pre.entries[i].progress_spec(),
    ensures
        post.inv(),
{
    let qa = pre.quorum_accepted;
    let q2 = post.quorum_accepted;
    let vc = pre.voter_count as int;
    assert forall|j: int, k: int| #![trigger post.pw(-1, q2, j), post.pw(-1, q2, k)]
        0 <= j < k < vc && p_gt(post.pw(-1, q2, k), q2) implies p_ge(post.pw(-1, q2, j), post.pw(-1, q2, k)) by {
        lemma_order(post.pw(-1, q2, k), q2, qa);
        assert(pre.pw(-1, qa, j) == post.pw(-1, q2, j));
        assert(pre.pw(-1, qa, k) == post.pw(-1, q2, k));
    }
    assert(pre.prefix_ids(i + 1).subset_of(post.voters_ge_with(-1, q2, q2))) by {
        broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
        let f2 = |j: int| p_ge(post.pw(-1, q2, j), q2);
        let g = |j: int| pre.entries[j].id_spec();
        assert forall|id: Entry::Id| #[trigger] pre.prefix_ids(i + 1).contains(id) implies post.voters_ge_with(-1, q2, q2).contains(id) by {
            let t = choose|t: int| #[trigger] Set::<int>::range(0, i + 1).contains(t) && g(t) == id;
            lemma_order(pre.entries[t].progress_spec(), q2, q2);
            if t < i {
                assert(pre.pw(-1, qa, t) == pre.entries[t].progress_spec());
                assert(pre.pw(-1, qa, i) == pre.entries[i].progress_spec());
            }
            assert(Set::<int>::range(0, vc).filter(f2).contains(t));
            assert(post.entries[t] == pre.entries[t]);
        }
    }
    pre.quorum_set.lemma_quorum_monotone(pre.prefix_ids(i + 1), post.voters_ge_with(-1, q2, q2));
}


/// The scan's id list is the prefix's ids.
pub proof fn lemma_prefix_ids_of<Entry: VecProgressEntry, QS: QuorumSet<Id = Entry::Id>>(vp: VecProgress<Entry, QS>, ids: Seq<Entry::Id>, i: int)
    requires
        ids.len() == i + 1,
        forall|t: int| 0 <= t < i + 1 ==> #[trigger] ids[t] == vp.entries[t].id_spec(),
    ensures
        ids.as_ref().unref().to_set() == vp.prefix_ids(i + 1),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    assert(ids.as_ref().unref() =~= ids);
    assert forall|id: Entry::Id| #[trigger] ids.to_set().contains(id) == vp.prefix_ids(i + 1).contains(id) by {
        broadcast use vstd::seq::Seq::to_set_ensures;
        if ids.to_set().contains(id) {
            let t = choose|t: int| 0 <= t < ids.len() && ids[t] == id;
            assert(Set::<int>::range(0, i + 1).contains(t));
        }
        if vp.prefix_ids(i + 1).contains(id) {
            let t = choose|t: int| #[trigger] Set::<int>::range(0, i + 1).contains(t) && vp.entries[t].id_spec() == id;
            assert(ids[t] == id);
            assert(ids.contains(id));
        }
    }
    assert(ids.to_set() =~= vp.prefix_ids(i + 1));
}


/// The default value is the bottom of the order (bool's `false`, `Option`'s `None`).
pub open spec fn default_bottom<P: PartialOrd + Default>() -> bool {
    forall|d: P| #[trigger] call_ensures(<P as Default>::default, (), d) ==> forall|p: P| #[trigger] p_ge(p, d)
}

/// A fully sorted (descending) voter prefix with a sound value satisfies the invariant: the construction.
pub proof fn lemma_sorted_inv<Entry: VecProgressEntry, QS: QuorumSet<Id = Entry::Id>>(vp: VecProgress<Entry, QS>, hit: int)
    requires
        total_order::<Entry::Progress>(),
        vp.voter_count <= vp.entries.len(),
        forall|i: int, j: int| #![trigger vp.entries[i], vp.entries[j]] 0 <= i < j < vp.voter_count ==> p_ge(vp.entries[i].progress_spec(), vp.entries[j].progress_spec()),
        hit == -1 ==> forall|p: Entry::Progress| #[trigger] p_ge(p, vp.quorum_accepted),
        hit != -1 ==> 0 <= hit < vp.voter_count && vp.quorum_accepted == vp.entries[hit].progress_spec() && vp.quorum_set.is_quorum_spec(vp.prefix_ids(hit + 1)),
    ensures
        vp.inv(),
{
    let qa = vp.quorum_accepted;
    assert forall|j: int, k: int| #![trigger vp.pw(-1, qa, j), vp.pw(-1, qa, k)]
        0 <= j < k < vp.voter_count && p_gt(vp.pw(-1, qa, k), qa) implies p_ge(vp.pw(-1, qa, j), vp.pw(-1, qa, k)) by {
        assert(vp.pw(-1, qa, j) == vp.entries[j].progress_spec());
        assert(vp.pw(-1, qa, k) == vp.entries[k].progress_spec());
    }
    if hit != -1 {
        assert(vp.prefix_ids(hit + 1).subset_of(vp.voters_ge_with(-1, qa, qa))) by {
            broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
            let f2 = |j: int| p_ge(vp.pw(-1, qa, j), qa);
            let g = |j: int| vp.entries[j].id_spec();
            assert forall|id: Entry::Id| #[trigger] vp.prefix_ids(hit + 1).contains(id) implies vp.voters_ge_with(-1, qa, qa).contains(id) by {
                let t = choose|t: int| #[trigger] Set::<int>::range(0, hit + 1).contains(t) && g(t) == id;
                lemma_order(vp.entries[t].progress_spec(), qa, qa);
                assert(Set::<int>::range(0, vp.voter_count as int).filter(f2).contains(t));
            }
        }
        vp.quorum_set.lemma_quorum_monotone(vp.prefix_ids(hit + 1), vp.voters_ge_with(-1, qa, qa));
    }
}


/// The construction's id list is the sorted prefix's ids.
pub proof fn lemma_ids_prefix_seq<Entry: VecProgressEntry>(es: Seq<Entry>, ids: Seq<Entry::Id>, i: int)
    requires
        ids.len() == i + 1,
        forall|t: int| 0 <= t < i + 1 ==> #[trigger] ids[t] == es[t].id_spec(),
    ensures
        ids.as_ref().unref().to_set() == Set::<int>::range(0, i + 1).map(|t: int| es[t].id_spec()),
{
    broadcast use vstd::set::Set::lemma_map_contains;
    let target = Set::<int>::range(0, i + 1).map(|t: int| es[t].id_spec());
    assert(ids.as_ref().unref() =~= ids);
    assert forall|id: Entry::Id| #[trigger] ids.to_set().contains(id) == target.contains(id) by {
        broadcast use vstd::seq::Seq::to_set_ensures;
        if ids.to_set().contains(id) {
            let t = choose|t: int| 0 <= t < ids.len() && ids[t] == id;
            assert(Set::<int>::range(0, i + 1).contains(t));
        }
        if target.contains(id) {
            let t = choose|t: int| #[trigger] Set::<int>::range(0, i + 1).contains(t) && es[t].id_spec() == id;
            assert(ids[t] == id);
            assert(ids.contains(id));
        }
    }
    assert(ids.to_set() =~= target);
}

} // verus!
