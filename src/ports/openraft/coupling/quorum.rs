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
    /// [O4-3] The same ids and progress values as `pre` (other entry data may differ), the same voters, accepted value
    /// and quorum set.
    pub open spec fn same_values(&self, pre: Self) -> bool {
        &&& self.entries.len() == pre.entries.len()
        &&& forall|j: int| #![trigger self.entries@[j]] 0 <= j < self.entries.len() ==>
                self.entries@[j].id_spec() == pre.entries@[j].id_spec() && self.entries@[j].progress_spec() == pre.entries@[j].progress_spec()
        &&& self.voter_count == pre.voter_count
        &&& self.quorum_accepted == pre.quorum_accepted
        &&& self.quorum_set == pre.quorum_set
    }

    /// [O4-3] The accepted value is one of the voters' progress values.
    pub open spec fn qa_of_voter(&self) -> bool {
        exists|t: int| 0 <= t < self.voter_count && t < self.entries.len() && #[trigger] self.entries@[t].progress_spec() == self.quorum_accepted
    }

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

    /// The ids of the voters whose progress is at least `q`.
    pub open spec fn at_least(&self, q: Entry::Progress) -> Set<Entry::Id> {
        Set::<int>::range(0, self.voter_count as int).filter(|j: int| p_ge(self.entries[j].progress_spec(), q)).map(|j: int| self.entries[j].id_spec())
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

/// [O4-3] The invariant reads only the entries' ids and progress values (the replication streams change the
/// entries' other data).
/// [O4-7] Every progress keeps its own values.
pub proof fn lemma_same_values_refl<Entry: VecProgressEntry, QS: QuorumSet<Id = Entry::Id>>(p: VecProgress<Entry, QS>)
    ensures p.same_values(p),
{
}

pub proof fn lemma_inv_values<Entry: VecProgressEntry, QS: QuorumSet<Id = Entry::Id>>(pre: VecProgress<Entry, QS>, post: VecProgress<Entry, QS>)
    requires
        pre.inv(),
        post.same_values(pre),
    ensures
        post.inv(),
{
    let qa = pre.quorum_accepted;
    assert forall|j: int| 0 <= j < post.entries.len() implies #[trigger] post.pw(-1, qa, j) == pre.pw(-1, qa, j) by {
        assert(post.entries@[j].progress_spec() == pre.entries@[j].progress_spec());
    }
    assert(Set::<int>::range(0, pre.voter_count as int).filter(|j: int| p_ge(post.pw(-1, qa, j), qa))
        =~= Set::<int>::range(0, pre.voter_count as int).filter(|j: int| p_ge(pre.pw(-1, qa, j), qa)));
    assert(post.voters_ge_with(-1, qa, qa) =~= pre.voters_ge_with(-1, qa, qa)) by {
        broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
        let fs = Set::<int>::range(0, pre.voter_count as int).filter(|j: int| p_ge(pre.pw(-1, qa, j), qa));
        assert forall|id: Entry::Id| #[trigger] post.voters_ge_with(-1, qa, qa).contains(id) == pre.voters_ge_with(-1, qa, qa).contains(id) by {
            if post.voters_ge_with(-1, qa, qa).contains(id) {
                let t = choose|t: int| #[trigger] fs.contains(t) && post.entries[t].id_spec() == id;
                assert(post.entries@[t].id_spec() == pre.entries@[t].id_spec());
            }
            if pre.voters_ge_with(-1, qa, qa).contains(id) {
                let t = choose|t: int| #[trigger] fs.contains(t) && pre.entries[t].id_spec() == id;
                assert(post.entries@[t].id_spec() == pre.entries@[t].id_spec());
            }
        }
    }
    assert forall|j: int, k: int| #![trigger post.pw(-1, qa, j), post.pw(-1, qa, k)]
        0 <= j < k < post.voter_count && p_gt(post.pw(-1, qa, k), post.quorum_accepted) implies p_ge(post.pw(-1, qa, j), post.pw(-1, qa, k)) by {
        assert(post.pw(-1, qa, j) == pre.pw(-1, qa, j));
        assert(post.pw(-1, qa, k) == pre.pw(-1, qa, k));
    }
}

/// [O4-3] One entry changed in place (its id kept): the invariant reads the entry at its previous progress
/// (`update_at`'s precondition).
pub proof fn lemma_inv_with_update<Entry: VecProgressEntry, QS: QuorumSet<Id = Entry::Id>>(pre: VecProgress<Entry, QS>, post: VecProgress<Entry, QS>, index: int)
    requires
        pre.inv(),
        0 <= index < pre.entries.len(),
        post.entries.len() == pre.entries.len(),
        forall|j: int| #![trigger post.entries@[j]] 0 <= j < post.entries.len() && j != index ==> post.entries@[j] == pre.entries@[j],
        post.entries@[index].id_spec() == pre.entries@[index].id_spec(),
        post.voter_count == pre.voter_count,
        post.quorum_accepted == pre.quorum_accepted, post.quorum_set == pre.quorum_set,
    ensures
        post.inv_with(index, pre.entries@[index].progress_spec()),
{
    let qa = pre.quorum_accepted;
    let prev = pre.entries@[index].progress_spec();
    assert forall|j: int| 0 <= j < post.entries.len() implies #[trigger] post.pw(index, prev, j) == pre.pw(-1, qa, j) by {
        if j != index { assert(post.entries@[j] == pre.entries@[j]); }
    }
    assert(Set::<int>::range(0, pre.voter_count as int).filter(|j: int| p_ge(post.pw(index, prev, j), qa))
        =~= Set::<int>::range(0, pre.voter_count as int).filter(|j: int| p_ge(pre.pw(-1, qa, j), qa)));
    assert(post.voters_ge_with(index, prev, qa) =~= pre.voters_ge_with(-1, qa, qa)) by {
        broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
        let fs = Set::<int>::range(0, pre.voter_count as int).filter(|j: int| p_ge(pre.pw(-1, qa, j), qa));
        assert forall|id: Entry::Id| #[trigger] post.voters_ge_with(index, prev, qa).contains(id) == pre.voters_ge_with(-1, qa, qa).contains(id) by {
            if post.voters_ge_with(index, prev, qa).contains(id) {
                let t = choose|t: int| #[trigger] fs.contains(t) && post.entries[t].id_spec() == id;
                if t != index { assert(post.entries@[t] == pre.entries@[t]); }
            }
            if pre.voters_ge_with(-1, qa, qa).contains(id) {
                let t = choose|t: int| #[trigger] fs.contains(t) && pre.entries[t].id_spec() == id;
                if t != index { assert(post.entries@[t] == pre.entries@[t]); }
            }
        }
    }
    assert forall|j: int, k: int| #![trigger post.pw(index, prev, j), post.pw(index, prev, k)]
        0 <= j < k < post.voter_count && p_gt(post.pw(index, prev, k), post.quorum_accepted) implies p_ge(post.pw(index, prev, j), post.pw(index, prev, k)) by {
        assert(post.pw(index, prev, j) == pre.pw(-1, qa, j));
        assert(post.pw(index, prev, k) == pre.pw(-1, qa, k));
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


/// A rotation inside the voters keeps the voters at least `q`, for every `q`.
pub proof fn lemma_rotate_at_least<Entry: VecProgressEntry, QS: QuorumSet<Id = Entry::Id>>(pre: VecProgress<Entry, QS>, post: VecProgress<Entry, QS>, r: int, index: int)
    requires
        post.entries@ == rotated(pre.entries@, r, index),
        0 <= r <= index < pre.voter_count <= pre.entries.len(),
        post.voter_count == pre.voter_count,
    ensures
        forall|q: Entry::Progress| #[trigger] post.at_least(q) == pre.at_least(q),
{
    broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
    let vc = pre.voter_count as int;
    let src = |t: int| if t < r || t > index { t } else if t == r { index } else { t - 1 };
    let dst = |t: int| if t < r || t > index { t } else if t == index { r } else { t + 1 };
    assert forall|t: int| 0 <= t < post.entries.len() implies #[trigger] post.entries[t] == pre.entries[src(t)] by {}
    assert forall|q: Entry::Progress| #[trigger] post.at_least(q) == pre.at_least(q) by {
        let fa = |j: int| p_ge(post.entries[j].progress_spec(), q);
        let fb = |j: int| p_ge(pre.entries[j].progress_spec(), q);
        let ga = |j: int| post.entries[j].id_spec();
        let gb = |j: int| pre.entries[j].id_spec();
        assert forall|id: Entry::Id| #[trigger] post.at_least(q).contains(id) == pre.at_least(q).contains(id) by {
            if post.at_least(q).contains(id) {
                let t = choose|t: int| #[trigger] Set::<int>::range(0, vc).filter(fa).contains(t) && ga(t) == id;
                assert(Set::<int>::range(0, vc).filter(fb).contains(src(t)));
            }
            if pre.at_least(q).contains(id) {
                let t = choose|t: int| #[trigger] Set::<int>::range(0, vc).filter(fb).contains(t) && gb(t) == id;
                assert(src(dst(t)) == t);
                assert(Set::<int>::range(0, vc).filter(fa).contains(dst(t)));
            }
        }
        assert(post.at_least(q) =~= pre.at_least(q));
    }
}

/// One entry's progress set (its id kept): the voters at least `q` gain at most that entry's id, and the old state's
/// invariant is the new state's, with that entry read at its old progress.
pub proof fn lemma_set_progress<Entry: VecProgressEntry, QS: QuorumSet<Id = Entry::Id>>(pre: VecProgress<Entry, QS>, mid: VecProgress<Entry, QS>, index: int)
    requires
        0 <= index < pre.entries.len(),
        pre.voter_count <= pre.entries.len(),
        mid.entries.len() == pre.entries.len(),
        forall|j: int| 0 <= j < pre.entries.len() && j != index ==> #[trigger] mid.entries[j] == pre.entries[j],
        mid.entries[index].id_spec() == pre.entries[index].id_spec(),
        mid.voter_count == pre.voter_count, mid.quorum_accepted == pre.quorum_accepted, mid.quorum_set == pre.quorum_set,
    ensures
        forall|q: Entry::Progress| (#[trigger] mid.at_least(q)).subset_of(pre.at_least(q).insert(pre.entries[index].id_spec())),
        pre.inv() ==> mid.inv_with(index, pre.entries[index].progress_spec()),
{
    broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
    let vc = pre.voter_count as int;
    let prev = pre.entries[index].progress_spec();
    let qa = pre.quorum_accepted;
    assert forall|q: Entry::Progress| (#[trigger] mid.at_least(q)).subset_of(pre.at_least(q).insert(pre.entries[index].id_spec())) by {
        let fa = |j: int| p_ge(mid.entries[j].progress_spec(), q);
        let fb = |j: int| p_ge(pre.entries[j].progress_spec(), q);
        let ga = |j: int| mid.entries[j].id_spec();
        assert forall|id: Entry::Id| #[trigger] mid.at_least(q).contains(id) implies pre.at_least(q).insert(pre.entries[index].id_spec()).contains(id) by {
            let t = choose|t: int| #[trigger] Set::<int>::range(0, vc).filter(fa).contains(t) && ga(t) == id;
            if t != index { assert(mid.entries[t] == pre.entries[t]); assert(Set::<int>::range(0, vc).filter(fb).contains(t)); }
        }
    }
    assert forall|j: int| 0 <= j < pre.entries.len() implies #[trigger] mid.pw(index, prev, j) == pre.pw(-1, qa, j) by {}
    if pre.inv() {
        assert forall|j: int, k: int| #![trigger mid.pw(index, prev, j), mid.pw(index, prev, k)]
            0 <= j < k < vc && p_gt(mid.pw(index, prev, k), qa) implies p_ge(mid.pw(index, prev, j), mid.pw(index, prev, k)) by {
            assert(mid.pw(index, prev, j) == pre.pw(-1, qa, j));
            assert(mid.pw(index, prev, k) == pre.pw(-1, qa, k));
        }
        assert(mid.voters_ge_with(index, prev, qa) =~= pre.voters_ge_with(-1, qa, qa)) by {
            let fa = |j: int| p_ge(mid.pw(index, prev, j), qa);
            let fb = |j: int| p_ge(pre.pw(-1, qa, j), qa);
            assert(Set::<int>::range(0, vc).filter(fa) =~= Set::<int>::range(0, vc).filter(fb));
            let ids = Set::<int>::range(0, vc).filter(fb);
            assert forall|id: Entry::Id| #[trigger] mid.voters_ge_with(index, prev, qa).contains(id) == pre.voters_ge_with(-1, qa, qa).contains(id) by {
                if mid.voters_ge_with(index, prev, qa).contains(id) {
                    let t = choose|t: int| #[trigger] ids.contains(t) && mid.entries[t].id_spec() == id;
                    assert(pre.entries[t].id_spec() == id);
                }
                if pre.voters_ge_with(-1, qa, qa).contains(id) {
                    let t = choose|t: int| #[trigger] ids.contains(t) && pre.entries[t].id_spec() == id;
                    assert(mid.entries[t].id_spec() == id);
                }
            }
        }
    }
}


/// [O4-7] One entry's progress set (its id kept): a voter at least `q` after it was one before, or is that entry, at
/// least `q` at its new progress.
pub proof fn lemma_set_progress_at<Entry: VecProgressEntry, QS: QuorumSet<Id = Entry::Id>>(pre: VecProgress<Entry, QS>, mid: VecProgress<Entry, QS>, index: int)
    requires
        0 <= index < pre.entries.len(),
        pre.voter_count <= pre.entries.len(),
        mid.entries.len() == pre.entries.len(),
        forall|j: int| 0 <= j < pre.entries.len() && j != index ==> #[trigger] mid.entries[j] == pre.entries[j],
        mid.entries[index].id_spec() == pre.entries[index].id_spec(),
        mid.voter_count == pre.voter_count,
    ensures
        forall|q: Entry::Progress, x: Entry::Id| #[trigger] mid.at_least(q).contains(x) ==>
            pre.at_least(q).contains(x) || (x == pre.entries[index].id_spec() && p_ge(mid.entries[index].progress_spec(), q)),
{
    broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
    let vc = pre.voter_count as int;
    assert forall|q: Entry::Progress, x: Entry::Id| #[trigger] mid.at_least(q).contains(x) implies
        pre.at_least(q).contains(x) || (x == pre.entries[index].id_spec() && p_ge(mid.entries[index].progress_spec(), q)) by {
        let fa = |j: int| p_ge(mid.entries[j].progress_spec(), q);
        let fb = |j: int| p_ge(pre.entries[j].progress_spec(), q);
        let ga = |j: int| mid.entries[j].id_spec();
        let t = choose|t: int| #[trigger] Set::<int>::range(0, vc).filter(fa).contains(t) && ga(t) == x;
        if t != index { assert(mid.entries[t] == pre.entries[t]); assert(Set::<int>::range(0, vc).filter(fb).contains(t)); }
    }
}

/// The voters at least `q` read only the entries and the voter count.
pub proof fn lemma_at_least_frame<Entry: VecProgressEntry, QS: QuorumSet<Id = Entry::Id>>(a: VecProgress<Entry, QS>, b: VecProgress<Entry, QS>)
    requires a.entries@ == b.entries@, a.voter_count == b.voter_count,
    ensures forall|q: Entry::Progress| #[trigger] a.at_least(q) == b.at_least(q),
{
    broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
    assert forall|q: Entry::Progress| #[trigger] a.at_least(q) == b.at_least(q) by {
        let vc = a.voter_count as int;
        let fa = |j: int| p_ge(a.entries[j].progress_spec(), q);
        let fb = |j: int| p_ge(b.entries[j].progress_spec(), q);
        assert(Set::<int>::range(0, vc).filter(fa) =~= Set::<int>::range(0, vc).filter(fb));
        let ix = Set::<int>::range(0, vc).filter(fa);
        assert forall|id: Entry::Id| #[trigger] a.at_least(q).contains(id) == b.at_least(q).contains(id) by {
            if a.at_least(q).contains(id) { let t = choose|t: int| #[trigger] ix.contains(t) && a.entries[t].id_spec() == id; assert(b.entries[t] == a.entries[t]); }
            if b.at_least(q).contains(id) { let t = choose|t: int| #[trigger] ix.contains(t) && b.entries[t].id_spec() == id; assert(b.entries[t] == a.entries[t]); }
        }
        assert(a.at_least(q) =~= b.at_least(q));
    }
}


/// The facts `VecProgress`'s proofs need of the candidate's progress type (`bool`, ids `u64`).
pub proof fn lemma_vp_facts_bool()
    ensures
        total_order::<bool>(),
        crate::ports::openraft::shims::verus_glue::cmp_agrees::<bool>(),
        default_bottom::<bool>(),
        crate::ports::openraft::shims::verus_glue::clone_is_identity::<u64>(),
        crate::ports::openraft::shims::verus_glue::clone_is_identity::<bool>(),
        crate::ports::openraft::shims::verus_glue::eq_is_structural::<bool>(),
        crate::ports::openraft::shims::verus_glue::eq_is_structural::<u64>(),
{
    crate::ports::openraft::shims::verus_glue::lemma_total_order_bool();
    crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_bool();
    crate::ports::openraft::shims::verus_glue::lemma_progress_facts_bool();
    crate::ports::openraft::shims::verus_glue::lemma_eq_structural_u64();
    crate::ports::openraft::shims::verus_glue::lemma_bool_order();
    assert forall|d: bool| #[trigger] call_ensures(<bool as Default>::default, (), d) implies forall|p: bool| #[trigger] p_ge(p, d) by {
        assert(d == false);
    }
    assert forall|a: &u64, b: u64| #[trigger] call_ensures(<u64 as Clone>::clone, (a,), b) implies b == *a by {}
}


/// [O4-4] Cloning a leader id is the identity (its `Clone` is the copy, T16).
pub proof fn lemma_clone_clid()
    ensures crate::ports::openraft::shims::verus_glue::clone_is_identity::<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf>(),
{
    assert forall|a: &crate::ports::openraft::type_config::alias::CommittedLeaderIdOf, b: crate::ports::openraft::type_config::alias::CommittedLeaderIdOf|
        #[trigger] call_ensures(<crate::ports::openraft::type_config::alias::CommittedLeaderIdOf as Clone>::clone, (a,), b) implies b == *a by {}
}

/// [O4-3] Cloning the leader's quorum set (an `Arc`) is the identity.
pub proof fn lemma_clone_qs()
    ensures crate::ports::openraft::shims::verus_glue::clone_is_identity::<crate::ports::openraft::proposer::LeaderQuorumSet>(),
{
    assert forall|a: &crate::ports::openraft::proposer::LeaderQuorumSet, b: crate::ports::openraft::proposer::LeaderQuorumSet|
        #[trigger] call_ensures(<crate::ports::openraft::proposer::LeaderQuorumSet as Clone>::clone, (a,), b) implies b == *a by {}
}

/// [O4-3] The order facts of the leader's replication progress (`Option<LogId>` values, `u64` ids).
pub proof fn lemma_vp_facts_log_id()
    ensures
        total_order::<Option<crate::ports::openraft::type_config::alias::LogIdOf>>(),
        crate::ports::openraft::shims::verus_glue::cmp_agrees::<Option<crate::ports::openraft::type_config::alias::LogIdOf>>(),
        default_bottom::<Option<crate::ports::openraft::type_config::alias::LogIdOf>>(),
        crate::ports::openraft::shims::verus_glue::clone_is_identity::<u64>(),
        crate::ports::openraft::shims::verus_glue::clone_is_identity::<Option<crate::ports::openraft::type_config::alias::LogIdOf>>(),
        crate::ports::openraft::shims::verus_glue::eq_is_structural::<Option<crate::ports::openraft::type_config::alias::LogIdOf>>(),
        crate::ports::openraft::shims::verus_glue::eq_is_structural::<u64>(),
{
    crate::ports::openraft::shims::verus_glue::lemma_total_order_log_id();
    crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id();
    crate::ports::openraft::shims::verus_glue::lemma_progress_facts_log_id();
    crate::ports::openraft::shims::verus_glue::lemma_eq_structural_u64();
    crate::ports::openraft::shims::verus_glue::lemma_clid_ok_adv();
    broadcast use vstd::laws_cmp::group_laws_cmp;
    assert forall|d: Option<crate::ports::openraft::type_config::alias::LogIdOf>| #[trigger] call_ensures(<Option<crate::ports::openraft::type_config::alias::LogIdOf> as Default>::default, (), d)
        implies forall|p: Option<crate::ports::openraft::type_config::alias::LogIdOf>| #[trigger] p_ge(p, d) by {
        assert(d is None);
    }
    assert forall|a: &u64, b: u64| #[trigger] call_ensures(<u64 as Clone>::clone, (a,), b) implies b == *a by {}
}

/// [O4-7] The order facts of the leader's read clock (`Option<HostInstant>` values, `u64` ids).
pub proof fn lemma_vp_facts_instant()
    ensures
        total_order::<Option<crate::ports::openraft::shims::host_runtime::HostInstant>>(),
        crate::ports::openraft::shims::verus_glue::cmp_agrees::<Option<crate::ports::openraft::shims::host_runtime::HostInstant>>(),
        default_bottom::<Option<crate::ports::openraft::shims::host_runtime::HostInstant>>(),
        crate::ports::openraft::shims::verus_glue::clone_is_identity::<u64>(),
        crate::ports::openraft::shims::verus_glue::clone_is_identity::<Option<crate::ports::openraft::shims::host_runtime::HostInstant>>(),
        crate::ports::openraft::shims::verus_glue::eq_is_structural::<Option<crate::ports::openraft::shims::host_runtime::HostInstant>>(),
        crate::ports::openraft::shims::verus_glue::eq_is_structural::<u64>(),
{
    crate::ports::openraft::shims::verus_glue::lemma_total_order_instant();
    crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_instant();
    crate::ports::openraft::shims::verus_glue::lemma_progress_facts_instant();
    crate::ports::openraft::shims::verus_glue::lemma_eq_structural_u64();
    crate::ports::openraft::shims::verus_glue::lemma_eq_structural_instant();
    broadcast use vstd::laws_cmp::group_laws_cmp;
    assert forall|d: Option<crate::ports::openraft::shims::host_runtime::HostInstant>| #[trigger] call_ensures(<Option<crate::ports::openraft::shims::host_runtime::HostInstant> as Default>::default, (), d)
        implies forall|p: Option<crate::ports::openraft::shims::host_runtime::HostInstant>| #[trigger] p_ge(p, d) by {
        assert(d is None);
        assert forall|p: Option<crate::ports::openraft::shims::host_runtime::HostInstant>| #[trigger] p_ge(p, d) by {
            if let Some(x) = p { crate::ports::openraft::shims::verus_glue::lemma_instant_order(x, x, x); }
        }
    }
    assert forall|a: &u64, b: u64| #[trigger] call_ensures(<u64 as Clone>::clone, (a,), b) implies b == *a by {}
}

/// Every element of `s2` is one of `s1`'s. (The inner existential is wrapped in `contains`: a quantified
/// postcondition whose inner `exists` mentions the outer variable is not matched by the same assertion, the outer
/// trigger term never being ground in the negated goal.)
pub open spec fn members_of<E>(s2: Seq<E>, s1: Seq<E>) -> bool {
    forall|t: int| #![trigger s2[t]] 0 <= t < s2.len() ==> s1.contains(s2[t])
}

/// [O4-3] A rotation within the voter prefix keeps the voters (as values).
pub proof fn lemma_rotated_members<E>(s: Seq<E>, m: int, index: int, vc: int)
    requires 0 <= m <= index < vc <= s.len(),
    ensures members_of(rotated(s, m, index).take(vc), s.take(vc)),
{
    let r = rotated(s, m, index);
    assert forall|t: int| #![trigger r.take(vc)[t]] 0 <= t < vc implies s.take(vc).contains(r.take(vc)[t]) by {
        let k = if t < m || t > index { t } else if t == m { index } else { t - 1 };
        assert(r[t] == s[k]);
        assert(s.take(vc)[k] == s[k]);
    }
}

pub proof fn lemma_members_refl<E>(s: Seq<E>)
    ensures members_of(s, s),
{
    assert forall|t: int| #![trigger s[t]] 0 <= t < s.len() implies s.contains(s[t]) by {}
}

/// [O8-3d] A rotation within the entries keeps every entry (as a value): the learners beyond `index` stay in place.
pub proof fn lemma_rotated_members_all<E>(s: Seq<E>, m: int, index: int)
    requires 0 <= m <= index < s.len(),
    ensures members_of(rotated(s, m, index), s),
{
    let r = rotated(s, m, index);
    assert forall|t: int| #![trigger r[t]] 0 <= t < r.len() implies s.contains(r[t]) by {
        let k = if t < m || t > index { t } else if t == m { index } else { t - 1 };
        assert(r[t] == s[k]);
    }
}

/// `e` is a result of `f`.
pub open spec fn is_fresh<A, E, F: Fn(A) -> E>(f: F, e: E) -> bool {
    exists|x: A| #[trigger] call_ensures(f, (x,), e)
}

/// The first `n` elements are results of `f` (fresh entries).
pub open spec fn all_fresh<A, E, F: Fn(A) -> E>(f: F, es: Seq<E>, n: int) -> bool {
    forall|t: int| #![trigger es[t]] 0 <= t < n ==> is_fresh(f, es[t])
}

/// [S9 §4f, O8-3d] An entry kept from a map of old entries (the same value: id, progress and data).
pub open spec fn kept_in<K, E>(m: Map<K, E>, e: E) -> bool {
    exists|k: K| #[trigger] m.dom().contains(k) && m[k] == e
}

/// Every element is kept from the map or fresh (`f`'s result).
pub open spec fn kept_or_fresh_map<K, A, E, F: Fn(A) -> E>(f: F, m: Map<K, E>, es: Seq<E>) -> bool {
    forall|t: int| #![trigger es[t]] 0 <= t < es.len() ==> kept_in(m, es[t]) || is_fresh(f, es[t])
}

/// Every element is one of the old entries (the same value) or fresh: `upgrade_quorum_set` keeps the progress of
/// the ids that stay and starts the new ones with `f`.
pub open spec fn kept_or_fresh<A, E, F: Fn(A) -> E>(f: F, olds: Seq<E>, news: Seq<E>) -> bool {
    forall|t: int| #![trigger news[t]] 0 <= t < news.len() ==> olds.contains(news[t]) || is_fresh(f, news[t])
}

/// A permutation keeps "kept or fresh".
pub proof fn lemma_kept_perm<K, A, E, F: Fn(A) -> E>(f: F, m: Map<K, E>, s1: Seq<E>, s2: Seq<E>)
    requires kept_or_fresh_map(f, m, s1), members_of(s2, s1),
    ensures kept_or_fresh_map(f, m, s2),
{
    assert forall|t: int| #![trigger s2[t]] 0 <= t < s2.len() implies kept_in(m, s2[t]) || is_fresh(f, s2[t]) by {
        assert(s1.contains(s2[t]));
        let k = choose|k: int| 0 <= k < s1.len() && s1[k] == s2[t];
        assert(s1[k] == s2[t]);
    }
}

/// A permutation keeps "every element is one of the old ones".
pub proof fn lemma_perm_member<E>(s1: Seq<E>, s2: Seq<E>)
    requires s2.to_multiset() == s1.to_multiset(),
    ensures members_of(s2, s1),
{
    s1.to_multiset_ensures();
    s2.to_multiset_ensures();
    assert forall|t: int| #![trigger s2[t]] 0 <= t < s2.len() implies s1.contains(s2[t]) by {
        let x = s2[t];
        assert(s2.contains(x));
        assert(s2.to_multiset().count(x) > 0);
        assert(s1.to_multiset().count(x) > 0);
    }
}

/// Fresh entries stay fresh through a permutation.
pub proof fn lemma_fresh_perm<A, E, F: Fn(A) -> E>(f: F, s1: Seq<E>, s2: Seq<E>)
    requires all_fresh(f, s1, s1.len() as int), members_of(s2, s1),
    ensures all_fresh(f, s2, s2.len() as int),
{
    assert forall|t: int| #![trigger s2[t]] 0 <= t < s2.len() implies is_fresh(f, s2[t]) by {
        assert(s1.contains(s2[t]));
        let k = choose|k: int| 0 <= k < s1.len() && s1[k] == s2[t];
        assert(is_fresh(f, s1[k]));
    }
}


/// A candidate's tally built from `IdVal::new_default` starts empty: every voter's value is `bool`'s default, `false`.
pub broadcast proof fn lemma_fresh_tally_empty<QS: QuorumSet<Id = u64>>(vp: VecProgress<crate::ports::openraft::quorum_set::IdVal<u64, bool>, QS>)
    requires #[trigger] all_fresh(crate::ports::openraft::quorum_set::IdVal::<u64, bool>::new_default, vp.entries@, vp.voter_count as int),
    ensures vp.at_least(true) == Set::<u64>::empty(),
{
    broadcast use vstd::set::Set::lemma_map_contains, vstd::set::lemma_set_filter;
    crate::ports::openraft::shims::verus_glue::lemma_bool_order();
    let f = |j: int| p_ge(vp.entries[j].progress_spec(), true);
    assert forall|j: int| #[trigger] Set::<int>::range(0, vp.voter_count as int).contains(j) implies !f(j) by {
        assert(is_fresh(crate::ports::openraft::quorum_set::IdVal::<u64, bool>::new_default, vp.entries@[j]));
        let x = choose|x: u64| #[trigger] call_ensures(crate::ports::openraft::quorum_set::IdVal::<u64, bool>::new_default, (x,), vp.entries@[j]);
        assert(vp.entries[j].val == false);
    }
    assert(Set::<int>::range(0, vp.voter_count as int).filter(f) =~= Set::<int>::empty());
    assert(vp.at_least(true) =~= Set::<u64>::empty());
}

} // verus!
