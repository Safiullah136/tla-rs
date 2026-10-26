//! G1, the zero-cycle gate: what `Builder::is_acyclic` decides, and how it discharges the
//! Combined model's `no_zero_cycle`.
//!
//! The model assumes that every proper cycle strictly advances every timestamp
//! (`Dataflow::no_zero_cycle`: could-result-in is then antisymmetric, and the exchange proof
//! applies). Timely only prints a warning when a cycle of zero summaries exists. The gate splits
//! the assumption in two: `no_zero_path`, no proper cycle sums to zero, which the check decides on
//! the finite graph (`is_acyclic` is Kahn's algorithm on the zero-summary edges), and the
//! strict-advance law `advance_law`, a non-zero summary moves every timestamp strictly, which is
//! a property of the timestamp type (vacuous for `Root`, inherited by `Product`, and for the
//! integers the headroom assumption of G3: `usize::MAX + 1` saturates).

use vstd::prelude::*;
use crate::ports::timely::alpha::{Nodes, Edges, dataflow_of_parts, builder_shape, builder_dataflow, builder_summary, loc_index, loc_of_index, num_locations, shape_nonneg, node_offset, lemma_node_offset_mono, lemma_loc_index_inverse, lemma_index_loc_inverse, laws_hold, po_of, sm_of, results_in_of, conn_summaries};
use crate::ports::timely::outputs::{shape_bounds, edges_ok, builder_pre, lemma_builder_dataflow_wf, lemma_conn_summaries_rev};
use crate::ports::timely::progress::{Location, Port, Target};
use crate::ports::timely::progress::operate::PortConnectivity;
use crate::ports::timely::progress::frontier::Antichain;
use crate::ports::timely::progress::reachability::{Builder, Tracker};
use crate::ports::timely::progress::timestamp::{Timestamp, PathSummary, Root};
use crate::ports::timely::order::{PartialOrder, Product};
use crate::protocol::Timely::graph::{Dataflow, Edge, path, path_sum, lemma_plus_zero};
use crate::protocol::Timely::zmset::{sum_int, lemma_sum_int_congr, lemma_sum_int_pick_changed, lemma_sum_int_nonneg, lemma_sum_int_ge, lemma_sum_int_zero};

verus! {

// -------------------------------------------------------------------------------------------
// The two halves of `no_zero_cycle`
// -------------------------------------------------------------------------------------------

/// No proper cycle sums to zero.
pub open spec fn no_zero_path<T, S>(g: Dataflow<T, S>) -> bool {
    forall|l: int, xs: Seq<Edge<S>>| #[trigger] path(g, l, l, xs) && xs.len() > 0 ==> path_sum(g, xs) != g.sm.zero
}

/// The strict-advance law: a non-zero summary moves every timestamp strictly.
pub open spec fn advance_law<T: Timestamp>() -> bool {
    forall|t: T, s: T::Summary| #![trigger s.spec_results_in(t)]
        s != T::Summary::spec_zero() ==> t.spec_less_than(&s.spec_results_in(t))
}

/// The two halves give the model's assumption, for a graph over the trait specs.
pub proof fn lemma_no_zero_cycle<T: Timestamp>(g: Dataflow<T, T::Summary>)
    requires
        laws_hold::<T>(), advance_law::<T>(),
        g.po == po_of::<T>(), g.results_in == results_in_of::<T>(), g.sm == sm_of::<T>(),
        no_zero_path(g),
    ensures g.no_zero_cycle(),
{
    reveal(laws_hold);
    assert forall|l: int, xs: Seq<Edge<T::Summary>>, t: T| #[trigger] path(g, l, l, xs) && xs.len() > 0
        implies g.po.lt(t, #[trigger] (g.results_in)(t, path_sum(g, xs))) by {
        let s = path_sum(g, xs);
        assert(s != T::Summary::spec_zero());
        assert(t.spec_less_than(&s.spec_results_in(t)));
        assert((g.results_in)(t, s) == s.spec_results_in(t));
        assert((g.po.le)(t, s.spec_results_in(t)) == t.spec_less_equal(&s.spec_results_in(t)));
    }
}

/// [G1] The tracker's ghost flag is justified by its graph: set only by the gated `build`, after
/// the check. Opaque, and a function of the tables, so that every tracker method keeps it for free.
#[verifier::opaque]
pub open spec fn acyclic_flag_ok<T: Timestamp>(flag: bool, shape: Seq<(int, int)>, nodes: Nodes<T>, edges: Edges) -> bool {
    flag ==> (laws_hold::<T>() ==> no_zero_path(dataflow_of_parts::<T>(shape, nodes, edges)))
}

/// `Root` has one summary, zero: the law is vacuous.
pub proof fn lemma_advance_root()
    ensures advance_law::<Root>(),
{
    assert forall|t: Root, s: Root| #![trigger s.spec_results_in(t)] s != Root::spec_zero() implies t.spec_less_than(&s.spec_results_in(t)) by {
        assert(s == Root);
    }
}

/// A summary moves a timestamp at or above it (zero is least, `results_in` is monotone).
pub proof fn lemma_results_in_ge<T: Timestamp>(t: T, s: T::Summary)
    requires laws_hold::<T>(),
    ensures t.spec_less_equal(&s.spec_results_in(t)),
{
    reveal(laws_hold);
    assert(T::Summary::spec_zero().spec_results_in(t) == t);
    assert(T::Summary::spec_zero().spec_less_equal(&s));
    assert(t.spec_less_equal(&t));
}

/// The strict order is the order with inequality.
pub proof fn lemma_lt_parts<T: Timestamp>(a: T, b: T)
    requires laws_hold::<T>(),
    ensures a.spec_less_than(&b) <==> a.spec_less_equal(&b) && a != b,
{
    reveal(laws_hold);
}

/// A pair advances strictly when its components do.
pub proof fn lemma_advance_product<A: Timestamp, B: Timestamp>()
    requires laws_hold::<A>(), laws_hold::<B>(), laws_hold::<Product<A, B>>(), advance_law::<A>(), advance_law::<B>(),
    ensures advance_law::<Product<A, B>>(),
{
    assert forall|t: Product<A, B>, s: Product<A::Summary, B::Summary>| #![trigger s.spec_results_in(t)]
        s != <Product<A::Summary, B::Summary> as PathSummary<Product<A, B>>>::spec_zero() implies t.spec_less_than(&s.spec_results_in(t)) by {
        let r = s.spec_results_in(t);
        lemma_results_in_ge::<A>(t.outer, s.outer);
        lemma_results_in_ge::<B>(t.inner, s.inner);
        assert(t.spec_less_equal(&r));
        if s.outer != A::Summary::spec_zero() {
            assert(t.outer.spec_less_than(&r.outer));
            lemma_lt_parts::<A>(t.outer, r.outer);
        } else {
            assert(s.inner != B::Summary::spec_zero());
            assert(t.inner.spec_less_than(&r.inner));
            lemma_lt_parts::<B>(t.inner, r.inner);
        }
        assert(t != r);
        lemma_lt_parts::<Product<A, B>>(t, r);
    }
}

// -------------------------------------------------------------------------------------------
// The zero-summary slots the check counts
// -------------------------------------------------------------------------------------------
//
// `is_acyclic` charges one in-degree per *slot*: every stashed edge into an input, and every
// zero element of a connectivity entry into an output. Slots are grouped by their source
// location (the order the check both loads and discharges them in); `slots_from(b, i)` lists the
// targets of location `i`'s slots.

/// The number of entries equal to `j`.
pub open spec fn cnt(s: Seq<int>, j: int) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { cnt(s.drop_last(), j) + (if s.last() == j { 1int } else { 0int }) }
}

/// The slots of the first `m` elements of an entry for output `q` of node `n`: one per zero
/// element, into output `(n, q)`.
pub open spec fn elem_slots<S: PathSummary<T>, T: Timestamp>(shape: Seq<(int, int)>, n: int, q: usize, xs: Seq<S>, m: int) -> Seq<int>
    decreases m,
{
    if m <= 0 {
        Seq::empty()
    } else {
        elem_slots::<S, T>(shape, n, q, xs, m - 1)
            + (if xs[m - 1] == S::spec_zero() { Seq::<int>::empty().push(loc_index(shape, Location { node: n as usize, port: Port::Source(q) })) } else { Seq::<int>::empty() })
    }
}

/// The slots of one connectivity entry `(output, antichain)` of an input of node `n`.
pub open spec fn entry_slots<S: PathSummary<T>, T: Timestamp>(shape: Seq<(int, int)>, n: int, e: (usize, Antichain<S>)) -> Seq<int> {
    elem_slots::<S, T>(shape, n, e.0, e.1@, e.1@.len() as int)
}

/// The slots of the first `k` entries of an input's connectivity.
pub open spec fn entries_slots<S: PathSummary<T>, T: Timestamp>(shape: Seq<(int, int)>, n: int, es: Seq<(usize, Antichain<S>)>, k: int) -> Seq<int>
    decreases k,
{
    if k <= 0 { Seq::empty() } else { entries_slots::<S, T>(shape, n, es, k - 1) + entry_slots::<S, T>(shape, n, es[k - 1]) }
}

/// The targets of location `i`'s slots: an output's stashed edges, an input's zero summaries.
pub open spec fn slots_from<T: Timestamp>(b: Builder<T>, i: int) -> Seq<int> {
    let shape = builder_shape(b);
    let l = loc_of_index(shape, i);
    match l.port {
        Port::Source(q) => b.edges@[l.node as int]@[q as int]@.map_values(|t: Target| loc_index(shape, Location { node: t.node, port: Port::Target(t.port) })),
        Port::Target(p) => {
            let es = b.nodes@[l.node as int]@[p as int].spec_entries();
            entries_slots::<T::Summary, T>(shape, l.node as int, es, es.len() as int)
        }
    }
}

/// The slots into `j` from the locations in `sel` (among the first `n`).
pub open spec fn sum_sel<T: Timestamp>(b: Builder<T>, sel: Set<int>, j: int, n: int) -> int {
    sum_int(|i: int| if sel.contains(i) { cnt(slots_from(b, i), j) } else { 0 }, n)
}

/// What the check needs of the builder: well-formed tables, index bounds, edges in range
/// (`builder_pre` without the "at least one location" clause the output contract needs).
pub open spec fn check_pre<T: Timestamp>(b: Builder<T>) -> bool {
    &&& b.wf()
    &&& shape_ok(builder_shape(b))
    &&& edges_ok(b)
}

/// The per-node offsets the check computes.
pub open spec fn offsets_ok(shape: Seq<(int, int)>, offsets: Seq<usize>) -> bool {
    &&& offsets.len() == shape.len()
    &&& forall|n: int| 0 <= n < shape.len() ==> (#[trigger] offsets[n]) as int == node_offset(shape, n)
}

/// Every worklist entry's index is below `bound` (the fill order is the index order).
pub open spec fn wl_below(shape: Seq<(int, int)>, wl: Seq<Location>, bound: int) -> bool {
    forall|k: int| 0 <= k < wl.len() ==> loc_index(shape, #[trigger] wl[k]) < bound
}

// --- counting lemmas ---

pub proof fn lemma_cnt_nonneg(s: Seq<int>, j: int)
    ensures cnt(s, j) >= 0,
    decreases s.len(),
{
    if s.len() > 0 { lemma_cnt_nonneg(s.drop_last(), j); }
}

pub proof fn lemma_cnt_push(s: Seq<int>, x: int, j: int)
    ensures cnt(s.push(x), j) == cnt(s, j) + (if x == j { 1int } else { 0int }),
{
    assert(s.push(x).drop_last() =~= s);
    assert(s.push(x).last() == x);
}

pub proof fn lemma_cnt_empty(j: int)
    ensures cnt(Seq::<int>::empty(), j) == 0,
{
}

pub proof fn lemma_cnt_add(a: Seq<int>, c: Seq<int>, j: int)
    ensures cnt(a + c, j) == cnt(a, j) + cnt(c, j),
    decreases c.len(),
{
    if c.len() == 0 {
        assert(a + c =~= a);
    } else {
        let c1 = c.drop_last();
        lemma_cnt_add(a, c1, j);
        assert((a + c1).push(c.last()) =~= a + c);
        lemma_cnt_push(a + c1, c.last(), j);
        assert(c1.push(c.last()) =~= c);
        lemma_cnt_push(c1, c.last(), j);
    }
}

/// `take(k + 1)` is `take(k)` plus the element.
pub proof fn lemma_cnt_take_succ(s: Seq<int>, k: int, j: int)
    requires 0 <= k < s.len(),
    ensures cnt(s.take(k + 1), j) == cnt(s.take(k), j) + (if s[k] == j { 1int } else { 0int }),
{
    assert(s.take(k + 1) =~= s.take(k).push(s[k]));
    lemma_cnt_push(s.take(k), s[k], j);
}

pub proof fn lemma_cnt_take_le(s: Seq<int>, k: int, j: int)
    requires 0 <= k <= s.len(),
    ensures cnt(s.take(k), j) <= cnt(s, j),
    decreases s.len() - k,
{
    if k == s.len() {
        assert(s.take(k) =~= s);
    } else {
        lemma_cnt_take_succ(s, k, j);
        lemma_cnt_take_le(s, k + 1, j);
    }
}

pub proof fn lemma_cnt_take_all(s: Seq<int>, j: int)
    ensures cnt(s.take(s.len() as int), j) == cnt(s, j),
{
    assert(s.take(s.len() as int) =~= s);
}

/// An element of the sequence is counted.
pub proof fn lemma_cnt_contains(s: Seq<int>, j: int)
    requires s.contains(j),
    ensures cnt(s, j) > 0,
    decreases s.len(),
{
    let i = choose|i: int| 0 <= i < s.len() && s[i] == j;
    if i == s.len() - 1 {
        lemma_cnt_nonneg(s.drop_last(), j);
    } else {
        assert(s.drop_last()[i] == j);
        assert(s.drop_last().contains(j));
        lemma_cnt_contains(s.drop_last(), j);
    }
}

// --- sums over a selection ---

pub proof fn lemma_sum_sel_nonneg<T: Timestamp>(b: Builder<T>, sel: Set<int>, j: int, n: int)
    ensures sum_sel(b, sel, j, n) >= 0,
{
    let g = |i: int| if sel.contains(i) { cnt(slots_from(b, i), j) } else { 0 };
    assert forall|i: int| 0 <= i < n implies #[trigger] g(i) >= 0 by { lemma_cnt_nonneg(slots_from(b, i), j); }
    lemma_sum_int_nonneg(g, n);
}

pub proof fn lemma_sum_sel_empty<T: Timestamp>(b: Builder<T>, j: int, n: int)
    ensures sum_sel(b, Set::<int>::empty(), j, n) == 0,
{
    let g = |i: int| if Set::<int>::empty().contains(i) { cnt(slots_from(b, i), j) } else { 0 };
    lemma_sum_int_congr(g, |i: int| 0int, n);
    lemma_sum_int_zero(n);
}

/// Adding a location to the selection adds its slots.
pub proof fn lemma_sum_sel_insert<T: Timestamp>(b: Builder<T>, sel: Set<int>, i: int, j: int, n: int)
    requires 0 <= i < n, !sel.contains(i),
    ensures sum_sel(b, sel.insert(i), j, n) == sum_sel(b, sel, j, n) + cnt(slots_from(b, i), j),
{
    let g = |x: int| if sel.contains(x) { cnt(slots_from(b, x), j) } else { 0 };
    let h = |x: int| if sel.insert(i).contains(x) { cnt(slots_from(b, x), j) } else { 0 };
    assert forall|x: int| 0 <= x < n && x != i implies #[trigger] h(x) == g(x) by {}
    assert(h(i) == g(i) + cnt(slots_from(b, i), j));
    lemma_sum_int_pick_changed(g, h, n, i, cnt(slots_from(b, i), j));
}

/// Removing a location from the selection removes its slots.
pub proof fn lemma_sum_sel_remove<T: Timestamp>(b: Builder<T>, sel: Set<int>, i: int, j: int, n: int)
    requires 0 <= i < n, sel.contains(i),
    ensures sum_sel(b, sel.remove(i), j, n) == sum_sel(b, sel, j, n) - cnt(slots_from(b, i), j),
{
    let g = |x: int| if sel.contains(x) { cnt(slots_from(b, x), j) } else { 0 };
    let h = |x: int| if sel.remove(i).contains(x) { cnt(slots_from(b, x), j) } else { 0 };
    assert forall|x: int| 0 <= x < n && x != i implies #[trigger] h(x) == g(x) by {}
    assert(h(i) == g(i) - cnt(slots_from(b, i), j));
    lemma_sum_int_pick_changed(g, h, n, i, -cnt(slots_from(b, i), j));
}

/// A selected location's slots are within the sum.
pub proof fn lemma_sum_sel_ge<T: Timestamp>(b: Builder<T>, sel: Set<int>, i: int, j: int, n: int)
    requires 0 <= i < n, sel.contains(i),
    ensures sum_sel(b, sel, j, n) >= cnt(slots_from(b, i), j),
{
    lemma_sum_sel_remove(b, sel, i, j, n);
    lemma_sum_sel_nonneg(b, sel.remove(i), j, n);
}

/// Two selections that agree below `n` give the same sum.
pub proof fn lemma_sum_sel_congr<T: Timestamp>(b: Builder<T>, s1: Set<int>, s2: Set<int>, j: int, n: int)
    requires forall|i: int| 0 <= i < n ==> (s1.contains(i) <==> s2.contains(i)),
    ensures sum_sel(b, s1, j, n) == sum_sel(b, s2, j, n),
{
    let g = |x: int| if s1.contains(x) { cnt(slots_from(b, x), j) } else { 0 };
    let h = |x: int| if s2.contains(x) { cnt(slots_from(b, x), j) } else { 0 };
    assert forall|x: int| 0 <= x < n implies #[trigger] g(x) == h(x) by {}
    lemma_sum_int_congr(g, h, n);
}

// --- a zero summary between two locations is a slot ---

/// A zero element among the first `m` is a slot.
pub proof fn lemma_elem_slots_contains<S: PathSummary<T>, T: Timestamp>(shape: Seq<(int, int)>, n: int, q: usize, xs: Seq<S>, m: int, k: int)
    requires 0 <= k < m <= xs.len(), xs[k] == S::spec_zero(),
    ensures elem_slots::<S, T>(shape, n, q, xs, m).contains(loc_index(shape, Location { node: n as usize, port: Port::Source(q) })),
    decreases m,
{
    let tgt = loc_index(shape, Location { node: n as usize, port: Port::Source(q) });
    let prev = elem_slots::<S, T>(shape, n, q, xs, m - 1);
    if k == m - 1 {
        let one = Seq::<int>::empty().push(tgt);
        assert((prev + one)[prev.len() as int] == tgt);
    } else {
        lemma_elem_slots_contains::<S, T>(shape, n, q, xs, m - 1, k);
        let z = choose|z: int| 0 <= z < prev.len() && prev[z] == tgt;
        let cur = elem_slots::<S, T>(shape, n, q, xs, m);
        assert(cur[z] == tgt);
    }
}

/// An entry's zero element is a slot into the entry's output.
pub proof fn lemma_entries_slots_contains<S: PathSummary<T>, T: Timestamp>(shape: Seq<(int, int)>, n: int, es: Seq<(usize, Antichain<S>)>, k: int, j: int, m: int)
    requires 0 <= j < k <= es.len(), 0 <= m < es[j].1@.len(), es[j].1@[m] == S::spec_zero(),
    ensures entries_slots::<S, T>(shape, n, es, k).contains(loc_index(shape, Location { node: n as usize, port: Port::Source(es[j].0) })),
    decreases k,
{
    let tgt = loc_index(shape, Location { node: n as usize, port: Port::Source(es[j].0) });
    let prev = entries_slots::<S, T>(shape, n, es, k - 1);
    if j == k - 1 {
        let e = es[k - 1];
        lemma_elem_slots_contains::<S, T>(shape, n, e.0, e.1@, e.1@.len() as int, m);
        let sl = entry_slots::<S, T>(shape, n, e);
        let z = choose|z: int| 0 <= z < sl.len() && sl[z] == tgt;
        assert((prev + sl)[prev.len() + z] == tgt);
    } else {
        lemma_entries_slots_contains::<S, T>(shape, n, es, k - 1, j, m);
        let z = choose|z: int| 0 <= z < prev.len() && prev[z] == tgt;
        assert((prev + entry_slots::<S, T>(shape, n, es[k - 1]))[z] == tgt);
    }
}

// --- the steps the check takes through the slots ---

/// One more element: one more slot when it is zero.
pub proof fn lemma_elem_slots_step<S: PathSummary<T>, T: Timestamp>(shape: Seq<(int, int)>, n: int, q: usize, xs: Seq<S>, m: int, j: int)
    requires 0 <= m < xs.len(),
    ensures
        cnt(elem_slots::<S, T>(shape, n, q, xs, m + 1), j) == cnt(elem_slots::<S, T>(shape, n, q, xs, m), j)
            + (if xs[m] == S::spec_zero() && j == loc_index(shape, Location { node: n as usize, port: Port::Source(q) }) { 1int } else { 0int }),
{
    let prev = elem_slots::<S, T>(shape, n, q, xs, m);
    let tgt = loc_index(shape, Location { node: n as usize, port: Port::Source(q) });
    if xs[m] == S::spec_zero() {
        assert(prev + Seq::<int>::empty().push(tgt) =~= prev.push(tgt));
        lemma_cnt_push(prev, tgt, j);
    } else {
        assert(prev + Seq::<int>::empty() =~= prev);
    }
}

/// One more entry: its slots.
pub proof fn lemma_entries_slots_step<S: PathSummary<T>, T: Timestamp>(shape: Seq<(int, int)>, n: int, es: Seq<(usize, Antichain<S>)>, k: int, j: int)
    requires 0 <= k < es.len(),
    ensures cnt(entries_slots::<S, T>(shape, n, es, k + 1), j) == cnt(entries_slots::<S, T>(shape, n, es, k), j) + cnt(entry_slots::<S, T>(shape, n, es[k]), j),
{
    lemma_cnt_add(entries_slots::<S, T>(shape, n, es, k), entry_slots::<S, T>(shape, n, es[k]), j);
}

pub proof fn lemma_elem_slots_mono<S: PathSummary<T>, T: Timestamp>(shape: Seq<(int, int)>, n: int, q: usize, xs: Seq<S>, m1: int, m2: int, j: int)
    requires 0 <= m1 <= m2 <= xs.len(),
    ensures cnt(elem_slots::<S, T>(shape, n, q, xs, m1), j) <= cnt(elem_slots::<S, T>(shape, n, q, xs, m2), j),
    decreases m2 - m1,
{
    if m1 < m2 {
        lemma_elem_slots_step::<S, T>(shape, n, q, xs, m1, j);
        lemma_elem_slots_mono::<S, T>(shape, n, q, xs, m1 + 1, m2, j);
    }
}

pub proof fn lemma_entries_slots_mono<S: PathSummary<T>, T: Timestamp>(shape: Seq<(int, int)>, n: int, es: Seq<(usize, Antichain<S>)>, k1: int, k2: int, j: int)
    requires 0 <= k1 <= k2 <= es.len(),
    ensures cnt(entries_slots::<S, T>(shape, n, es, k1), j) <= cnt(entries_slots::<S, T>(shape, n, es, k2), j),
    decreases k2 - k1,
{
    if k1 < k2 {
        lemma_entries_slots_step::<S, T>(shape, n, es, k1, j);
        lemma_cnt_nonneg(entry_slots::<S, T>(shape, n, es[k1]), j);
        lemma_entries_slots_mono::<S, T>(shape, n, es, k1 + 1, k2, j);
    }
}

/// What the check has charged so far of input `(n, p)`'s slots: the first `k` entries whole and
/// the first `m` elements of entry `k`.
pub open spec fn target_processed<S: PathSummary<T>, T: Timestamp>(shape: Seq<(int, int)>, n: int, es: Seq<(usize, Antichain<S>)>, k: int, m: int) -> Seq<int> {
    entries_slots::<S, T>(shape, n, es, k) + elem_slots::<S, T>(shape, n, es[k].0, es[k].1@, m)
}

/// The charged slots are among the input's slots.
pub proof fn lemma_target_processed_le<S: PathSummary<T>, T: Timestamp>(shape: Seq<(int, int)>, n: int, es: Seq<(usize, Antichain<S>)>, k: int, m: int, j: int)
    requires 0 <= k < es.len(), 0 <= m <= es[k].1@.len(),
    ensures cnt(target_processed::<S, T>(shape, n, es, k, m), j) <= cnt(entries_slots::<S, T>(shape, n, es, es.len() as int), j),
{
    lemma_cnt_add(entries_slots::<S, T>(shape, n, es, k), elem_slots::<S, T>(shape, n, es[k].0, es[k].1@, m), j);
    lemma_elem_slots_mono::<S, T>(shape, n, es[k].0, es[k].1@, m, es[k].1@.len() as int, j);
    lemma_entries_slots_step::<S, T>(shape, n, es, k, j);
    lemma_entries_slots_mono::<S, T>(shape, n, es, k + 1, es.len() as int, j);
}

/// A zero summary from location `i` to location `j` in the builder's graph is one of `i`'s slots.
pub proof fn lemma_zero_edge_slot<T: Timestamp>(b: Builder<T>, i: int, j: int)
    requires
        check_pre(b), 0 <= i < num_locations(builder_shape(b)), 0 <= j < num_locations(builder_shape(b)),
        builder_dataflow(b).summary(i, j).contains(T::Summary::spec_zero()),
    ensures cnt(slots_from(b, i), j) > 0,
{
    let shape = builder_shape(b);
    let li = loc_of_index(shape, i);
    let lj = loc_of_index(shape, j);
    lemma_index_loc_inverse(shape, i);
    lemma_index_loc_inverse(shape, j);
    assert(builder_summary(b, li, lj).contains(T::Summary::spec_zero()));
    match (li.port, lj.port) {
        (Port::Source(q), Port::Target(p)) => {
            let t = Target { node: lj.node, port: p };
            assert(b.edges@[li.node as int]@[q as int]@.contains(t));
            let k = choose|k: int| 0 <= k < b.edges@[li.node as int]@[q as int]@.len() && b.edges@[li.node as int]@[q as int]@[k] == t;
            let sl = slots_from(b, i);
            assert(sl[k] == loc_index(shape, Location { node: t.node, port: Port::Target(t.port) }));
            assert(Location { node: t.node, port: Port::Target(t.port) } == lj);
            assert(sl[k] == j);
            assert(sl.contains(j));
            lemma_cnt_contains(sl, j);
        }
        (Port::Target(p), Port::Source(q)) => {
            assert(li.node == lj.node);
            let es = b.nodes@[li.node as int]@[p as int].spec_entries();
            lemma_conn_summaries_rev(es, q as int, T::Summary::spec_zero());
            let (jj, m) = choose|jj: int, m: int| 0 <= jj < es.len() && es[jj].0 == q && 0 <= m < es[jj].1@.len() && #[trigger] es[jj].1@[m] == T::Summary::spec_zero();
            lemma_entries_slots_contains::<T::Summary, T>(shape, li.node as int, es, es.len() as int, jj, m);
            assert(Location { node: li.node, port: Port::Source(es[jj].0) } == lj);
            assert(slots_from(b, i).contains(j));
            lemma_cnt_contains(slots_from(b, i), j);
        }
        _ => { assert(false); }
    }
}

// --- a zero sum has zero labels; an order along the slots forbids a zero cycle ---

/// Each summand is at most the sum (zero is least, `+` is monotone).
pub proof fn lemma_summand_le<T: Timestamp>(a: T::Summary, c: T::Summary)
    requires laws_hold::<T>(),
    ensures a.spec_less_equal(&a.spec_followed_by(&c)), c.spec_less_equal(&a.spec_followed_by(&c)),
{
    reveal(laws_hold);
    assert(a.spec_followed_by(&T::Summary::spec_zero()) == a);
    assert(T::Summary::spec_zero().spec_followed_by(&c) == c);
    assert(a.spec_less_equal(&a));
    assert(c.spec_less_equal(&c));
    assert(T::Summary::spec_zero().spec_less_equal(&c));
    assert(T::Summary::spec_zero().spec_less_equal(&a));
    assert(a.spec_followed_by(&T::Summary::spec_zero()).spec_less_equal(&a.spec_followed_by(&c)));
    assert(T::Summary::spec_zero().spec_followed_by(&c).spec_less_equal(&a.spec_followed_by(&c)));
}

/// A path whose sum is zero has every label zero.
pub proof fn lemma_zero_sum_labels<T: Timestamp>(g: Dataflow<T, T::Summary>, l1: int, l2: int, xs: Seq<Edge<T::Summary>>)
    requires laws_hold::<T>(), g.sm == sm_of::<T>(), path(g, l1, l2, xs), path_sum(g, xs) == T::Summary::spec_zero(),
    ensures forall|k: int| 0 <= k < xs.len() ==> (#[trigger] xs[k]).lbl == T::Summary::spec_zero(),
    decreases xs.len(),
{
    reveal(laws_hold);
    if xs.len() > 0 {
        let e = xs.last();
        let ys = xs.drop_last();
        let a = path_sum(g, ys);
        assert(path_sum(g, xs) == a.spec_followed_by(&e.lbl));
        lemma_summand_le::<T>(a, e.lbl);
        assert(T::Summary::spec_zero().spec_less_equal(&a));
        assert(T::Summary::spec_zero().spec_less_equal(&e.lbl));
        assert(a == T::Summary::spec_zero());
        assert(e.lbl == T::Summary::spec_zero());
        lemma_zero_sum_labels(g, l1, e.from, ys);
        assert forall|k: int| 0 <= k < xs.len() implies (#[trigger] xs[k]).lbl == T::Summary::spec_zero() by {
            if k < ys.len() { assert(xs[k] == ys[k]); } else { assert(xs[k] == e); }
        }
    }
}

/// The order increases along every slot (the pop order of Kahn's algorithm).
pub open spec fn slots_ordered<T: Timestamp>(b: Builder<T>, order: Map<int, int>) -> bool {
    forall|i: int, j: int| 0 <= i < num_locations(builder_shape(b)) && 0 <= j < num_locations(builder_shape(b)) && #[trigger] cnt(slots_from(b, i), j) > 0 ==> order[i] < order[j]
}

/// Along a path of zero labels the order strictly increases.
pub proof fn lemma_order_along_path<T: Timestamp>(b: Builder<T>, order: Map<int, int>, l1: int, l2: int, xs: Seq<Edge<T::Summary>>)
    requires
        check_pre(b),
        slots_ordered(b, order),
        path(builder_dataflow(b), l1, l2, xs), xs.len() > 0,
        forall|k: int| 0 <= k < xs.len() ==> (#[trigger] xs[k]).lbl == T::Summary::spec_zero(),
    ensures order[l1] < order[l2],
    decreases xs.len(),
{
    let g = builder_dataflow(b);
    let e = xs.last();
    let ys = xs.drop_last();
    assert(e.lbl == T::Summary::spec_zero());
    assert(g.summary(e.from, e.to).contains(T::Summary::spec_zero()));
    lemma_zero_edge_slot(b, e.from, e.to);
    assert(order[e.from] < order[e.to]);
    if ys.len() > 0 {
        assert forall|k: int| 0 <= k < ys.len() implies (#[trigger] ys[k]).lbl == T::Summary::spec_zero() by { assert(ys[k] == xs[k]); }
        lemma_order_along_path(b, order, l1, e.from, ys);
    } else {
        assert(l1 == e.from);
    }
}

/// An order that increases along every slot leaves no zero cycle.
pub proof fn lemma_order_no_zero_path<T: Timestamp>(b: Builder<T>, order: Map<int, int>)
    requires
        laws_hold::<T>(), check_pre(b),
        slots_ordered(b, order),
    ensures no_zero_path(builder_dataflow(b)),
{
    let g = builder_dataflow(b);
    assert forall|l: int, xs: Seq<Edge<T::Summary>>| #[trigger] path(g, l, l, xs) && xs.len() > 0 implies path_sum(g, xs) != g.sm.zero by {
        if path_sum(g, xs) == g.sm.zero {
            lemma_zero_sum_labels(g, l, l, xs);
            lemma_order_along_path(b, order, l, l, xs);
        }
    }
}

// -------------------------------------------------------------------------------------------
// The check's selections and loop facts
// -------------------------------------------------------------------------------------------

/// Whether location `l` has been loaded by the time the check reaches `(node, port)` of phase
/// `phase` (1: the outputs' stashed edges, 2: the inputs' zero summaries).
pub open spec fn loaded_before(l: Location, phase: int, node: int, port: int) -> bool {
    match l.port {
        Port::Source(q) => phase == 2 || l.node < node || (l.node == node && q < port),
        Port::Target(p) => phase == 2 && (l.node < node || (l.node == node && p < port)),
    }
}

/// `sel` is the set of loaded locations at `(phase, node, port)`.
pub open spec fn sel_is(shape: Seq<(int, int)>, sel: Set<int>, phase: int, node: int, port: int) -> bool {
    forall|i: int| #[trigger] sel.contains(i) <==> (0 <= i < num_locations(shape) && loaded_before(loc_of_index(shape, i), phase, node, port))
}

/// The index bounds every selection lemma needs.
pub open spec fn shape_ok(shape: Seq<(int, int)>) -> bool {
    &&& shape_nonneg(shape)
    &&& num_locations(shape) <= usize::MAX
    &&& shape.len() <= usize::MAX
}

pub proof fn lemma_sel_start(shape: Seq<(int, int)>)
    ensures sel_is(shape, Set::<int>::empty(), 1, 0, 0),
{
    assert forall|i: int| #[trigger] Set::<int>::empty().contains(i) <==> (0 <= i < num_locations(shape) && loaded_before(loc_of_index(shape, i), 1, 0, 0)) by {
        if 0 <= i < num_locations(shape) {
            let l = loc_of_index(shape, i);
            match l.port { Port::Source(q) => {}, Port::Target(p) => {} }
        }
    }
}

/// Loading location `l = (node, port)` of the phase: it was not loaded, and now it is.
pub proof fn lemma_sel_insert(shape: Seq<(int, int)>, sel: Set<int>, phase: int, node: int, port: int)
    requires
        shape_ok(shape), phase == 1 || phase == 2, 0 <= node < shape.len(),
        0 <= port < (if phase == 1 { shape[node].1 } else { shape[node].0 }),
        sel_is(shape, sel, phase, node, port),
    ensures ({
        let l = if phase == 1 { Location { node: node as usize, port: Port::Source(port as usize) } } else { Location { node: node as usize, port: Port::Target(port as usize) } };
        let idx = loc_index(shape, l);
        &&& 0 <= idx < num_locations(shape)
        &&& !sel.contains(idx)
        &&& sel_is(shape, sel.insert(idx), phase, node, port + 1)
    }),
{
    // the port count fits a `usize`: the casts round-trip
    lemma_node_offset_mono(shape, 0, node);
    lemma_node_offset_mono(shape, node + 1, shape.len() as int);
    assert(node_offset(shape, node + 1) == node_offset(shape, node) + shape[node].0 + shape[node].1);
    assert((port as usize) as int == port);
    assert((node as usize) as int == node);
    let l = if phase == 1 { Location { node: node as usize, port: Port::Source(port as usize) } } else { Location { node: node as usize, port: Port::Target(port as usize) } };
    assert(Tracker::<u64>::loc_ok(shape, l));
    lemma_loc_index_inverse(shape, l);
    let idx = loc_index(shape, l);
    assert(loc_of_index(shape, idx) == l);
    assert(!loaded_before(l, phase, node, port)) by {
        match l.port { Port::Source(q) => {}, Port::Target(p) => {} }
    }
    assert(!sel.contains(idx));
    assert forall|x: int| #[trigger] sel.insert(idx).contains(x) <==> (0 <= x < num_locations(shape) && loaded_before(loc_of_index(shape, x), phase, node, port + 1)) by {
        if x == idx {
            assert(loaded_before(l, phase, node, port + 1)) by {
                match l.port { Port::Source(q) => {}, Port::Target(p) => {} }
            }
        } else if 0 <= x < num_locations(shape) {
            lemma_index_loc_inverse(shape, x);
            let lx = loc_of_index(shape, x);
            assert(lx != l);
            match lx.port {
                Port::Source(q) => { if phase == 1 && lx.node == node && (q as int) == port { assert(lx == l); } }
                Port::Target(p) => { if phase == 2 && lx.node == node && (p as int) == port { assert(lx == l); } }
            }
        }
    }
}

/// After the last port of a node, the selection is the next node's first.
pub proof fn lemma_sel_next_node(shape: Seq<(int, int)>, sel: Set<int>, phase: int, node: int)
    requires
        shape_ok(shape), phase == 1 || phase == 2, 0 <= node < shape.len(),
        sel_is(shape, sel, phase, node, if phase == 1 { shape[node].1 } else { shape[node].0 }),
    ensures sel_is(shape, sel, phase, node + 1, 0),
{
    let cap = if phase == 1 { shape[node].1 } else { shape[node].0 };
    assert forall|x: int| #[trigger] sel.contains(x) <==> (0 <= x < num_locations(shape) && loaded_before(loc_of_index(shape, x), phase, node + 1, 0)) by {
        if 0 <= x < num_locations(shape) {
            lemma_index_loc_inverse(shape, x);
            let lx = loc_of_index(shape, x);
            match lx.port { Port::Source(q) => {}, Port::Target(p) => {} }
        }
    }
}

/// After the last node of phase 1, every output is loaded: phase 2 starts there.
pub proof fn lemma_sel_phase(shape: Seq<(int, int)>, sel: Set<int>)
    requires shape_ok(shape), sel_is(shape, sel, 1, shape.len() as int, 0),
    ensures sel_is(shape, sel, 2, 0, 0),
{
    assert forall|x: int| #[trigger] sel.contains(x) <==> (0 <= x < num_locations(shape) && loaded_before(loc_of_index(shape, x), 2, 0, 0)) by {
        if 0 <= x < num_locations(shape) {
            lemma_index_loc_inverse(shape, x);
            let lx = loc_of_index(shape, x);
            match lx.port { Port::Source(q) => {}, Port::Target(p) => {} }
        }
    }
}

/// After the last node of phase 2, everything is loaded.
pub proof fn lemma_sel_full(shape: Seq<(int, int)>, sel: Set<int>)
    requires shape_ok(shape), sel_is(shape, sel, 2, shape.len() as int, 0),
    ensures forall|i: int| 0 <= i < num_locations(shape) ==> sel.contains(i),
{
    assert forall|i: int| 0 <= i < num_locations(shape) implies sel.contains(i) by {
        lemma_index_loc_inverse(shape, i);
        let lx = loc_of_index(shape, i);
        match lx.port { Port::Source(q) => {}, Port::Target(p) => {} }
    }
}

/// The in-degrees are the slots from the selected locations.
pub open spec fn degrees_ok<T: Timestamp>(b: Builder<T>, sel: Set<int>, deg: Seq<usize>) -> bool {
    let nl = num_locations(builder_shape(b));
    &&& deg.len() == nl
    &&& forall|j: int| 0 <= j < nl ==> (#[trigger] deg[j]) as int == sum_sel(b, sel, j, nl)
}

/// The in-degrees are the slots from the selected locations, less the charged slots of `i`.
pub open spec fn degrees_minus<T: Timestamp>(b: Builder<T>, sel: Set<int>, deg: Seq<usize>, processed: Seq<int>) -> bool {
    let nl = num_locations(builder_shape(b));
    &&& deg.len() == nl
    &&& forall|j: int| 0 <= j < nl ==> (#[trigger] deg[j]) as int == sum_sel(b, sel, j, nl) - cnt(processed, j)
}

pub proof fn lemma_degrees_minus_start<T: Timestamp>(b: Builder<T>, sel: Set<int>, deg: Seq<usize>)
    requires degrees_ok(b, sel, deg),
    ensures degrees_minus(b, sel, deg, Seq::<int>::empty()),
{
    let nl = num_locations(builder_shape(b));
    assert forall|j: int| 0 <= j < nl implies (#[trigger] deg[j]) as int == sum_sel(b, sel, j, nl) - cnt(Seq::<int>::empty(), j) by {
        lemma_cnt_empty(j);
    }
}

/// All of `i`'s slots charged: `i` leaves the selection.
pub proof fn lemma_degrees_minus_end<T: Timestamp>(b: Builder<T>, sel: Set<int>, deg: Seq<usize>, i: int)
    requires degrees_minus(b, sel, deg, slots_from(b, i)), sel.contains(i), 0 <= i < num_locations(builder_shape(b)),
    ensures degrees_ok(b, sel.remove(i), deg),
{
    let nl = num_locations(builder_shape(b));
    assert forall|j: int| 0 <= j < nl implies (#[trigger] deg[j]) as int == sum_sel(b, sel.remove(i), j, nl) by {
        lemma_sum_sel_remove(b, sel, i, j, nl);
    }
}

/// Loading all of `i`'s slots (`i` fresh): `i` joins the selection.
pub proof fn lemma_degrees_loaded<T: Timestamp>(b: Builder<T>, sel: Set<int>, deg: Seq<usize>, i: int)
    requires
        !sel.contains(i), 0 <= i < num_locations(builder_shape(b)), deg.len() == num_locations(builder_shape(b)),
        forall|j: int| 0 <= j < num_locations(builder_shape(b)) ==> (#[trigger] deg[j]) as int == sum_sel(b, sel, j, num_locations(builder_shape(b))) + cnt(slots_from(b, i), j),
    ensures degrees_ok(b, sel.insert(i), deg),
{
    let nl = num_locations(builder_shape(b));
    assert forall|j: int| 0 <= j < nl implies (#[trigger] deg[j]) as int == sum_sel(b, sel.insert(i), j, nl) by {
        lemma_sum_sel_insert(b, sel, i, j, nl);
    }
}

/// One slot of `i` into `t` charged: the in-degree of `t` was positive and drops by one.
pub proof fn lemma_charge<T: Timestamp>(b: Builder<T>, sel: Set<int>, deg: Seq<usize>, i: int, processed: Seq<int>, t: int)
    requires
        degrees_minus(b, sel, deg, processed), sel.contains(i),
        0 <= i < num_locations(builder_shape(b)), 0 <= t < num_locations(builder_shape(b)),
        cnt(processed.push(t), t) <= cnt(slots_from(b, i), t),
    ensures
        deg[t] >= 1,
        degrees_minus(b, sel, deg.update(t, (deg[t] - 1) as usize), processed.push(t)),
{
    let nl = num_locations(builder_shape(b));
    lemma_sum_sel_ge(b, sel, i, t, nl);
    lemma_cnt_push(processed, t, t);
    assert(deg[t] >= 1);
    let deg2 = deg.update(t, (deg[t] - 1) as usize);
    assert forall|j: int| 0 <= j < nl implies (#[trigger] deg2[j]) as int == sum_sel(b, sel, j, nl) - cnt(processed.push(t), j) by {
        lemma_cnt_push(processed, t, j);
    }
}

/// One slot of `i` loaded into `t` (phase 1 / 2): the in-degree of `t` rises by one.
pub proof fn lemma_load<T: Timestamp>(b: Builder<T>, sel: Set<int>, deg: Seq<usize>, processed: Seq<int>, t: int)
    requires
        deg.len() == num_locations(builder_shape(b)), 0 <= t < num_locations(builder_shape(b)),
        forall|j: int| 0 <= j < num_locations(builder_shape(b)) ==> (#[trigger] deg[j]) as int == sum_sel(b, sel, j, num_locations(builder_shape(b))) + cnt(processed, j),
        deg[t] < usize::MAX,
    ensures
        forall|j: int| 0 <= j < num_locations(builder_shape(b)) ==> (#[trigger] deg.update(t, (deg[t] + 1) as usize)[j]) as int == sum_sel(b, sel, j, num_locations(builder_shape(b))) + cnt(processed.push(t), j),
{
    let nl = num_locations(builder_shape(b));
    let deg2 = deg.update(t, (deg[t] + 1) as usize);
    assert forall|j: int| 0 <= j < nl implies (#[trigger] deg2[j]) as int == sum_sel(b, sel, j, nl) + cnt(processed.push(t), j) by {
        lemma_cnt_push(processed, t, j);
    }
}

/// The worklist: locations in range with in-degree zero, not yet popped, listed once.
pub open spec fn wl_ok(shape: Seq<(int, int)>, deg: Seq<usize>, done: Set<int>, wl: Seq<Location>) -> bool {
    &&& forall|k: int| 0 <= k < wl.len() ==> Tracker::<u64>::loc_ok(shape, #[trigger] wl[k])
        && deg[loc_index(shape, wl[k])] == 0 && !done.contains(loc_index(shape, wl[k]))
    &&& forall|k1: int, k2: int| 0 <= k1 < k2 < wl.len() ==> loc_index(shape, #[trigger] wl[k1]) != loc_index(shape, #[trigger] wl[k2])
}

/// Every location below `upto` with in-degree zero was popped or is on the worklist.
pub open spec fn zeros_covered(shape: Seq<(int, int)>, deg: Seq<usize>, done: Set<int>, wl: Seq<Location>, upto: int) -> bool {
    forall|j: int| 0 <= j < upto && #[trigger] deg[j] == 0 ==> done.contains(j) || exists|k: int| 0 <= k < wl.len() && loc_index(shape, #[trigger] wl[k]) == j
}

/// The popped locations: in range, in-degree zero, numbered below `next`.
pub open spec fn done_ok(deg: Seq<usize>, done: Set<int>, order: Map<int, int>, next: int, nl: int) -> bool {
    forall|j: int| #[trigger] done.contains(j) ==> 0 <= j < nl && deg[j] == 0 && order.contains_key(j) && order[j] < next
}

/// Every slot into a popped location comes from a location popped earlier.
pub open spec fn slots_ordered_done<T: Timestamp>(b: Builder<T>, done: Set<int>, order: Map<int, int>) -> bool {
    let nl = num_locations(builder_shape(b));
    forall|i: int, j: int| 0 <= i < nl && 0 <= j < nl && #[trigger] cnt(slots_from(b, i), j) > 0 && done.contains(j) ==> done.contains(i) && order[i] < order[j]
}

/// The selection is the complement of the popped set.
pub open spec fn sel_complement(sel: Set<int>, done: Set<int>, nl: int) -> bool {
    forall|i: int| 0 <= i < nl ==> (#[trigger] sel.contains(i) <==> !done.contains(i))
}

/// Popping the worklist's last location `l` (index `i`): it joins `done` with the next number.
pub proof fn lemma_pop<T: Timestamp>(b: Builder<T>, sel: Set<int>, deg: Seq<usize>, done: Set<int>, order: Map<int, int>, next: int, wl: Seq<Location>, l: Location)
    requires
        shape_ok(builder_shape(b)), wl.len() > 0, wl.last() == l,
        wl_ok(builder_shape(b), deg, done, wl), degrees_ok(b, sel, deg), sel_complement(sel, done, num_locations(builder_shape(b))),
        done_ok(deg, done, order, next, num_locations(builder_shape(b))), slots_ordered_done(b, done, order),
        zeros_covered(builder_shape(b), deg, done, wl, num_locations(builder_shape(b))),
    ensures ({
        let shape = builder_shape(b);
        let i = loc_index(shape, l);
        let done2 = done.insert(i);
        let order2 = order.insert(i, next);
        &&& 0 <= i < num_locations(shape) && deg[i] == 0 && !done.contains(i) && sel.contains(i)
        &&& wl_ok(shape, deg, done2, wl.drop_last())
        &&& done_ok(deg, done2, order2, next + 1, num_locations(shape))
        &&& slots_ordered_done(b, done2, order2)
        &&& zeros_covered(shape, deg, done2, wl.drop_last(), num_locations(shape))
    }),
{
    let shape = builder_shape(b);
    let nl = num_locations(shape);
    let i = loc_index(shape, l);
    lemma_loc_index_inverse(shape, l);
    let done2 = done.insert(i);
    let order2 = order.insert(i, next);
    let wl2 = wl.drop_last();
    assert(wl[wl.len() - 1] == l);
    assert forall|k: int| 0 <= k < wl2.len() implies Tracker::<u64>::loc_ok(shape, #[trigger] wl2[k])
        && deg[loc_index(shape, wl2[k])] == 0 && !done2.contains(loc_index(shape, wl2[k])) by {
        assert(wl2[k] == wl[k]);
        assert(loc_index(shape, wl[k]) != loc_index(shape, wl[wl.len() - 1]));
    }
    assert forall|k1: int, k2: int| 0 <= k1 < k2 < wl2.len() implies loc_index(shape, #[trigger] wl2[k1]) != loc_index(shape, #[trigger] wl2[k2]) by {
        assert(wl2[k1] == wl[k1] && wl2[k2] == wl[k2]);
    }
    assert forall|j: int| #[trigger] done2.contains(j) implies 0 <= j < nl && deg[j] == 0 && order2.contains_key(j) && order2[j] < next + 1 by {}
    // every slot into `i` comes from a popped location: the unpopped ones contribute nothing
    assert forall|x: int, j: int| 0 <= x < nl && 0 <= j < nl && #[trigger] cnt(slots_from(b, x), j) > 0 && done2.contains(j)
        implies done2.contains(x) && order2[x] < order2[j] by {
        if j == i {
            if !done.contains(x) {
                assert(sel.contains(x));
                lemma_sum_sel_ge(b, sel, x, i, nl);
                assert(deg[i] as int == sum_sel(b, sel, i, nl));
                assert(false);
            }
            assert(order2[x] == order[x] && order[x] < next);
        } else {
            assert(done.contains(x) && order[x] < order[j]);
            assert(x != i && j != i);
        }
    }
    assert forall|j: int| 0 <= j < nl && #[trigger] deg[j] == 0 implies done2.contains(j) || exists|k: int| 0 <= k < wl2.len() && loc_index(shape, #[trigger] wl2[k]) == j by {
        if !done2.contains(j) {
            let k = choose|k: int| 0 <= k < wl.len() && loc_index(shape, #[trigger] wl[k]) == j;
            assert(k < wl.len() - 1);
            assert(wl2[k] == wl[k]);
        }
    }
}

/// Charging one slot into `t` (location `lt`): if its in-degree reaches zero it joins the worklist.
pub proof fn lemma_charge_wl(shape: Seq<(int, int)>, deg: Seq<usize>, done: Set<int>, order: Map<int, int>, next: int, nl: int, wl: Seq<Location>, lt: Location)
    requires
        shape_ok(shape), nl == num_locations(shape), deg.len() == nl, Tracker::<u64>::loc_ok(shape, lt),
        deg[loc_index(shape, lt)] >= 1,
        wl_ok(shape, deg, done, wl), done_ok(deg, done, order, next, nl), zeros_covered(shape, deg, done, wl, nl),
    ensures ({
        let t = loc_index(shape, lt);
        let deg2 = deg.update(t, (deg[t] - 1) as usize);
        let wl2 = if deg2[t] == 0 { wl.push(lt) } else { wl };
        &&& wl_ok(shape, deg2, done, wl2)
        &&& done_ok(deg2, done, order, next, nl)
        &&& zeros_covered(shape, deg2, done, wl2, nl)
        &&& !done.contains(t)
    }),
{
    let t = loc_index(shape, lt);
    lemma_loc_index_inverse(shape, lt);
    let deg2 = deg.update(t, (deg[t] - 1) as usize);
    let wl2 = if deg2[t] == 0 { wl.push(lt) } else { wl };
    assert(!done.contains(t));
    assert forall|k: int| 0 <= k < wl2.len() implies Tracker::<u64>::loc_ok(shape, #[trigger] wl2[k])
        && deg2[loc_index(shape, wl2[k])] == 0 && !done.contains(loc_index(shape, wl2[k])) by {
        if k < wl.len() {
            assert(wl2[k] == wl[k]);
            assert(loc_index(shape, wl[k]) != t);
        } else {
            assert(wl2[k] == lt);
        }
    }
    assert forall|k1: int, k2: int| 0 <= k1 < k2 < wl2.len() implies loc_index(shape, #[trigger] wl2[k1]) != loc_index(shape, #[trigger] wl2[k2]) by {
        if k2 < wl.len() {
            assert(wl2[k1] == wl[k1] && wl2[k2] == wl[k2]);
        } else {
            assert(wl2[k1] == wl[k1] && wl2[k2] == lt);
            assert(loc_index(shape, wl[k1]) != t);
        }
    }
    assert forall|j: int| #[trigger] done.contains(j) implies 0 <= j < nl && deg2[j] == 0 && order.contains_key(j) && order[j] < next by {
        assert(j != t);
    }
    assert forall|j: int| 0 <= j < nl && #[trigger] deg2[j] == 0 implies done.contains(j) || exists|k: int| 0 <= k < wl2.len() && loc_index(shape, #[trigger] wl2[k]) == j by {
        if j == t {
            assert(wl2[wl2.len() - 1] == lt);
        } else if !done.contains(j) {
            let k = choose|k: int| 0 <= k < wl.len() && loc_index(shape, #[trigger] wl[k]) == j;
            assert(wl2[k] == wl[k]);
        }
    }
}

/// Filling the worklist in index order: location `l` at index `bound` is pushed when its
/// in-degree is zero.
pub proof fn lemma_fill(shape: Seq<(int, int)>, deg: Seq<usize>, wl: Seq<Location>, l: Location, bound: int)
    requires
        shape_ok(shape), deg.len() == num_locations(shape), Tracker::<u64>::loc_ok(shape, l), loc_index(shape, l) == bound,
        wl_ok(shape, deg, Set::<int>::empty(), wl), wl_below(shape, wl, bound), zeros_covered(shape, deg, Set::<int>::empty(), wl, bound),
    ensures ({
        let wl2 = if deg[bound] == 0 { wl.push(l) } else { wl };
        &&& wl_ok(shape, deg, Set::<int>::empty(), wl2)
        &&& wl_below(shape, wl2, bound + 1)
        &&& zeros_covered(shape, deg, Set::<int>::empty(), wl2, bound + 1)
    }),
{
    lemma_loc_index_inverse(shape, l);
    let wl2 = if deg[bound] == 0 { wl.push(l) } else { wl };
    assert forall|k: int| 0 <= k < wl2.len() implies Tracker::<u64>::loc_ok(shape, #[trigger] wl2[k])
        && deg[loc_index(shape, wl2[k])] == 0 && !Set::<int>::empty().contains(loc_index(shape, wl2[k])) by {
        if k < wl.len() { assert(wl2[k] == wl[k]); } else { assert(wl2[k] == l); }
    }
    assert forall|k1: int, k2: int| 0 <= k1 < k2 < wl2.len() implies loc_index(shape, #[trigger] wl2[k1]) != loc_index(shape, #[trigger] wl2[k2]) by {
        if k2 < wl.len() { assert(wl2[k1] == wl[k1] && wl2[k2] == wl[k2]); } else { assert(wl2[k1] == wl[k1] && wl2[k2] == l); }
    }
    assert forall|k: int| 0 <= k < wl2.len() implies loc_index(shape, #[trigger] wl2[k]) < bound + 1 by {
        if k < wl.len() { assert(wl2[k] == wl[k]); } else { assert(wl2[k] == l); }
    }
    assert forall|j: int| 0 <= j < bound + 1 && #[trigger] deg[j] == 0 implies Set::<int>::empty().contains(j) || exists|k: int| 0 <= k < wl2.len() && loc_index(shape, #[trigger] wl2[k]) == j by {
        if j == bound {
            assert(wl2[wl2.len() - 1] == l);
        } else {
            let k = choose|k: int| 0 <= k < wl.len() && loc_index(shape, #[trigger] wl[k]) == j;
            assert(wl2[k] == wl[k]);
        }
    }
}

/// When nothing remains and the worklist is empty, every location was popped: the pop order is
/// an order along the slots.
pub proof fn lemma_all_done<T: Timestamp>(b: Builder<T>, deg: Seq<usize>, done: Set<int>, order: Map<int, int>, wl: Seq<Location>)
    requires
        deg.len() == num_locations(builder_shape(b)), pos_count(deg) == 0, wl.len() == 0,
        zeros_covered(builder_shape(b), deg, done, wl, num_locations(builder_shape(b))),
        slots_ordered_done(b, done, order),
    ensures slots_ordered(b, order),
{
    let nl = num_locations(builder_shape(b));
    lemma_pos_count_zero(deg);
    assert forall|i: int, j: int| 0 <= i < nl && 0 <= j < nl && #[trigger] cnt(slots_from(b, i), j) > 0 implies order[i] < order[j] by {
        assert(deg[j] == 0);
        assert(done.contains(j));
    }
}

// -------------------------------------------------------------------------------------------
// The positive-count bookkeeping of `remaining`
// -------------------------------------------------------------------------------------------

/// The number of positive entries.
pub open spec fn pos_count(s: Seq<usize>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { pos_count(s.drop_last()) + (if s.last() > 0 { 1int } else { 0int }) }
}

pub proof fn lemma_pos_count_push(s: Seq<usize>, x: usize)
    ensures pos_count(s.push(x)) == pos_count(s) + (if x > 0 { 1int } else { 0int }),
{
    assert(s.push(x).drop_last() =~= s);
    assert(s.push(x).last() == x);
}

/// Lowering one entry by one: the count drops by one exactly when the entry reaches zero.
pub proof fn lemma_pos_count_update(s: Seq<usize>, k: int, v: usize)
    requires 0 <= k < s.len(), s[k] >= 1, v == s[k] - 1,
    ensures pos_count(s.update(k, v)) == pos_count(s) - (if v == 0 { 1int } else { 0int }),
    decreases s.len(),
{
    let t = s.update(k, v);
    if k == s.len() - 1 {
        assert(t.drop_last() =~= s.drop_last());
        assert(t.last() == v);
        assert(s.last() == s[k]);
    } else {
        assert(t.drop_last() =~= s.drop_last().update(k, v));
        assert(t.last() == s.last());
        lemma_pos_count_update(s.drop_last(), k, v);
    }
}

/// No positive entry: every entry is zero.
pub proof fn lemma_pos_count_zero(s: Seq<usize>)
    requires pos_count(s) == 0,
    ensures forall|k: int| 0 <= k < s.len() ==> #[trigger] s[k] == 0,
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_pos_count_nonneg(s.drop_last());
        assert(s.last() == 0);
        lemma_pos_count_zero(s.drop_last());
        assert forall|k: int| 0 <= k < s.len() implies #[trigger] s[k] == 0 by {
            if k < s.len() - 1 { assert(s.drop_last()[k] == s[k]); }
        }
    }
}

pub proof fn lemma_pos_count_nonneg(s: Seq<usize>)
    ensures pos_count(s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 { lemma_pos_count_nonneg(s.drop_last()); }
}

/// The count is at most the length.
pub proof fn lemma_pos_count_le_len(s: Seq<usize>)
    ensures pos_count(s) <= s.len(),
    decreases s.len(),
{
    if s.len() > 0 { lemma_pos_count_le_len(s.drop_last()); }
}

/// A positive entry: the count is positive.
pub proof fn lemma_pos_count_pos(s: Seq<usize>, k: int)
    requires 0 <= k < s.len(), s[k] > 0,
    ensures pos_count(s) > 0,
    decreases s.len(),
{
    if k == s.len() - 1 {
        lemma_pos_count_nonneg(s.drop_last());
    } else {
        assert(s.drop_last()[k] == s[k]);
        lemma_pos_count_pos(s.drop_last(), k);
    }
}

} // verus!
