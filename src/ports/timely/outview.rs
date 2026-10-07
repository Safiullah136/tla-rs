//! [D7 step 2] The tracker's output side as a view (`roadmap.md` §3.3.3): what `propagate_all`
//! accumulates in `output_changes` is, output by output, the change of `out_cnt`, the images of
//! every location's pointstamp frontier under that location's scope-output table entries.
//!
//! `outs_since(a, b)` states that from tracker state `a` to `b` each output's pending batch grew
//! by exactly the change of that view (pointwise, so that the arithmetic stays linear). The drains
//! of `propagate_all` establish it run by run; `drain_output_at` empties a batch into the scope's
//! `output_capabilities`.
use vstd::prelude::*;
use crate::ports::timely::alpha::*;
use crate::ports::timely::progress::{Location, Port};
use crate::ports::timely::progress::timestamp::{Timestamp, PathSummary};
use crate::ports::timely::progress::reachability::Tracker;
use crate::ports::timely::progress::timestamp::Refines;
use crate::ports::timely::order::PartialOrder;
use crate::ports::timely::shims::columnar::Vecs;
use crate::ports::timely::progress::operate::PortConnectivity;
use crate::ports::timely::refine::{n0_source, n0_target};
use crate::protocol::Timely::scope_out::sum_complete;
use crate::ports::timely::outputs::{OutTable, table_complete, table_dominates, builder_pre, output_loc, lemma_conn_summaries_mem};
use crate::ports::timely::progress::frontier::Antichain;
use crate::ports::timely::progress::reachability::Builder;
use crate::protocol::Timely::graph::{is_path_sum, path, path_sum, lemma_path_locs, Edge};
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::image::*;
use crate::protocol::Timely::propagate::{frontier_mset, PConfig, next_propagate, propagate_result};
use crate::protocol::Timely::combined::{propagate_chain, propagate_step, propagate_all as spec_propagate_all};
use crate::protocol::Timely::graph::Dataflow;
use crate::ports::timely::progress::change_batch::ChangeBatch;

verus! {

/// A summary's action on a timestamp, as a function.
pub open spec fn res_of<T: Timestamp>(s: T::Summary) -> spec_fn(T) -> T {
    |t: T| s.spec_results_in(t)
}

/// The count at `u` of the images of `f` under the entries of `es` that are for output `o`.
pub open spec fn ent_cnt<T: Timestamp>(es: Seq<(usize, T::Summary)>, o: int, f: ZMset<T>, u: T) -> int
    decreases es.len(),
{
    if es.len() == 0 {
        0
    } else {
        ent_cnt::<T>(es.drop_last(), o, f, u) + if es.last().0 as int == o { image_count(res_of::<T>(es.last().1), f, u) } else { 0 }
    }
}

/// A location's scope-output table entries, from the two tables.
pub open spec fn entries_parts<S>(tsums: Vecs<Vecs<Vec<(usize, S)>>>, ssums: Vecs<Vecs<Vec<(usize, S)>>>, l: Location) -> Seq<(usize, S)> {
    match l.port {
        Port::Target(p) => tsums.spec_entries(l.node as int, p as int),
        Port::Source(q) => ssums.spec_entries(l.node as int, q as int),
    }
}

/// A location's scope-output table entries.
pub open spec fn loc_entries<T: Timestamp>(tr: Tracker<T>, l: Location) -> Seq<(usize, T::Summary)> {
    entries_parts(tr.spec_tsums(), tr.spec_ssums(), l)
}

/// The contribution of location index `i` to output `o` at `u`.
pub open spec fn out_term<T: Timestamp>(tr: Tracker<T>, o: int, u: T) -> spec_fn(int) -> int {
    |i: int| ent_cnt::<T>(loc_entries(tr, loc_of_index(tr.shape(), i)), o, frontier_mset(po_of::<T>(), glob_at(tr, loc_of_index(tr.shape(), i))), u)
}

/// The output view: the count at `u` of the images, at output `o`, of every location's
/// pointstamp frontier.
pub open spec fn out_cnt<T: Timestamp>(tr: Tracker<T>, o: int, u: T) -> int {
    sum_int(out_term(tr, o, u), num_locations(tr.shape()))
}

/// An output's pending batch, as a count.
pub open spec fn oc_cnt<T: Timestamp>(tr: Tracker<T>, o: int, u: T) -> int {
    zmset_of(tr.spec_out_batch(o)).zcount(u)
}

/// A list of output batches: one's count, and whether all stayed exact (for loops in which the
/// tracker is borrowed).
pub open spec fn oc_cnt_v<T>(v: Seq<ChangeBatch<T>>, o: int, u: T) -> int {
    zmset_of(v[o]@).zcount(u)
}

pub open spec fn oc_exact_v<T>(v: Seq<ChangeBatch<T>>) -> bool {
    forall|o: int| 0 <= o < v.len() ==> (#[trigger] v[o]).exact()
}

/// From `a` to `b`, each output's pending batch grew by the change of the output view.
pub open spec fn outs_since<T: Timestamp>(a: Tracker<T>, b: Tracker<T>) -> bool {
    forall|o: int, u: T| 0 <= o < b.spec_outputs() ==>
        #[trigger] oc_cnt(b, o, u) + out_cnt(a, o, u) == oc_cnt(a, o, u) + out_cnt(b, o, u)
}

/// The scope-output tables of two trackers agree.
pub open spec fn same_tables<T: Timestamp>(a: Tracker<T>, b: Tracker<T>) -> bool {
    &&& b.spec_tsums() == a.spec_tsums()
    &&& b.spec_ssums() == a.spec_ssums()
}

// -------------------------------------------------------------------------------------------
// The algebra
// -------------------------------------------------------------------------------------------

/// The image of a single entry.
pub proof fn lemma_image_count_single<T, U>(f: spec_fn(T) -> U, t: T, n: int, u: U)
    ensures image_count(f, ZMset::<T>::single(t, n), u) == if f(t) == u { n } else { 0 },
{
    crate::ports::timely::refine::lemma_image_single_zmset(f, t, n);
    lemma_zcount_image(f, ZMset::<T>::single(t, n), u);
    lemma_zcount_single(f(t), n, u);
}

/// `ent_cnt` is additive in the multiset.
pub proof fn lemma_ent_cnt_add<T: Timestamp>(es: Seq<(usize, T::Summary)>, o: int, f1: ZMset<T>, f2: ZMset<T>, u: T)
    ensures ent_cnt::<T>(es, o, f1.add(f2), u) == ent_cnt::<T>(es, o, f1, u) + ent_cnt::<T>(es, o, f2, u),
    decreases es.len(),
{
    if es.len() > 0 {
        lemma_ent_cnt_add::<T>(es.drop_last(), o, f1, f2, u);
        lemma_image_add(res_of::<T>(es.last().1), f1, f2, u);
    }
}

/// `ent_cnt` of the empty multiset is zero.
pub proof fn lemma_ent_cnt_empty<T: Timestamp>(es: Seq<(usize, T::Summary)>, o: int, u: T)
    ensures ent_cnt::<T>(es, o, ZMset::<T>::empty(), u) == 0,
    decreases es.len(),
{
    if es.len() > 0 {
        lemma_ent_cnt_empty::<T>(es.drop_last(), o, u);
        lemma_zcount_image(res_of::<T>(es.last().1), ZMset::<T>::empty(), u);
        lemma_image_count_single(res_of::<T>(es.last().1), u, 0, u);
        assert(ZMset::<T>::empty() == ZMset::<T>::single(u, 0)) by {
            lemma_empty_wf::<T>();
            lemma_single_wf(u, 0);
            assert forall|x: T| #[trigger] ZMset::<T>::empty().zcount(x) == ZMset::<T>::single(u, 0).zcount(x) by {
                lemma_zcount_empty::<T>(x);
                lemma_zcount_single(u, 0, x);
            }
            lemma_ext(ZMset::<T>::empty(), ZMset::<T>::single(u, 0));
        }
    }
}

/// `ent_cnt` over one more entry of the table, for a single change.
pub proof fn lemma_ent_cnt_take_step<T: Timestamp>(es: Seq<(usize, T::Summary)>, k: int, o: int, t: T, d: int, u: T)
    requires 0 <= k < es.len(),
    ensures ent_cnt::<T>(es.take(k + 1), o, ZMset::<T>::single(t, d), u)
        == ent_cnt::<T>(es.take(k), o, ZMset::<T>::single(t, d), u)
            + if es[k].0 as int == o && es[k].1.spec_results_in(t) == u { d } else { 0 },
{
    assert(es.take(k + 1).drop_last() =~= es.take(k));
    assert(es.take(k + 1).last() == es[k]);
    lemma_image_count_single(res_of::<T>(es[k].1), t, d, u);
}

/// `ent_cnt` of the whole table equals that of the table taken to its length.
pub proof fn lemma_ent_cnt_take_all<T: Timestamp>(es: Seq<(usize, T::Summary)>, o: int, f: ZMset<T>, u: T)
    ensures ent_cnt::<T>(es.take(es.len() as int), o, f, u) == ent_cnt::<T>(es, o, f, u),
{
    assert(es.take(es.len() as int) =~= es);
}

/// `ent_cnt` of the empty prefix is zero.
pub proof fn lemma_ent_cnt_take0<T: Timestamp>(es: Seq<(usize, T::Summary)>, o: int, f: ZMset<T>, u: T)
    ensures ent_cnt::<T>(es.take(0), o, f, u) == 0,
{
    assert(es.take(0) =~= Seq::<(usize, T::Summary)>::empty());
}

/// One scope-output table entry processed in a drain's run: the batch of its output gained the
/// image of the change, the other batches are as they were.
pub proof fn lemma_out_entry_step<T: Timestamp>(ocj: Seq<ChangeBatch<T>>, ock: Seq<ChangeBatch<T>>, oc: Seq<ChangeBatch<T>>,
    es: Seq<(usize, T::Summary)>, k: int, time: T, diff: i64, out_time: T)
    requires
        0 <= k < es.len(), (es[k].0 as int) < ock.len(),
        out_time == es[k].1.spec_results_in(time),
        oc.len() == ock.len(),
        forall|o: int| 0 <= o < ock.len() && o != es[k].0 as int ==> #[trigger] oc[o] == ock[o],
        oc[es[k].0 as int].exact() ==> ock[es[k].0 as int].exact(),
        oc[es[k].0 as int].exact() ==> zmset_of(oc[es[k].0 as int]@) == zmset_step(zmset_of(ock[es[k].0 as int]@), (out_time, diff)),
        oc_exact_v(ock) ==> forall|o: int, u: T| 0 <= o < ock.len() ==>
            #[trigger] oc_cnt_v(ock, o, u) == oc_cnt_v(ocj, o, u) + ent_cnt::<T>(es.take(k), o, ZMset::<T>::single(time, diff as int), u),
    ensures
        oc_exact_v(oc) ==> oc_exact_v(ock),
        oc_exact_v(oc) ==> forall|o: int, u: T| 0 <= o < oc.len() ==>
            #[trigger] oc_cnt_v(oc, o, u) == oc_cnt_v(ocj, o, u) + ent_cnt::<T>(es.take(k + 1), o, ZMset::<T>::single(time, diff as int), u),
{
    let out = es[k].0 as int;
    if oc_exact_v(oc) {
        assert forall|o: int| 0 <= o < ock.len() implies (#[trigger] ock[o]).exact() by {
            assert(oc[o].exact());
        }
        assert forall|o: int, u: T| 0 <= o < oc.len() implies
            #[trigger] oc_cnt_v(oc, o, u) == oc_cnt_v(ocj, o, u) + ent_cnt::<T>(es.take(k + 1), o, ZMset::<T>::single(time, diff as int), u) by {
            lemma_ent_cnt_take_step::<T>(es, k, o, time, diff as int, u);
            assert(oc_cnt_v(ock, o, u) == oc_cnt_v(ocj, o, u) + ent_cnt::<T>(es.take(k), o, ZMset::<T>::single(time, diff as int), u));
            if o == out {
                assert(oc[out].exact());
                lemma_zcount_add(zmset_of(ock[out]@), ZMset::<T>::single(out_time, diff as int), u);
                lemma_zcount_single(out_time, diff as int, u);
            } else {
                assert(oc[o] == ock[o]);
            }
        }
    }
}

/// `outs_since` composes.
pub proof fn lemma_outs_since_trans<T: Timestamp>(a: Tracker<T>, b: Tracker<T>, c: Tracker<T>)
    requires outs_since(a, b), outs_since(b, c), c.spec_outputs() == b.spec_outputs(),
    ensures outs_since(a, c),
{
    assert forall|o: int, u: T| 0 <= o < c.spec_outputs() implies
        #[trigger] oc_cnt(c, o, u) + out_cnt(a, o, u) == oc_cnt(a, o, u) + out_cnt(c, o, u) by {
        assert(oc_cnt(b, o, u) + out_cnt(a, o, u) == oc_cnt(a, o, u) + out_cnt(b, o, u));
        assert(oc_cnt(c, o, u) + out_cnt(b, o, u) == oc_cnt(b, o, u) + out_cnt(c, o, u));
    }
}

/// Two states with the same pending batches, pointstamps and tables are `outs_since` each other.
pub proof fn lemma_outs_since_same<T: Timestamp>(a: Tracker<T>, b: Tracker<T>)
    requires
        b.shape() == a.shape(), b.spec_outputs() == a.spec_outputs(),
        forall|o: int| 0 <= o < a.spec_outputs() ==> #[trigger] b.spec_out_batch(o) == a.spec_out_batch(o),
        forall|l: Location| #[trigger] glob_at(b, l) == glob_at(a, l),
        same_tables(a, b),
    ensures outs_since(a, b),
{
    assert forall|o: int, u: T| 0 <= o < b.spec_outputs() implies
        #[trigger] oc_cnt(b, o, u) + out_cnt(a, o, u) == oc_cnt(a, o, u) + out_cnt(b, o, u) by {
        let fa = out_term(a, o, u);
        let fb = out_term(b, o, u);
        assert forall|i: int| 0 <= i < num_locations(a.shape()) implies #[trigger] fb(i) == fa(i) by {
            let l = loc_of_index(a.shape(), i);
            assert(loc_entries(b, l) == loc_entries(a, l));
        }
        lemma_sum_int_congr(fb, fa, num_locations(a.shape()));
    }
}

/// One run of pointstamp changes at `location` (its frontier moved by `ch`, its pending batches
/// grew by the images of `ch` under its table entries, nothing else moved): the batches grew by
/// the change of the output view.
pub proof fn lemma_outs_since_run<T: Timestamp>(a: Tracker<T>, b: Tracker<T>, location: Location, ch: ZMset<T>)
    requires
        crate::ports::timely::refine::structural(a), b.shape() == a.shape(), b.spec_outputs() == a.spec_outputs(), same_tables(a, b),
        Tracker::<T>::loc_ok(a.shape(), location),
        forall|l: Location| Tracker::<T>::loc_ok(a.shape(), l) && l != location ==> #[trigger] glob_at(b, l) == glob_at(a, l),
        frontier_mset(po_of::<T>(), glob_at(b, location)) == frontier_mset(po_of::<T>(), glob_at(a, location)).add(ch),
        forall|o: int, u: T| 0 <= o < a.spec_outputs() ==> #[trigger] oc_cnt(b, o, u) == oc_cnt(a, o, u) + ent_cnt::<T>(loc_entries(a, location), o, ch, u),
    ensures outs_since(a, b),
{
    let shape = a.shape();
    let nl = num_locations(shape);
    let loc = loc_index(shape, location);
    lemma_loc_index_inverse(shape, location);
    assert forall|o: int, u: T| 0 <= o < b.spec_outputs() implies
        #[trigger] oc_cnt(b, o, u) + out_cnt(a, o, u) == oc_cnt(a, o, u) + out_cnt(b, o, u) by {
        let fa = out_term(a, o, u);
        let fb = out_term(b, o, u);
        let es = loc_entries(a, location);
        let d = ent_cnt::<T>(es, o, ch, u);
        assert forall|i: int| 0 <= i < nl && i != loc implies #[trigger] fb(i) == fa(i) by {
            lemma_index_loc_inverse(shape, i);
            let l = loc_of_index(shape, i);
            assert(l != location);
            assert(loc_entries(b, l) == loc_entries(a, l));
            assert(glob_at(b, l) == glob_at(a, l));
        }
        assert(fb(loc) == fa(loc) + d) by {
            assert(loc_entries(b, location) == es);
            lemma_ent_cnt_add::<T>(es, o, frontier_mset(po_of::<T>(), glob_at(a, location)), ch, u);
        }
        lemma_sum_int_pick_changed(fa, fb, nl, loc, d);
    }
}

/// The spec's propagation moves implications and work, never pointstamps.
pub proof fn lemma_propagate_chain_pts<T, S>(g: Dataflow<T, S>, b: Seq<PConfig<T>>, i: int)
    requires propagate_chain(g, b), 0 <= i < b.len(),
    ensures b[i].pts == b[0].pts,
    decreases i,
{
    if i > 0 {
        lemma_propagate_chain_pts(g, b, i - 1);
        let j = i - 1;
        assert(0 <= j < b.len() - 1);
        assert(propagate_step(g, b[j], b[j + 1]));
        assert(j + 1 == i);
        let (loc, t) = choose|loc: int, t: T| #[trigger] next_propagate(g, b[i - 1], b[i], loc, t);
        assert(b[i] == propagate_result(g, b[i - 1], loc, t));
    }
}

pub proof fn lemma_propagate_all_pts<T, S>(g: Dataflow<T, S>, c0: PConfig<T>, c1: PConfig<T>)
    requires spec_propagate_all(g, c0, c1),
    ensures c1.pts == c0.pts,
{
    let b = choose|b: Seq<PConfig<T>>| #[trigger] propagate_chain(g, b) && b[0] == c0 && b.last() == c1 && crate::protocol::Timely::propagate_safety::all_work_empty(c1);
    lemma_propagate_chain_pts(g, b, b.len() - 1);
}

/// Two states with the same pending batches, tables and pointstamps (as the view's `pts`) are
/// `outs_since` each other.
pub proof fn lemma_outs_since_same_pts<T: Timestamp>(a: Tracker<T>, b: Tracker<T>)
    requires
        b.shape() == a.shape(), b.spec_outputs() == a.spec_outputs(),
        forall|o: int| 0 <= o < a.spec_outputs() ==> #[trigger] b.spec_out_batch(o) == a.spec_out_batch(o),
        pconfig_of(b).pts == pconfig_of(a).pts,
        same_tables(a, b),
    ensures outs_since(a, b),
{
    assert forall|o: int, u: T| 0 <= o < b.spec_outputs() implies
        #[trigger] oc_cnt(b, o, u) + out_cnt(a, o, u) == oc_cnt(a, o, u) + out_cnt(b, o, u) by {
        let fa = out_term(a, o, u);
        let fb = out_term(b, o, u);
        assert forall|i: int| 0 <= i < num_locations(a.shape()) implies #[trigger] fb(i) == fa(i) by {
            let l = loc_of_index(a.shape(), i);
            assert(loc_entries(b, l) == loc_entries(a, l));
            assert(pconfig_of(b).pts[i] == pconfig_of(a).pts[i]);
            assert(glob_at(b, l) == glob_at(a, l));
        }
        lemma_sum_int_congr(fb, fa, num_locations(a.shape()));
    }
}

// -------------------------------------------------------------------------------------------
// The output view as a multiset, and its image in the outer timestamps (the scope's side)
// -------------------------------------------------------------------------------------------

/// `to_outer`, as a function.
pub open spec fn outer_fn<TI: Timestamp + Refines<TO>, TO: Timestamp>() -> spec_fn(TI) -> TO {
    |t: TI| t.spec_to_outer()
}

/// The images of `f` under the entries of `es` that are for output `o`, as a multiset.
pub open spec fn ent_img<T: Timestamp>(es: Seq<(usize, T::Summary)>, o: int, f: ZMset<T>) -> ZMset<T>
    decreases es.len(),
{
    if es.len() == 0 {
        ZMset::empty()
    } else {
        let r = ent_img::<T>(es.drop_last(), o, f);
        if es.last().0 as int == o { r.add(image(res_of::<T>(es.last().1), f)) } else { r }
    }
}

pub proof fn lemma_zcount_ent_img<T: Timestamp>(es: Seq<(usize, T::Summary)>, o: int, f: ZMset<T>, u: T)
    ensures ent_img::<T>(es, o, f).zcount(u) == ent_cnt::<T>(es, o, f, u),
    decreases es.len(),
{
    if es.len() == 0 {
        lemma_zcount_empty::<T>(u);
    } else {
        lemma_zcount_ent_img::<T>(es.drop_last(), o, f, u);
        if es.last().0 as int == o {
            lemma_zcount_add(ent_img::<T>(es.drop_last(), o, f), image(res_of::<T>(es.last().1), f), u);
            lemma_zcount_image(res_of::<T>(es.last().1), f, u);
        }
    }
}

/// The location terms of the output view, as multisets.
pub open spec fn out_mterm<T: Timestamp>(tr: Tracker<T>, o: int) -> spec_fn(int) -> ZMset<T> {
    |i: int| ent_img::<T>(loc_entries(tr, loc_of_index(tr.shape(), i)), o, frontier_mset(po_of::<T>(), pconfig_of(tr).pts[i]))
}

/// The output view, as a multiset: the images, at output `o`, of every location's pointstamp
/// frontier under that location's table entries.
pub open spec fn out_view<T: Timestamp>(tr: Tracker<T>, o: int) -> ZMset<T> {
    sum_range(out_mterm(tr, o), num_locations(tr.shape()))
}

pub proof fn lemma_zcount_out_view<T: Timestamp>(tr: Tracker<T>, o: int, u: T)
    ensures out_view(tr, o).zcount(u) == out_cnt(tr, o, u),
{
    let n = num_locations(tr.shape());
    lemma_zcount_sum_range(out_mterm(tr, o), n, u);
    let g = |i: int| out_mterm(tr, o)(i).zcount(u);
    let h = out_term(tr, o, u);
    assert forall|i: int| 0 <= i < n implies #[trigger] g(i) == h(i) by {
        let l = loc_of_index(tr.shape(), i);
        assert(pconfig_of(tr).pts[i] == glob_at(tr, l));
        lemma_zcount_ent_img::<T>(loc_entries(tr, l), o, frontier_mset(po_of::<T>(), glob_at(tr, l)), u);
    }
    lemma_sum_int_congr(g, h, n);
}

/// The output view depends on the shape, the tables and the pointstamps only.
pub proof fn lemma_out_view_congr<T: Timestamp>(a: Tracker<T>, b: Tracker<T>, o: int)
    requires b.shape() == a.shape(), pconfig_of(b).pts == pconfig_of(a).pts, same_tables(a, b),
    ensures out_view(b, o) == out_view(a, o),
{
    let n = num_locations(a.shape());
    assert forall|u: T| #[trigger] out_view(b, o).zcount(u) == out_view(a, o).zcount(u) by {
        lemma_zcount_sum_range(out_mterm(b, o), n, u);
        lemma_zcount_sum_range(out_mterm(a, o), n, u);
        let gb = |i: int| out_mterm(b, o)(i).zcount(u);
        let ga = |i: int| out_mterm(a, o)(i).zcount(u);
        assert forall|i: int| 0 <= i < n implies #[trigger] gb(i) == ga(i) by {
            let l = loc_of_index(a.shape(), i);
            assert(loc_entries(b, l) == loc_entries(a, l));
        }
        lemma_sum_int_congr(gb, ga, n);
    }
    lemma_sum_range_wf(out_mterm(a, o), n);
    lemma_sum_range_wf(out_mterm(b, o), n);
    lemma_ext(out_view(b, o), out_view(a, o));
}

/// The images of a list of entries mapped by `f` (`ToOuter`) are the image of their multiset.
pub proof fn lemma_zmset_of_map<TI, TO>(s: Seq<(TI, i64)>, f: spec_fn(TI) -> TO, v: TO)
    ensures zmset_of(s.map_values(|e: (TI, i64)| (f(e.0), e.1))).zcount(v) == image_count(f, zmset_of(s), v),
    decreases s.len(),
{
    let m = |e: (TI, i64)| (f(e.0), e.1);
    if s.len() == 0 {
        assert(s.map_values(m) =~= Seq::<(TO, i64)>::empty());
        crate::ports::timely::refine::lemma_zmset_of_empty::<TO>();
        crate::ports::timely::refine::lemma_zmset_of_empty::<TI>();
        lemma_zcount_empty::<TO>(v);
        lemma_zcount_image(f, ZMset::<TI>::empty(), v);
        lemma_zcount_empty::<TO>(v);
        // the image of nothing is nothing: it equals twice itself
        lemma_empty_wf::<TI>();
        lemma_add_empty(ZMset::<TI>::empty());
        lemma_image_add(f, ZMset::<TI>::empty(), ZMset::<TI>::empty(), v);
    } else {
        let s0 = s.drop_last();
        let e = s.last();
        assert(s =~= s0.push(e));
        assert(s.map_values(m) =~= s0.map_values(m).push(m(e)));
        lemma_zmset_of_map(s0, f, v);
        crate::ports::timely::alpha::lemma_zmset_of_push(s0.map_values(m), m(e));
        crate::ports::timely::alpha::lemma_zmset_of_push(s0, e);
        lemma_zcount_add(zmset_of(s0.map_values(m)), ZMset::<TO>::single(f(e.0), e.1 as int), v);
        lemma_zcount_single(f(e.0), e.1 as int, v);
        lemma_image_add(f, zmset_of(s0), ZMset::<TI>::single(e.0, e.1 as int), v);
        lemma_image_count_single(f, e.0, e.1 as int, v);
    }
}

// -------------------------------------------------------------------------------------------
// Positivity: a listed summary applied to a frontier element shows in the output view
// -------------------------------------------------------------------------------------------

// -------------------------------------------------------------------------------------------
// The scope's table: the tracker's rows for the children's ports, the scope summary's for the
// scope's inputs (`allocate_from`'s distribution of `summarize_outputs`'s rows)
// -------------------------------------------------------------------------------------------

pub open spec fn sum_to_parts<T: Timestamp>(shape: Seq<(int, int)>, tsums: Nodes<T>, ssums: Nodes<T>, ss: Seq<PortConnectivity<T::Summary>>) -> spec_fn(int, int) -> Set<T::Summary> {
    |l: int, o: int| if 0 <= l < num_locations(shape) && n0_source(shape, l) {
        match loc_of_index(shape, l).port {
            Port::Source(i) => conn_summaries(ss[i as int].spec_entries(), o),
            Port::Target(_) => Set::empty(),
        }
    } else {
        summaries_to(entries_parts(tsums, ssums, loc_of_index(shape, l)), o)
    }
}

/// The scope's output `o`, by location index, and the locations that are not scope outputs.
pub open spec fn oloc_of(shape: Seq<(int, int)>) -> spec_fn(int) -> int {
    |o: int| loc_index(shape, crate::ports::timely::outputs::output_loc(o))
}
pub open spec fn not_out_of(shape: Seq<(int, int)>) -> spec_fn(int) -> bool {
    |l: int| !(0 <= l < num_locations(shape) && n0_target(shape, l))
}

/// The scope's table is complete for its graph, if the flag says so (opaque: a function of the
/// fixed parts only, so every method of the scope keeps it for free, as G1's flag).
#[verifier::opaque]
pub open spec fn tables_ok_parts<T: Timestamp>(flag: bool, shape: Seq<(int, int)>, nodes: Nodes<T>, edges: Edges,
    tsums: Nodes<T>, ssums: Nodes<T>, ss: Seq<PortConnectivity<T::Summary>>) -> bool {
    flag ==> sum_complete(dataflow_of_parts::<T>(shape, nodes, edges), sum_to_parts::<T>(shape, tsums, ssums, ss), oloc_of(shape), not_out_of(shape), shape[0].0)
}

/// A location's row of a table of summaries to the outputs (none: no summaries).
pub open spec fn row_of<S>(tbl: OutTable<S>, l: Location) -> Seq<(usize, Antichain<S>)> {
    if exists|i: int| 0 <= i < tbl.len() && #[trigger] tbl[i].0 == l {
        tbl[choose|i: int| 0 <= i < tbl.len() && #[trigger] tbl[i].0 == l].1.spec_entries()
    } else {
        Seq::empty()
    }
}

/// `allocate_from`'s distribution of the rows (T28): a child's port gets its row flattened into
/// the tracker's tables, a scope input its row as the scope summary's.
pub open spec fn rows_dist<T: Timestamp>(shape: Seq<(int, int)>, tsums: Nodes<T>, ssums: Nodes<T>, ss: Seq<PortConnectivity<T::Summary>>, tbl: OutTable<T::Summary>) -> bool {
    &&& forall|n: int, p: int| 1 <= n < shape.len() && 0 <= p < shape[n].0 ==>
        #[trigger] tsums.spec_entries(n, p) == conn_flat(row_of(tbl, Location { node: n as usize, port: Port::Target(p as usize) }))
    &&& forall|n: int, q: int| 1 <= n < shape.len() && 0 <= q < shape[n].1 ==>
        #[trigger] ssums.spec_entries(n, q) == conn_flat(row_of(tbl, Location { node: n as usize, port: Port::Source(q as usize) }))
    &&& ss.len() == shape[0].1
    &&& forall|q: int| 0 <= q < shape[0].1 ==> #[trigger] ss[q].spec_entries() == row_of(tbl, Location { node: 0, port: Port::Source(q as usize) })
}

/// A complete table with one row per location, distributed by `allocate_from`, makes the scope's
/// table complete for its graph.
pub proof fn lemma_tables_complete<T: Timestamp>(b: Builder<T>, tbl: OutTable<T::Summary>, shape: Seq<(int, int)>, nodes: Nodes<T>, edges: Edges,
    tsums: Nodes<T>, ssums: Nodes<T>, ss: Seq<PortConnectivity<T::Summary>>)
    requires
        builder_pre(b), table_complete(b, tbl),
        forall|i: int, j: int| 0 <= i < j < tbl.len() ==> (#[trigger] tbl[i]).0 != (#[trigger] tbl[j]).0,
        rows_dist::<T>(shape, tsums, ssums, ss, tbl),
        shape == builder_shape(b), dataflow_of_parts::<T>(shape, nodes, edges) == builder_dataflow(b),
    ensures sum_complete(dataflow_of_parts::<T>(shape, nodes, edges), sum_to_parts::<T>(shape, tsums, ssums, ss), oloc_of(shape), not_out_of(shape), shape[0].0),
{
    let g = dataflow_of_parts::<T>(shape, nodes, edges);
    let st = sum_to_parts::<T>(shape, tsums, ssums, ss);
    let oloc = oloc_of(shape);
    let not_out = not_out_of(shape);
    assert forall|l: int, o: int, s: T::Summary| #[trigger] is_path_sum(g, l, oloc(o), s) && not_out(l) && 0 <= o < shape[0].0
        implies exists|s2: T::Summary| #[trigger] st(l, o).contains(s2) && g.sm.le(s2, s) by {
        let xs = choose|xs: Seq<Edge<T::Summary>>| #[trigger] path(g, l, oloc(o), xs) && s == path_sum(g, xs);
        lemma_path_locs(g, l, oloc(o), xs);
        lemma_index_loc_inverse(shape, l);
        let loc = loc_of_index(shape, l);
        assert(loc_index(shape, loc) == l);
        assert(!n0_target(shape, l));
        assert(loc.node >= 1 || (loc.port is Source));
        assert(is_path_sum(builder_dataflow(b), loc_index(shape, loc), loc_index(shape, output_loc(o)), s));
        assert(table_dominates(tbl, loc, o, s));
        let (i, j, k) = choose|i: int, j: int, k: int| 0 <= i < tbl.len() && tbl[i].0 == loc
            && 0 <= j < tbl[i].1.spec_entries().len() && tbl[i].1.spec_entries()[j].0 == o
            && 0 <= k < tbl[i].1.spec_entries()[j].1@.len() && (#[trigger] tbl[i].1.spec_entries()[j].1@[k]).spec_less_equal(&s);
        // the row of `loc` is row `i` (one row per location)
        let i2 = choose|i2: int| 0 <= i2 < tbl.len() && #[trigger] tbl[i2].0 == loc;
        if i2 != i {
            if i2 < i { assert(tbl[i2].0 != tbl[i].0); } else { assert(tbl[i].0 != tbl[i2].0); }
        }
        let e = tbl[i].1.spec_entries();
        assert(row_of(tbl, loc) == e);
        lemma_conn_summaries_mem(e, j, k);
        let s2 = e[j].1@[k];
        assert(conn_summaries(e, o).contains(s2));
        if n0_source(shape, l) {
            match loc.port {
                Port::Source(qq) => {
                    assert(loc == (Location { node: 0, port: Port::Source(qq as int as usize) }));
                    assert(ss[qq as int].spec_entries() == row_of(tbl, Location { node: 0, port: Port::Source(qq as int as usize) }));
                    assert(st(l, o) == conn_summaries(ss[qq as int].spec_entries(), o));
                }
                Port::Target(_) => {}
            }
        } else {
            assert(loc.node >= 1);
            crate::ports::timely::alpha::lemma_summaries_to_flat(e, o);
            match loc.port {
                Port::Target(pp) => {
                    assert(loc == (Location { node: loc.node as int as usize, port: Port::Target(pp as int as usize) }));
                    assert(tsums.spec_entries(loc.node as int, pp as int) == conn_flat(row_of(tbl, Location { node: loc.node as int as usize, port: Port::Target(pp as int as usize) })));
                }
                Port::Source(qq) => {
                    assert(loc == (Location { node: loc.node as int as usize, port: Port::Source(qq as int as usize) }));
                    assert(ssums.spec_entries(loc.node as int, qq as int) == conn_flat(row_of(tbl, Location { node: loc.node as int as usize, port: Port::Source(qq as int as usize) })));
                }
            }
            assert(st(l, o) == summaries_to(conn_flat(e), o));
        }
        assert(st(l, o).contains(s2));
        assert(g.sm.le(s2, s));
    }
}

/// `to_outer` is monotone (a `Refines` law; proved for the instances below).
pub open spec fn to_outer_mono<TI: Timestamp + Refines<TO>, TO: Timestamp>() -> bool {
    forall|a: TI, b: TI| #[trigger] a.spec_less_equal(&b) ==> a.spec_to_outer().spec_less_equal(&b.spec_to_outer())
}

pub proof fn lemma_ent_cnt_nonneg<T: Timestamp>(es: Seq<(usize, T::Summary)>, o: int, f: ZMset<T>, u: T)
    requires f.nonneg(),
    ensures ent_cnt::<T>(es, o, f, u) >= 0,
    decreases es.len(),
{
    if es.len() > 0 {
        lemma_ent_cnt_nonneg::<T>(es.drop_last(), o, f, u);
        lemma_image_nonneg(res_of::<T>(es.last().1), f, u);
    }
}

/// A summary listed for output `o` applied to a positive element shows positively.
pub proof fn lemma_ent_cnt_pos<T: Timestamp>(es: Seq<(usize, T::Summary)>, o: int, f: ZMset<T>, t: T, s2: T::Summary)
    requires f.nonneg(), f.zcount(t) > 0, summaries_to(es, o).contains(s2),
    ensures ent_cnt::<T>(es, o, f, s2.spec_results_in(t)) > 0,
    decreases es.len(),
{
    let u = s2.spec_results_in(t);
    if es.len() > 0 {
        let r = es.drop_last();
        lemma_ent_cnt_nonneg::<T>(r, o, f, u);
        lemma_image_nonneg(res_of::<T>(es.last().1), f, u);
        if summaries_to(r, o).contains(s2) {
            lemma_ent_cnt_pos::<T>(r, o, f, t, s2);
        } else {
            assert(es.last().0 as int == o && es.last().1 == s2);
            assert(res_of::<T>(s2)(t) == u);
            lemma_image_pos_of(res_of::<T>(s2), f, t);
        }
    }
}

/// The output view is non-negative, and positive where a listed summary meets a frontier element.
pub proof fn lemma_out_view_pos<T: Timestamp>(tr: Tracker<T>, o: int, i: int, t: T, s2: T::Summary)
    requires
        0 <= i < num_locations(tr.shape()),
        frontier_mset(po_of::<T>(), pconfig_of(tr).pts[i]).zcount(t) > 0,
        summaries_to(loc_entries(tr, loc_of_index(tr.shape(), i)), o).contains(s2),
    ensures
        out_view(tr, o).zcount(s2.spec_results_in(t)) > 0,
        out_view(tr, o).nonneg(),
{
    let n = num_locations(tr.shape());
    assert forall|j: int, u: T| 0 <= j < n implies #[trigger] out_term(tr, o, u)(j) >= 0 by {
        let l = loc_of_index(tr.shape(), j);
        crate::protocol::Timely::propagate::lemma_frontier_mset_nonneg(po_of::<T>(), glob_at(tr, l));
        lemma_ent_cnt_nonneg::<T>(loc_entries(tr, l), o, frontier_mset(po_of::<T>(), glob_at(tr, l)), u);
    }
    assert forall|u: T| #[trigger] out_view(tr, o).zcount(u) >= 0 by {
        lemma_zcount_out_view(tr, o, u);
        lemma_sum_int_nonneg(out_term(tr, o, u), n);
    }
    let u = s2.spec_results_in(t);
    lemma_zcount_out_view(tr, o, u);
    let l = loc_of_index(tr.shape(), i);
    assert(pconfig_of(tr).pts[i] == glob_at(tr, l));
    crate::protocol::Timely::propagate::lemma_frontier_mset_nonneg(po_of::<T>(), glob_at(tr, l));
    lemma_ent_cnt_pos::<T>(loc_entries(tr, l), o, frontier_mset(po_of::<T>(), glob_at(tr, l)), t, s2);
    let z = |j: int| 0int;
    assert forall|j: int| 0 <= j < n && j != i implies #[trigger] out_term(tr, o, u)(j) >= z(j) by {}
    lemma_sum_int_ge_pick(z, out_term(tr, o, u), n, i, 1);
    lemma_sum_int_zero(n);
}

/// `to_outer_mono` for the instances: a timestamp refining itself, the integers refining `Root`,
/// and `Product` (its outer projection, under the product order).
pub proof fn lemma_to_outer_mono_id<T: Timestamp>()
    ensures to_outer_mono::<T, T>(),
{
}

pub proof fn lemma_to_outer_mono_root_u64()
    ensures to_outer_mono::<u64, crate::ports::timely::progress::timestamp::Root>(),
{
}

pub proof fn lemma_to_outer_mono_root_u32()
    ensures to_outer_mono::<u32, crate::ports::timely::progress::timestamp::Root>(),
{
}

pub proof fn lemma_to_outer_mono_root_usize()
    ensures to_outer_mono::<usize, crate::ports::timely::progress::timestamp::Root>(),
{
}

pub proof fn lemma_to_outer_mono_product<TO: Timestamp, TI: Timestamp>()
    ensures to_outer_mono::<crate::ports::timely::order::Product<TO, TI>, TO>(),
{
}

/// [D7 step 3] The `Refines` laws the composition of two levels needs: `to_inner` and `summarize`
/// are specified, `to_outer` undoes `to_inner`, both conversions are monotone, and `summarize` is an
/// upper bound (the outer action of a summarized path is at or below the inner action read back
/// out), as the trait's documentation demands.
pub open spec fn refines_laws<TI: Timestamp + Refines<TO>, TO: Timestamp>() -> bool {
    &&& TI::obeys_refines_spec()
    &&& forall|t: TO| #[trigger] TI::spec_to_inner(t).spec_to_outer() == t
    &&& forall|a: TO, b: TO| #[trigger] a.spec_less_equal(&b) ==> TI::spec_to_inner(a).spec_less_equal(&TI::spec_to_inner(b))
    &&& to_outer_mono::<TI, TO>()
    &&& forall|t: TO, s: TI::Summary| #![trigger TI::spec_summarize(s).spec_results_in(t), s.spec_results_in(TI::spec_to_inner(t))]
        TI::spec_summarize(s).spec_results_in(t).spec_less_equal(&s.spec_results_in(TI::spec_to_inner(t)).spec_to_outer())
}

/// A timestamp refining itself obeys the laws (its order reflexive).
pub proof fn lemma_refines_laws_id<T: Timestamp>()
    requires laws_hold::<T>(),
    ensures refines_laws::<T, T>(),
{
    reveal(laws_hold);
}

/// `Product` refining its outer coordinate obeys the laws (both orders reflexive).
pub proof fn lemma_refines_laws_product<TO: Timestamp, TI: Timestamp>()
    requires laws_hold::<TO>(), laws_hold::<TI>(),
    ensures refines_laws::<crate::ports::timely::order::Product<TO, TI>, TO>(),
{
    reveal(laws_hold);
    lemma_to_outer_mono_product::<TO, TI>();
}

} // verus!
