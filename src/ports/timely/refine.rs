//! [D3] The refinement lemmas of the Timely port: what one pass of `Tracker::propagate_all`
//! does, in the D0 spec's terms. Port-owned (no counterpart in timely); the views and laws
//! are `alpha.rs`'s, the spec is `crate::protocol::Timely`.
//!
//! Three layers: the worklist's algebra (`wl_count`: the heap as the spec's `work`), images
//! of a change list through a summary (`through`, `image_count` of a fold), and the
//! contribution of the pushes along an operator's entries (`entries_contrib`,
//! `edges_contrib`) as the spec's `after_summary`.

use vstd::prelude::*;
use vstd::set::*;
use crate::ports::timely::alpha::*;
use crate::ports::timely::progress::{Location, Port, Target};
use crate::ports::timely::progress::timestamp::{Timestamp, PathSummary};
use crate::ports::timely::shims::collections::Reverse;
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::finsum::*;
use crate::protocol::Timely::image::*;
use crate::protocol::Timely::graph::Dataflow;
use crate::protocol::Timely::propagate::*;
use crate::protocol::Timely::propagate_safety::{propagate_behavior, all_work_empty};
use crate::protocol::Timely::order::{frontier, PO};
use core::cmp::Ordering;
use vstd::std_specs::cmp::OrdSpec;
use crate::ports::timely::order::PartialOrder;

verus! {

// -------------------------------------------------------------------------------------------
// The worklist: the heap's entries as counts per (location, time)
// -------------------------------------------------------------------------------------------

/// A worklist entry: `(time, location, diff)` under `Reverse` (the heap pops the least).
pub type WEntry<T> = Reverse<(T, Location, i64)>;

pub open spec fn wl_contrib<T>(e: WEntry<T>, l: Location, t: T) -> int {
    if e.0.1 == l && e.0.0 == t { e.0.2 as int } else { 0 }
}

/// The sum of the diffs of the entries at `(l, t)`.
pub open spec fn wl_count<T>(w: Seq<WEntry<T>>, l: Location, t: T) -> int
    decreases w.len(),
{
    if w.len() == 0 { 0 } else { wl_count(w.drop_last(), l, t) + wl_contrib(w.last(), l, t) }
}

/// `worklist_at` (the view) counts as `wl_count`.
pub proof fn lemma_worklist_at_zcount<T>(w: Seq<WEntry<T>>, l: Location, t: T)
    ensures worklist_at(w, l).zcount(t) == wl_count(w, l, t),
    decreases w.len(),
{
    if w.len() == 0 {
        lemma_zcount_empty::<T>(t);
    } else {
        lemma_worklist_at_zcount(w.drop_last(), l, t);
        let e = w.last().0;
        if e.1 == l {
            lemma_zcount_add(worklist_at(w.drop_last(), l), ZMset::single(e.0, e.2 as int), t);
            lemma_zcount_single(e.0, e.2 as int, t);
        }
    }
}

pub proof fn lemma_worklist_at_wf<T>(w: Seq<WEntry<T>>, l: Location)
    ensures worklist_at(w, l).wf(),
    decreases w.len(),
{
    if w.len() == 0 {
        lemma_empty_wf::<T>();
    } else {
        lemma_worklist_at_wf(w.drop_last(), l);
        let e = w.last().0;
        if e.1 == l {
            lemma_single_wf(e.0, e.2 as int);
            lemma_add_wf(worklist_at(w.drop_last(), l), ZMset::single(e.0, e.2 as int));
        }
    }
}

pub proof fn lemma_wl_count_push<T>(w: Seq<WEntry<T>>, e: WEntry<T>, l: Location, t: T)
    ensures wl_count(w.push(e), l, t) == wl_count(w, l, t) + wl_contrib(e, l, t),
{
    assert(w.push(e).drop_last() =~= w);
}

pub proof fn lemma_wl_count_add<T>(a: Seq<WEntry<T>>, b: Seq<WEntry<T>>, l: Location, t: T)
    ensures wl_count(a + b, l, t) == wl_count(a, l, t) + wl_count(b, l, t),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_wl_count_add(a, b.drop_last(), l, t);
    }
}

/// Removing an entry (what the heap's `pop` does) takes its contribution away.
pub proof fn lemma_wl_count_remove<T>(w: Seq<WEntry<T>>, i: int, l: Location, t: T)
    requires 0 <= i < w.len(),
    ensures wl_count(w.remove(i), l, t) == wl_count(w, l, t) - wl_contrib(w[i], l, t),
    decreases w.len(),
{
    let u = w.remove(i);
    if i == w.len() - 1 {
        assert(u =~= w.drop_last());
    } else {
        assert(u.drop_last() =~= w.drop_last().remove(i));
        assert(u.last() == w.last());
        lemma_wl_count_remove(w.drop_last(), i, l, t);
    }
}

pub proof fn lemma_wl_count_absent<T>(w: Seq<WEntry<T>>, l: Location, t: T)
    requires forall|i: int| 0 <= i < w.len() ==> !((#[trigger] w[i]).0.1 == l && w[i].0.0 == t),
    ensures wl_count(w, l, t) == 0,
    decreases w.len(),
{
    if w.len() > 0 { lemma_wl_count_absent(w.drop_last(), l, t); }
}

/// Two worklists with the same counts everywhere have the same view at every location.
pub proof fn lemma_worklist_at_ext<T>(w1: Seq<WEntry<T>>, w2: Seq<WEntry<T>>, l: Location)
    requires forall|t: T| #[trigger] wl_count(w1, l, t) == wl_count(w2, l, t),
    ensures worklist_at(w1, l) == worklist_at(w2, l),
{
    lemma_worklist_at_wf(w1, l);
    lemma_worklist_at_wf(w2, l);
    assert forall|t: T| worklist_at(w1, l).zcount(t) == worklist_at(w2, l).zcount(t) by {
        lemma_worklist_at_zcount(w1, l, t);
        lemma_worklist_at_zcount(w2, l, t);
    }
    lemma_ext(worklist_at(w1, l), worklist_at(w2, l));
}

// -------------------------------------------------------------------------------------------
// Images: a change list pushed through a function on its keys
// -------------------------------------------------------------------------------------------

/// The entries with their keys mapped (what the pushes through one summary are).
pub open spec fn through<T, U>(f: spec_fn(T) -> U, s: Seq<(T, i64)>) -> Seq<(U, i64)> {
    s.map(|i: int, e: (T, i64)| (f(e.0), e.1))
}

pub proof fn lemma_image_count_empty<T, U>(f: spec_fn(T) -> U, u: U)
    ensures image_count(f, ZMset::<T>::empty(), u) == 0,
{
    assert(ZMset::<T>::empty().support() =~= Set::<T>::empty());
    lemma_sum_set_empty(ZMset::<T>::empty().support(), image_summand(f, ZMset::<T>::empty(), u));
}

pub proof fn lemma_image_count_single<T, U>(f: spec_fn(T) -> U, t: T, n: int, u: U)
    ensures image_count(f, ZMset::<T>::single(t, n), u) == if f(t) == u { n } else { 0 },
{
    if n == 0 {
        lemma_image_count_empty(f, u);
    } else {
        let m = ZMset::<T>::single(t, n);
        let g = image_summand(f, m, u);
        assert(m.support() =~= Set::<T>::empty().insert(t));
        lemma_sum_set_insert(Set::<T>::empty(), g, t);
        lemma_sum_set_empty(Set::<T>::empty(), g);
        assert(m.zcount(t) == n);
    }
}

/// `image_count` depends on the function only through its values.
pub proof fn lemma_image_count_fun_congr<T, U>(f1: spec_fn(T) -> U, f2: spec_fn(T) -> U, m: ZMset<T>, u: U)
    requires forall|t: T| #[trigger] f1(t) == f2(t),
    ensures image_count(f1, m, u) == image_count(f2, m, u),
{
    let g1 = image_summand(f1, m, u);
    let g2 = image_summand(f2, m, u);
    assert forall|t: T| m.support().contains(t) implies #[trigger] g1(t) == g2(t) by {}
    lemma_sum_set_congr(m.support(), g1, g2);
}

/// The image of a fold is the fold of the mapped entries.
pub proof fn lemma_image_count_zmset_of<T, U>(f: spec_fn(T) -> U, s: Seq<(T, i64)>, u: U)
    ensures image_count(f, zmset_of(s), u) == key_sum(through(f, s), u),
    decreases s.len(),
{
    if s.len() == 0 {
        assert(through(f, s) =~= Seq::<(U, i64)>::empty());
        lemma_image_count_empty(f, u);
    } else {
        let e = s.last();
        lemma_image_count_zmset_of(f, s.drop_last(), u);
        assert(zmset_of(s) == zmset_of(s.drop_last()).add(ZMset::single(e.0, e.1 as int)));
        lemma_image_add(f, zmset_of(s.drop_last()), ZMset::single(e.0, e.1 as int), u);
        lemma_image_count_single(f, e.0, e.1 as int, u);
        assert(through(f, s).drop_last() =~= through(f, s.drop_last()));
        assert(through(f, s).last() == (f(e.0), e.1));
    }
}

/// The image under the identity is the multiset itself.
pub proof fn lemma_image_count_id<T>(f: spec_fn(T) -> T, m: ZMset<T>, u: T)
    requires forall|t: T| #[trigger] f(t) == t,
    ensures image_count(f, m, u) == m.zcount(u),
{
    let g = image_summand(f, m, u);
    let z = |t: T| 0int;
    if m.support().contains(u) {
        lemma_sum_set_remove(m.support(), g, u);
        assert forall|t: T| m.support().remove(u).contains(t) implies #[trigger] g(t) == z(t) by {}
        lemma_sum_set_congr(m.support().remove(u), g, z);
        lemma_sum_set_zero::<T>(m.support().remove(u));
        assert(g(u) == m.zcount(u));
    } else {
        assert forall|t: T| m.support().contains(t) implies #[trigger] g(t) == z(t) by {}
        lemma_sum_set_congr(m.support(), g, z);
        lemma_sum_set_zero::<T>(m.support());
        assert(m.zcount(u) == 0);
    }
}

// -------------------------------------------------------------------------------------------
// The pushes along an operator's entries, as `after_summary`
// -------------------------------------------------------------------------------------------

/// The action of a summary as a function (the spec's `res_fn(dataflow_of(tr), s)`, by value).
pub open spec fn res_of<T: Timestamp>(s: T::Summary) -> spec_fn(T) -> T {
    |t: T| s.spec_results_in(t)
}

/// The pushes into the worklist when the changes `chs` at an input of operator `node` go
/// through its connectivity `entries` (`(output, summary)` pairs): what they add at `(l, u)`.
pub open spec fn entries_contrib<T: Timestamp>(node: usize, entries: Seq<(usize, T::Summary)>, chs: Seq<(T, i64)>, l: Location, u: T) -> int
    decreases entries.len(),
{
    if entries.len() == 0 {
        0
    } else {
        let e = entries.last();
        entries_contrib(node, entries.drop_last(), chs, l, u)
            + if l == (Location { node, port: Port::Source(e.0) }) { key_sum(through(res_of::<T>(e.1), chs), u) } else { 0 }
    }
}

/// The pushes when the changes at an output of `node` go along its edges `targets`.
pub open spec fn edges_contrib<T>(targets: Seq<Target>, chs: Seq<(T, i64)>, l: Location, u: T) -> int
    decreases targets.len(),
{
    if targets.len() == 0 {
        0
    } else {
        let tg = targets.last();
        edges_contrib(targets.drop_last(), chs, l, u)
            + if l == (Location { node: tg.node, port: Port::Target(tg.port) }) { key_sum(chs, u) } else { 0 }
    }
}

/// No `(output, summary)` pair twice (the builder's antichains), no target twice (one stream
/// per input): the structural clauses the spec's sets need.
pub open spec fn distinct_entries<S>(entries: Seq<(usize, S)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < entries.len() ==> entries[i] != entries[j]
}

pub open spec fn distinct_targets(targets: Seq<Target>) -> bool {
    forall|i: int, j: int| 0 <= i < j < targets.len() ==> targets[i] != targets[j]
}

/// A summary in `summaries_to` comes from an entry.
pub proof fn lemma_summaries_to_mem<S>(entries: Seq<(usize, S)>, o: int, s: S)
    requires summaries_to(entries, o).contains(s),
    ensures exists|k: int| 0 <= k < entries.len() && #[trigger] entries[k] == (o as usize, s),
    decreases entries.len(),
{
    if entries.len() > 0 {
        let e = entries.last();
        if e.0 == o && e.1 == s {
            assert(entries[entries.len() - 1] == (o as usize, s));
        } else {
            lemma_summaries_to_mem(entries.drop_last(), o, s);
            let k = choose|k: int| 0 <= k < entries.drop_last().len() && #[trigger] entries.drop_last()[k] == (o as usize, s);
            assert(entries[k] == (o as usize, s));
        }
    }
}

/// Both contributions are linear in the change list.
pub proof fn lemma_entries_contrib_add<T: Timestamp>(node: usize, entries: Seq<(usize, T::Summary)>, a: Seq<(T, i64)>, b: Seq<(T, i64)>, l: Location, u: T)
    ensures entries_contrib::<T>(node, entries, a + b, l, u) == entries_contrib::<T>(node, entries, a, l, u) + entries_contrib::<T>(node, entries, b, l, u),
    decreases entries.len(),
{
    if entries.len() > 0 {
        let e = entries.last();
        lemma_entries_contrib_add::<T>(node, entries.drop_last(), a, b, l, u);
        assert(through(res_of::<T>(e.1), a + b) =~= through(res_of::<T>(e.1), a) + through(res_of::<T>(e.1), b));
        lemma_key_sum_add(through(res_of::<T>(e.1), a), through(res_of::<T>(e.1), b), u);
    }
}

pub proof fn lemma_edges_contrib_add<T>(targets: Seq<Target>, a: Seq<(T, i64)>, b: Seq<(T, i64)>, l: Location, u: T)
    ensures edges_contrib(targets, a + b, l, u) == edges_contrib(targets, a, l, u) + edges_contrib(targets, b, l, u),
    decreases targets.len(),
{
    if targets.len() > 0 {
        lemma_edges_contrib_add(targets.drop_last(), a, b, l, u);
        lemma_key_sum_add(a, b, u);
    }
}

pub proof fn lemma_entries_contrib_empty<T: Timestamp>(node: usize, entries: Seq<(usize, T::Summary)>, l: Location, u: T)
    ensures entries_contrib::<T>(node, entries, Seq::<(T, i64)>::empty(), l, u) == 0,
    decreases entries.len(),
{
    if entries.len() > 0 {
        let e = entries.last();
        lemma_entries_contrib_empty::<T>(node, entries.drop_last(), l, u);
        assert(through(res_of::<T>(e.1), Seq::<(T, i64)>::empty()) =~= Seq::<(T, i64)>::empty());
    }
}

pub proof fn lemma_edges_contrib_empty<T>(targets: Seq<Target>, l: Location, u: T)
    ensures edges_contrib(targets, Seq::<(T, i64)>::empty(), l, u) == 0,
    decreases targets.len(),
{
    if targets.len() > 0 { lemma_edges_contrib_empty(targets.drop_last(), l, u); }
}

/// A location that is not an output of `node` receives nothing through its entries.
pub proof fn lemma_entries_contrib_elsewhere<T: Timestamp>(node: usize, entries: Seq<(usize, T::Summary)>, chs: Seq<(T, i64)>, l: Location, u: T)
    requires !(l.node == node && l.port is Source),
    ensures entries_contrib::<T>(node, entries, chs, l, u) == 0,
    decreases entries.len(),
{
    if entries.len() > 0 { lemma_entries_contrib_elsewhere::<T>(node, entries.drop_last(), chs, l, u); }
}

/// The spec's `g` has the type's action (what `dataflow_of` gives).
pub open spec fn acts_as<T: Timestamp>(g: Dataflow<T, T::Summary>) -> bool {
    g.results_in == results_in_of::<T>()
}

/// The pushes through the entries at output `o` are the spec's `after_summary` through the
/// entries' summaries to `o` (for distinct entries).
pub proof fn lemma_entries_contrib_spec<T: Timestamp>(g: Dataflow<T, T::Summary>, node: usize, entries: Seq<(usize, T::Summary)>, chs: Seq<(T, i64)>, o: usize, u: T)
    requires acts_as::<T>(g), distinct_entries(entries),
    ensures entries_contrib::<T>(node, entries, chs, Location { node, port: Port::Source(o) }, u)
        == after_summary(g, zmset_of(chs), summaries_to(entries, o as int)).zcount(u),
    decreases entries.len(),
{
    let l = Location { node, port: Port::Source(o) };
    let fc = zmset_of(chs);
    lemma_zcount_after_summary(g, fc, summaries_to(entries, o as int), u);
    if entries.len() == 0 {
        lemma_sum_set_empty(Set::<T::Summary>::empty(), after_counts(g, fc, u));
    } else {
        let e = entries.last();
        let rest = entries.drop_last();
        assert(distinct_entries(rest));
        lemma_entries_contrib_spec::<T>(g, node, rest, chs, o, u);
        lemma_zcount_after_summary(g, fc, summaries_to(rest, o as int), u);
        if e.0 == o {
            // the last entry's summary is new to the set (distinct pairs)
            if summaries_to(rest, o as int).contains(e.1) {
                lemma_summaries_to_mem(rest, o as int, e.1);
                let k = choose|k: int| 0 <= k < rest.len() && #[trigger] rest[k] == (o as usize, e.1);
                assert(entries[k] == entries[entries.len() - 1]);
                assert(false);
            }
            lemma_sum_set_insert(summaries_to(rest, o as int), after_counts(g, fc, u), e.1);
            // its count is the mapped entries' count
            lemma_image_count_zmset_of(res_of::<T>(e.1), chs, u);
            assert forall|t: T| #[trigger] res_fn(g, e.1)(t) == res_of::<T>(e.1)(t) by {}
            lemma_image_count_fun_congr(res_fn(g, e.1), res_of::<T>(e.1), fc, u);
        }
    }
}

/// The pushes along the edges reach exactly the targets, with the changes themselves: the
/// spec's `after_summary` through the zero summary (for distinct targets, a type whose zero
/// summary acts as the identity).
pub proof fn lemma_edges_contrib_spec<T: Timestamp>(g: Dataflow<T, T::Summary>, targets: Seq<Target>, chs: Seq<(T, i64)>, l: Location, u: T)
    requires acts_as::<T>(g), distinct_targets(targets),
        forall|t: T| #[trigger] T::Summary::spec_zero().spec_results_in(t) == t,
    ensures edges_contrib(targets, chs, l, u)
        == after_summary(g, zmset_of(chs), if edge_to(targets, l) { Set::<T::Summary>::empty().insert(T::Summary::spec_zero()) } else { Set::<T::Summary>::empty() }).zcount(u),
    decreases targets.len(),
{
    let fc = zmset_of(chs);
    let zero = T::Summary::spec_zero();
    let one = Set::<T::Summary>::empty().insert(zero);
    lemma_zcount_after_summary(g, fc, Set::<T::Summary>::empty(), u);
    lemma_sum_set_empty(Set::<T::Summary>::empty(), after_counts(g, fc, u));
    lemma_zcount_after_summary(g, fc, one, u);
    lemma_sum_set_insert(Set::<T::Summary>::empty(), after_counts(g, fc, u), zero);
    lemma_image_count_id(res_fn(g, zero), fc, u);
    assert(after_summary(g, fc, one).zcount(u) == fc.zcount(u));
    lemma_zmset_of_zcount(chs, u);
    if targets.len() == 0 {
        assert(!edge_to(targets, l));
    } else {
        let tg = targets.last();
        let rest = targets.drop_last();
        assert(distinct_targets(rest));
        lemma_edges_contrib_spec::<T>(g, rest, chs, l, u);
        let here = l == (Location { node: tg.node, port: Port::Target(tg.port) });
        if here {
            // no earlier target is this location (distinct targets)
            if edge_to(rest, l) {
                let k = choose|k: int| 0 <= k < rest.len() && (#[trigger] rest[k]).node == l.node && Port::Target(rest[k].port) == l.port;
                assert(targets[k] == targets[targets.len() - 1]);
                assert(false);
            }
            assert(edge_to(targets, l)) by { assert(targets[targets.len() - 1] == tg); }
        } else {
            assert(edge_to(targets, l) == edge_to(rest, l)) by {
                if edge_to(targets, l) {
                    let k = choose|k: int| 0 <= k < targets.len() && (#[trigger] targets[k]).node == l.node && Port::Target(targets[k].port) == l.port;
                    assert(k < rest.len());
                    assert(rest[k] == targets[k]);
                }
                if edge_to(rest, l) {
                    let k = choose|k: int| 0 <= k < rest.len() && (#[trigger] rest[k]).node == l.node && Port::Target(rest[k].port) == l.port;
                    assert(targets[k] == rest[k]);
                }
            }
        }
    }
}

} // verus!

verus! {

// -------------------------------------------------------------------------------------------
// One worklist run of `propagate_all` is one `next_propagate` step
// -------------------------------------------------------------------------------------------

use crate::ports::timely::progress::reachability::Tracker;

/// The structural facts the spec's view needs of a tracker: a shape it can index, and
/// connectivity tables without duplicates (the builder's antichains; one stream per input).
/// Delivered by the trusted constructor (`allocate_from`), kept by every method (the tables
/// are never written).
pub open spec fn structural<T: Timestamp>(tr: Tracker<T>) -> bool {
    let shape = tr.shape();
    &&& shape_nonneg(shape)
    &&& num_locations(shape) <= usize::MAX
    &&& shape.len() <= usize::MAX
    &&& forall|n: int, p: int| 0 <= n < shape.len() && 0 <= p < shape[n].0 ==> distinct_entries(#[trigger] tr.spec_node_entries(n, p))
    &&& forall|n: int, o: int| 0 <= n < shape.len() && 0 <= o < shape[n].1 ==> distinct_targets(#[trigger] tr.spec_edge_entries(n, o))
}

/// The worklist pushes of one run at `location` with the drained changes `chs`: through the
/// node entries of a target, along the edges of a source.
pub open spec fn run_contrib<T: Timestamp>(tr: Tracker<T>, location: Location, chs: Seq<(T, i64)>, l2: Location, u: T) -> int {
    match location.port {
        Port::Target(p) => entries_contrib::<T>(location.node, tr.spec_node_entries(location.node as int, p as int), chs, l2, u),
        Port::Source(o) => edges_contrib(tr.spec_edge_entries(location.node as int, o as int), chs, l2, u),
    }
}

/// A target location receives nothing along edges (they end at targets of other nodes'
/// outputs, but the location pushed from is a source), a source nothing through entries.
proof fn lemma_edges_contrib_elsewhere<T>(targets: Seq<Target>, chs: Seq<(T, i64)>, l: Location, u: T)
    requires !(l.port is Target),
    ensures edges_contrib(targets, chs, l, u) == 0,
    decreases targets.len(),
{
    if targets.len() > 0 { lemma_edges_contrib_elsewhere(targets.drop_last(), chs, l, u); }
}

/// The step: the tracker `new` is `old` after one worklist run at `(location, time)` with
/// total `k`, in the spec's terms `next_propagate(g, pconfig_of(old), pconfig_of(new), loc, time)`.
pub proof fn lemma_propagate_step<T: Timestamp>(old: Tracker<T>, new: Tracker<T>, location: Location, time: T, k: int, chs: Seq<(T, i64)>)
    requires
        structural(old), laws_hold::<T>(), antichain_laws::<T>(),
        new.shape() == old.shape(), new.spec_nodes() == old.spec_nodes(), new.spec_edges() == old.spec_edges(),
        Tracker::<T>::loc_ok(old.shape(), location),
        // the run: its total, and its minimality over all worklists
        k != 0, k == wl_count(old.spec_worklist(), location, time),
        forall|l2: Location, t2: T| Tracker::<T>::loc_ok(old.shape(), l2) && #[trigger] wl_count(old.spec_worklist(), l2, t2) != 0
            ==> !po_of::<T>().lt(t2, time),
        // the pointstamps are untouched, the implications gain `(time, k)` at `location` only
        forall|l: Location| Tracker::<T>::loc_ok(old.shape(), l) ==> #[trigger] glob_at(new, l) == glob_at(old, l),
        imp_at(new, location) == imp_at(old, location).add(ZMset::single(time, k)),
        forall|l: Location| Tracker::<T>::loc_ok(old.shape(), l) && l != location ==> #[trigger] imp_at(new, l) == imp_at(old, l),
        // the drained changes are the implications' frontier change
        zmset_of(chs) == frontier_changes(po_of::<T>(), imp_at(new, location), imp_at(old, location)),
        // the worklist lost the run and gained its pushes
        forall|l2: Location, u: T| #[trigger] wl_count(new.spec_worklist(), l2, u)
            == wl_count(old.spec_worklist(), l2, u) - (if l2 == location && u == time { k } else { 0 }) + run_contrib(old, location, chs, l2, u),
    ensures
        next_propagate(dataflow_of(old), pconfig_of(old), pconfig_of(new), loc_index(old.shape(), location), time),
{
    let shape = old.shape();
    let g = dataflow_of(old);
    let c0 = pconfig_of(old);
    let c1 = pconfig_of(new);
    let po = po_of::<T>();
    let loc = loc_index(shape, location);
    let nl = num_locations(shape);
    reveal(laws_hold);
    lemma_loc_index_inverse(shape, location);
    assert(loc_of_index(shape, loc) == location);
    // k is the spec's count at loc
    assert(c0.work[loc] == worklist_at(old.spec_worklist(), location));
    lemma_worklist_at_zcount(old.spec_worklist(), location, time);
    assert(c0.work[loc].zcount(time) == k);
    let imp0 = imp_at(old, location);
    let imp1 = imp0.add(ZMset::single(time, k));
    assert(c0.imp[loc] == imp0);
    let fc = frontier_changes(po, imp1, imp0);
    assert(zmset_of(chs) == fc);
    // minimality
    assert forall|l2: int, t2: T| 0 <= l2 < c0.nl && #[trigger] c0.work[l2].zcount(t2) != 0 implies !po.lt(t2, time) by {
        lemma_index_loc_inverse(shape, l2);
        let l2l = loc_of_index(shape, l2);
        lemma_worklist_at_zcount(old.spec_worklist(), l2l, t2);
    }
    // the new configuration, field by field
    let c1_expected = propagate_result(g, c0, loc, time);
    assert(c1_expected.imp == c0.imp.update(loc, imp1));
    assert(c1_expected.work == Seq::new(c0.nl as nat, |l2: int|
            if l2 == loc { c0.work[loc].sub(ZMset::<T>::single(time, k)) }
            else { c0.work[l2].add(after_summary(g, fc, g.summary(loc, l2))) }));
    assert(c1.nl == c1_expected.nl);
    assert forall|i: int| 0 <= i < nl implies c1.pts[i] == c1_expected.pts[i] by {
        lemma_index_loc_inverse(shape, i);
    }
    assert(c1.pts =~= c1_expected.pts);
    assert forall|i: int| 0 <= i < nl implies c1.imp[i] == c1_expected.imp[i] by {
        lemma_index_loc_inverse(shape, i);
        if i != loc { assert(loc_of_index(shape, i) != location); }
    }
    assert(c1.imp =~= c1_expected.imp);
    assert forall|i: int| 0 <= i < nl implies c1.work[i] == c1_expected.work[i] by {
        lemma_index_loc_inverse(shape, i);
        let l2 = loc_of_index(shape, i);
        let w_old = old.spec_worklist();
        let w_new = new.spec_worklist();
        lemma_worklist_at_wf(w_new, l2);
        lemma_worklist_at_wf(w_old, l2);
        if i == loc {
            let rhs = c0.work[loc].sub(ZMset::<T>::single(time, k));
            lemma_sub_wf(c0.work[loc], ZMset::<T>::single(time, k));
            assert forall|u: T| #[trigger] worklist_at(w_new, l2).zcount(u) == rhs.zcount(u) by {
                lemma_worklist_at_zcount(w_new, location, u);
                lemma_worklist_at_zcount(w_old, location, u);
                lemma_zcount_sub(c0.work[loc], ZMset::<T>::single(time, k), u);
                lemma_zcount_single(time, k, u);
                match location.port {
                    Port::Target(p) => { lemma_entries_contrib_elsewhere::<T>(location.node, old.spec_node_entries(location.node as int, p as int), chs, location, u); }
                    Port::Source(o) => { lemma_edges_contrib_elsewhere(old.spec_edge_entries(location.node as int, o as int), chs, location, u); }
                }
            }
            lemma_ext(worklist_at(w_new, l2), rhs);
        } else {
            assert(l2 != location);
            let ss = g.summary(loc, i);
            assert(ss == summary_between(old, location, l2));
            let rhs = c0.work[i].add(after_summary(g, fc, ss));
            lemma_add_wf(c0.work[i], after_summary(g, fc, ss));
            assert forall|u: T| #[trigger] worklist_at(w_new, l2).zcount(u) == rhs.zcount(u) by {
                lemma_worklist_at_zcount(w_new, l2, u);
                lemma_worklist_at_zcount(w_old, l2, u);
                lemma_zcount_add(c0.work[i], after_summary(g, fc, ss), u);
                match location.port {
                    Port::Target(p) => {
                        let entries = old.spec_node_entries(location.node as int, p as int);
                        match l2.port {
                            Port::Source(o) => {
                                if l2.node == location.node {
                                    lemma_entries_contrib_spec::<T>(g, location.node, entries, chs, o, u);
                                } else {
                                    lemma_entries_contrib_elsewhere::<T>(location.node, entries, chs, l2, u);
                                    lemma_zcount_after_summary(g, fc, Set::<T::Summary>::empty(), u);
                                    lemma_sum_set_empty(Set::<T::Summary>::empty(), after_counts(g, fc, u));
                                }
                            }
                            Port::Target(_) => {
                                lemma_entries_contrib_elsewhere::<T>(location.node, entries, chs, l2, u);
                                lemma_zcount_after_summary(g, fc, Set::<T::Summary>::empty(), u);
                                lemma_sum_set_empty(Set::<T::Summary>::empty(), after_counts(g, fc, u));
                            }
                        }
                    }
                    Port::Source(o) => {
                        let targets = old.spec_edge_entries(location.node as int, o as int);
                        match l2.port {
                            Port::Target(_) => {
                                lemma_edges_contrib_spec::<T>(g, targets, chs, l2, u);
                            }
                            Port::Source(_) => {
                                lemma_edges_contrib_elsewhere(targets, chs, l2, u);
                                lemma_zcount_after_summary(g, fc, Set::<T::Summary>::empty(), u);
                                lemma_sum_set_empty(Set::<T::Summary>::empty(), after_counts(g, fc, u));
                            }
                        }
                    }
                }
            }
            lemma_ext(worklist_at(w_new, l2), rhs);
        }
    }
    assert(c1.work =~= c1_expected.work);
    assert(c1 == c1_expected);
    assert(g.loc_ok(loc));
}

} // verus!

verus! {

// -------------------------------------------------------------------------------------------
// The heap's order on worklist entries, and the run the pops take
// -------------------------------------------------------------------------------------------

/// The lexicographic order of entries (vstd's tuple `cmp_spec`): `a` is no greater than `b`.
pub open spec fn tuple_le<T: Ord>(a: (T, Location, i64), b: (T, Location, i64)) -> bool {
    a.cmp_spec(&b) != Ordering::Greater
}

/// `r` is no greater than any entry of `w` (what the heap's `pop` / `peek` deliver).
pub open spec fn min_of<T: Ord>(r: (T, Location, i64), w: Seq<WEntry<T>>) -> bool {
    forall|i: int| 0 <= i < w.len() ==> tuple_le(r, (#[trigger] w[i]).0)
}

pub proof fn lemma_min_of_remove<T: Ord>(r: (T, Location, i64), w: Seq<WEntry<T>>, i: int)
    requires min_of(r, w), 0 <= i < w.len(),
    ensures min_of(r, w.remove(i)),
{
    let u = w.remove(i);
    assert forall|j: int| 0 <= j < u.len() implies tuple_le(r, (#[trigger] u[j]).0) by {
        if j < i { assert(u[j] == w[j]); } else { assert(u[j] == w[j + 1]); }
    }
}

/// Below a minimum in the first component: a lawful `T` and a lexicographic order.
pub proof fn lemma_min_first<T: Ord>(r: (T, Location, i64), e: (T, Location, i64))
    requires key_laws::<T>(), tuple_le(r, e),
    ensures r.0.cmp_spec(&e.0) != Ordering::Greater,
{
}

/// The spec's minimality guard: a time with a non-zero worklist count anywhere is not strictly
/// below the popped minimum's time (G4: `Ord` extends the partial order).
pub proof fn lemma_min_minimality<T: PartialOrder + Ord>(r: (T, Location, i64), w: Seq<WEntry<T>>, l2: Location, t2: T)
    requires antichain_laws::<T>(), min_of(r, w), wl_count(w, l2, t2) != 0,
    ensures !po_of::<T>().lt(t2, r.0),
{
    let po = po_of::<T>();
    if po.lt(t2, r.0) {
        // some entry carries (t2, l2)
        if forall|i: int| 0 <= i < w.len() ==> !((#[trigger] w[i]).0.1 == l2 && w[i].0.0 == t2) {
            lemma_wl_count_absent(w, l2, t2);
        }
        let i = choose|i: int| 0 <= i < w.len() && (#[trigger] w[i]).0.1 == l2 && w[i].0.0 == t2;
        let e = w[i].0;
        lemma_min_first(r, e);
        assert(r.0.cmp_spec(&t2) != Ordering::Greater);
        // but t2 <_po r.0 puts t2 strictly below r.0 by Ord
        assert(t2.spec_less_equal(&r.0));
        assert(t2.cmp_spec(&r.0) != Ordering::Greater);
        assert(t2 != r.0);
        assert(t2.cmp_spec(&r.0) != Ordering::Equal);
        assert(t2.cmp_spec(&r.0) == Ordering::Less) by {
            match t2.cmp_spec(&r.0) { Ordering::Less => {}, Ordering::Equal => {}, Ordering::Greater => {} }
        }
        assert(r.0.cmp_spec(&t2) == Ordering::Greater);
    }
}

/// Between two entries with the same `(time, location)` sits only such an entry: the minimum
/// `p` of what remains, if it is not of the run, witnesses that no entry of the run remains.
pub proof fn lemma_run_exhausted<T: Ord>(r: (T, Location, i64), w: Seq<WEntry<T>>, p: (T, Location, i64))
    requires key_laws::<T>(), min_of(r, w), min_of(p, w), !(p.0 == r.0 && p.1 == r.1),
        exists|i: int| 0 <= i < w.len() && (#[trigger] w[i]).0 == p,
    ensures wl_count(w, r.1, r.0) == 0,
{
    lemma_key_laws_location();
    let pi = choose|i: int| 0 <= i < w.len() && (#[trigger] w[i]).0 == p;
    assert(tuple_le(r, w[pi].0));
    assert forall|i: int| 0 <= i < w.len() implies !((#[trigger] w[i]).0.1 == r.1 && w[i].0.0 == r.0) by {
        let e = w[i].0;
        if e.1 == r.1 && e.0 == r.0 {
            // r <= p <= e with e's key r's key: p's key is r's
            assert(tuple_le(r, p));
            assert(tuple_le(p, e));
            assert(r.0.cmp_spec(&p.0) != Ordering::Greater);
            assert(p.0.cmp_spec(&e.0) != Ordering::Greater);
            if p.0.cmp_spec(&r.0) == Ordering::Less { assert(r.0.cmp_spec(&p.0) == Ordering::Greater); }
            assert(p.0.cmp_spec(&r.0) == Ordering::Equal) by {
                match p.0.cmp_spec(&r.0) { Ordering::Less => {}, Ordering::Equal => {}, Ordering::Greater => {} }
            }
            assert(p.0 == r.0);
            assert(r.0.cmp_spec(&p.0) == Ordering::Equal);
            assert(r.1.cmp_spec(&p.1) != Ordering::Greater);
            assert(p.1.cmp_spec(&e.1) != Ordering::Greater);
            if p.1.cmp_spec(&r.1) == Ordering::Less { assert(r.1.cmp_spec(&p.1) == Ordering::Greater); }
            assert(p.1.cmp_spec(&r.1) == Ordering::Equal) by {
                match p.1.cmp_spec(&r.1) { Ordering::Less => {}, Ordering::Equal => {}, Ordering::Greater => {} }
            }
            assert(p.1 == r.1);
        }
    }
    lemma_wl_count_absent(w, r.1, r.0);
}

// -------------------------------------------------------------------------------------------
// The pushes, one entry at a time (the loops' invariants)
// -------------------------------------------------------------------------------------------

pub proof fn lemma_key_sum_singleton<K>(e: (K, i64), u: K)
    ensures key_sum(seq![e], u) == contrib(e, u),
{
    let s = seq![e];
    assert(s.len() == 1);
    assert(s.last() == e);
    assert(s.drop_last() =~= Seq::<(K, i64)>::empty());
    assert(key_sum(s.drop_last(), u) == 0);
}

/// Processing the `k`-th entry for one change `e`: its push.
pub proof fn lemma_entries_contrib_take_step<T: Timestamp>(node: usize, entries: Seq<(usize, T::Summary)>, k: int, e: (T, i64), l2: Location, u: T)
    requires 0 <= k < entries.len(),
    ensures entries_contrib::<T>(node, entries.take(k + 1), seq![e], l2, u)
        == entries_contrib::<T>(node, entries.take(k), seq![e], l2, u)
            + if l2 == (Location { node, port: Port::Source(entries[k].0) }) && res_of::<T>(entries[k].1)(e.0) == u { e.1 as int } else { 0 },
{
    let pre = entries.take(k + 1);
    assert(pre.drop_last() =~= entries.take(k));
    assert(pre.last() == entries[k]);
    let f = res_of::<T>(entries[k].1);
    assert(through(f, seq![e]) =~= seq![(f(e.0), e.1)]);
    lemma_key_sum_singleton((f(e.0), e.1), u);
}

pub proof fn lemma_edges_contrib_take_step<T>(targets: Seq<Target>, k: int, e: (T, i64), l2: Location, u: T)
    requires 0 <= k < targets.len(),
    ensures edges_contrib(targets.take(k + 1), seq![e], l2, u)
        == edges_contrib(targets.take(k), seq![e], l2, u)
            + if l2 == (Location { node: targets[k].node, port: Port::Target(targets[k].port) }) && e.0 == u { e.1 as int } else { 0 },
{
    let pre = targets.take(k + 1);
    assert(pre.drop_last() =~= targets.take(k));
    assert(pre.last() == targets[k]);
    lemma_key_sum_singleton(e, u);
}

/// Processing one more change: linearity over the change list.
pub proof fn lemma_entries_contrib_take_push<T: Timestamp>(node: usize, entries: Seq<(usize, T::Summary)>, chs: Seq<(T, i64)>, j: int, l2: Location, u: T)
    requires 0 <= j < chs.len(),
    ensures entries_contrib::<T>(node, entries, chs.take(j + 1), l2, u)
        == entries_contrib::<T>(node, entries, chs.take(j), l2, u) + entries_contrib::<T>(node, entries, seq![chs[j]], l2, u),
{
    assert(chs.take(j + 1) =~= chs.take(j) + seq![chs[j]]);
    lemma_entries_contrib_add::<T>(node, entries, chs.take(j), seq![chs[j]], l2, u);
}

pub proof fn lemma_edges_contrib_take_push<T>(targets: Seq<Target>, chs: Seq<(T, i64)>, j: int, l2: Location, u: T)
    requires 0 <= j < chs.len(),
    ensures edges_contrib(targets, chs.take(j + 1), l2, u)
        == edges_contrib(targets, chs.take(j), l2, u) + edges_contrib(targets, seq![chs[j]], l2, u),
{
    assert(chs.take(j + 1) =~= chs.take(j) + seq![chs[j]]);
    lemma_edges_contrib_add(targets, chs.take(j), seq![chs[j]], l2, u);
}

/// The fold of one entry is its single.
pub proof fn lemma_zmset_of_singleton<K>(e: (K, i64))
    ensures zmset_of(seq![e]) == ZMset::<K>::single(e.0, e.1 as int),
{
    assert(seq![e] =~= Seq::<(K, i64)>::empty().push(e));
    lemma_zmset_of_push(Seq::<(K, i64)>::empty(), e);
    lemma_single_wf(e.0, e.1 as int);
    lemma_add_comm(ZMset::<K>::empty(), ZMset::<K>::single(e.0, e.1 as int));
    lemma_add_empty(ZMset::<K>::single(e.0, e.1 as int));
}

// -------------------------------------------------------------------------------------------
// The ghost trace
// -------------------------------------------------------------------------------------------

/// A behavior extended by one step is a behavior.
pub proof fn lemma_behavior_extend<T, S>(g: Dataflow<T, S>, b: Seq<PConfig<T>>, c: PConfig<T>)
    requires propagate_behavior(g, b), next(g, b.last(), c),
    ensures propagate_behavior(g, b.push(c)),
{
    let b2 = b.push(c);
    assert(b2[0] == b[0]);
    assert forall|i: int| 0 <= i < b2.len() - 1 implies next(g, #[trigger] b2[i], b2[i + 1]) by {
        if i < b.len() - 1 {
            assert(b2[i] == b[i] && b2[i + 1] == b[i + 1]);
        } else {
            assert(b2[i] == b.last() && b2[i + 1] == c);
        }
    }
}

} // verus!

verus! {

/// The heap's elements obey vstd's `cmp` spec once the timestamps do (vstd's tuple specs,
/// `Reverse`'s and `Location`'s).
pub proof fn lemma_entry_obeys<T: Ord>()
    requires key_laws::<T>(),
    ensures <Reverse<(T, Location, i64)> as OrdSpec>::obeys_cmp_spec(),
{
}

/// The lexicographic order is antisymmetric (for a lawful `T`).
pub proof fn lemma_tuple_antisym<T: Ord>(a: (T, Location, i64), b: (T, Location, i64))
    requires key_laws::<T>(), tuple_le(a, b), tuple_le(b, a),
    ensures a == b,
{
    lemma_key_laws_location();
    if a.0.cmp_spec(&b.0) == Ordering::Less { assert(b.0.cmp_spec(&a.0) == Ordering::Greater); }
    assert(a.0.cmp_spec(&b.0) == Ordering::Equal) by {
        match a.0.cmp_spec(&b.0) { Ordering::Less => {}, Ordering::Equal => {}, Ordering::Greater => {} }
    }
    assert(a.0 == b.0);
    assert(b.0.cmp_spec(&a.0) == Ordering::Equal);
    if a.1.cmp_spec(&b.1) == Ordering::Less { assert(b.1.cmp_spec(&a.1) == Ordering::Greater); }
    assert(a.1.cmp_spec(&b.1) == Ordering::Equal) by {
        match a.1.cmp_spec(&b.1) { Ordering::Less => {}, Ordering::Equal => {}, Ordering::Greater => {} }
    }
    assert(a.1 == b.1);
    assert(b.1.cmp_spec(&a.1) == Ordering::Equal);
    assert(a.2.cmp_spec(&b.2) != Ordering::Greater);
    assert(b.2.cmp_spec(&a.2) != Ordering::Greater);
    assert(a.2 == b.2);
}

} // verus!

verus! {

pub proof fn lemma_prefix_trans<A>(a: Seq<A>, b: Seq<A>, c: Seq<A>)
    requires a.is_prefix_of(b), b.is_prefix_of(c),
    ensures a.is_prefix_of(c),
{
    assert forall|i: int| 0 <= i < a.len() implies a[i] == c[i] by {
        assert(a[i] == b[i]);
        assert(b[i] == c[i]);
    }
    assert(a =~= c.subrange(0, a.len() as int));
}

} // verus!

verus! {

// -------------------------------------------------------------------------------------------
// One run of pointstamp changes (passes 1 and 2 of `propagate_all`) is a chain of `next_cm`
// -------------------------------------------------------------------------------------------

/// The spec's guard for a change at `(loc, t)`: some frontier element of the location's
/// implications is at or below `t` (the operator contract, G5).
pub open spec fn cm_guard<T, S>(g: Dataflow<T, S>, c: PConfig<T>, loc: int, t: T) -> bool {
    exists|t2: T| #[trigger] frontier(g.po, c.imp[loc]).contains(t2) && g.po.le(t2, t)
}

/// The configurations along a run of changes at `loc`: `c`, then one `cm_result` per entry
/// (a zero entry is a stutter).
pub open spec fn cm_chain<T, S>(g: Dataflow<T, S>, c: PConfig<T>, loc: int, run: Seq<(T, i64)>) -> Seq<PConfig<T>>
    decreases run.len(),
{
    if run.len() == 0 {
        seq![c]
    } else {
        let b = cm_chain(g, c, loc, run.drop_last());
        b.push(cm_result(g, b.last(), loc, run.last().0, run.last().1 as int))
    }
}

/// The chain's shape and ends: a behavior fragment from `c`, whose last configuration has the
/// run folded into the pointstamps at `loc` and the frontier's total change in its worklist.
pub proof fn lemma_cm_chain<T, S>(g: Dataflow<T, S>, c: PConfig<T>, loc: int, run: Seq<(T, i64)>)
    requires
        g.loc_ok(loc), c.shape_ok(g), c.pts[loc].wf(), c.work[loc].wf(),
    ensures ({
        let b = cm_chain(g, c, loc, run);
        let last = b.last();
        &&& b.len() == run.len() + 1
        &&& b[0] == c
        &&& last.shape_ok(g)
        // the steps are the spec's under the operator contract (every change at a time the
        // implications' frontier covers); the end configuration regardless
        &&& (forall|i: int| 0 <= i < run.len() ==> cm_guard(g, c, loc, (#[trigger] run[i]).0))
            ==> forall|i: int| 0 <= i < b.len() - 1 ==> next(g, #[trigger] b[i], b[i + 1])
        &&& last.nl == c.nl && last.imp == c.imp
        &&& last.pts == c.pts.update(loc, c.pts[loc].add(zmset_of(run)))
        &&& last.work == c.work.update(loc, c.work[loc].add(frontier_changes(g.po, c.pts[loc].add(zmset_of(run)), c.pts[loc])))
        &&& last.pts[loc].wf() && last.work[loc].wf()
    }),
    decreases run.len(),
{
    let b = cm_chain(g, c, loc, run);
    if run.len() == 0 {
        assert(b.len() == 1 && b[0] == c);
        lemma_zmset_of_wf(run);
        assert(zmset_of(run) == ZMset::<T>::empty());
        lemma_add_empty(c.pts[loc]);
        assert(c.pts.update(loc, c.pts[loc]) =~= c.pts);
        lemma_sub_self(frontier_mset(g.po, c.pts[loc]));
        lemma_add_empty(c.work[loc]);
        assert(c.work.update(loc, c.work[loc]) =~= c.work);
    } else {
        let run1 = run.drop_last();
        let e = run.last();
        let t = e.0;
        let n = e.1 as int;
        lemma_cm_chain(g, c, loc, run1);
        let b1 = cm_chain(g, c, loc, run1);
        let c1 = b1.last();
        let c2 = cm_result(g, c1, loc, t, n);
        assert(b == b1.push(c2));
        assert(b.len() == run.len() + 1);
        assert(b[0] == c);
        // the fold of the run
        let m1 = c.pts[loc].add(zmset_of(run1));
        let m2 = c.pts[loc].add(zmset_of(run));
        assert(zmset_of(run) == zmset_of(run1).add(ZMset::single(t, n)));
        lemma_add_assoc(c.pts[loc], zmset_of(run1), ZMset::single(t, n));
        assert(c1.pts[loc] == m1);
        assert(c2.pts[loc] == m2);
        lemma_add_wf(m1, ZMset::single(t, n));
        // the worklist telescopes
        let fc1 = frontier_changes(g.po, m1, c.pts[loc]);
        let fc2 = frontier_changes(g.po, m2, c.pts[loc]);
        let step = frontier_changes(g.po, m2, m1);
        assert(c1.work[loc] == c.work[loc].add(fc1));
        assert(c2.work[loc] == c1.work[loc].add(step));
        lemma_add_wf(c.work[loc], fc2);
        lemma_add_wf(c1.work[loc], step);
        assert forall|u: T| #[trigger] c2.work[loc].zcount(u) == c.work[loc].add(fc2).zcount(u) by {
            lemma_zcount_add(c1.work[loc], step, u);
            lemma_zcount_add(c.work[loc], fc1, u);
            lemma_zcount_add(c.work[loc], fc2, u);
            lemma_zcount_sub(frontier_mset(g.po, m2), frontier_mset(g.po, m1), u);
            lemma_zcount_sub(frontier_mset(g.po, m1), frontier_mset(g.po, c.pts[loc]), u);
            lemma_zcount_sub(frontier_mset(g.po, m2), frontier_mset(g.po, c.pts[loc]), u);
        }
        lemma_ext(c2.work[loc], c.work[loc].add(fc2));
        assert(c2.pts =~= c.pts.update(loc, m2));
        assert(c2.work =~= c.work.update(loc, c.work[loc].add(fc2)));
        // the new step
        if forall|i: int| 0 <= i < run.len() ==> cm_guard(g, c, loc, (#[trigger] run[i]).0) {
        assert(forall|i: int| 0 <= i < run1.len() ==> cm_guard(g, c, loc, (#[trigger] run1[i]).0));
        assert forall|i: int| 0 <= i < b.len() - 1 implies next(g, #[trigger] b[i], b[i + 1]) by {
            if i < b1.len() - 1 {
                assert(b[i] == b1[i] && b[i + 1] == b1[i + 1]);
            } else {
                assert(b[i] == c1 && b[i + 1] == c2);
                if n != 0 {
                    assert(cm_guard(g, c, loc, t));
                    assert(c1.imp == c.imp);
                    assert(next_cm(g, c1, c2, loc, t, n));
                } else {
                    // a zero change: the configuration is unchanged
                    assert(ZMset::<T>::single(t, n) == ZMset::<T>::empty());
                    lemma_add_empty(m1);
                    assert(c2.pts[loc] == c1.pts[loc]);
                    lemma_sub_self(frontier_mset(g.po, m1));
                    lemma_add_empty(c1.work[loc]);
                    assert(c2.pts =~= c1.pts);
                    assert(c2.work =~= c1.work);
                    assert(c2 == c1);
                }
            }
        }
        }
    }
}

/// A behavior followed by a chain starting at its last configuration is a behavior.
pub proof fn lemma_behavior_append<T, S>(g: Dataflow<T, S>, tr: Seq<PConfig<T>>, b: Seq<PConfig<T>>)
    requires
        propagate_behavior(g, tr), b.len() >= 1, b[0] == tr.last(),
        forall|i: int| 0 <= i < b.len() - 1 ==> next(g, #[trigger] b[i], b[i + 1]),
    ensures
        propagate_behavior(g, tr + b.drop_first()),
        (tr + b.drop_first()).last() == b.last(),
        tr.is_prefix_of(tr + b.drop_first()),
{
    let tr2 = tr + b.drop_first();
    assert(tr2[0] == tr[0]);
    assert forall|i: int| 0 <= i < tr2.len() - 1 implies next(g, #[trigger] tr2[i], tr2[i + 1]) by {
        if i < tr.len() - 1 {
            assert(tr2[i] == tr[i] && tr2[i + 1] == tr[i + 1]);
        } else if i == tr.len() - 1 {
            assert(tr2[i] == tr.last() && tr2[i + 1] == b[1]);
            assert(b[0] == tr.last());
        } else {
            let k = i - tr.len();
            assert(tr2[i] == b[k + 1] && tr2[i + 1] == b[k + 2]);
        }
    }
    assert(tr2.last() == b.last());
    assert(tr =~= tr2.subrange(0, tr.len() as int));
}

/// The pushes of one run of pointstamp changes at `location`: the drained frontier changes,
/// at that location only.
pub open spec fn cm_contrib<T>(location: Location, chs: Seq<(T, i64)>, l2: Location, u: T) -> int {
    if l2 == location { key_sum(chs, u) } else { 0 }
}

/// The step at the tracker level: `new` is `old` after one run of changes `run` at `location`
/// (passes 1 and 2), the drained changes `chs` pushed at `location`: the chain of `next_cm`
/// steps from `pconfig_of(old)` ends at `pconfig_of(new)`.
pub proof fn lemma_cm_run<T: Timestamp>(old: Tracker<T>, new: Tracker<T>, location: Location, run: Seq<(T, i64)>, chs: Seq<(T, i64)>)
    requires
        structural(old), laws_hold::<T>(), antichain_laws::<T>(),
        new.shape() == old.shape(), new.spec_nodes() == old.spec_nodes(), new.spec_edges() == old.spec_edges(),
        Tracker::<T>::loc_ok(old.shape(), location),
        // the pointstamps at `location` gain the run; nothing else of the ports changes
        glob_at(new, location) == glob_at(old, location).add(zmset_of(run)),
        forall|l: Location| Tracker::<T>::loc_ok(old.shape(), l) && l != location ==> #[trigger] glob_at(new, l) == glob_at(old, l),
        forall|l: Location| Tracker::<T>::loc_ok(old.shape(), l) ==> #[trigger] imp_at(new, l) == imp_at(old, l),
        // the drained changes are the pointstamp frontier's change
        zmset_of(chs) == frontier_changes(po_of::<T>(), glob_at(new, location), glob_at(old, location)),
        // the worklist gained them at `location`
        forall|l2: Location, u: T| #[trigger] wl_count(new.spec_worklist(), l2, u)
            == wl_count(old.spec_worklist(), l2, u) + cm_contrib(location, chs, l2, u),
    ensures ({
        let b = cm_chain(dataflow_of(old), pconfig_of(old), loc_index(old.shape(), location), run);
        &&& b.len() == run.len() + 1
        &&& b[0] == pconfig_of(old)
        &&& b.last() == pconfig_of(new)
        // the steps are the spec's under the operator contract
        &&& (forall|i: int| 0 <= i < run.len() ==> cm_guard(dataflow_of(old), pconfig_of(old), loc_index(old.shape(), location), (#[trigger] run[i]).0))
            ==> forall|i: int| 0 <= i < b.len() - 1 ==> next(dataflow_of(old), #[trigger] b[i], b[i + 1])
    }),
{
    let shape = old.shape();
    let g = dataflow_of(old);
    let c0 = pconfig_of(old);
    let c1 = pconfig_of(new);
    let po = po_of::<T>();
    let loc = loc_index(shape, location);
    let nl = num_locations(shape);
    lemma_loc_index_inverse(shape, location);
    assert(loc_of_index(shape, loc) == location);
    assert(c0.shape_ok(g));
    assert(c0.pts[loc] == glob_at(old, location));
    assert(c0.work[loc] == worklist_at(old.spec_worklist(), location));
    lemma_worklist_at_wf(old.spec_worklist(), location);
    // the pointstamps' view is a fold, hence canonical
    assert(c0.pts[loc].wf()) by {
        assert(glob_at(old, location) == zmset_of(old.spec_port(location).pointstamps.spec_updates()));
        lemma_zmset_of_wf(old.spec_port(location).pointstamps.spec_updates());
    }
    lemma_cm_chain(g, c0, loc, run);
    let b = cm_chain(g, c0, loc, run);
    let last = b.last();
    // the chain's end is the new tracker's view, field by field
    assert(c1.nl == last.nl);
    assert forall|i: int| 0 <= i < c1.pts.len() implies #[trigger] c1.pts[i] == last.pts[i] by {
        lemma_index_loc_inverse(shape, i);
        let l = loc_of_index(shape, i);
        if i == loc { assert(l == location); } else { assert(l != location); }
    }
    assert(c1.pts =~= last.pts);
    assert forall|i: int| 0 <= i < c1.imp.len() implies #[trigger] c1.imp[i] == last.imp[i] by {
        lemma_index_loc_inverse(shape, i);
    }
    assert(c1.imp =~= last.imp);
    assert forall|i: int| 0 <= i < c1.work.len() implies #[trigger] c1.work[i] == last.work[i] by {
        lemma_index_loc_inverse(shape, i);
        let l = loc_of_index(shape, i);
        let w_old = old.spec_worklist();
        let w_new = new.spec_worklist();
        lemma_worklist_at_wf(w_new, l);
        lemma_worklist_at_wf(w_old, l);
        if i == loc {
            assert(l == location);
            let fc = frontier_changes(po, c0.pts[loc].add(zmset_of(run)), c0.pts[loc]);
            assert(fc == zmset_of(chs));
            let rhs = c0.work[loc].add(fc);
            lemma_add_wf(c0.work[loc], fc);
            assert forall|u: T| #[trigger] worklist_at(w_new, l).zcount(u) == rhs.zcount(u) by {
                lemma_worklist_at_zcount(w_new, location, u);
                lemma_worklist_at_zcount(w_old, location, u);
                lemma_zcount_add(c0.work[loc], fc, u);
                lemma_zmset_of_zcount(chs, u);
            }
            lemma_ext(worklist_at(w_new, l), rhs);
            assert(last.work[i] == rhs);
        } else {
            assert(l != location);
            assert forall|u: T| #[trigger] worklist_at(w_new, l).zcount(u) == worklist_at(w_old, l).zcount(u) by {
                lemma_worklist_at_zcount(w_new, l, u);
                lemma_worklist_at_zcount(w_old, l, u);
            }
            lemma_ext(worklist_at(w_new, l), worklist_at(w_old, l));
            assert(last.work[i] == c0.work[i]);
        }
    }
    assert(c1.work =~= last.work);
    assert(c1 == last);
}

} // verus!

verus! {

use crate::protocol::Timely::combined::{cm_all, msg_at, propagate_chain, propagate_step, propagate_all as spec_propagate_all};
use crate::protocol::Timely::exchange::lemma_zcount_slice;
use crate::protocol::Timely::exchange_ext::{Ext, inner_part, lemma_zcount_inner_part};
use crate::protocol::Timely::combined::{cri_po, cri_le};
use crate::protocol::Timely::graph::{Edge, path, path_sum, is_path_sum, lemma_path_locs};
use crate::ports::timely::progress::reachability::run_remaining;

// -------------------------------------------------------------------------------------------
// `cm_all`: the pending pointstamp changes applied at once (the Combined model's RecvUpd)
// -------------------------------------------------------------------------------------------

/// Every location's pointstamps and worklist are canonical multisets.
pub open spec fn entries_wf<T>(c: PConfig<T>) -> bool {
    forall|l: int| 0 <= l < c.nl ==> (#[trigger] c.pts[l]).wf() && c.work[l].wf()
}

pub proof fn lemma_pconfig_entries_wf<T: Timestamp>(tr: Tracker<T>)
    ensures entries_wf(pconfig_of(tr)),
{
    let c = pconfig_of(tr);
    let shape = tr.shape();
    assert forall|l: int| 0 <= l < c.nl implies (#[trigger] c.pts[l]).wf() && c.work[l].wf() by {
        let loc = loc_of_index(shape, l);
        lemma_zmset_of_wf(tr.spec_port(loc).pointstamps.spec_updates());
        lemma_worklist_at_wf(tr.spec_worklist(), loc);
    }
}

/// `cm_all` keeps the shape and the entries' canonicity.
pub proof fn lemma_cm_all_wf<T, S>(g: Dataflow<T, S>, c: PConfig<T>, m: ZMset<(int, T)>)
    requires c.shape_ok(g),
    ensures cm_all(g, c, m).shape_ok(g), entries_wf(cm_all(g, c, m)),
{
    let r = cm_all(g, c, m);
    assert forall|l: int| 0 <= l < r.nl implies (#[trigger] r.pts[l]).wf() && r.work[l].wf() by {
        lemma_add_wf(c.pts[l], msg_at(m, l));
        lemma_add_wf(c.work[l], frontier_changes(g.po, c.pts[l].add(msg_at(m, l)), c.pts[l]));
    }
}

/// The empty message has nothing at any location.
pub proof fn lemma_msg_at_empty<T>(l: int)
    ensures msg_at(ZMset::<(int, T)>::empty(), l) == ZMset::<T>::empty(),
{
    let e = msg_at(ZMset::<(int, T)>::empty(), l);
    lemma_from_counts_wf(ZMset::<(int, T)>::empty().support().filter(|x: (int, T)| x.0 == l).map_by(|x: (int, T)| x.1, |t: T| (l, t)), |t: T| ZMset::<(int, T)>::empty().zcount((l, t)));
    lemma_empty_wf::<T>();
    assert forall|t: T| #[trigger] e.zcount(t) == ZMset::<T>::empty().zcount(t) by {
        lemma_zcount_slice(ZMset::<(int, T)>::empty(), l, t);
        lemma_zcount_empty::<(int, T)>((l, t));
        lemma_zcount_empty::<T>(t);
    }
    lemma_ext(e, ZMset::<T>::empty());
}

/// Applying nothing changes nothing.
pub proof fn lemma_cm_all_empty<T, S>(g: Dataflow<T, S>, c: PConfig<T>)
    requires c.shape_ok(g), entries_wf(c),
    ensures cm_all(g, c, ZMset::<(int, T)>::empty()) == c,
{
    let r = cm_all(g, c, ZMset::<(int, T)>::empty());
    assert(r.pts.len() == c.pts.len() && r.work.len() == c.work.len());
    assert forall|l: int| 0 <= l < r.pts.len() implies #[trigger] r.pts[l] == c.pts[l] by {
        lemma_msg_at_empty::<T>(l);
        lemma_add_empty(c.pts[l]);
    }
    assert forall|l: int| 0 <= l < r.work.len() implies #[trigger] r.work[l] == c.work[l] by {
        lemma_msg_at_empty::<T>(l);
        lemma_add_empty(c.pts[l]);
        lemma_sub_self(frontier_mset(g.po, c.pts[l]));
        lemma_add_empty(c.work[l]);
    }
    assert(r.pts =~= c.pts);
    assert(r.work =~= c.work);
}

/// Applying `a` then `b` is applying `a + b` (the frontier changes telescope).
pub proof fn lemma_cm_all_add<T, S>(g: Dataflow<T, S>, c: PConfig<T>, a: ZMset<(int, T)>, b: ZMset<(int, T)>)
    requires c.shape_ok(g),
    ensures cm_all(g, cm_all(g, c, a), b) == cm_all(g, c, a.add(b)),
{
    let r1 = cm_all(g, c, a);
    let r2 = cm_all(g, r1, b);
    let r = cm_all(g, c, a.add(b));
    assert(r1.nl == c.nl && r2.nl == c.nl && r.nl == c.nl);
    assert forall|l: int| 0 <= l < r2.pts.len() implies #[trigger] r2.pts[l] == r.pts[l] by {
        let pa = c.pts[l].add(msg_at(a, l));
        let pab = pa.add(msg_at(b, l));
        let pr = c.pts[l].add(msg_at(a.add(b), l));
        lemma_add_wf(pa, msg_at(b, l));
        lemma_add_wf(c.pts[l], msg_at(a.add(b), l));
        assert forall|t: T| pab.zcount(t) == pr.zcount(t) by {
            lemma_zcount_add(pa, msg_at(b, l), t);
            lemma_zcount_add(c.pts[l], msg_at(a, l), t);
            lemma_zcount_add(c.pts[l], msg_at(a.add(b), l), t);
            lemma_zcount_slice(a, l, t);
            lemma_zcount_slice(b, l, t);
            lemma_zcount_slice(a.add(b), l, t);
            lemma_zcount_add(a, b, (l, t));
        }
        lemma_ext(pab, pr);
    }
    assert(r2.pts =~= r.pts);
    assert forall|l: int| 0 <= l < r2.work.len() implies #[trigger] r2.work[l] == r.work[l] by {
        let pa = c.pts[l].add(msg_at(a, l));
        let pab = pa.add(msg_at(b, l));
        let pr = c.pts[l].add(msg_at(a.add(b), l));
        assert(pab == pr);
        let w1 = c.work[l].add(frontier_changes(g.po, pa, c.pts[l]));
        let w2 = w1.add(frontier_changes(g.po, pab, pa));
        let wr = c.work[l].add(frontier_changes(g.po, pr, c.pts[l]));
        lemma_add_wf(w1, frontier_changes(g.po, pab, pa));
        lemma_add_wf(c.work[l], frontier_changes(g.po, pr, c.pts[l]));
        assert forall|t: T| w2.zcount(t) == wr.zcount(t) by {
            lemma_zcount_add(w1, frontier_changes(g.po, pab, pa), t);
            lemma_zcount_add(c.work[l], frontier_changes(g.po, pa, c.pts[l]), t);
            lemma_zcount_add(c.work[l], frontier_changes(g.po, pr, c.pts[l]), t);
            lemma_zcount_sub(frontier_mset(g.po, pa), frontier_mset(g.po, c.pts[l]), t);
            lemma_zcount_sub(frontier_mset(g.po, pab), frontier_mset(g.po, pa), t);
            lemma_zcount_sub(frontier_mset(g.po, pr), frontier_mset(g.po, c.pts[l]), t);
        }
        lemma_ext(w2, wr);
    }
    assert(r2.work =~= r.work);
}

/// A run of changes at one location, as a pointstamp multiset over `(location, time)`.
pub open spec fn inject<T>(loc: int, run: Seq<(T, i64)>) -> ZMset<(int, T)> {
    zmset_of(run.map(|i: int, e: (T, i64)| ((loc, e.0), e.1)))
}

pub proof fn lemma_inject_zcount<T>(loc: int, run: Seq<(T, i64)>, l: int, t: T)
    ensures inject(loc, run).zcount((l, t)) == if l == loc { key_sum(run, t) } else { 0 },
    decreases run.len(),
{
    let mapped = run.map(|i: int, e: (T, i64)| ((loc, e.0), e.1));
    lemma_zmset_of_zcount(mapped, (l, t));
    if run.len() == 0 {
        assert(mapped =~= Seq::<((int, T), i64)>::empty());
    } else {
        let run1 = run.drop_last();
        let mapped1 = run1.map(|i: int, e: (T, i64)| ((loc, e.0), e.1));
        assert(mapped.drop_last() =~= mapped1);
        assert(mapped.last() == ((loc, run.last().0), run.last().1));
        lemma_inject_zcount(loc, run1, l, t);
        lemma_zmset_of_zcount(mapped1, (l, t));
    }
}

/// `msg_at(inject(loc, run), l)` is the run's multiset at `loc` and empty elsewhere.
pub proof fn lemma_msg_at_inject<T>(loc: int, run: Seq<(T, i64)>, l: int)
    ensures msg_at(inject(loc, run), l) == if l == loc { zmset_of(run) } else { ZMset::<T>::empty() },
{
    let m = inject(loc, run);
    let e = msg_at(m, l);
    lemma_from_counts_wf(m.support().filter(|x: (int, T)| x.0 == l).map_by(|x: (int, T)| x.1, |t: T| (l, t)), |t: T| m.zcount((l, t)));
    if l == loc {
        lemma_zmset_of_wf(run);
        assert forall|t: T| #[trigger] e.zcount(t) == zmset_of(run).zcount(t) by {
            lemma_zcount_slice(m, l, t);
            lemma_inject_zcount(loc, run, l, t);
            lemma_zmset_of_zcount(run, t);
        }
        lemma_ext(e, zmset_of(run));
    } else {
        lemma_empty_wf::<T>();
        assert forall|t: T| #[trigger] e.zcount(t) == ZMset::<T>::empty().zcount(t) by {
            lemma_zcount_slice(m, l, t);
            lemma_inject_zcount(loc, run, l, t);
            lemma_zcount_empty::<T>(t);
        }
        lemma_ext(e, ZMset::<T>::empty());
    }
}

/// The end of a run's chain is `cm_all` with the run injected at its location.
pub proof fn lemma_cm_chain_is_cm_all<T, S>(g: Dataflow<T, S>, c: PConfig<T>, loc: int, run: Seq<(T, i64)>)
    requires g.loc_ok(loc), c.shape_ok(g), entries_wf(c),
    ensures cm_chain(g, c, loc, run).last() == cm_all(g, c, inject(loc, run)),
{
    lemma_cm_chain(g, c, loc, run);
    let last = cm_chain(g, c, loc, run).last();
    let r = cm_all(g, c, inject(loc, run));
    assert(last.nl == r.nl && last.imp == r.imp);
    assert(last.pts.len() == r.pts.len() && last.work.len() == r.work.len());
    assert forall|l: int| 0 <= l < r.pts.len() implies #[trigger] last.pts[l] == r.pts[l] by {
        lemma_msg_at_inject(loc, run, l);
        if l != loc { lemma_add_empty(c.pts[l]); }
    }
    assert forall|l: int| 0 <= l < r.work.len() implies #[trigger] last.work[l] == r.work[l] by {
        lemma_msg_at_inject(loc, run, l);
        if l != loc {
            lemma_add_empty(c.pts[l]);
            lemma_sub_self(frontier_mset(g.po, c.pts[l]));
            lemma_add_empty(c.work[l]);
        }
    }
    assert(last.pts =~= r.pts);
    assert(last.work =~= r.work);
}

/// The image of a fold's sum is the sum of the images (as multisets).
pub proof fn lemma_image_add_zmset<T, U>(f: spec_fn(T) -> U, a: ZMset<T>, b: ZMset<T>)
    ensures image(f, a.add(b)) == image(f, a).add(image(f, b)),
{
    let l = image(f, a.add(b));
    let r = image(f, a).add(image(f, b));
    lemma_from_counts_wf(a.add(b).support().map(f), |u: U| image_count(f, a.add(b), u));
    lemma_add_wf(image(f, a), image(f, b));
    assert forall|u: U| l.zcount(u) == r.zcount(u) by {
        lemma_zcount_image(f, a.add(b), u);
        lemma_zcount_add(image(f, a), image(f, b), u);
        lemma_zcount_image(f, a, u);
        lemma_zcount_image(f, b, u);
        lemma_image_add(f, a, b, u);
    }
    lemma_ext(l, r);
}

/// An empty multiset's image is empty.
pub proof fn lemma_image_empty_zmset<T, U>(f: spec_fn(T) -> U)
    ensures image(f, ZMset::<T>::empty()) == ZMset::<U>::empty(),
{
    let l = image(f, ZMset::<T>::empty());
    lemma_from_counts_wf(ZMset::<T>::empty().support().map(f), |u: U| image_count(f, ZMset::<T>::empty(), u));
    lemma_empty_wf::<U>();
    assert forall|u: U| #[trigger] l.zcount(u) == ZMset::<U>::empty().zcount(u) by {
        lemma_zcount_image(f, ZMset::<T>::empty(), u);
        lemma_image_count_empty(f, u);
        lemma_zcount_empty::<U>(u);
    }
    lemma_ext(l, ZMset::<U>::empty());
}

/// The injected run equals the image of the run's batch entries (keyed `(K, T)` with the
/// location `loc`) under the relocation `f`, when every entry's key relocates to `loc`.
pub proof fn lemma_inject_is_image<K, T>(f: spec_fn((K, T)) -> (int, T), loc: int, sub: Seq<((K, T), i64)>)
    requires forall|i: int| 0 <= i < sub.len() ==> f((#[trigger] sub[i]).0) == (loc, sub[i].0.1),
    ensures inject(loc, run_remaining(sub, 0)) == image(f, zmset_of(sub)),
{
    let run = run_remaining(sub, 0);
    let mapped = run.map(|i: int, e: (T, i64)| ((loc, e.0), e.1));
    assert(sub.skip(0) =~= sub);
    assert(mapped =~= through(f, sub));
    let l = inject(loc, run);
    let r = image(f, zmset_of(sub));
    lemma_zmset_of_wf(mapped);
    lemma_from_counts_wf(zmset_of(sub).support().map(f), |u: (int, T)| image_count(f, zmset_of(sub), u));
    assert forall|u: (int, T)| l.zcount(u) == r.zcount(u) by {
        lemma_zcount_image(f, zmset_of(sub), u);
        lemma_image_count_zmset_of(f, sub, u);
        lemma_zmset_of_zcount(mapped, u);
    }
    lemma_ext(l, r);
}

} // verus!

verus! {

use crate::ports::timely::progress::Source;

// -------------------------------------------------------------------------------------------
// The pending pointstamp changes of a tracker, in the spec's `(location, time)` coordinates
// -------------------------------------------------------------------------------------------

/// A target-keyed entry's key, relocated.
pub open spec fn reloc_target<T>(shape: Seq<(int, int)>) -> spec_fn((Target, T)) -> (int, T) {
    |k: (Target, T)| (loc_index(shape, Location { node: k.0.node, port: Port::Target(k.0.port) }), k.1)
}

/// A source-keyed entry's key, relocated.
pub open spec fn reloc_source<T>(shape: Seq<(int, int)>) -> spec_fn((Source, T)) -> (int, T) {
    |k: (Source, T)| (loc_index(shape, Location { node: k.0.node, port: Port::Source(k.0.port) }), k.1)
}

/// The pointstamp changes a tracker holds for its next `propagate_all` (both batches), as the
/// spec's message multiset: what the Combined model's RecvUpd applies with `cm_all`.
pub open spec fn pending_view<T: Timestamp>(tr: Tracker<T>) -> ZMset<(int, T)> {
    image(reloc_target::<T>(tr.shape()), zmset_of(tr.spec_target_changes()))
        .add(image(reloc_source::<T>(tr.shape()), zmset_of(tr.spec_source_changes())))
}

/// A structural tracker's view has the dataflow's shape (`nl >= 0`, so the sequences have `nl`
/// entries).
pub proof fn lemma_pconfig_shape_ok<T: Timestamp>(tr: Tracker<T>)
    requires structural(tr),
    ensures pconfig_of(tr).shape_ok(dataflow_of(tr)),
{
    let shape = tr.shape();
    lemma_node_offset_mono(shape, 0, shape.len() as int);
    assert(num_locations(shape) >= 0);
}

/// The worklist empty: every spec worklist empty.
pub proof fn lemma_all_work_empty<T: Timestamp>(tr: Tracker<T>)
    requires tr.spec_worklist().len() == 0,
    ensures all_work_empty(pconfig_of(tr)),
{
    let c = pconfig_of(tr);
    let shape = tr.shape();
    assert forall|l: int, t: T| 0 <= l < c.nl implies #[trigger] c.work[l].zcount(t) == 0 by {
        let loc = loc_of_index(shape, l);
        lemma_worklist_at_zcount(tr.spec_worklist(), loc, t);
    }
}

} // verus!

verus! {

/// A propagate chain extended by one propagate step is a propagate chain.
pub proof fn lemma_pchain_extend<T, S>(g: Dataflow<T, S>, b: Seq<PConfig<T>>, c: PConfig<T>)
    requires propagate_chain(g, b), propagate_step(g, b.last(), c),
    ensures propagate_chain(g, b.push(c)),
{
    let b2 = b.push(c);
    assert forall|i: int| 0 <= i < b2.len() - 1 implies #[trigger] propagate_step(g, b2[i], b2[i + 1]) by {
        if i < b.len() - 1 {
            assert(b2[i] == b[i] && b2[i + 1] == b[i + 1]);
        } else {
            assert(b2[i] == b.last() && b2[i + 1] == c);
        }
    }
}

} // verus!

verus! {

// -------------------------------------------------------------------------------------------
// The worker's view of the Combined model, and its local actions (the ghost log's entries)
// -------------------------------------------------------------------------------------------

/// A location-keyed entry's key, relocated.
pub open spec fn reloc_loc<T>(shape: Seq<(int, int)>) -> spec_fn((Location, T)) -> (int, T) {
    |k: (Location, T)| (loc_index(shape, k.0), k.1)
}

/// A pointstamp batch (keyed by location) as the spec's message multiset over `(location, time)`.
pub open spec fn batch_msg<T>(shape: Seq<(int, int)>, s: Seq<((Location, T), i64)>) -> ZMset<(int, T)> {
    image(reloc_loc::<T>(shape), zmset_of(s))
}

/// What one worker sees and changes of a Combined configuration: its unsent progress (`temp`)
/// and its propagation state (`prop`, with the pointstamp changes received but not yet applied
/// folded in, since the spec's RecvUpd applies them at once).
#[verifier::reject_recursive_types(T)]
pub struct LView<T> {
    pub temp: ZMset<(int, T)>,
    pub prop: PConfig<T>,
}

/// A worker's local action, as the ghost log records it: the spec's four worker actions.
/// `PerformOp` carries the change a child reported (its legality is the operator contract,
/// G5, checked at composition); `SendUpd` the message broadcast; `RecvUpd` the message
/// received with its sender and sequence number; `Propagate` has no data.
#[verifier::reject_recursive_types(T)]
pub enum LAction<T> {
    PerformOp { child: int, delta: ZMset<(int, T)> },
    SendUpd { msg: ZMset<(int, T)> },
    RecvUpd { from: int, seq: int, msg: ZMset<(int, T)> },
    Propagate,
    /// [D7] The parent's frontier accepted at the scope's inputs (`accept_frontier`): the change
    /// `d` at child 0's sources, applied to the worker's pointstamps as a received message is.
    Accept { d: ZMset<(int, T)> },
}

/// [D7] The external pointstamps of a scope with this shape: child 0's sources (the scope's
/// inputs) and targets (its outputs). At the root scope child 0 has no ports and both classes are
/// empty, so the inner part of every message is the message.
pub open spec fn ext_of<T>(shape: Seq<(int, int)>) -> Ext<(int, T)> {
    Ext {
        src: |x: (int, T)| 0 <= x.0 < num_locations(shape) && loc_of_index(shape, x.0).node == 0 && (loc_of_index(shape, x.0).port is Source),
        tgt: |x: (int, T)| 0 <= x.0 < num_locations(shape) && loc_of_index(shape, x.0).node == 0 && (loc_of_index(shape, x.0).port is Target),
    }
}

/// The local effect of each action (the spec's action restricted to the worker's components).
/// [D7] A received message is applied in its inner part; the external part is the scope's
/// report to its parent.
pub open spec fn local_step<T: Timestamp>(g: Dataflow<T, T::Summary>, e: Ext<(int, T)>, v0: LView<T>, a: LAction<T>, v1: LView<T>) -> bool {
    match a {
        LAction::PerformOp { child, delta } => v1 == (LView { temp: v0.temp.add(delta), prop: v0.prop }),
        LAction::SendUpd { msg } => msg == v0.temp && v1 == (LView { temp: ZMset::<(int, T)>::empty(), prop: v0.prop }),
        LAction::RecvUpd { from, seq, msg } => v1 == (LView { temp: v0.temp, prop: cm_all(g, v0.prop, inner_part(e, msg)) }),
        LAction::Propagate => v1.temp == v0.temp && spec_propagate_all(g, v0.prop, v1.prop),
        LAction::Accept { d } => v1 == (LView { temp: v0.temp, prop: cm_all(g, v0.prop, d) }),
    }
}

/// `views` are the states along `log`.
pub open spec fn local_run<T: Timestamp>(g: Dataflow<T, T::Summary>, e: Ext<(int, T)>, views: Seq<LView<T>>, log: Seq<LAction<T>>) -> bool {
    &&& views.len() == log.len() + 1
    &&& forall|i: int| 0 <= i < log.len() ==> local_step(g, e, views[i], #[trigger] log[i], views[i + 1])
}

pub proof fn lemma_local_run_extend<T: Timestamp>(g: Dataflow<T, T::Summary>, e: Ext<(int, T)>, views: Seq<LView<T>>, log: Seq<LAction<T>>, a: LAction<T>, v: LView<T>)
    requires local_run(g, e, views, log), local_step(g, e, views.last(), a, v),
    ensures local_run(g, e, views.push(v), log.push(a)),
{
    let views2 = views.push(v);
    let log2 = log.push(a);
    assert forall|i: int| 0 <= i < log2.len() implies local_step(g, e, views2[i], #[trigger] log2[i], views2[i + 1]) by {
        if i < log.len() {
            assert(log2[i] == log[i] && views2[i] == views[i] && views2[i + 1] == views[i + 1]);
        } else {
            assert(log2[i] == a && views2[i] == views.last() && views2[i + 1] == v);
        }
    }
}

/// A received message, as `Progcaster::recv` reports it: sender, sequence number, batch.
pub struct RecvRec<T> {
    pub from: int,
    pub seq: int,
    pub msg: Seq<((Location, T), i64)>,
}

/// The multiset of a list of received batches.
pub open spec fn recs_sum<T>(recs: Seq<RecvRec<T>>) -> ZMset<(Location, T)>
    decreases recs.len(),
{
    if recs.len() == 0 { ZMset::empty() } else { recs_sum(recs.drop_last()).add(zmset_of(recs.last().msg)) }
}

pub proof fn lemma_recs_sum_wf<T>(recs: Seq<RecvRec<T>>)
    ensures recs_sum(recs).wf(),
    decreases recs.len(),
{
    if recs.len() == 0 { lemma_empty_wf::<(Location, T)>(); } else { lemma_recs_sum_wf(recs.drop_last()); lemma_add_wf(recs_sum(recs.drop_last()), zmset_of(recs.last().msg)); }
}

} // verus!

verus! {

/// The RecvUpd entries of a batch of received messages (relocated to the spec's coordinates).
pub open spec fn recv_actions<T>(shape: Seq<(int, int)>, recs: Seq<RecvRec<T>>) -> Seq<LAction<T>> {
    recs.map(|i: int, r: RecvRec<T>| LAction::RecvUpd { from: r.from, seq: r.seq, msg: batch_msg(shape, r.msg) })
}

/// The views along them: each message's inner part applied with `cm_all`.
pub open spec fn recv_views<T: Timestamp>(g: Dataflow<T, T::Summary>, e: Ext<(int, T)>, v0: LView<T>, shape: Seq<(int, int)>, recs: Seq<RecvRec<T>>) -> Seq<LView<T>>
    decreases recs.len(),
{
    if recs.len() == 0 {
        seq![v0]
    } else {
        let vs = recv_views(g, e, v0, shape, recs.drop_last());
        vs.push(LView { temp: vs.last().temp, prop: cm_all(g, vs.last().prop, inner_part(e, batch_msg(shape, recs.last().msg))) })
    }
}

/// [D7] The inner part is additive.
pub proof fn lemma_inner_part_add<T>(e: Ext<(int, T)>, a: ZMset<(int, T)>, b: ZMset<(int, T)>)
    ensures inner_part(e, a.add(b)) == inner_part(e, a).add(inner_part(e, b)),
{
    let l = inner_part(e, a.add(b));
    let r = inner_part(e, a).add(inner_part(e, b));
    lemma_from_counts_wf(a.add(b).support(), |t: (int, T)| if e.is_ext(t) { 0 } else { a.add(b).zcount(t) });
    lemma_from_counts_wf(a.support(), |t: (int, T)| if e.is_ext(t) { 0 } else { a.zcount(t) });
    lemma_from_counts_wf(b.support(), |t: (int, T)| if e.is_ext(t) { 0 } else { b.zcount(t) });
    lemma_add_wf(inner_part(e, a), inner_part(e, b));
    assert forall|t: (int, T)| #[trigger] l.zcount(t) == r.zcount(t) by {
        lemma_zcount_inner_part(e, a.add(b), t);
        lemma_zcount_inner_part(e, a, t);
        lemma_zcount_inner_part(e, b, t);
        lemma_zcount_add(a, b, t);
        lemma_zcount_add(inner_part(e, a), inner_part(e, b), t);
    }
    lemma_ext(l, r);
}

/// [D7] With no external pointstamps, the inner part of a canonical multiset is the multiset.
pub proof fn lemma_inner_part_id<T>(e: Ext<(int, T)>, m: ZMset<(int, T)>)
    requires m.wf(), forall|x: (int, T)| !(#[trigger] e.is_ext(x)),
    ensures inner_part(e, m) == m,
{
    lemma_from_counts_wf(m.support(), |t: (int, T)| if e.is_ext(t) { 0 } else { m.zcount(t) });
    assert forall|t: (int, T)| #[trigger] inner_part(e, m).zcount(t) == m.zcount(t) by {
        lemma_zcount_inner_part(e, m, t);
        assert(!e.is_ext(t));
    }
    lemma_ext(inner_part(e, m), m);
}

/// [D7] The inner part of nothing is nothing.
pub proof fn lemma_inner_part_empty<T>(e: Ext<(int, T)>)
    ensures inner_part(e, ZMset::<(int, T)>::empty()) == ZMset::<(int, T)>::empty(),
{
    let m = ZMset::<(int, T)>::empty();
    lemma_from_counts_wf(m.support(), |t: (int, T)| if e.is_ext(t) { 0 } else { m.zcount(t) });
    lemma_empty_wf::<(int, T)>();
    assert forall|t: (int, T)| #[trigger] inner_part(e, m).zcount(t) == m.zcount(t) by {
        lemma_zcount_inner_part(e, m, t);
        lemma_zcount_empty::<(int, T)>(t);
    }
    lemma_ext(inner_part(e, m), m);
}

/// [D7] The inner part of a single entry: the entry if inner, nothing if external.
pub proof fn lemma_inner_part_single<T>(e: Ext<(int, T)>, x: (int, T), n: int)
    ensures
        e.is_ext(x) ==> inner_part(e, ZMset::<(int, T)>::single(x, n)) == ZMset::<(int, T)>::empty(),
        !e.is_ext(x) ==> inner_part(e, ZMset::<(int, T)>::single(x, n)) == ZMset::<(int, T)>::single(x, n),
{
    let m = ZMset::<(int, T)>::single(x, n);
    lemma_from_counts_wf(m.support(), |t: (int, T)| if e.is_ext(t) { 0 } else { m.zcount(t) });
    lemma_single_wf(x, n);
    lemma_empty_wf::<(int, T)>();
    if e.is_ext(x) {
        assert forall|t: (int, T)| #[trigger] inner_part(e, m).zcount(t) == ZMset::<(int, T)>::empty().zcount(t) by {
            lemma_zcount_inner_part(e, m, t);
            lemma_zcount_single(x, n, t);
            lemma_zcount_empty::<(int, T)>(t);
        }
        lemma_ext(inner_part(e, m), ZMset::<(int, T)>::empty());
    } else {
        assert forall|t: (int, T)| #[trigger] inner_part(e, m).zcount(t) == m.zcount(t) by {
            lemma_zcount_inner_part(e, m, t);
            lemma_zcount_single(x, n, t);
        }
        lemma_ext(inner_part(e, m), m);
    }
}

/// [D7] A location's pointstamp is external exactly when the location is child 0's.
pub proof fn lemma_ext_of_loc<T>(shape: Seq<(int, int)>, l: Location, t: T)
    requires shape_nonneg(shape), Tracker::<u64>::loc_ok(shape, l),
    ensures ext_of::<T>(shape).is_ext((loc_index(shape, l), t)) <==> l.node == 0,
{
    lemma_loc_index_inverse(shape, l);
    let i = loc_index(shape, l);
    assert(loc_of_index(shape, i) == l);
    match l.port { Port::Target(p) => {}, Port::Source(q) => {} }
}

/// [D7] At the root scope (child 0 without ports) no pointstamp is external.
pub proof fn lemma_ext_of_root<T>(shape: Seq<(int, int)>)
    requires shape_nonneg(shape), num_locations(shape) <= usize::MAX, shape.len() <= usize::MAX, shape.len() >= 1, shape[0] == (0int, 0int),
    ensures forall|x: (int, T)| !(#[trigger] ext_of::<T>(shape).is_ext(x)),
{
    let e = ext_of::<T>(shape);
    assert forall|x: (int, T)| !(#[trigger] e.is_ext(x)) by {
        if 0 <= x.0 < num_locations(shape) {
            lemma_index_loc_inverse(shape, x.0);
            let l = loc_of_index(shape, x.0);
            if l.node == 0 {
                match l.port { Port::Target(p) => { assert(false); }, Port::Source(q) => { assert(false); } }
            }
        }
    }
}

/// [D7] Node 0 (the scope itself) has no internal connectivity in the tracker's tables
/// (`build_tracker` gives each of its ports `PortConnectivity::default()`).
pub open spec fn node0_rows_empty<T: Timestamp>(shape: Seq<(int, int)>, nodes: Nodes<T>) -> bool {
    forall|p: int| 0 <= p < shape[0].0 ==> (#[trigger] nodes.spec_entries(0, p)).len() == 0
}

/// [D7] Whether index `i` is a target / a source of node 0.
pub open spec fn n0_target(shape: Seq<(int, int)>, i: int) -> bool {
    loc_of_index(shape, i).node == 0 && (loc_of_index(shape, i).port is Target)
}

pub open spec fn n0_source(shape: Seq<(int, int)>, i: int) -> bool {
    loc_of_index(shape, i).node == 0 && (loc_of_index(shape, i).port is Source)
}

/// [D7] With node 0 blank, no summary leaves a node-0 target and none enters a node-0 source:
/// the only summaries at node 0 are its internal ones, and edges run from sources to targets.
proof fn lemma_node0_no_summary<T: Timestamp>(shape: Seq<(int, int)>, nodes: Nodes<T>, edges: Edges, i1: int, i2: int)
    requires
        shape_nonneg(shape), num_locations(shape) <= usize::MAX, shape.len() <= usize::MAX, node0_rows_empty::<T>(shape, nodes),
        0 <= i1 < num_locations(shape), 0 <= i2 < num_locations(shape),
        n0_target(shape, i1) || n0_source(shape, i2),
    ensures (dataflow_of_parts::<T>(shape, nodes, edges).summary)(i1, i2) == Set::<T::Summary>::empty(),
{
    lemma_index_loc_inverse(shape, i1);
    lemma_index_loc_inverse(shape, i2);
    let l1 = loc_of_index(shape, i1);
    let l2 = loc_of_index(shape, i2);
    match l1.port {
        Port::Target(p) => {
            match l2.port {
                Port::Source(o) => {
                    if l1.node == l2.node {
                        assert(l1.node == 0);
                        assert((p as int) < shape[0].0);
                        assert(nodes.spec_entries(0, p as int).len() == 0);
                        assert(summaries_to(nodes.spec_entries(l1.node as int, p as int), o as int) == Set::<T::Summary>::empty());
                    }
                }
                Port::Target(q) => {}
            }
        }
        Port::Source(o) => {}
    }
}

/// [D7] With node 0 blank, a path from a node-0 target is empty.
proof fn lemma_no_path_from_n0_target<T: Timestamp>(shape: Seq<(int, int)>, nodes: Nodes<T>, edges: Edges, l1: int, l2: int, xs: Seq<Edge<T::Summary>>)
    requires
        shape_nonneg(shape), num_locations(shape) <= usize::MAX, shape.len() <= usize::MAX, node0_rows_empty::<T>(shape, nodes),
        path(dataflow_of_parts::<T>(shape, nodes, edges), l1, l2, xs), n0_target(shape, l1),
    ensures xs.len() == 0,
    decreases xs.len(),
{
    let g = dataflow_of_parts::<T>(shape, nodes, edges);
    if xs.len() > 0 {
        let e = xs.last();
        lemma_no_path_from_n0_target::<T>(shape, nodes, edges, l1, e.from, xs.drop_last());
        assert(e.from == l1);
        lemma_node0_no_summary::<T>(shape, nodes, edges, l1, e.to);
        assert(g.summary(e.from, e.to).contains(e.lbl));
        assert(false);
    }
}

/// [D7] With node 0 blank, a path into a node-0 source is empty.
proof fn lemma_no_path_into_n0_source<T: Timestamp>(shape: Seq<(int, int)>, nodes: Nodes<T>, edges: Edges, l1: int, l2: int, xs: Seq<Edge<T::Summary>>)
    requires
        shape_nonneg(shape), num_locations(shape) <= usize::MAX, shape.len() <= usize::MAX, node0_rows_empty::<T>(shape, nodes),
        path(dataflow_of_parts::<T>(shape, nodes, edges), l1, l2, xs), n0_source(shape, l2),
    ensures xs.len() == 0,
{
    let g = dataflow_of_parts::<T>(shape, nodes, edges);
    if xs.len() > 0 {
        let e = xs.last();
        lemma_node0_no_summary::<T>(shape, nodes, edges, e.from, l2);
        assert(g.summary(e.from, e.to).contains(e.lbl));
        assert(false);
    }
}

/// [D7] THE INSTANCE LEMMA: the scope's external classes are well formed for its graph when
/// node 0 is blank (`exchange_ext::Ext::wf`, what `compose::certs_ok` asks): nothing leaves a
/// scope output and nothing enters a scope input except along the empty path.
pub proof fn lemma_ext_of_wf<T: Timestamp>(shape: Seq<(int, int)>, nodes: Nodes<T>, edges: Edges)
    requires shape_nonneg(shape), num_locations(shape) <= usize::MAX, shape.len() <= usize::MAX, node0_rows_empty::<T>(shape, nodes),
    ensures ext_of::<T>(shape).wf(cri_po(dataflow_of_parts::<T>(shape, nodes, edges))),
{
    let e = ext_of::<T>(shape);
    let g = dataflow_of_parts::<T>(shape, nodes, edges);
    let po = cri_po(g);
    assert forall|t: (int, T)| #[trigger] (e.src)(t) implies !(e.tgt)(t) by {}
    assert forall|s: (int, T), t: (int, T)| #[trigger] (e.tgt)(s) && #[trigger] po.le(s, t) implies (e.tgt)(t) by {
        if s != t {
            assert(cri_le(g, s, t));
            let sm = choose|sm: T::Summary| #[trigger] is_path_sum(g, s.0, t.0, sm) && g.po.le(g.results_in(s.1, sm), t.1);
            let xs = choose|xs: Seq<Edge<T::Summary>>| #[trigger] path(g, s.0, t.0, xs) && sm == path_sum(g, xs);
            lemma_no_path_from_n0_target::<T>(shape, nodes, edges, s.0, t.0, xs);
            assert(s.0 == t.0);
        }
    }
    assert forall|s: (int, T), t: (int, T)| #[trigger] (e.src)(t) && #[trigger] po.le(s, t) implies (e.src)(s) by {
        if s != t {
            assert(cri_le(g, s, t));
            let sm = choose|sm: T::Summary| #[trigger] is_path_sum(g, s.0, t.0, sm) && g.po.le(g.results_in(s.1, sm), t.1);
            let xs = choose|xs: Seq<Edge<T::Summary>>| #[trigger] path(g, s.0, t.0, xs) && sm == path_sum(g, xs);
            lemma_path_locs(g, s.0, t.0, xs);
            lemma_no_path_into_n0_source::<T>(shape, nodes, edges, s.0, t.0, xs);
            assert(s.0 == t.0);
        }
    }
}

/// The relocated sum of the received batches is the sum of the relocated batches.
pub proof fn lemma_image_recs_sum<T>(shape: Seq<(int, int)>, recs: Seq<RecvRec<T>>)
    ensures image(reloc_loc::<T>(shape), recs_sum(recs)) == recs_msgs_sum(shape, recs),
    decreases recs.len(),
{
    if recs.len() == 0 {
        lemma_image_empty_zmset::<(Location, T), (int, T)>(reloc_loc::<T>(shape));
    } else {
        lemma_image_recs_sum(shape, recs.drop_last());
        lemma_image_add_zmset(reloc_loc::<T>(shape), recs_sum(recs.drop_last()), zmset_of(recs.last().msg));
    }
}

/// The relocated messages, summed.
pub open spec fn recs_msgs_sum<T>(shape: Seq<(int, int)>, recs: Seq<RecvRec<T>>) -> ZMset<(int, T)>
    decreases recs.len(),
{
    if recs.len() == 0 { ZMset::empty() } else { recs_msgs_sum(shape, recs.drop_last()).add(batch_msg(shape, recs.last().msg)) }
}

/// The relocated messages' sum is canonical.
pub proof fn lemma_recs_msgs_sum_wf<T>(shape: Seq<(int, int)>, recs: Seq<RecvRec<T>>)
    ensures recs_msgs_sum(shape, recs).wf(),
    decreases recs.len(),
{
    if recs.len() == 0 {
        lemma_empty_wf::<(int, T)>();
    } else {
        lemma_recs_msgs_sum_wf(shape, recs.drop_last());
        lemma_image_wf(reloc_loc::<T>(shape), zmset_of(recs.last().msg));
        lemma_add_wf(recs_msgs_sum(shape, recs.drop_last()), batch_msg(shape, recs.last().msg));
    }
}

/// Receiving `recs` is the chain of their RecvUpd steps, ending with all of them applied.
pub proof fn lemma_recv_run<T: Timestamp>(g: Dataflow<T, T::Summary>, e: Ext<(int, T)>, v0: LView<T>, shape: Seq<(int, int)>, recs: Seq<RecvRec<T>>)
    requires v0.prop.shape_ok(g), entries_wf(v0.prop),
    ensures ({
        let vs = recv_views(g, e, v0, shape, recs);
        &&& local_run(g, e, vs, recv_actions(shape, recs))
        &&& vs[0] == v0
        &&& vs.last() == (LView { temp: v0.temp, prop: cm_all(g, v0.prop, inner_part(e, recs_msgs_sum(shape, recs))) })
    }),
    decreases recs.len(),
{
    let vs = recv_views(g, e, v0, shape, recs);
    let acts = recv_actions(shape, recs);
    if recs.len() == 0 {
        assert(acts =~= Seq::<LAction<T>>::empty());
        lemma_empty_wf::<(int, T)>();
        assert forall|x: (int, T)| #[trigger] inner_part(e, ZMset::<(int, T)>::empty()).zcount(x) == 0 by {
            lemma_zcount_inner_part(e, ZMset::<(int, T)>::empty(), x);
            lemma_zcount_empty::<(int, T)>(x);
        }
        lemma_from_counts_wf(ZMset::<(int, T)>::empty().support(), |t: (int, T)| if e.is_ext(t) { 0 } else { ZMset::<(int, T)>::empty().zcount(t) });
        lemma_ext(inner_part(e, ZMset::<(int, T)>::empty()), ZMset::<(int, T)>::empty());
        lemma_cm_all_empty(g, v0.prop);
    } else {
        let recs1 = recs.drop_last();
        lemma_recv_run(g, e, v0, shape, recs1);
        let vs1 = recv_views(g, e, v0, shape, recs1);
        assert(vs1.len() >= 1);
        let acts1 = recv_actions(shape, recs1);
        let r = recs.last();
        let a = LAction::RecvUpd { from: r.from, seq: r.seq, msg: batch_msg(shape, r.msg) };
        assert(acts =~= acts1.push(a));
        let v = LView { temp: vs1.last().temp, prop: cm_all(g, vs1.last().prop, inner_part(e, batch_msg(shape, r.msg))) };
        assert(local_step(g, e, vs1.last(), a, v));
        lemma_local_run_extend(g, e, vs1, acts1, a, v);
        lemma_cm_all_add(g, v0.prop, inner_part(e, recs_msgs_sum(shape, recs1)), inner_part(e, batch_msg(shape, r.msg)));
        lemma_inner_part_add(e, recs_msgs_sum(shape, recs1), batch_msg(shape, r.msg));
    }
}

/// Two runs chained: the second starts where the first ends.
pub proof fn lemma_local_run_append<T: Timestamp>(g: Dataflow<T, T::Summary>, e: Ext<(int, T)>, views: Seq<LView<T>>, log: Seq<LAction<T>>, views2: Seq<LView<T>>, log2: Seq<LAction<T>>)
    requires local_run(g, e, views, log), local_run(g, e, views2, log2), views2[0] == views.last(),
    ensures local_run(g, e, views + views2.drop_first(), log + log2), (views + views2.drop_first()).last() == views2.last(),
{
    let vs = views + views2.drop_first();
    let lg = log + log2;
    assert(vs.len() == lg.len() + 1);
    assert forall|i: int| 0 <= i < lg.len() implies local_step(g, e, vs[i], #[trigger] lg[i], vs[i + 1]) by {
        if i < log.len() {
            assert(lg[i] == log[i]);
            assert(vs[i] == views[i]);
            if i + 1 < views.len() { assert(vs[i + 1] == views[i + 1]); }
        } else {
            let k = i - log.len();
            assert(lg[i] == log2[k]);
            if k == 0 { assert(vs[i] == views.last()); assert(views.last() == views2[0]); } else { assert(vs[i] == views2[k]); }
            assert(vs[i + 1] == views2[k + 1]);
        }
    }
    if views2.len() == 1 { assert(vs =~= views); } else { assert(vs.last() == views2.last()); }
}

/// `b + (a - b) == a` for a canonical `a`.
pub proof fn lemma_add_sub_round<K>(a: ZMset<K>, b: ZMset<K>)
    requires a.wf(),
    ensures b.add(a.sub(b)) == a,
{
    lemma_add_wf(b, a.sub(b));
    assert forall|t: K| #[trigger] b.add(a.sub(b)).zcount(t) == a.zcount(t) by {
        lemma_zcount_add(b, a.sub(b), t);
        lemma_zcount_sub(a, b, t);
    }
    lemma_ext(b.add(a.sub(b)), a);
}

/// The fold of nothing.
pub proof fn lemma_zmset_of_empty<K>()
    ensures zmset_of(Seq::<(K, i64)>::empty()) == ZMset::<K>::empty(),
{
}

} // verus!

verus! {

/// The image of a single is the single of the image.
pub proof fn lemma_image_single_zmset<T, U>(f: spec_fn(T) -> U, t: T, n: int)
    ensures image(f, ZMset::<T>::single(t, n)) == ZMset::<U>::single(f(t), n),
{
    let l = image(f, ZMset::<T>::single(t, n));
    let r = ZMset::<U>::single(f(t), n);
    lemma_from_counts_wf(ZMset::<T>::single(t, n).support().map(f), |u: U| image_count(f, ZMset::<T>::single(t, n), u));
    lemma_single_wf(f(t), n);
    assert forall|u: U| #[trigger] l.zcount(u) == r.zcount(u) by {
        lemma_zcount_image(f, ZMset::<T>::single(t, n), u);
        lemma_image_count_single(f, t, n, u);
        lemma_zcount_single(f(t), n, u);
    }
    lemma_ext(l, r);
}

} // verus!

verus! {

/// `a + 0 == a` for a canonical `a`.
pub proof fn lemma_add_empty_right<K>(a: ZMset<K>)
    requires a.wf(),
    ensures a.add(ZMset::<K>::empty()) == a,
{
    lemma_add_empty(a);
}

/// The pending view is canonical (a sum of images).
pub proof fn lemma_pending_view_wf<T: Timestamp>(tr: Tracker<T>)
    ensures pending_view(tr).wf(),
{
    lemma_add_wf(image(reloc_target::<T>(tr.shape()), zmset_of(tr.spec_target_changes())), image(reloc_source::<T>(tr.shape()), zmset_of(tr.spec_source_changes())));
}

/// An image is canonical.
pub proof fn lemma_image_wf<T, U>(f: spec_fn(T) -> U, m: ZMset<T>)
    ensures image(f, m).wf(),
{
    lemma_from_counts_wf(m.support().map(f), |u: U| image_count(f, m, u));
}

} // verus!

verus! {

// -------------------------------------------------------------------------------------------
// D4: the output coupling — the frontier changes a tracker pushes for the operators
// -------------------------------------------------------------------------------------------

/// The frontier changes the tracker has pushed and not yet handed out, in the spec's coordinates.
pub open spec fn pushed_view<T: Timestamp>(tr: Tracker<T>) -> ZMset<(int, T)> {
    batch_msg(tr.shape(), tr.spec_pushed())
}

/// From `a` to `b`, the pushed changes grew by exactly the frontier changes of the implications,
/// location by location.
pub open spec fn pushes_since<T: Timestamp>(a: Tracker<T>, b: Tracker<T>) -> bool {
    forall|i: int| 0 <= i < num_locations(b.shape()) ==>
        #[trigger] msg_at(pushed_view(b), i) == msg_at(pushed_view(a), i).add(frontier_changes(po_of::<T>(), pconfig_of(b).imp[i], pconfig_of(a).imp[i]))
}

/// A run's frontier changes as pushed entries at `l`.
pub open spec fn tag_loc<T>(l: Location, run: Seq<(T, i64)>) -> Seq<((Location, T), i64)> {
    run.map(|i: int, e: (T, i64)| ((l, e.0), e.1))
}

/// A location's slice of a message is canonical.
pub proof fn lemma_msg_at_wf<T>(m: ZMset<(int, T)>, l: int)
    ensures msg_at(m, l).wf(),
{
    lemma_from_counts_wf(m.support().filter(|x: (int, T)| x.0 == l).map_by(|x: (int, T)| x.1, |t: T| (l, t)), |t: T| m.zcount((l, t)));
}

pub proof fn lemma_msg_at_add<T>(a: ZMset<(int, T)>, b: ZMset<(int, T)>, l: int)
    ensures msg_at(a.add(b), l) == msg_at(a, l).add(msg_at(b, l)),
{
    let x = msg_at(a.add(b), l);
    let y = msg_at(a, l).add(msg_at(b, l));
    assert forall|t: T| #[trigger] x.zcount(t) == y.zcount(t) by {
        lemma_zcount_slice(a.add(b), l, t);
        lemma_zcount_add(a, b, (l, t));
        lemma_zcount_add(msg_at(a, l), msg_at(b, l), t);
        lemma_zcount_slice(a, l, t);
        lemma_zcount_slice(b, l, t);
    }
    lemma_msg_at_wf(a.add(b), l);
    lemma_add_wf(msg_at(a, l), msg_at(b, l));
    lemma_ext(x, y);
}

pub proof fn lemma_msg_at_single<T>(x: (int, T), n: int, l: int)
    ensures msg_at(ZMset::<(int, T)>::single(x, n), l) == if x.0 == l { ZMset::<T>::single(x.1, n) } else { ZMset::<T>::empty() },
{
    let a = msg_at(ZMset::<(int, T)>::single(x, n), l);
    let b = if x.0 == l { ZMset::<T>::single(x.1, n) } else { ZMset::<T>::empty() };
    assert forall|t: T| #[trigger] a.zcount(t) == b.zcount(t) by {
        lemma_zcount_slice(ZMset::<(int, T)>::single(x, n), l, t);
        lemma_zcount_single(x, n, (l, t));
        lemma_zcount_single(x.1, n, t);
        lemma_zcount_empty::<T>(t);
    }
    lemma_msg_at_wf(ZMset::<(int, T)>::single(x, n), l);
    lemma_single_wf(x.1, n);
    lemma_empty_wf::<T>();
    lemma_ext(a, b);
}

/// The pushed entries of one run, read at a location: the run's multiset at the run's location,
/// nothing elsewhere.
pub proof fn lemma_msg_at_tag_loc<T: Timestamp>(shape: Seq<(int, int)>, l: Location, run: Seq<(T, i64)>, i: int)
    ensures msg_at(batch_msg(shape, tag_loc(l, run)), i) == if i == loc_index(shape, l) { zmset_of(run) } else { ZMset::<T>::empty() },
    decreases run.len(),
{
    let f = reloc_loc::<T>(shape);
    if run.len() == 0 {
        assert(tag_loc(l, run) =~= Seq::<((Location, T), i64)>::empty());
        lemma_zmset_of_empty::<(Location, T)>();
        lemma_image_empty_zmset::<(Location, T), (int, T)>(f);
        lemma_msg_at_empty::<T>(i);
        lemma_zmset_of_empty::<T>();
    } else {
        let e = run.last();
        let pre = run.drop_last();
        assert(tag_loc(l, run) =~= tag_loc(l, pre).push(((l, e.0), e.1)));
        assert(run =~= pre.push(e));
        lemma_msg_at_tag_loc(shape, l, pre, i);
        lemma_zmset_of_push(tag_loc(l, pre), ((l, e.0), e.1));
        lemma_zmset_of_push(pre, e);
        lemma_image_add_zmset(f, zmset_of(tag_loc(l, pre)), ZMset::<(Location, T)>::single((l, e.0), e.1 as int));
        lemma_image_single_zmset(f, (l, e.0), e.1 as int);
        assert(f((l, e.0)) == (loc_index(shape, l), e.0));
        lemma_msg_at_add(batch_msg(shape, tag_loc(l, pre)), ZMset::<(int, T)>::single((loc_index(shape, l), e.0), e.1 as int), i);
        lemma_msg_at_single((loc_index(shape, l), e.0), e.1 as int, i);
        if i != loc_index(shape, l) {
            lemma_empty_wf::<T>();
            lemma_add_empty(ZMset::<T>::empty());
        }
    }
}

/// Frontier changes telescope.
pub proof fn lemma_fc_telescope<T>(po: PO<T>, x: ZMset<T>, y: ZMset<T>, z: ZMset<T>)
    ensures frontier_changes(po, z, x) == frontier_changes(po, y, x).add(frontier_changes(po, z, y)),
{
    let a = frontier_changes(po, z, x);
    let b = frontier_changes(po, y, x).add(frontier_changes(po, z, y));
    assert forall|t: T| #[trigger] a.zcount(t) == b.zcount(t) by {
        lemma_zcount_sub(frontier_mset(po, z), frontier_mset(po, x), t);
        lemma_zcount_sub(frontier_mset(po, y), frontier_mset(po, x), t);
        lemma_zcount_sub(frontier_mset(po, z), frontier_mset(po, y), t);
        lemma_zcount_add(frontier_changes(po, y, x), frontier_changes(po, z, y), t);
    }
    lemma_sub_wf(frontier_mset(po, z), frontier_mset(po, x));
    lemma_add_wf(frontier_changes(po, y, x), frontier_changes(po, z, y));
    lemma_ext(a, b);
}

pub proof fn lemma_fc_self<T>(po: PO<T>, x: ZMset<T>)
    ensures frontier_changes(po, x, x) == ZMset::<T>::empty(),
{
    lemma_sub_self(frontier_mset(po, x));
}

pub proof fn lemma_pushes_since_refl<T: Timestamp>(a: Tracker<T>)
    ensures pushes_since(a, a),
{
    assert forall|i: int| 0 <= i < num_locations(a.shape()) implies
        #[trigger] msg_at(pushed_view(a), i) == msg_at(pushed_view(a), i).add(frontier_changes(po_of::<T>(), pconfig_of(a).imp[i], pconfig_of(a).imp[i])) by {
        lemma_fc_self(po_of::<T>(), pconfig_of(a).imp[i]);
        lemma_msg_at_wf(pushed_view(a), i);
        lemma_add_empty(msg_at(pushed_view(a), i));
    }
}

pub proof fn lemma_pushes_since_trans<T: Timestamp>(a: Tracker<T>, b: Tracker<T>, c: Tracker<T>)
    requires pushes_since(a, b), pushes_since(b, c), a.shape() == b.shape(), b.shape() == c.shape(),
    ensures pushes_since(a, c),
{
    let po = po_of::<T>();
    assert forall|i: int| 0 <= i < num_locations(c.shape()) implies
        #[trigger] msg_at(pushed_view(c), i) == msg_at(pushed_view(a), i).add(frontier_changes(po, pconfig_of(c).imp[i], pconfig_of(a).imp[i])) by {
        let ia = pconfig_of(a).imp[i];
        let ib = pconfig_of(b).imp[i];
        let ic = pconfig_of(c).imp[i];
        assert(msg_at(pushed_view(b), i) == msg_at(pushed_view(a), i).add(frontier_changes(po, ib, ia)));
        lemma_add_assoc(msg_at(pushed_view(a), i), frontier_changes(po, ib, ia), frontier_changes(po, ic, ib));
        lemma_fc_telescope(po, ia, ib, ic);
    }
}

/// Nothing pushed, nothing implied: the relation carries over.
pub proof fn lemma_pushes_since_same<T: Timestamp>(a: Tracker<T>, b: Tracker<T>, c: Tracker<T>)
    requires pushes_since(a, b), pushed_view(c) == pushed_view(b), pconfig_of(c).imp == pconfig_of(b).imp, c.shape() == b.shape(),
    ensures pushes_since(a, c),
{
}

/// One propagate run: the implications at `location` changed by `chs`'s multiset (the frontier
/// delta), nothing else did, and the pushed changes gained `chs` at `location`.
pub proof fn lemma_pushes_run<T: Timestamp>(t0: Tracker<T>, t2: Tracker<T>, location: Location, chs: Seq<(T, i64)>)
    requires
        structural(t0), t2.shape() == t0.shape(), Tracker::<T>::loc_ok(t0.shape(), location),
        zmset_of(chs) == frontier_changes(po_of::<T>(), imp_at(t2, location), imp_at(t0, location)),
        forall|l: Location| Tracker::<T>::loc_ok(t0.shape(), l) && l != location ==> #[trigger] imp_at(t2, l) == imp_at(t0, l),
        zmset_of(t2.spec_pushed()) == zmset_of(t0.spec_pushed()).add(zmset_of(tag_loc(location, chs))),
    ensures pushes_since(t0, t2),
{
    let shape = t0.shape();
    let po = po_of::<T>();
    let f = reloc_loc::<T>(shape);
    lemma_image_add_zmset(f, zmset_of(t0.spec_pushed()), zmset_of(tag_loc(location, chs)));
    assert(pushed_view(t2) == pushed_view(t0).add(batch_msg(shape, tag_loc(location, chs))));
    lemma_loc_index_inverse(shape, location);
    assert forall|i: int| 0 <= i < num_locations(shape) implies
        #[trigger] msg_at(pushed_view(t2), i) == msg_at(pushed_view(t0), i).add(frontier_changes(po, pconfig_of(t2).imp[i], pconfig_of(t0).imp[i])) by {
        lemma_msg_at_add(pushed_view(t0), batch_msg(shape, tag_loc(location, chs)), i);
        lemma_msg_at_tag_loc(shape, location, chs, i);
        lemma_index_loc_inverse(shape, i);
        let l = loc_of_index(shape, i);
        if i == loc_index(shape, location) {
            assert(l == location);
        } else {
            assert(l != location);
            assert(imp_at(t2, l) == imp_at(t0, l));
            lemma_fc_self(po, imp_at(t2, l));
        }
    }
}

} // verus!
