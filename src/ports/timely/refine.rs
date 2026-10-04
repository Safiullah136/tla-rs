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
pub proof fn lemma_propagate_step<T: TimestampLaws>(old: Tracker<T>, new: Tracker<T>, location: Location, time: T, k: int, chs: Seq<(T, i64)>)
    requires
        structural(old), antichain_laws::<T>(),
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
    T::lemma_laws();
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
