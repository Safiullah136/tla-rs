//! D4, the output-summary contract (`historical-bugs.md` T-E1 / T-E2): what `summarize_outputs`
//! must compute, stated against the spec's graph.
//!
//! The tracker's `target_summaries` / `source_summaries` tables give, for every location of a scope,
//! the summaries along which it can reach each of the scope's outputs. The abstract model takes
//! these as given; the two historical bugs of the progress core (#654 in 2025, #383 in 2021) were
//! both in their computation. The contract: every summary listed is the summary of a path from
//! the location to that output (`table_sound`), and every path's summary is dominated by a listed
//! one (`table_complete`). The scope's output `o` is child 0's input `o` (`output_loc`).

use vstd::prelude::*;
use crate::ports::timely::alpha::{builder_shape, builder_dataflow, builder_summary, loc_index, loc_of_index, num_locations, shape_nonneg, lemma_loc_index_inverse, lemma_index_loc_inverse, laws_hold, po_of, sm_of, results_in_of, conn_summaries};
use crate::ports::timely::progress::{Location, Port, Target};
use crate::ports::timely::progress::operate::{PortConnectivity, PortConnectivityBuilder, conn_refines, listed, dominated};
use crate::ports::timely::progress::frontier::{Antichain, order_po};
use crate::ports::timely::progress::reachability::{Builder, Tracker};
use crate::ports::timely::progress::timestamp::{Timestamp, PathSummary};
use crate::ports::timely::order::PartialOrder;
use crate::protocol::Timely::graph::{Dataflow, Summaries, Edge, path, path_sum, is_path_sum, lemma_path_empty, lemma_path_push, lemma_path_trans, lemma_path_locs, lemma_plus_zero, lemma_plus_assoc};

verus! {

/// The scope's output `o` as a location of the graph: child 0's input `o`.
pub open spec fn output_loc(o: int) -> Location {
    Location { node: 0, port: Port::Target(o as usize) }
}

/// The table `summarize_outputs` returns: rows `(location, connectivity)`, the connectivity listing
/// an antichain of summaries per output.
pub type OutTable<S> = Seq<(Location, PortConnectivity<S>)>;

/// Soundness: every summary listed for `(location, o)` is the summary of a path from the location
/// to output `o` in the builder's graph.
pub open spec fn table_sound<T: Timestamp>(b: Builder<T>, tbl: OutTable<T::Summary>) -> bool {
    let g = builder_dataflow(b);
    let shape = builder_shape(b);
    forall|i: int, j: int, k: int| #![trigger tbl[i].1.spec_entries()[j].1@[k]]
        0 <= i < tbl.len() && 0 <= j < tbl[i].1.spec_entries().len() && 0 <= k < tbl[i].1.spec_entries()[j].1@.len()
        ==> is_path_sum(g, loc_index(shape, tbl[i].0), loc_index(shape, output_loc(tbl[i].1.spec_entries()[j].0 as int)), tbl[i].1.spec_entries()[j].1@[k])
}

/// Some summary the table lists for `(l, o)` is at or below `s`.
pub open spec fn table_dominates<S: PartialOrder>(tbl: OutTable<S>, l: Location, o: int, s: S) -> bool {
    exists|i: int, j: int, k: int| 0 <= i < tbl.len() && tbl[i].0 == l
        && 0 <= j < tbl[i].1.spec_entries().len() && tbl[i].1.spec_entries()[j].0 == o
        && 0 <= k < tbl[i].1.spec_entries()[j].1@.len() && (#[trigger] tbl[i].1.spec_entries()[j].1@[k]).spec_less_equal(&s)
}

/// Completeness: every path from an internal location (a child's port) to output `o` has its
/// summary dominated by a summary listed for `(location, o)`.
pub open spec fn table_complete<T: Timestamp>(b: Builder<T>, tbl: OutTable<T::Summary>) -> bool {
    let g = builder_dataflow(b);
    let shape = builder_shape(b);
    forall|l: Location, o: int, s: T::Summary| #![trigger is_path_sum(g, loc_index(shape, l), loc_index(shape, output_loc(o)), s)]
        Tracker::<T>::loc_ok(shape, l) && l.node >= 1 && 0 <= o < shape[0].0
        && is_path_sum(g, loc_index(shape, l), loc_index(shape, output_loc(o)), s)
        ==> table_dominates(tbl, l, o, s)
}

/// Every edge's target is fed by one source (what Timely's `connect` builds; `summarize_outputs`
/// walks "the (unique) edge leading to" a target, so its completeness needs it).
pub open spec fn single_source<T: Timestamp>(b: Builder<T>) -> bool {
    forall|n1: int, o1: int, k1: int, n2: int, o2: int, k2: int|
        0 <= n1 < b.edges@.len() && 0 <= o1 < b.edges@[n1]@.len() && 0 <= k1 < b.edges@[n1]@[o1]@.len()
        && 0 <= n2 < b.edges@.len() && 0 <= o2 < b.edges@[n2]@.len() && 0 <= k2 < b.edges@[n2]@[o2]@.len()
        && #[trigger] b.edges@[n1]@[o1]@[k1] == #[trigger] b.edges@[n2]@[o2]@[k2]
        ==> n1 == n2 && o1 == o2
}

/// Every edge names an existing source and target (the builder's debug asserts; G14).
pub open spec fn edges_ok<T: Timestamp>(b: Builder<T>) -> bool {
    let shape = builder_shape(b);
    &&& b.edges@.len() == shape.len()
    &&& forall|n: int| 0 <= n < shape.len() ==> (#[trigger] b.edges@[n])@.len() == shape[n].1
    &&& forall|n: int, o: int, k: int| 0 <= n < shape.len() && 0 <= o < shape[n].1 && 0 <= k < b.edges@[n]@[o]@.len()
        ==> Tracker::<T>::target_ok(shape, #[trigger] b.edges@[n]@[o]@[k])
}


// -------------------------------------------------------------------------------------------
// The builder's graph is a dataflow; paths read from the front
// -------------------------------------------------------------------------------------------

/// The index bounds `loc_index` / `loc_of_index` need (the `structural` facts, in the builder's terms).
pub open spec fn shape_bounds<T: Timestamp>(b: Builder<T>) -> bool {
    let shape = builder_shape(b);
    &&& shape_nonneg(shape)
    &&& num_locations(shape) <= usize::MAX
    &&& shape.len() <= usize::MAX
    &&& num_locations(shape) > 0
}

/// The builder's graph is well-formed for a lawful timestamp type (`lemma_laws_dataflow` from
/// the `laws_hold` hypothesis, plus no self-summaries: an input is never an output).
pub proof fn lemma_builder_dataflow_wf<T: Timestamp>(b: Builder<T>)
    requires laws_hold::<T>(), shape_bounds(b),
    ensures builder_dataflow(b).wf(),
{
    let g = builder_dataflow(b);
    reveal(laws_hold);
    assert(g.po.wf()) by {
        assert forall|a: T| #[trigger] (g.po.le)(a, a) by {}
    }
    reveal(Summaries::order_law);
    reveal(Summaries::zero_le_law);
    reveal(Summaries::plus_mono_law);
    reveal(Summaries::monoid_law);
    assert(g.sm.po().wf()) by {
        assert forall|a: T::Summary| #[trigger] (g.sm.po().le)(a, a) by {}
    }
    assert(g.sm.order_law());
    assert(g.sm.zero_le_law());
    assert forall|s1: T::Summary, s2: T::Summary, s3: T::Summary, s4: T::Summary|
        #[trigger] (g.sm.le)(s1, s2) && #[trigger] (g.sm.le)(s3, s4) implies (g.sm.le)((g.sm.plus)(s1, s3), (g.sm.plus)(s2, s4)) by {
        assert(s1.spec_followed_by(&s3).spec_less_equal(&s2.spec_followed_by(&s4)));
    }
    assert(g.sm.plus_mono_law());
    assert(g.sm.monoid_law());
    reveal(Dataflow::results_in_zero_law);
    reveal(Dataflow::results_in_mono_law);
    reveal(Dataflow::results_in_compose_law);
    assert forall|t1: T, t2: T, s1: T::Summary, s2: T::Summary|
        #[trigger] (g.po.le)(t1, t2) && #[trigger] (g.sm.le)(s1, s2) implies (g.po.le)((g.results_in)(t1, s1), (g.results_in)(t2, s2)) by {
        assert(s1.spec_results_in(t1).spec_less_equal(&s2.spec_results_in(t2)));
    }
    reveal(Dataflow::no_self_edge_law);
    assert forall|l: int| #[trigger] (g.summary)(l, l) =~= Set::<T::Summary>::empty() by {
        let loc = loc_of_index(builder_shape(b), l);
        match loc.port {
            Port::Target(p) => {},
            Port::Source(o) => {},
        }
    }
}

/// A path read from its first edge: it starts at `l1`, and the rest is a path from the edge's end.
pub proof fn lemma_path_first<T, S>(g: Dataflow<T, S>, l1: int, l3: int, xs: Seq<Edge<S>>)
    requires g.wf(), path(g, l1, l3, xs), xs.len() > 0,
    ensures
        xs[0].from == l1, g.loc_ok(xs[0].to), g.summary(xs[0].from, xs[0].to).contains(xs[0].lbl),
        path(g, xs[0].to, l3, xs.drop_first()),
        path_sum(g, xs) == g.sm.plus(xs[0].lbl, path_sum(g, xs.drop_first())),
    decreases xs.len(),
{
    let e = xs[0];
    if xs.len() == 1 {
        assert(xs.last() == e);
        assert(xs.drop_last() =~= Seq::<Edge<S>>::empty());
        assert(path(g, l1, e.from, Seq::<Edge<S>>::empty()));
        assert(xs.drop_first() =~= Seq::<Edge<S>>::empty());
        lemma_plus_zero(g.sm, e.lbl);
    } else {
        let last = xs.last();
        let ys = xs.drop_last();
        assert(path(g, l1, last.from, ys));
        lemma_path_first(g, l1, last.from, ys);
        assert(ys[0] == e);
        lemma_path_push(g, e.to, last.from, ys.drop_first(), last);
        assert(ys.drop_first().push(last) =~= xs.drop_first());
        lemma_plus_assoc(g.sm, e.lbl, path_sum(g, ys.drop_first()), last.lbl);
    }
}

/// One edge in front of a path sum is a path sum.
pub proof fn lemma_is_path_sum_step<T, S>(g: Dataflow<T, S>, l1: int, l2: int, l3: int, lbl: S, s: S)
    requires g.wf(), g.loc_ok(l1), g.loc_ok(l2), g.summary(l1, l2).contains(lbl), is_path_sum(g, l2, l3, s),
    ensures is_path_sum(g, l1, l3, g.sm.plus(lbl, s)),
{
    let e = Edge { from: l1, lbl, to: l2 };
    lemma_path_empty(g, l1);
    lemma_path_push(g, l1, l1, Seq::<Edge<S>>::empty(), e);
    lemma_plus_zero(g.sm, lbl);
    assert(path_sum(g, Seq::<Edge<S>>::empty().push(e)) == lbl);
    assert(is_path_sum(g, l1, l2, lbl));
    crate::protocol::Timely::graph::lemma_is_path_sum_trans(g, l1, l2, l3, lbl, s);
}

/// An element of an input's connectivity entry is among the summaries recorded for its output.
pub proof fn lemma_conn_summaries_mem<S>(entries: Seq<(usize, Antichain<S>)>, j: int, k: int)
    requires 0 <= j < entries.len(), 0 <= k < entries[j].1@.len(),
    ensures conn_summaries(entries, entries[j].0 as int).contains(entries[j].1@[k]),
    decreases entries.len(),
{
    if j == entries.len() - 1 {
        assert(entries.last() == entries[j]);
        assert(entries[j].1@.to_set().contains(entries[j].1@[k]));
    } else {
        lemma_conn_summaries_mem(entries.drop_last(), j, k);
        assert(entries.drop_last()[j] == entries[j]);
    }
}

/// A recorded summary of `(n, p)` to output `q` is an edge of the graph from the input `(n, p)` to
/// the output `(n, q)`.
pub proof fn lemma_internal_in_graph<T: Timestamp>(b: Builder<T>, n: int, p: int, q: int, op: T::Summary)
    requires
        shape_bounds(b), 0 <= n < builder_shape(b).len(), 0 <= p < builder_shape(b)[n].0, 0 <= q < builder_shape(b)[n].1,
        conn_summaries(b.nodes@[n]@[p].spec_entries(), q).contains(op),
    ensures ({
        let g = builder_dataflow(b);
        let shape = builder_shape(b);
        let l1 = Location { node: n as usize, port: Port::Target(p as usize) };
        let l2 = Location { node: n as usize, port: Port::Source(q as usize) };
        &&& g.loc_ok(loc_index(shape, l1)) && g.loc_ok(loc_index(shape, l2))
        &&& g.summary(loc_index(shape, l1), loc_index(shape, l2)).contains(op)
    }),
{
    let shape = builder_shape(b);
    let l1 = Location { node: n as usize, port: Port::Target(p as usize) };
    let l2 = Location { node: n as usize, port: Port::Source(q as usize) };
    lemma_loc_index_inverse(shape, l1);
    lemma_loc_index_inverse(shape, l2);
}

/// An edge of the builder from output `(n, q)` to target `t` is a zero-summary edge of the graph.
pub proof fn lemma_edge_in_graph<T: Timestamp>(b: Builder<T>, n: int, q: int, k: int)
    requires
        shape_bounds(b), edges_ok(b), 0 <= n < builder_shape(b).len(), 0 <= q < builder_shape(b)[n].1, 0 <= k < b.edges@[n]@[q]@.len(),
    ensures ({
        let g = builder_dataflow(b);
        let shape = builder_shape(b);
        let t = b.edges@[n]@[q]@[k];
        let l1 = Location { node: n as usize, port: Port::Source(q as usize) };
        let l2 = Location { node: t.node, port: Port::Target(t.port) };
        &&& g.loc_ok(loc_index(shape, l1)) && g.loc_ok(loc_index(shape, l2))
        &&& g.summary(loc_index(shape, l1), loc_index(shape, l2)).contains(T::Summary::spec_zero())
    }),
{
    let shape = builder_shape(b);
    let t = b.edges@[n]@[q]@[k];
    let l1 = Location { node: n as usize, port: Port::Source(q as usize) };
    let l2 = Location { node: t.node, port: Port::Target(t.port) };
    lemma_loc_index_inverse(shape, l1);
    lemma_loc_index_inverse(shape, l2);
    assert(b.edges@[n]@[q]@.contains(t));
}

// -------------------------------------------------------------------------------------------
// Completeness from closure
// -------------------------------------------------------------------------------------------

/// The closure facts a domination relation `dom(location, output, summary)` has to satisfy for
/// every path's summary to be dominated: upward closed in the summary; the output seeds (zero at
/// the source of every edge into an output); closed backwards along edges (target to its source)
/// and through operators (output to each input, composing the recorded summary in front). Node 0
/// has no internal connectivity.
pub open spec fn closure_ok<T: Timestamp>(b: Builder<T>, dom: spec_fn(Location, int, T::Summary) -> bool) -> bool {
    let shape = builder_shape(b);
    &&& forall|l: Location, o: int, s: T::Summary, s2: T::Summary| #[trigger] dom(l, o, s) && #[trigger] s.spec_less_equal(&s2) ==> dom(l, o, s2)
    &&& forall|n: int, q: int, k: int| 0 <= n < shape.len() && 0 <= q < shape[n].1 && 0 <= k < b.edges@[n]@[q]@.len() && (#[trigger] b.edges@[n]@[q]@[k]).node == 0
        ==> dom(Location { node: n as usize, port: Port::Source(q as usize) }, b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero())
    &&& forall|n: int, q: int, k: int, o: int, s: T::Summary| 0 <= n < shape.len() && 0 <= q < shape[n].1 && 0 <= k < b.edges@[n]@[q]@.len() && (#[trigger] b.edges@[n]@[q]@[k]).node >= 1
        && #[trigger] dom(Location { node: b.edges@[n]@[q]@[k].node, port: Port::Target(b.edges@[n]@[q]@[k].port) }, o, s)
        ==> dom(Location { node: n as usize, port: Port::Source(q as usize) }, o, s)
    &&& forall|n: int, p: int, q: int, op: T::Summary, o: int, s: T::Summary| 1 <= n < shape.len() && 0 <= p < shape[n].0 && 0 <= q < shape[n].1
        && #[trigger] conn_summaries(b.nodes@[n]@[p].spec_entries(), q).contains(op)
        && #[trigger] dom(Location { node: n as usize, port: Port::Source(q as usize) }, o, s)
        ==> dom(Location { node: n as usize, port: Port::Target(p as usize) }, o, op.spec_followed_by(&s))
    &&& forall|p: int| 0 <= p < shape[0].0 ==> (#[trigger] b.nodes@[0]@[p]).spec_entries().len() == 0
}

/// Under `closure_ok`, every path from an internal location to an output has its summary dominated.
pub proof fn lemma_complete_from_closure<T: Timestamp>(b: Builder<T>, dom: spec_fn(Location, int, T::Summary) -> bool, l: Location, o: int, xs: Seq<Edge<T::Summary>>)
    requires
        laws_hold::<T>(), shape_bounds(b), edges_ok(b), b.wf(), closure_ok(b, dom),
        Tracker::<T>::loc_ok(builder_shape(b), l), l.node >= 1, 0 <= o < builder_shape(b)[0].0,
        path(builder_dataflow(b), loc_index(builder_shape(b), l), loc_index(builder_shape(b), output_loc(o)), xs),
    ensures dom(l, o, path_sum(builder_dataflow(b), xs)),
    decreases xs.len(),
{
    let g = builder_dataflow(b);
    let shape = builder_shape(b);
    lemma_builder_dataflow_wf(b);
    reveal(laws_hold);
    let out = output_loc(o);
    lemma_loc_index_inverse(shape, l);
    lemma_loc_index_inverse(shape, out);
    if xs.len() == 0 {
        // the empty path: `l` would be the output itself, a node-0 location
        assert(loc_index(shape, l) == loc_index(shape, out));
        assert(l == out);
        assert(false);
    } else {
        lemma_path_first(g, loc_index(shape, l), loc_index(shape, out), xs);
        let e = xs[0];
        let rest = xs.drop_first();
        let l2 = loc_of_index(shape, e.to);
        lemma_index_loc_inverse(shape, e.to);
        assert(loc_of_index(shape, e.from) == l);
        // the edge's label is one of the builder's summaries between `l` and `l2`
        assert(g.summary(e.from, e.to) == builder_summary(b, l, l2));
        assert(builder_summary(b, l, l2).contains(e.lbl));
        match (l.port, l2.port) {
            (Port::Source(q), Port::Target(p2)) => {
                let n = l.node as int;
                assert(b.edges@[n]@[q as int]@.contains(Target { node: l2.node, port: p2 }));
                let k = choose|k: int| 0 <= k < b.edges@[n]@[q as int]@.len() && b.edges@[n]@[q as int]@[k] == Target { node: l2.node, port: p2 };
                assert(e.lbl == T::Summary::spec_zero());
                if l2.node == 0 {
                    // nothing leaves a node-0 input: the rest is empty and `l2` is the output
                    if rest.len() > 0 {
                        lemma_path_first(g, e.to, loc_index(shape, out), rest);
                        let l3 = loc_of_index(shape, rest[0].to);
                        lemma_index_loc_inverse(shape, rest[0].to);
                        assert(g.summary(rest[0].from, rest[0].to) == builder_summary(b, l2, l3));
                        match (l2.port, l3.port) {
                            (Port::Target(pp), Port::Source(oo)) => {
                                assert(conn_summaries(b.nodes@[0]@[pp as int].spec_entries(), oo as int) =~= Set::<T::Summary>::empty()) by {
                                    assert(b.nodes@[0]@[pp as int].spec_entries() =~= Seq::<(usize, Antichain<T::Summary>)>::empty());
                                }
                                assert(false);
                            }
                            _ => { assert(false); }
                        }
                    }
                    assert(e.to == loc_index(shape, out));
                    assert(l2 == out);
                    assert(p2 as int == o);
                    assert(dom(l, o, T::Summary::spec_zero()));
                    assert(rest =~= Seq::<Edge<T::Summary>>::empty());
                    lemma_plus_zero(g.sm, T::Summary::spec_zero());
                    assert(path_sum(g, xs) == T::Summary::spec_zero());
                } else {
                    lemma_complete_from_closure(b, dom, l2, o, rest);
                    assert(dom(l, o, path_sum(g, rest)));
                    lemma_plus_zero(g.sm, path_sum(g, rest));
                    assert(path_sum(g, xs) == path_sum(g, rest));
                }
            }
            (Port::Target(p), Port::Source(q)) => {
                let n = l.node as int;
                assert(l2.node == l.node);
                lemma_complete_from_closure(b, dom, l2, o, rest);
                let src = Location { node: n as usize, port: Port::Source(q as usize) };
                let tgt = Location { node: n as usize, port: Port::Target(p as usize) };
                assert(l2 == src);
                assert(l == tgt);
                assert(dom(src, o, path_sum(g, rest)));
                assert(conn_summaries(b.nodes@[n]@[p as int].spec_entries(), q as int).contains(e.lbl));
                assert(dom(tgt, o, e.lbl.spec_followed_by(&path_sum(g, rest))));
                assert(path_sum(g, xs) == e.lbl.spec_followed_by(&path_sum(g, rest)));
            }
            _ => { assert(false); }
        }
    }
}


// -------------------------------------------------------------------------------------------
// Soundness bookkeeping for `summarize_outputs`
// -------------------------------------------------------------------------------------------

/// `s` is the summary of a path from `l` to output `o` (and both are locations of the graph).
pub open spec fn sum_ok<T: Timestamp>(b: Builder<T>, l: Location, o: int, s: T::Summary) -> bool {
    let shape = builder_shape(b);
    &&& Tracker::<T>::loc_ok(shape, l)
    &&& 0 <= o < shape[0].0
    &&& is_path_sum(builder_dataflow(b), loc_index(shape, l), loc_index(shape, output_loc(o)), s)
}

/// What `summarize_outputs` requires of the builder, restated in every loop invariant (loop isolation).
pub open spec fn builder_pre<T: Timestamp>(b: Builder<T>) -> bool {
    &&& b.wf()
    &&& shape_bounds(b)
    &&& edges_ok(b)
}

/// The location and output of a triple are in range (what the code's indexing needs, laws or not).
pub open spec fn loc_part<T: Timestamp>(b: Builder<T>, l: Location, o: int) -> bool {
    let shape = builder_shape(b);
    &&& Tracker::<T>::loc_ok(shape, l)
    &&& 0 <= o < shape[0].0
}

pub open spec fn todo_locs<T: Timestamp>(b: Builder<T>, td: Seq<(Location, usize, T::Summary)>) -> bool {
    forall|i: int| 0 <= i < td.len() ==> loc_part(b, (#[trigger] td[i]).0, td[i].1 as int)
}

pub open spec fn props_locs<T: Timestamp>(b: Builder<T>, ps: Seq<((Location, usize), T::Summary)>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> loc_part(b, (#[trigger] ps[i]).0.0, ps[i].0.1 as int)
}

/// The summary order is reflexive and transitive under the laws (`order_po` for `Antichain`'s contracts).
pub proof fn lemma_order_po_summary<T: Timestamp>()
    requires laws_hold::<T>(),
    ensures order_po::<T::Summary>(),
{
    reveal(laws_hold);
    reveal(order_po);
}

/// Soundness and ranges survive a permutation of the proposals.
pub proof fn lemma_props_perm<T: Timestamp>(b: Builder<T>, a: Seq<((Location, usize), T::Summary)>, c: Seq<((Location, usize), T::Summary)>, laws: bool)
    requires c.to_multiset() == a.to_multiset(), props_locs(b, a), laws ==> props_ok(b, a),
    ensures props_locs(b, c), laws ==> props_ok(b, c),
{
    assert forall|i: int| 0 <= i < c.len() implies loc_part(b, (#[trigger] c[i]).0.0, c[i].0.1 as int) && (laws ==> sum_ok(b, c[i].0.0, c[i].0.1 as int, c[i].1)) by {
        vstd::seq_lib::to_multiset_contains(c, c[i]);
        vstd::seq_lib::to_multiset_contains(a, c[i]);
        assert(c.contains(c[i]));
        assert(a.contains(c[i]));
        let ia = choose|ia: int| 0 <= ia < a.len() && a[ia] == c[i];
        assert(loc_part(b, a[ia].0.0, a[ia].0.1 as int));
        if laws { assert(sum_ok(b, a[ia].0.0, a[ia].0.1 as int, a[ia].1)); }
    }
}

pub open spec fn todo_ok<T: Timestamp>(b: Builder<T>, td: Seq<(Location, usize, T::Summary)>) -> bool {
    forall|i: int| 0 <= i < td.len() ==> sum_ok(b, (#[trigger] td[i]).0, td[i].1 as int, td[i].2)
}

pub open spec fn props_ok<T: Timestamp>(b: Builder<T>, ps: Seq<((Location, usize), T::Summary)>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> sum_ok(b, (#[trigger] ps[i]).0.0, ps[i].0.1 as int, ps[i].1)
}

/// Every element of every accumulated antichain is sound.
pub open spec fn acc_ok<T: Timestamp>(b: Builder<T>, acc: Seq<((Location, usize), Antichain<T::Summary>)>) -> bool {
    forall|i: int, k: int| 0 <= i < acc.len() && 0 <= k < acc[i].1@.len() ==> sum_ok(b, acc[i].0.0, acc[i].0.1 as int, #[trigger] acc[i].1@[k])
}

pub open spec fn rows_ok<T: Timestamp>(b: Builder<T>, rows: Seq<(Location, PortConnectivityBuilder<T::Summary>)>) -> bool {
    forall|i: int, j: int, k: int| 0 <= i < rows.len() && 0 <= j < rows[i].1.spec_entries().len() && 0 <= k < rows[i].1.spec_entries()[j].1@.len()
        ==> sum_ok(b, rows[i].0, rows[i].1.spec_entries()[j].0 as int, #[trigger] rows[i].1.spec_entries()[j].1@[k])
}

/// A reverse edge as `summarize_outputs` lists it: `(target, source)` for an edge of the builder.
pub open spec fn rev_ok<T: Timestamp>(b: Builder<T>, e: (Location, Location)) -> bool {
    match (e.0.port, e.1.port) {
        (Port::Target(p), Port::Source(q)) =>
            e.1.node < b.edges@.len() && q < b.edges@[e.1.node as int]@.len()
            && b.edges@[e.1.node as int]@[q as int]@.contains(Target { node: e.0.node, port: p }),
        _ => false,
    }
}

/// Soundness survives a permutation of the accumulated entries, and the addition of sound ones.
pub proof fn lemma_acc_ok_add<T: Timestamp>(b: Builder<T>, a: Seq<((Location, usize), Antichain<T::Summary>)>, f: Seq<((Location, usize), Antichain<T::Summary>)>, c: Seq<((Location, usize), Antichain<T::Summary>)>)
    requires acc_ok(b, a), acc_ok(b, f), c.to_multiset() == a.to_multiset().add(f.to_multiset()),
    ensures acc_ok(b, c),
{
    broadcast use vstd::multiset::group_multiset_axioms;
    assert forall|i: int, k: int| 0 <= i < c.len() && 0 <= k < c[i].1@.len() implies sum_ok(b, c[i].0.0, c[i].0.1 as int, #[trigger] c[i].1@[k]) by {
        vstd::seq_lib::to_multiset_contains(c, c[i]);
        vstd::seq_lib::to_multiset_contains(a, c[i]);
        vstd::seq_lib::to_multiset_contains(f, c[i]);
        assert(c.contains(c[i]));
        if a.contains(c[i]) {
            let ia = choose|ia: int| 0 <= ia < a.len() && a[ia] == c[i];
            assert(sum_ok(b, a[ia].0.0, a[ia].0.1 as int, a[ia].1@[k]));
        } else {
            assert(f.contains(c[i]));
            let ifr = choose|ifr: int| 0 <= ifr < f.len() && f[ifr] == c[i];
            assert(sum_ok(b, f[ifr].0.0, f[ifr].0.1 as int, f[ifr].1@[k]));
        }
    }
}

pub proof fn lemma_acc_ok_perm<T: Timestamp>(b: Builder<T>, a: Seq<((Location, usize), Antichain<T::Summary>)>, c: Seq<((Location, usize), Antichain<T::Summary>)>)
    requires acc_ok(b, a), c.to_multiset() == a.to_multiset(),
    ensures acc_ok(b, c),
{
    assert forall|i: int, k: int| 0 <= i < c.len() && 0 <= k < c[i].1@.len() implies sum_ok(b, c[i].0.0, c[i].0.1 as int, #[trigger] c[i].1@[k]) by {
        vstd::seq_lib::to_multiset_contains(c, c[i]);
        vstd::seq_lib::to_multiset_contains(a, c[i]);
        assert(c.contains(c[i]));
        assert(a.contains(c[i]));
        let ia = choose|ia: int| 0 <= ia < a.len() && a[ia] == c[i];
        assert(sum_ok(b, a[ia].0.0, a[ia].0.1 as int, a[ia].1@[k]));
    }
}

/// Freezing sound rows gives a sound table.
pub proof fn lemma_table_sound_from_rows<T: Timestamp>(b: Builder<T>, rows: Seq<(Location, PortConnectivityBuilder<T::Summary>)>, tbl: OutTable<T::Summary>)
    requires
        rows_ok(b, rows), tbl.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] tbl[i]).0 == rows[i].0 && conn_refines(rows[i].1.spec_entries(), tbl[i].1.spec_entries()),
    ensures table_sound(b, tbl),
{
    assert forall|i: int, j: int, k: int| #![trigger tbl[i].1.spec_entries()[j].1@[k]]
        0 <= i < tbl.len() && 0 <= j < tbl[i].1.spec_entries().len() && 0 <= k < tbl[i].1.spec_entries()[j].1@.len()
        implies is_path_sum(builder_dataflow(b), loc_index(builder_shape(b), tbl[i].0), loc_index(builder_shape(b), output_loc(tbl[i].1.spec_entries()[j].0 as int)), tbl[i].1.spec_entries()[j].1@[k]) by {
        let e = tbl[i].1.spec_entries();
        let r = rows[i].1.spec_entries();
        assert(listed(r, e[j].0, e[j].1@[k]));
        let (i2, m2) = choose|i2: int, m2: int| 0 <= i2 < r.len() && 0 <= m2 < r[i2].1@.len() && r[i2].0 == e[j].0 && #[trigger] r[i2].1@[m2] == e[j].1@[k];
        assert(sum_ok(b, rows[i].0, r[i2].0 as int, r[i2].1@[m2]));
    }
}

} // verus!
