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
use crate::ports::timely::progress::frontier::{Antichain, order_po, dom_in};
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

/// Completeness: every path from a location that is not a scope output (a child's port, or
/// [D7] a scope input) to output `o` has its summary dominated by a summary listed for
/// `(location, o)`.
pub open spec fn table_complete<T: Timestamp>(b: Builder<T>, tbl: OutTable<T::Summary>) -> bool {
    let g = builder_dataflow(b);
    let shape = builder_shape(b);
    forall|l: Location, o: int, s: T::Summary| #![trigger is_path_sum(g, loc_index(shape, l), loc_index(shape, output_loc(o)), s)]
        Tracker::<T>::loc_ok(shape, l) && (l.node >= 1 || (l.port is Source)) && 0 <= o < shape[0].0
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
}

/// The builder's graph is well-formed for a lawful timestamp type (`lemma_laws_dataflow` from
/// the `laws_hold` hypothesis, plus no self-summaries: an input is never an output).
/// [D7] At a location of the graph (so the graph has one: an empty dataflow has none, and
/// `summarize_outputs` runs on it too).
pub proof fn lemma_builder_dataflow_wf_at<T: Timestamp>(b: Builder<T>, l: Location)
    requires laws_hold::<T>(), shape_bounds(b), Tracker::<T>::loc_ok(builder_shape(b), l),
    ensures builder_dataflow(b).wf(),
{
    lemma_loc_index_inverse(builder_shape(b), l);
    lemma_builder_dataflow_wf(b);
}

pub proof fn lemma_builder_dataflow_wf<T: Timestamp>(b: Builder<T>)
    requires laws_hold::<T>(), shape_bounds(b), num_locations(builder_shape(b)) > 0,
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
    &&& node0_blank(b)
}

/// Under `closure_ok`, every path from a location that is not a scope output to an output has its
/// summary dominated.
pub proof fn lemma_complete_from_closure<T: Timestamp>(b: Builder<T>, dom: spec_fn(Location, int, T::Summary) -> bool, l: Location, o: int, xs: Seq<Edge<T::Summary>>)
    requires
        laws_hold::<T>(), shape_bounds(b), edges_ok(b), b.wf(), closure_ok(b, dom),
        Tracker::<T>::loc_ok(builder_shape(b), l), l.node >= 1 || (l.port is Source), 0 <= o < builder_shape(b)[0].0,
        path(builder_dataflow(b), loc_index(builder_shape(b), l), loc_index(builder_shape(b), output_loc(o)), xs),
    ensures dom(l, o, path_sum(builder_dataflow(b), xs)),
    decreases xs.len(),
{
    let g = builder_dataflow(b);
    let shape = builder_shape(b);
    lemma_builder_dataflow_wf_at(b, l);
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
                // [D7] a target here is a child's (node 0's targets are the outputs, and node 0 is blank)
                assert(n >= 1);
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

// -------------------------------------------------------------------------------------------
// Completeness bookkeeping for `summarize_outputs`
// -------------------------------------------------------------------------------------------
//
// The algorithm is a backward closure. A triple `(l, o, s)` ("`l` reaches output `o` along `s`")
// is *expanded* once every one-step predecessor of `l` has been proposed: the source of every
// edge into `l` with the same `s` (for an input), or every input of `l`'s operator with its
// recorded summary composed in front (for an output). The round structure keeps every
// accumulated triple expanded into the accumulated antichains, expanded into this round's
// proposals, or on the `todo` list, and the output seeds likewise. With `todo` empty the
// accumulated antichains satisfy `closure_ok`, and `lemma_complete_from_closure` finishes.

pub type Acc<S> = Seq<((Location, usize), Antichain<S>)>;
pub type Props<S> = Seq<((Location, usize), S)>;
pub type Todo<S> = Seq<(Location, usize, S)>;

/// Node 0 (the scope itself) has no internal connectivity (what `Subgraph::build` gives it; the
/// last clause of `closure_ok`).
pub open spec fn node0_blank<T: Timestamp>(b: Builder<T>) -> bool {
    forall|p: int| 0 <= p < builder_shape(b)[0].0 ==> (#[trigger] b.nodes@[0]@[p]).spec_entries().len() == 0
}

/// Some accumulated summary for `(l, o)` is at or below `s`.
pub open spec fn acc_dom<S: PartialOrder>(acc: Acc<S>, l: Location, o: int, s: S) -> bool {
    exists|i: int, k: int| 0 <= i < acc.len() && acc[i].0.0 == l && acc[i].0.1 == o && 0 <= k < acc[i].1@.len() && (#[trigger] acc[i].1@[k]).spec_less_equal(&s)
}

/// Some proposal for `(l, o)` is at or below `s`.
pub open spec fn props_dom<S: PartialOrder>(ps: Props<S>, l: Location, o: int, s: S) -> bool {
    exists|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).0.0 == l && ps[j].0.1 == o && ps[j].1.spec_less_equal(&s)
}

/// `(l, o, s)` is on the `todo` list.
pub open spec fn todo_has<S>(td: Todo<S>, l: Location, o: int, s: S) -> bool {
    exists|i: int| 0 <= i < td.len() && (#[trigger] td[i]).0 == l && td[i].1 == o && td[i].2 == s
}

/// `s` is an element of the antichain accumulated for `key`.
pub open spec fn elem_in<S>(acc: Acc<S>, key: (Location, usize), s: S) -> bool {
    exists|i: int, k: int| 0 <= i < acc.len() && acc[i].0 == key && 0 <= k < acc[i].1@.len() && #[trigger] acc[i].1@[k] == s
}

pub open spec fn dom_of_acc<S: PartialOrder>(acc: Acc<S>) -> spec_fn(Location, int, S) -> bool {
    |l: Location, o: int, s: S| acc_dom(acc, l, o, s)
}

pub open spec fn dom_of_props<S: PartialOrder>(ps: Props<S>) -> spec_fn(Location, int, S) -> bool {
    |l: Location, o: int, s: S| props_dom(ps, l, o, s)
}

pub open spec fn no_props<S>() -> Props<S> { Seq::empty() }

pub open spec fn no_todo<S>() -> Todo<S> { Seq::empty() }

/// `a` is a prefix of `b` (lists only grow by `push`).
pub open spec fn prefix_of<A>(a: Seq<A>, b: Seq<A>) -> bool {
    a.len() <= b.len() && forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] == b[i]
}

/// `(l, o, s)` has been walked back one step into `dom`: the source of every edge into `l` (for
/// an input), or every input of `l`'s operator with its recorded summary composed in front (for
/// an output).
pub open spec fn expanded<T: Timestamp>(b: Builder<T>, dom: spec_fn(Location, int, T::Summary) -> bool, l: Location, o: int, s: T::Summary) -> bool {
    let shape = builder_shape(b);
    match l.port {
        Port::Target(p) => forall|n: int, q: int, k: int| 0 <= n < shape.len() && 0 <= q < shape[n].1 && 0 <= k < b.edges@[n]@[q]@.len()
            && (#[trigger] b.edges@[n]@[q]@[k]) == (Target { node: l.node, port: p })
            ==> dom(Location { node: n as usize, port: Port::Source(q as usize) }, o, s),
        Port::Source(q) => forall|p: int, op: T::Summary| 0 <= p < shape[l.node as int].0
            && #[trigger] conn_summaries(b.nodes@[l.node as int]@[p].spec_entries(), q as int).contains(op)
            ==> dom(Location { node: l.node, port: Port::Target(p as usize) }, o, op.spec_followed_by(&s)),
    }
}

/// Every accumulated triple is expanded into the accumulated antichains, expanded into the
/// proposals, or on `todo`.
pub open spec fn acc_closed<T: Timestamp>(b: Builder<T>, acc: Acc<T::Summary>, ps: Props<T::Summary>, td: Todo<T::Summary>) -> bool {
    forall|i: int, k: int| 0 <= i < acc.len() && 0 <= k < acc[i].1@.len() ==>
        expanded(b, dom_of_acc(acc), acc[i].0.0, acc[i].0.1 as int, #[trigger] acc[i].1@[k])
        || expanded(b, dom_of_props(ps), acc[i].0.0, acc[i].0.1 as int, acc[i].1@[k])
        || todo_has(td, acc[i].0.0, acc[i].0.1 as int, acc[i].1@[k])
}

/// The source of every edge into an output is accumulated or proposed with zero, or the output's
/// seed is on `todo`.
pub open spec fn seeds_closed<T: Timestamp>(b: Builder<T>, acc: Acc<T::Summary>, ps: Props<T::Summary>, td: Todo<T::Summary>) -> bool {
    let shape = builder_shape(b);
    forall|n: int, q: int, k: int| 0 <= n < shape.len() && 0 <= q < shape[n].1 && 0 <= k < b.edges@[n]@[q]@.len() && (#[trigger] b.edges@[n]@[q]@[k]).node == 0
        ==> acc_dom(acc, Location { node: n as usize, port: Port::Source(q as usize) }, b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero())
         || props_dom(ps, Location { node: n as usize, port: Port::Source(q as usize) }, b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero())
         || todo_has(td, output_loc(b.edges@[n]@[q]@[k].port as int), b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero())
}

/// The reverse-edge list has an entry for every edge.
pub open spec fn rev_complete<T: Timestamp>(b: Builder<T>, rev: Seq<(Location, Location)>) -> bool {
    let shape = builder_shape(b);
    forall|n: int, q: int, k: int| 0 <= n < shape.len() && 0 <= q < shape[n].1 && 0 <= k < b.edges@[n]@[q]@.len()
        ==> rev.contains(#[trigger] rev_entry(b, n, q, k))
}

// [P-1] The two reverse indexes `summarize_outputs` reads, as arrays indexed by location
// (`src_of[n][p]`: the source of the edge into `Target(n, p)`; `rev_conn[n][q]`: the `(input,
// entry)` pairs of node `n`'s connectivity that name output `q`), in place of the original's two
// sorted vectors searched by `binary_search_by_key` / `partition_point`.

/// `src_of` has a slot per input of every node.
pub open spec fn src_shape<T: Timestamp>(b: Builder<T>, s: Seq<Vec<Option<Location>>>) -> bool {
    &&& s.len() == b.nodes@.len()
    &&& forall|n: int| 0 <= n < s.len() ==> (#[trigger] s[n])@.len() == b.nodes@[n]@.len()
}

/// Every source recorded in `src_of` is an edge's source.
pub open spec fn src_sound<T: Timestamp>(b: Builder<T>, s: Seq<Vec<Option<Location>>>) -> bool {
    forall|n: int, p: int| 0 <= n < s.len() && 0 <= p < s[n]@.len() && (#[trigger] s[n]@[p]) is Some
        ==> rev_ok(b, (Location { node: n as usize, port: Port::Target(p as usize) }, s[n]@[p].unwrap()))
}

/// The edges before `(node, output, kk)` in the builder's walk order have a recorded source.
pub open spec fn src_prefix<T: Timestamp>(b: Builder<T>, s: Seq<Vec<Option<Location>>>, node: int, output: int, kk: int) -> bool {
    forall|n: int, q: int, k: int| 0 <= n < b.edges@.len() && 0 <= q < b.edges@[n]@.len() && 0 <= k < b.edges@[n]@[q]@.len()
        && (n < node || (n == node && q < output) || (n == node && q == output && k < kk))
        ==> s[(#[trigger] b.edges@[n]@[q]@[k]).node as int]@[b.edges@[n]@[q]@[k].port as int] is Some
}

/// Every edge's target has a recorded source.
pub open spec fn src_complete<T: Timestamp>(b: Builder<T>, s: Seq<Vec<Option<Location>>>) -> bool {
    forall|n: int, q: int, k: int| 0 <= n < b.edges@.len() && 0 <= q < b.edges@[n]@.len() && 0 <= k < b.edges@[n]@[q]@.len()
        ==> s[(#[trigger] b.edges@[n]@[q]@[k]).node as int]@[b.edges@[n]@[q]@[k].port as int] is Some
}

/// `rev_conn` has a list per output of every node.
pub open spec fn rc_shape<T: Timestamp>(b: Builder<T>, rc: Seq<Vec<Vec<(usize, usize)>>>, upto: int) -> bool {
    &&& rc.len() == upto
    &&& forall|n: int| 0 <= n < upto ==> (#[trigger] rc[n])@.len() == b.edges@[n]@.len()
}

/// Every pair listed for `(n, q)` is an entry of node `n`'s connectivity naming output `q`.
pub open spec fn row_sound<T: Timestamp>(b: Builder<T>, n: int, row: Seq<Vec<(usize, usize)>>) -> bool {
    forall|q: int, i: int| 0 <= q < row.len() && 0 <= i < row[q]@.len() ==> {
        let pj = #[trigger] row[q]@[i];
        &&& (pj.0 as int) < b.nodes@[n]@.len()
        &&& (pj.1 as int) < b.nodes@[n]@[pj.0 as int].spec_entries().len()
        &&& b.nodes@[n]@[pj.0 as int].spec_entries()[pj.1 as int].0 == q
    }
}

/// The pair `(p, j)` is in the list (compared as integers).
pub open spec fn pair_listed(l: Seq<(usize, usize)>, p: int, j: int) -> bool {
    exists|i: int| 0 <= i < l.len() && (#[trigger] l[i]).0 as int == p && l[i].1 as int == j
}

/// The entries before `(pp, jj)` of node `n`'s connectivity are listed under their output.
pub open spec fn row_complete<T: Timestamp>(b: Builder<T>, n: int, row: Seq<Vec<(usize, usize)>>, pp: int, jj: int) -> bool {
    forall|p: int, j: int| 0 <= p < b.nodes@[n]@.len() && 0 <= j < b.nodes@[n]@[p].spec_entries().len() && (p < pp || (p == pp && j < jj))
        ==> pair_listed(row[(#[trigger] b.nodes@[n]@[p].spec_entries()[j]).0 as int]@, p, j)
}

/// Every node below `upto` has its full reverse index.
pub open spec fn rc_ok<T: Timestamp>(b: Builder<T>, rc: Seq<Vec<Vec<(usize, usize)>>>, upto: int) -> bool {
    &&& rc_shape(b, rc, upto)
    &&& forall|n: int| 0 <= n < upto ==> row_sound(b, n, (#[trigger] rc[n])@)
    &&& forall|n: int| 0 <= n < upto ==> row_complete(b, n, (#[trigger] rc[n])@, b.nodes@[n]@.len() as int, 0)
}

/// The pairs `list[..i]` have been walked: each element of each listed entry's antichain is proposed.
pub open spec fn list_walked<T: Timestamp>(b: Builder<T>, ps: Props<T::Summary>, n: int, list: Seq<(usize, usize)>, o: int, s: T::Summary, i: int) -> bool {
    forall|i2: int, m: int| 0 <= i2 < i && 0 <= m < b.nodes@[n]@[list[i2].0 as int].spec_entries()[list[i2].1 as int].1@.len()
        ==> props_dom(ps, Location { node: n as usize, port: Port::Target(list[i2].0) }, o,
            (#[trigger] b.nodes@[n]@[list[i2].0 as int].spec_entries()[list[i2].1 as int].1@[m]).spec_followed_by(&s))
}

/// Every triple of `a1` is dominated in `a2`.
pub open spec fn acc_covered<S: PartialOrder>(a1: Acc<S>, a2: Acc<S>) -> bool {
    forall|i: int, k: int| 0 <= i < a1.len() && 0 <= k < a1[i].1@.len() ==> acc_dom(a2, a1[i].0.0, a1[i].0.1 as int, #[trigger] a1[i].1@[k])
}

/// Every triple of `a2` was in `a1` or is on `td`.
pub open spec fn elems_from<S>(a2: Acc<S>, a1: Acc<S>, td: Todo<S>) -> bool {
    forall|i: int, k: int| 0 <= i < a2.len() && 0 <= k < a2[i].1@.len()
        ==> elem_in(a1, a2[i].0, #[trigger] a2[i].1@[k]) || todo_has(td, a2[i].0.0, a2[i].0.1 as int, a2[i].1@[k])
}

/// Every proposal is dominated in `acc`.
pub open spec fn props_covered<S: PartialOrder>(ps: Props<S>, acc: Acc<S>) -> bool {
    forall|j: int| 0 <= j < ps.len() ==> acc_dom(acc, (#[trigger] ps[j]).0.0, ps[j].0.1 as int, ps[j].1)
}

// --- the walk of one output's inputs (the `Port::Source` arm), in three nested prefixes ---

/// Inputs `p2 < p` of node `n` have been walked for output `q`: every recorded summary, composed
/// in front of `s`, is proposed for the input to output `o`.
pub open spec fn inputs_walked<T: Timestamp>(b: Builder<T>, ps: Props<T::Summary>, n: int, q: int, o: int, s: T::Summary, p: int) -> bool {
    forall|p2: int, op: T::Summary| 0 <= p2 < p && #[trigger] conn_summaries(b.nodes@[n]@[p2].spec_entries(), q).contains(op)
        ==> props_dom(ps, Location { node: n as usize, port: Port::Target(p2 as usize) }, o, op.spec_followed_by(&s))
}

/// Entries `j2 < j` of input `p`'s connectivity have been walked for output `q`.
pub open spec fn entries_walked<T: Timestamp>(b: Builder<T>, ps: Props<T::Summary>, n: int, p: int, q: int, o: int, s: T::Summary, j: int) -> bool {
    forall|j2: int, m: int| 0 <= j2 < j && b.nodes@[n]@[p].spec_entries()[j2].0 == q && 0 <= m < b.nodes@[n]@[p].spec_entries()[j2].1@.len()
        ==> props_dom(ps, Location { node: n as usize, port: Port::Target(p as usize) }, o, (#[trigger] b.nodes@[n]@[p].spec_entries()[j2].1@[m]).spec_followed_by(&s))
}

/// Elements `m2 < m` of one entry's antichain have been walked.
pub open spec fn elems_walked<T: Timestamp>(ps: Props<T::Summary>, ops: Seq<T::Summary>, l: Location, o: int, s: T::Summary, m: int) -> bool {
    forall|m2: int| 0 <= m2 < m ==> props_dom(ps, l, o, (#[trigger] ops[m2]).spec_followed_by(&s))
}

/// The reverse-edge entry `summarize_outputs` lists for the edge `(n, q, k)`: `(target, source)`.
pub open spec fn rev_entry<T: Timestamp>(b: Builder<T>, n: int, q: int, k: int) -> (Location, Location) {
    (Location { node: b.edges@[n]@[q]@[k].node, port: Port::Target(b.edges@[n]@[q]@[k].port) }, Location { node: n as usize, port: Port::Source(q as usize) })
}

/// The edges before `(node, output, kk)` in the builder's walk order have their reverse entries listed.
pub open spec fn rev_prefix<T: Timestamp>(b: Builder<T>, rev: Seq<(Location, Location)>, node: int, output: int, kk: int) -> bool {
    forall|n: int, q: int, k: int| 0 <= n < b.edges@.len() && 0 <= q < b.edges@[n]@.len() && 0 <= k < b.edges@[n]@[q]@.len()
        && (n < node || (n == node && q < output) || (n == node && q == output && k < kk))
        ==> rev.contains(#[trigger] rev_entry(b, n, q, k))
}

/// The edges before `(node, output, kk)` into node 0 have their seeds on `td`.
pub open spec fn seeds_prefix<T: Timestamp>(b: Builder<T>, td: Todo<T::Summary>, node: int, output: int, kk: int) -> bool {
    forall|n: int, q: int, k: int| 0 <= n < b.edges@.len() && 0 <= q < b.edges@[n]@.len() && 0 <= k < b.edges@[n]@[q]@.len()
        && (n < node || (n == node && q < output) || (n == node && q == output && k < kk))
        && (#[trigger] b.edges@[n]@[q]@[k]).node == 0
        ==> todo_has(td, output_loc(b.edges@[n]@[q]@[k].port as int), b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero())
}

// --- lemmas ---

pub proof fn lemma_props_dom_perm<S: PartialOrder>(ps1: Props<S>, ps2: Props<S>, l: Location, o: int, s: S)
    requires ps2.to_multiset() == ps1.to_multiset(), props_dom(ps1, l, o, s),
    ensures props_dom(ps2, l, o, s),
{
    let j = choose|j: int| 0 <= j < ps1.len() && (#[trigger] ps1[j]).0.0 == l && ps1[j].0.1 == o && ps1[j].1.spec_less_equal(&s);
    vstd::seq_lib::to_multiset_contains(ps1, ps1[j]);
    vstd::seq_lib::to_multiset_contains(ps2, ps1[j]);
    assert(ps1.contains(ps1[j]));
    assert(ps2.contains(ps1[j]));
    let j2 = choose|j2: int| 0 <= j2 < ps2.len() && ps2[j2] == ps1[j];
    assert(ps2[j2].0.0 == l && ps2[j2].0.1 == o && ps2[j2].1.spec_less_equal(&s));
}

pub proof fn lemma_acc_refl<S: PartialOrder>(a: Acc<S>, td: Todo<S>)
    requires order_po::<S>(),
    ensures acc_covered(a, a), elems_from(a, a, td),
{
    reveal(order_po);
    assert forall|i: int, k: int| 0 <= i < a.len() && 0 <= k < a[i].1@.len() implies acc_dom(a, a[i].0.0, a[i].0.1 as int, #[trigger] a[i].1@[k]) && elem_in(a, a[i].0, a[i].1@[k]) by {
        assert(a[i].1@[k].spec_less_equal(&a[i].1@[k]));
    }
}

pub proof fn lemma_push_keeps_contains<A>(s: Seq<A>, x: A, y: A)
    requires s.contains(y),
    ensures s.push(x).contains(y), s.push(x).contains(x),
{
    let i = choose|i: int| 0 <= i < s.len() && s[i] == y;
    assert(s.push(x)[i] == y);
    assert(s.push(x)[s.len() as int] == x);
}

/// A recorded summary of a connectivity is some entry's element.
pub proof fn lemma_conn_summaries_rev<S>(entries: Seq<(usize, Antichain<S>)>, q: int, op: S)
    requires conn_summaries(entries, q).contains(op),
    ensures exists|j: int, m: int| 0 <= j < entries.len() && entries[j].0 == q && 0 <= m < entries[j].1@.len() && #[trigger] entries[j].1@[m] == op,
    decreases entries.len(),
{
    if entries.len() == 0 {
        assert(false);
    } else if entries.last().0 == q && entries.last().1@.to_set().contains(op) {
        let j = entries.len() - 1;
        let m = choose|m: int| 0 <= m < entries[j].1@.len() && entries[j].1@[m] == op;
        assert(entries[j].1@[m] == op);
    } else {
        lemma_conn_summaries_rev(entries.drop_last(), q, op);
        let (j, m) = choose|j: int, m: int| 0 <= j < entries.drop_last().len() && entries.drop_last()[j].0 == q && 0 <= m < entries.drop_last()[j].1@.len() && #[trigger] entries.drop_last()[j].1@[m] == op;
        assert(entries[j] == entries.drop_last()[j]);
        assert(entries[j].1@[m] == op);
    }
}

pub proof fn lemma_acc_dom_up<S: PartialOrder>(acc: Acc<S>, l: Location, o: int, s: S, s2: S)
    requires order_po::<S>(), acc_dom(acc, l, o, s), s.spec_less_equal(&s2),
    ensures acc_dom(acc, l, o, s2),
{
    reveal(order_po);
    let (i, k) = choose|i: int, k: int| 0 <= i < acc.len() && acc[i].0.0 == l && acc[i].0.1 == o && 0 <= k < acc[i].1@.len() && (#[trigger] acc[i].1@[k]).spec_less_equal(&s);
    assert(acc[i].1@[k].spec_less_equal(&s2));
}

pub proof fn lemma_acc_dom_mono<S: PartialOrder>(a1: Acc<S>, a2: Acc<S>, l: Location, o: int, s: S)
    requires order_po::<S>(), acc_covered(a1, a2), acc_dom(a1, l, o, s),
    ensures acc_dom(a2, l, o, s),
{
    let (i, k) = choose|i: int, k: int| 0 <= i < a1.len() && a1[i].0.0 == l && a1[i].0.1 == o && 0 <= k < a1[i].1@.len() && (#[trigger] a1[i].1@[k]).spec_less_equal(&s);
    assert(acc_dom(a2, a1[i].0.0, a1[i].0.1 as int, a1[i].1@[k]));
    lemma_acc_dom_up(a2, l, o, a1[i].1@[k], s);
}

pub proof fn lemma_acc_covered_trans<S: PartialOrder>(a1: Acc<S>, a2: Acc<S>, a3: Acc<S>)
    requires order_po::<S>(), acc_covered(a1, a2), acc_covered(a2, a3),
    ensures acc_covered(a1, a3),
{
    assert forall|i: int, k: int| 0 <= i < a1.len() && 0 <= k < a1[i].1@.len() implies acc_dom(a3, a1[i].0.0, a1[i].0.1 as int, #[trigger] a1[i].1@[k]) by {
        lemma_acc_dom_mono(a2, a3, a1[i].0.0, a1[i].0.1 as int, a1[i].1@[k]);
    }
}

/// One antichain of `a1` replaced by one that dominates its elements (an `insert`): `a1` is covered.
pub proof fn lemma_acc_step_covered<S: PartialOrder>(a1: Acc<S>, a2: Acc<S>, pos: int)
    requires
        order_po::<S>(), a1.len() == a2.len(), 0 <= pos < a1.len(),
        forall|i: int| 0 <= i < a1.len() && i != pos ==> #[trigger] a2[i] == a1[i],
        a2[pos].0 == a1[pos].0,
        forall|x: int| 0 <= x < a1[pos].1@.len() ==> dom_in(a2[pos].1@, #[trigger] a1[pos].1@[x]),
    ensures acc_covered(a1, a2),
{
    reveal(order_po);
    assert forall|i: int, k: int| 0 <= i < a1.len() && 0 <= k < a1[i].1@.len() implies acc_dom(a2, a1[i].0.0, a1[i].0.1 as int, #[trigger] a1[i].1@[k]) by {
        if i == pos {
            let y = choose|y: int| 0 <= y < a2[pos].1@.len() && (#[trigger] a2[pos].1@[y]).spec_less_equal(&a1[pos].1@[k]);
            assert(a2[i].1@[y].spec_less_equal(&a1[i].1@[k]));
        } else {
            assert(a2[i].1@[k].spec_less_equal(&a1[i].1@[k]));
        }
    }
}

/// A pushed entry covers the old ones.
pub proof fn lemma_acc_push_covered<S: PartialOrder>(a: Acc<S>, x: ((Location, usize), Antichain<S>))
    requires order_po::<S>(),
    ensures acc_covered(a, a.push(x)),
{
    reveal(order_po);
    assert forall|i: int, k: int| 0 <= i < a.len() && 0 <= k < a[i].1@.len() implies acc_dom(a.push(x), a[i].0.0, a[i].0.1 as int, #[trigger] a[i].1@[k]) by {
        assert(a.push(x)[i] == a[i]);
        assert(a.push(x)[i].1@[k].spec_less_equal(&a[i].1@[k]));
    }
}

/// A permutation covers and is covered, element for element.
pub proof fn lemma_acc_perm_facts<S: PartialOrder>(a1: Acc<S>, a2: Acc<S>)
    requires order_po::<S>(), a2.to_multiset() == a1.to_multiset(),
    ensures
        acc_covered(a1, a2),
        forall|i: int, k: int| 0 <= i < a2.len() && 0 <= k < a2[i].1@.len() ==> elem_in(a1, a2[i].0, #[trigger] a2[i].1@[k]),
{
    reveal(order_po);
    assert forall|i: int, k: int| 0 <= i < a1.len() && 0 <= k < a1[i].1@.len() implies acc_dom(a2, a1[i].0.0, a1[i].0.1 as int, #[trigger] a1[i].1@[k]) by {
        vstd::seq_lib::to_multiset_contains(a1, a1[i]);
        vstd::seq_lib::to_multiset_contains(a2, a1[i]);
        assert(a1.contains(a1[i]));
        assert(a2.contains(a1[i]));
        let i2 = choose|i2: int| 0 <= i2 < a2.len() && a2[i2] == a1[i];
        assert(a2[i2].1@[k].spec_less_equal(&a1[i].1@[k]));
    }
    assert forall|i: int, k: int| 0 <= i < a2.len() && 0 <= k < a2[i].1@.len() implies elem_in(a1, a2[i].0, #[trigger] a2[i].1@[k]) by {
        vstd::seq_lib::to_multiset_contains(a2, a2[i]);
        vstd::seq_lib::to_multiset_contains(a1, a2[i]);
        assert(a2.contains(a2[i]));
        assert(a1.contains(a2[i]));
        let i1 = choose|i1: int| 0 <= i1 < a1.len() && a1[i1] == a2[i];
        assert(a1[i1].1@[k] == a2[i].1@[k]);
    }
}

pub proof fn lemma_dom_in_trans<S: PartialOrder>(prev: Seq<S>, after: Seq<S>, s: S)
    requires order_po::<S>(), dom_in(prev, s), forall|x: int| 0 <= x < prev.len() ==> dom_in(after, #[trigger] prev[x]),
    ensures dom_in(after, s),
{
    reveal(order_po);
    let y = choose|y: int| 0 <= y < prev.len() && (#[trigger] prev[y]).spec_less_equal(&s);
    let z = choose|z: int| 0 <= z < after.len() && (#[trigger] after[z]).spec_less_equal(&prev[y]);
    assert(after[z].spec_less_equal(&s));
}

pub proof fn lemma_todo_has_grow<S>(td1: Todo<S>, td2: Todo<S>, l: Location, o: int, s: S)
    requires prefix_of(td1, td2), todo_has(td1, l, o, s),
    ensures todo_has(td2, l, o, s),
{
    let i = choose|i: int| 0 <= i < td1.len() && (#[trigger] td1[i]).0 == l && td1[i].1 == o && td1[i].2 == s;
    assert(td2[i] == td1[i]);
}

/// Domination by the proposals survives their growth.
pub proof fn lemma_props_dom_grow<S: PartialOrder>(ps1: Props<S>, ps2: Props<S>)
    requires prefix_of(ps1, ps2),
    ensures forall|l: Location, o: int, s: S| #[trigger] props_dom(ps1, l, o, s) ==> props_dom(ps2, l, o, s),
{
    assert forall|l: Location, o: int, s: S| #[trigger] props_dom(ps1, l, o, s) implies props_dom(ps2, l, o, s) by {
        let j = choose|j: int| 0 <= j < ps1.len() && (#[trigger] ps1[j]).0.0 == l && ps1[j].0.1 == o && ps1[j].1.spec_less_equal(&s);
        assert(ps2[j] == ps1[j]);
    }
}

/// `expanded` instantiated for an output (the match binder is a `usize`; the instance is spelled
/// out in its terms).
pub proof fn lemma_expanded_source<T: Timestamp>(b: Builder<T>, dom: spec_fn(Location, int, T::Summary) -> bool, n: int, q: int, o: int, s: T::Summary, p: int, op: T::Summary)
    requires
        shape_bounds(b), 0 <= n < builder_shape(b).len(), 0 <= q < builder_shape(b)[n].1, 0 <= p < builder_shape(b)[n].0,
        expanded(b, dom, Location { node: n as usize, port: Port::Source(q as usize) }, o, s),
        conn_summaries(b.nodes@[n]@[p].spec_entries(), q).contains(op),
    ensures dom(Location { node: n as usize, port: Port::Target(p as usize) }, o, op.spec_followed_by(&s)),
{
    let shape = builder_shape(b);
    assert(shape[n] == (b.shape@[n].0 as int, b.shape@[n].1 as int));
    let l = Location { node: n as usize, port: Port::Source(q as usize) };
    match l.port {
        Port::Source(qq) => {
            assert(qq as int == q);
            assert(l.node as int == n);
            assert(conn_summaries(b.nodes@[l.node as int]@[p].spec_entries(), qq as int).contains(op));
            assert(dom(Location { node: l.node, port: Port::Target(p as usize) }, o, op.spec_followed_by(&s)));
        }
        Port::Target(_) => { assert(false); }
    }
}

/// `expanded` instantiated for an input and one edge into it.
pub proof fn lemma_expanded_target<T: Timestamp>(b: Builder<T>, dom: spec_fn(Location, int, T::Summary) -> bool, t: Target, o: int, s: T::Summary, n: int, q: int, k: int)
    requires
        0 <= n < builder_shape(b).len(), 0 <= q < builder_shape(b)[n].1, 0 <= k < b.edges@[n]@[q]@.len(), b.edges@[n]@[q]@[k] == t,
        expanded(b, dom, Location { node: t.node, port: Port::Target(t.port) }, o, s),
    ensures dom(Location { node: n as usize, port: Port::Source(q as usize) }, o, s),
{
    let l = Location { node: t.node, port: Port::Target(t.port) };
    match l.port {
        Port::Target(pp) => {
            assert(b.edges@[n]@[q]@[k] == (Target { node: l.node, port: pp }));
        }
        Port::Source(_) => { assert(false); }
    }
}

/// Expansion is monotone in the relation.
pub proof fn lemma_expanded_mono<T: Timestamp>(b: Builder<T>, d1: spec_fn(Location, int, T::Summary) -> bool, d2: spec_fn(Location, int, T::Summary) -> bool, l: Location, o: int, s: T::Summary)
    requires expanded(b, d1, l, o, s), forall|l2: Location, o2: int, s2: T::Summary| #[trigger] d1(l2, o2, s2) ==> d2(l2, o2, s2),
    ensures expanded(b, d2, l, o, s),
{
    let shape = builder_shape(b);
    match l.port {
        Port::Target(p) => {
            assert forall|n: int, q: int, k: int| 0 <= n < shape.len() && 0 <= q < shape[n].1 && 0 <= k < b.edges@[n]@[q]@.len()
                && (#[trigger] b.edges@[n]@[q]@[k]) == (Target { node: l.node, port: p })
                implies d2(Location { node: n as usize, port: Port::Source(q as usize) }, o, s) by {
                assert(d1(Location { node: n as usize, port: Port::Source(q as usize) }, o, s));
            }
        }
        Port::Source(q) => {
            assert forall|p: int, op: T::Summary| 0 <= p < shape[l.node as int].0
                && #[trigger] conn_summaries(b.nodes@[l.node as int]@[p].spec_entries(), q as int).contains(op)
                implies d2(Location { node: l.node, port: Port::Target(p as usize) }, o, op.spec_followed_by(&s)) by {
                assert(d1(Location { node: l.node, port: Port::Target(p as usize) }, o, op.spec_followed_by(&s)));
            }
        }
    }
}

pub proof fn lemma_expanded_acc_mono<T: Timestamp>(b: Builder<T>, a1: Acc<T::Summary>, a2: Acc<T::Summary>, l: Location, o: int, s: T::Summary)
    requires order_po::<T::Summary>(), acc_covered(a1, a2), expanded(b, dom_of_acc(a1), l, o, s),
    ensures expanded(b, dom_of_acc(a2), l, o, s),
{
    assert forall|l2: Location, o2: int, s2: T::Summary| #[trigger] dom_of_acc(a1)(l2, o2, s2) implies dom_of_acc(a2)(l2, o2, s2) by {
        lemma_acc_dom_mono(a1, a2, l2, o2, s2);
    }
    lemma_expanded_mono(b, dom_of_acc(a1), dom_of_acc(a2), l, o, s);
}

pub proof fn lemma_expanded_props_to_acc<T: Timestamp>(b: Builder<T>, ps: Props<T::Summary>, acc: Acc<T::Summary>, l: Location, o: int, s: T::Summary)
    requires order_po::<T::Summary>(), props_covered(ps, acc), expanded(b, dom_of_props(ps), l, o, s),
    ensures expanded(b, dom_of_acc(acc), l, o, s),
{
    assert forall|l2: Location, o2: int, s2: T::Summary| #[trigger] dom_of_props(ps)(l2, o2, s2) implies dom_of_acc(acc)(l2, o2, s2) by {
        let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).0.0 == l2 && ps[j].0.1 == o2 && ps[j].1.spec_less_equal(&s2);
        assert(acc_dom(acc, ps[j].0.0, ps[j].0.1 as int, ps[j].1));
        lemma_acc_dom_up(acc, l2, o2, ps[j].1, s2);
    }
    lemma_expanded_mono(b, dom_of_props(ps), dom_of_acc(acc), l, o, s);
}

pub proof fn lemma_expanded_props_perm<T: Timestamp>(b: Builder<T>, ps1: Props<T::Summary>, ps2: Props<T::Summary>, l: Location, o: int, s: T::Summary)
    requires ps2.to_multiset() == ps1.to_multiset(), expanded(b, dom_of_props(ps1), l, o, s),
    ensures expanded(b, dom_of_props(ps2), l, o, s),
{
    assert forall|l2: Location, o2: int, s2: T::Summary| #[trigger] dom_of_props(ps1)(l2, o2, s2) implies dom_of_props(ps2)(l2, o2, s2) by {
        let j = choose|j: int| 0 <= j < ps1.len() && (#[trigger] ps1[j]).0.0 == l2 && ps1[j].0.1 == o2 && ps1[j].1.spec_less_equal(&s2);
        vstd::seq_lib::to_multiset_contains(ps1, ps1[j]);
        vstd::seq_lib::to_multiset_contains(ps2, ps1[j]);
        assert(ps1.contains(ps1[j]));
        assert(ps2.contains(ps1[j]));
        let j2 = choose|j2: int| 0 <= j2 < ps2.len() && ps2[j2] == ps1[j];
        assert(ps2[j2].0.0 == l2 && ps2[j2].0.1 == o2 && ps2[j2].1.spec_less_equal(&s2));
    }
    lemma_expanded_mono(b, dom_of_props(ps1), dom_of_props(ps2), l, o, s);
}

pub proof fn lemma_expanded_props_grow<T: Timestamp>(b: Builder<T>, ps1: Props<T::Summary>, ps2: Props<T::Summary>, l: Location, o: int, s: T::Summary)
    requires prefix_of(ps1, ps2), expanded(b, dom_of_props(ps1), l, o, s),
    ensures expanded(b, dom_of_props(ps2), l, o, s),
{
    lemma_props_dom_grow(ps1, ps2);
    assert forall|l2: Location, o2: int, s2: T::Summary| #[trigger] dom_of_props(ps1)(l2, o2, s2) implies dom_of_props(ps2)(l2, o2, s2) by {
        assert(props_dom(ps1, l2, o2, s2));
    }
    lemma_expanded_mono(b, dom_of_props(ps1), dom_of_props(ps2), l, o, s);
}

/// One insert into the batch antichain: the group's proposals so far stay dominated.
pub proof fn lemma_batch_step<S: PartialOrder>(prev: Seq<S>, after: Seq<S>, next: S, ps: Props<S>, g0: int, idx: int)
    requires
        order_po::<S>(), 0 <= g0 <= idx < ps.len(), ps[idx].1 == next,
        forall|x: int| 0 <= x < prev.len() ==> dom_in(after, #[trigger] prev[x]),
        dom_in(after, next),
        forall|j: int| g0 <= j < idx ==> dom_in(prev, (#[trigger] ps[j]).1),
    ensures forall|j: int| g0 <= j < idx + 1 ==> dom_in(after, (#[trigger] ps[j]).1),
{
    assert forall|j: int| g0 <= j < idx + 1 implies dom_in(after, (#[trigger] ps[j]).1) by {
        if j < idx { lemma_dom_in_trans(prev, after, ps[j].1); }
    }
}

/// The provenance half of `lemma_insert_step`: every triple after the insert was there before or is
/// the inserted element, now on `todo`.
pub proof fn lemma_insert_provenance<S: PartialOrder>(acc_g: Acc<S>, a_before: Acc<S>, a_after: Acc<S>, fresh: Acc<S>, pos: int, key: (Location, usize), prev: Seq<S>, element: S, inserted: bool, todo_prev: Todo<S>, todo_after: Todo<S>)
    requires
        0 <= pos < a_before.len(), a_after.len() == a_before.len(),
        forall|i: int| 0 <= i < a_before.len() && i != pos ==> #[trigger] a_after[i] == a_before[i],
        a_after[pos].0 == a_before[pos].0, a_before[pos].0 == key, a_before[pos].1@ == prev,
        forall|y: int| 0 <= y < a_after[pos].1@.len() ==> prev.contains(#[trigger] a_after[pos].1@[y]) || a_after[pos].1@[y] == element,
        inserted ==> todo_after == todo_prev.push((key.0, key.1, element)),
        !inserted ==> todo_after == todo_prev && a_after[pos].1@ == prev,
        elems_from(a_before + fresh, acc_g + fresh, todo_prev),
    ensures
        elems_from(a_after + fresh, acc_g + fresh, todo_after),
        prefix_of(todo_prev, todo_after),
{
    let a1 = a_before + fresh;
    let a2 = a_after + fresh;
    assert(prefix_of(todo_prev, todo_after));
    assert forall|i: int, k: int| 0 <= i < a2.len() && 0 <= k < a2[i].1@.len() implies elem_in(acc_g + fresh, a2[i].0, #[trigger] a2[i].1@[k]) || todo_has(todo_after, a2[i].0.0, a2[i].0.1 as int, a2[i].1@[k]) by {
        if i == pos {
            if prev.contains(a2[i].1@[k]) {
                let z = choose|z: int| 0 <= z < prev.len() && prev[z] == a2[i].1@[k];
                assert(a1[i].1@[z] == a2[i].1@[k]);
                if todo_has(todo_prev, a1[i].0.0, a1[i].0.1 as int, a1[i].1@[z]) {
                    lemma_todo_has_grow(todo_prev, todo_after, a1[i].0.0, a1[i].0.1 as int, a1[i].1@[z]);
                }
            } else {
                assert(a2[i].1@[k] == element);
                assert(inserted);
                assert(todo_after[todo_after.len() - 1] == (key.0, key.1, element));
            }
        } else {
            assert(a2[i] == a1[i]);
            if todo_has(todo_prev, a1[i].0.0, a1[i].0.1 as int, a1[i].1@[k]) {
                lemma_todo_has_grow(todo_prev, todo_after, a1[i].0.0, a1[i].0.1 as int, a1[i].1@[k]);
            }
        }
    }
}

/// The coverage half of one `insert_ref` into the antichain at `pos`: the entries before the group are
/// still dominated.
pub proof fn lemma_insert_covered<S: PartialOrder>(acc_g: Acc<S>, a_before: Acc<S>, a_after: Acc<S>, fresh: Acc<S>, pos: int, prev: Seq<S>)
    requires
        order_po::<S>(),
        0 <= pos < a_before.len(), a_after.len() == a_before.len(),
        forall|i: int| 0 <= i < a_before.len() && i != pos ==> #[trigger] a_after[i] == a_before[i],
        a_after[pos].0 == a_before[pos].0, a_before[pos].1@ == prev,
        forall|x: int| 0 <= x < prev.len() ==> dom_in(a_after[pos].1@, #[trigger] prev[x]),
        acc_covered(acc_g + fresh, a_before + fresh),
    ensures acc_covered(acc_g + fresh, a_after + fresh),
{
    let a1 = a_before + fresh;
    let a2 = a_after + fresh;
    assert(a1.len() == a2.len());
    assert forall|i: int| 0 <= i < a1.len() && i != pos implies #[trigger] a2[i] == a1[i] by {
        if i < a_before.len() { assert(a_after[i] == a_before[i]); }
    }
    assert(a2[pos].0 == a1[pos].0);
    assert(a1[pos].1@ == prev);
    assert forall|x: int| 0 <= x < a1[pos].1@.len() implies dom_in(a2[pos].1@, #[trigger] a1[pos].1@[x]) by {}
    lemma_acc_step_covered(a1, a2, pos);
    lemma_acc_covered_trans(acc_g + fresh, a1, a2);
}

/// The batch elements inserted so far stay dominated by the antichain at `pos`.
pub proof fn lemma_insert_elems<S: PartialOrder>(prev: Seq<S>, after: Seq<S>, element: S, elems: Seq<S>, e: int)
    requires
        order_po::<S>(), 0 <= e < elems.len(), elems[e] == element,
        forall|x: int| 0 <= x < prev.len() ==> dom_in(after, #[trigger] prev[x]),
        dom_in(after, element),
        forall|e2: int| 0 <= e2 < e ==> dom_in(prev, #[trigger] elems[e2]),
    ensures forall|e2: int| 0 <= e2 < e + 1 ==> dom_in(after, #[trigger] elems[e2]),
{
    assert forall|e2: int| 0 <= e2 < e + 1 implies dom_in(after, #[trigger] elems[e2]) by {
        if e2 < e { lemma_dom_in_trans(prev, after, elems[e2]); }
    }
}

/// The closure facts carry from `a1`/`td1` to `a2`/`td2` when `a1` is dominated in `a2`, every
/// triple of `a2` was in `a1` or is on `td2`, and `td1` is a prefix of `td2`.
pub proof fn lemma_closed_transfer<T: Timestamp>(b: Builder<T>, a1: Acc<T::Summary>, a2: Acc<T::Summary>, ps: Props<T::Summary>, td1: Todo<T::Summary>, td2: Todo<T::Summary>)
    requires
        order_po::<T::Summary>(), acc_covered(a1, a2), elems_from(a2, a1, td2), prefix_of(td1, td2),
        acc_closed(b, a1, ps, td1), seeds_closed(b, a1, ps, td1),
    ensures acc_closed(b, a2, ps, td2), seeds_closed(b, a2, ps, td2),
{
    assert forall|i: int, k: int| 0 <= i < a2.len() && 0 <= k < a2[i].1@.len() implies
        expanded(b, dom_of_acc(a2), a2[i].0.0, a2[i].0.1 as int, #[trigger] a2[i].1@[k])
        || expanded(b, dom_of_props(ps), a2[i].0.0, a2[i].0.1 as int, a2[i].1@[k])
        || todo_has(td2, a2[i].0.0, a2[i].0.1 as int, a2[i].1@[k]) by {
        if elem_in(a1, a2[i].0, a2[i].1@[k]) {
            let (i1, k1) = choose|i1: int, k1: int| 0 <= i1 < a1.len() && a1[i1].0 == a2[i].0 && 0 <= k1 < a1[i1].1@.len() && #[trigger] a1[i1].1@[k1] == a2[i].1@[k];
            let l = a1[i1].0.0;
            let o = a1[i1].0.1 as int;
            let s = a1[i1].1@[k1];
            if expanded(b, dom_of_acc(a1), l, o, s) {
                lemma_expanded_acc_mono(b, a1, a2, l, o, s);
            } else if todo_has(td1, l, o, s) {
                lemma_todo_has_grow(td1, td2, l, o, s);
            }
        }
    }
    let shape = builder_shape(b);
    assert forall|n: int, q: int, k: int| 0 <= n < shape.len() && 0 <= q < shape[n].1 && 0 <= k < b.edges@[n]@[q]@.len() && (#[trigger] b.edges@[n]@[q]@[k]).node == 0
        implies acc_dom(a2, Location { node: n as usize, port: Port::Source(q as usize) }, b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero())
         || props_dom(ps, Location { node: n as usize, port: Port::Source(q as usize) }, b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero())
         || todo_has(td2, output_loc(b.edges@[n]@[q]@[k].port as int), b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero()) by {
        let src = Location { node: n as usize, port: Port::Source(q as usize) };
        let o = b.edges@[n]@[q]@[k].port as int;
        if acc_dom(a1, src, o, T::Summary::spec_zero()) {
            lemma_acc_dom_mono(a1, a2, src, o, T::Summary::spec_zero());
        } else if todo_has(td1, output_loc(o), o, T::Summary::spec_zero()) {
            lemma_todo_has_grow(td1, td2, output_loc(o), o, T::Summary::spec_zero());
        }
    }
}

/// With `todo` empty and nothing proposed, the accumulated antichains are a closure.
pub proof fn lemma_closure_from_closed<T: Timestamp>(b: Builder<T>, acc: Acc<T::Summary>)
    requires
        laws_hold::<T>(), shape_bounds(b), b.wf(), node0_blank(b),
        acc_closed(b, acc, no_props(), no_todo()), seeds_closed(b, acc, no_props(), no_todo()),
    ensures closure_ok(b, dom_of_acc(acc)),
{
    reveal(laws_hold);
    lemma_order_po_summary::<T>();
    reveal(order_po);
    let shape = builder_shape(b);
    let dom = dom_of_acc(acc);
    // upward closed
    assert forall|l: Location, o: int, s: T::Summary, s2: T::Summary| #[trigger] dom(l, o, s) && #[trigger] s.spec_less_equal(&s2) implies dom(l, o, s2) by {
        lemma_acc_dom_up(acc, l, o, s, s2);
    }
    // the seeds
    assert forall|n: int, q: int, k: int| 0 <= n < shape.len() && 0 <= q < shape[n].1 && 0 <= k < b.edges@[n]@[q]@.len() && (#[trigger] b.edges@[n]@[q]@[k]).node == 0
        implies dom(Location { node: n as usize, port: Port::Source(q as usize) }, b.edges@[n]@[q]@[k].port as int, T::Summary::spec_zero()) by {
        let src = Location { node: n as usize, port: Port::Source(q as usize) };
        let o = b.edges@[n]@[q]@[k].port as int;
        assert(!props_dom(no_props::<T::Summary>(), src, o, T::Summary::spec_zero()));
        assert(!todo_has(no_todo::<T::Summary>(), output_loc(o), o, T::Summary::spec_zero()));
        assert(acc_dom(acc, src, o, T::Summary::spec_zero()));
    }
    // backwards along an edge
    assert forall|n: int, q: int, k: int, o: int, s: T::Summary| 0 <= n < shape.len() && 0 <= q < shape[n].1 && 0 <= k < b.edges@[n]@[q]@.len() && (#[trigger] b.edges@[n]@[q]@[k]).node >= 1
        && #[trigger] dom(Location { node: b.edges@[n]@[q]@[k].node, port: Port::Target(b.edges@[n]@[q]@[k].port) }, o, s)
        implies dom(Location { node: n as usize, port: Port::Source(q as usize) }, o, s) by {
        let t = b.edges@[n]@[q]@[k];
        let tl = Location { node: t.node, port: Port::Target(t.port) };
        let src = Location { node: n as usize, port: Port::Source(q as usize) };
        assert(acc_dom(acc, tl, o, s));
        let (i, k2) = choose|i: int, k2: int| 0 <= i < acc.len() && acc[i].0.0 == tl && acc[i].0.1 == o && 0 <= k2 < acc[i].1@.len() && (#[trigger] acc[i].1@[k2]).spec_less_equal(&s);
        let s0 = acc[i].1@[k2];
        assert(!todo_has(no_todo::<T::Summary>(), tl, o, s0));
        if expanded(b, dom_of_props(no_props::<T::Summary>()), tl, o, s0) {
            lemma_expanded_target(b, dom_of_props(no_props::<T::Summary>()), t, o, s0, n, q, k);
            assert(!props_dom(no_props::<T::Summary>(), src, o, s0));
            assert(false);
        }
        assert(expanded(b, dom, tl, o, s0));
        lemma_expanded_target(b, dom, t, o, s0, n, q, k);
        lemma_acc_dom_up(acc, src, o, s0, s);
    }
    // backwards through an operator
    assert forall|n: int, p: int, q: int, op: T::Summary, o: int, s: T::Summary| 1 <= n < shape.len() && 0 <= p < shape[n].0 && 0 <= q < shape[n].1
        && #[trigger] conn_summaries(b.nodes@[n]@[p].spec_entries(), q).contains(op)
        && #[trigger] dom(Location { node: n as usize, port: Port::Source(q as usize) }, o, s)
        implies dom(Location { node: n as usize, port: Port::Target(p as usize) }, o, op.spec_followed_by(&s)) by {
        let src = Location { node: n as usize, port: Port::Source(q as usize) };
        let tgt = Location { node: n as usize, port: Port::Target(p as usize) };
        // the port counts are `usize`s: the casts round-trip
        assert(shape[n] == (b.shape@[n].0 as int, b.shape@[n].1 as int));
        assert((n as usize) as int == n && (p as usize) as int == p && (q as usize) as int == q);
        assert(acc_dom(acc, src, o, s));
        let (i, k2) = choose|i: int, k2: int| 0 <= i < acc.len() && acc[i].0.0 == src && acc[i].0.1 == o && 0 <= k2 < acc[i].1@.len() && (#[trigger] acc[i].1@[k2]).spec_less_equal(&s);
        let s0 = acc[i].1@[k2];
        assert(!todo_has(no_todo::<T::Summary>(), src, o, s0));
        if expanded(b, dom_of_props(no_props::<T::Summary>()), src, o, s0) {
            lemma_expanded_source(b, dom_of_props(no_props::<T::Summary>()), n, q, o, s0, p, op);
            assert(!props_dom(no_props::<T::Summary>(), tgt, o, op.spec_followed_by(&s0)));
            assert(false);
        }
        assert(expanded(b, dom, src, o, s0));
        lemma_expanded_source(b, dom, n, q, o, s0, p, op);
        assert(op.spec_less_equal(&op));
        assert(op.spec_followed_by(&s0).spec_less_equal(&op.spec_followed_by(&s)));
        lemma_acc_dom_up(acc, tgt, o, op.spec_followed_by(&s0), op.spec_followed_by(&s));
    }
}

/// An accumulated antichain appears as a row entry.
pub open spec fn rows_has<S>(rows: Seq<(Location, PortConnectivityBuilder<S>)>, l: Location, o: usize, ac: Antichain<S>) -> bool {
    exists|i: int, j: int| 0 <= i < rows.len() && rows[i].0 == l && 0 <= j < rows[i].1.spec_entries().len() && #[trigger] rows[i].1.spec_entries()[j] == (o, ac)
}

/// Every accumulated antichain with an element appears as a row entry.
pub open spec fn rows_cover<S>(acc: Acc<S>, rows: Seq<(Location, PortConnectivityBuilder<S>)>) -> bool {
    forall|i: int| 0 <= i < acc.len() && (#[trigger] acc[i]).1@.len() > 0 ==> rows_has(rows, acc[i].0.0, acc[i].0.1, acc[i].1)
}

/// Closed accumulated antichains, grouped into rows and frozen, give a complete table.
pub proof fn lemma_table_complete_from_rows<T: Timestamp>(b: Builder<T>, acc: Acc<T::Summary>, rows: Seq<(Location, PortConnectivityBuilder<T::Summary>)>, tbl: OutTable<T::Summary>)
    requires
        laws_hold::<T>(), shape_bounds(b), edges_ok(b), b.wf(), node0_blank(b),
        acc_closed(b, acc, no_props(), no_todo()), seeds_closed(b, acc, no_props(), no_todo()),
        rows_cover(acc, rows),
        tbl.len() == rows.len(),
        forall|i: int| 0 <= i < rows.len() ==> (#[trigger] tbl[i]).0 == rows[i].0 && conn_refines(rows[i].1.spec_entries(), tbl[i].1.spec_entries()),
    ensures table_complete(b, tbl),
{
    lemma_closure_from_closed(b, acc);
    lemma_order_po_summary::<T>();
    reveal(order_po);
    let g = builder_dataflow(b);
    let shape = builder_shape(b);
    assert forall|l: Location, o: int, s: T::Summary| #![trigger is_path_sum(g, loc_index(shape, l), loc_index(shape, output_loc(o)), s)]
        Tracker::<T>::loc_ok(shape, l) && (l.node >= 1 || (l.port is Source)) && 0 <= o < shape[0].0 && is_path_sum(g, loc_index(shape, l), loc_index(shape, output_loc(o)), s)
        implies table_dominates(tbl, l, o, s) by {
        let xs = choose|xs: Seq<Edge<T::Summary>>| #[trigger] path(g, loc_index(shape, l), loc_index(shape, output_loc(o)), xs) && s == path_sum(g, xs);
        lemma_complete_from_closure(b, dom_of_acc(acc), l, o, xs);
        assert(acc_dom(acc, l, o, s));
        let (i, k) = choose|i: int, k: int| 0 <= i < acc.len() && acc[i].0.0 == l && acc[i].0.1 == o && 0 <= k < acc[i].1@.len() && (#[trigger] acc[i].1@[k]).spec_less_equal(&s);
        assert(rows_has(rows, acc[i].0.0, acc[i].0.1, acc[i].1));
        let (r, j) = choose|r: int, j: int| 0 <= r < rows.len() && rows[r].0 == acc[i].0.0 && 0 <= j < rows[r].1.spec_entries().len() && #[trigger] rows[r].1.spec_entries()[j] == (acc[i].0.1, acc[i].1);
        let re = rows[r].1.spec_entries();
        let te = tbl[r].1.spec_entries();
        assert(dominated(te, re[j].0, re[j].1@[k]));
        let (j2, m2) = choose|j2: int, m2: int| 0 <= j2 < te.len() && 0 <= m2 < te[j2].1@.len() && te[j2].0 == re[j].0 && (#[trigger] te[j2].1@[m2]).spec_less_equal(&re[j].1@[k]);
        assert(te[j2].1@[m2].spec_less_equal(&s));
        assert(tbl[r].0 == l);
        assert(te[j2].0 == o);
    }
}

} // verus!
