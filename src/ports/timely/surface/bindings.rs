//! [A16 2026-10-17] The output side of the Timely port as a view (D7): what `propagate_all` accumulates in
//! `output_changes` is, output by output, the change of `out_cnt`, the images of every location's pointstamp
//! frontier under that location's scope-output table entries; `outs_since(a, b)` says each output's pending
//! batch grew by exactly that change. The spec functions of `outview.rs`, moved verbatim; the lemmas stay
//! there. The index: `docs/ghost-log/timely/audit-surface.md`.
use vstd::prelude::*;
#[allow(unused_imports)]
use crate::ports::timely::alpha::{Nodes, Edges}; // the type aliases stay in alpha.rs
#[allow(unused_imports)]
use crate::ports::timely::order::{PartialOrder, Product};
#[allow(unused_imports)]
use crate::ports::timely::progress::timestamp::{Root, Timestamp, PathSummary, Refines};
#[allow(unused_imports)]
use crate::ports::timely::progress::{ChangeBatch, Location, Port, Target, Source};
#[allow(unused_imports)]
use crate::ports::timely::progress::frontier::{MutableAntichain, Antichain};
#[allow(unused_imports)]
use crate::ports::timely::progress::reachability::{Tracker, Builder};
#[allow(unused_imports)]
use crate::ports::timely::progress::operate::PortConnectivity;
#[allow(unused_imports)]
use crate::ports::timely::shims::collections::Reverse;
#[allow(unused_imports)]
use crate::ports::timely::shims::columnar::Vecs;
#[allow(unused_imports)]
use vstd::seq_lib::*;
#[allow(unused_imports)]
use vstd::std_specs::cmp::{OrdSpec, PartialEqSpec};
#[allow(unused_imports)]
use crate::ports::timely::shims::smallvec::nonzero_delta;
#[allow(unused_imports)]
use core::cmp::Ordering;
#[allow(unused_imports)]
use crate::protocol::Timely::order::{PO, frontier};
#[allow(unused_imports)]
use crate::protocol::Timely::propagate::{frontier_mset, PConfig, next_propagate, propagate_result};
#[allow(unused_imports)]
use crate::protocol::Timely::zmset::*;
#[allow(unused_imports)]
use crate::protocol::Timely::image::*;
#[allow(unused_imports)]
use crate::protocol::Timely::graph::{Dataflow, Summaries, is_path_sum, path, path_sum, Edge};
#[allow(unused_imports)]
use crate::protocol::Timely::scope_out::sum_complete;
#[allow(unused_imports)]
use crate::protocol::Timely::combined::{propagate_chain, propagate_step, propagate_all as spec_propagate_all};
#[allow(unused_imports)]
use crate::ports::timely::refine::{n0_source, n0_target};
#[allow(unused_imports)]
use crate::ports::timely::outputs::{OutTable, table_complete, table_dominates, builder_pre, output_loc};
#[allow(unused_imports)]
use crate::ports::timely::progress::change_batch::ChangeBatch as CB;
use crate::ports::timely::alpha::{loc_of_index, num_locations, zmset_of, po_of, conn_flat, summaries_to, pconfig_of, loc_index, glob_at, dataflow_of_parts, conn_summaries};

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

/// The location terms of the output view, as multisets.
pub open spec fn out_mterm<T: Timestamp>(tr: Tracker<T>, o: int) -> spec_fn(int) -> ZMset<T> {
    |i: int| ent_img::<T>(loc_entries(tr, loc_of_index(tr.shape(), i)), o, frontier_mset(po_of::<T>(), pconfig_of(tr).pts[i]))
}

/// The output view, as a multiset: the images, at output `o`, of every location's pointstamp
/// frontier under that location's table entries.
pub open spec fn out_view<T: Timestamp>(tr: Tracker<T>, o: int) -> ZMset<T> {
    sum_range(out_mterm(tr, o), num_locations(tr.shape()))
}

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

} // verus!
