//! [A16 2026-10-17] The scope of the Timely theorem, the hand-written part: the law bundles `laws_hold`
//! (`scope_gen.rs`, generated) is built from (`key_laws`, `order_laws`, `ord_compat`, `antichain_laws`), and
//! the laws a refinement between timestamp types needs (`to_outer_mono`, `refines_laws`). The configuration
//! gate `Subgraph::gate` and `view_exact` stay in `progress/subgraph.rs` (they read the scope's fields). The
//! table: `docs/ghost-log/timely/gate.md`. The index: `docs/ghost-log/timely/audit-surface.md`.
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
use crate::ports::timely::alpha::po_of;

verus! {

/// `to_outer` is monotone (a `Refines` law; proved for the instances below).
pub open spec fn to_outer_mono<TI: Timestamp + Refines<TO>, TO: Timestamp>() -> bool {
    forall|a: TI, b: TI| #[trigger] a.spec_less_equal(&b) ==> a.spec_to_outer().spec_less_equal(&b.spec_to_outer())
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

/// The laws a key type's `==` and `cmp` must satisfy for compaction to be the multiset: the
/// executable comparisons are their specs, equality is `==`, and `cmp` is a total order
/// consistent with it. The integers have them by vstd; `Product` by [`order::Product`]'s
/// (trusted, lexicographic) spec impls.
pub open spec fn key_laws<K: Ord>() -> bool {
    &&& K::obeys_eq_spec()
    &&& K::obeys_cmp_spec()
    &&& forall|a: K, b: K| #[trigger] a.eq_spec(&b) <==> a == b
    &&& forall|a: K, b: K| (#[trigger] a.cmp_spec(&b)) == Ordering::Equal <==> a == b
    &&& forall|a: K, b: K| (#[trigger] a.cmp_spec(&b)) == Ordering::Less <==> b.cmp_spec(&a) == Ordering::Greater
}

/// The order laws of a `PartialOrder` type: `less_equal` / `less_than` are their specs, and the
/// spec is a partial order.
pub open spec fn order_laws<T: PartialOrder>() -> bool {
    &&& <T as PartialOrder>::obeys_order_spec()
    &&& po_of::<T>().wf()
    &&& forall|a: T, b: T| #[trigger] a.spec_less_than(&b) <==> a.spec_less_equal(&b) && a != b
}

/// `Ord` is a linear extension of the partial order (roadmap G4: what makes the sorted
/// compacted updates rebuild the frontier without displacing an element).
pub open spec fn ord_compat<T: PartialOrder + Ord>() -> bool {
    forall|a: T, b: T| #[trigger] a.spec_less_equal(&b) ==> a.cmp_spec(&b) != Ordering::Greater
}

/// Everything `MutableAntichain`'s functional contract assumes of its element type.
pub open spec fn antichain_laws<T: PartialOrder + Ord>() -> bool {
    key_laws::<T>() && order_laws::<T>() && ord_compat::<T>()
}

} // verus!
