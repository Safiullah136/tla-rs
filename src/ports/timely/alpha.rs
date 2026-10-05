//! [D3] The abstraction vocabulary of the Timely port: how the port's values are read as the
//! spec's (`src/protocol/Timely`). Port-owned file, no timely counterpart (the raft-rs
//! counterpart is `src/ports/raftrs/alpha.rs`).
//!
//! Part 1 (this file's first half): the timestamp laws. The spec's dataflow (`graph::Dataflow`)
//! carries a partial order on timestamps, a monoid of summaries with a partial order, and the
//! action `results_in`, with laws (`Dataflow::wf`). The port's traits (`PartialOrder`,
//! `PathSummary`) carry specifications of their exec methods (D3: `spec_less_equal`,
//! `spec_results_in`, ...); `TimestampLaws` is the trait a timestamp type implements to supply the
//! laws, proved per instance (`u32`, `u64`, `usize`, `Root`, `Product`), the counterpart of the
//! `PartialOrder` laws raft-rs trusts for `HashMap` keys. Every other `Timestamp` type is outside
//! the coupling.
//!
//! Part 2 (the second half): the views. A `ChangeBatch` is a signed multiset, a `MutableAntichain`
//! is the signed multiset of its updates, the tracker's per-port antichains are the spec's `pts` /
//! `imp`, its worklist the spec's `work`, the scope's `local_pointstamp` the spec's `temp`; the
//! locations are numbered `0..nl` in the order `is_acyclic` uses (targets of node 0, its sources,
//! node 1, ...), and the tracker's nested lists are the spec's `summary`.

use vstd::prelude::*;
use crate::ports::timely::order::{PartialOrder, Product};
use crate::ports::timely::progress::timestamp::{Root, Timestamp, PathSummary};
use crate::ports::timely::progress::{ChangeBatch, Location, Port, Target, Source};
use crate::ports::timely::progress::frontier::{MutableAntichain, Antichain};
use crate::ports::timely::progress::reachability::{Tracker, Builder};
use crate::ports::timely::shims::collections::Reverse;
use crate::ports::timely::shims::columnar::Vecs;
use vstd::seq_lib::*;
use vstd::std_specs::cmp::{OrdSpec, PartialEqSpec};
use crate::ports::timely::shims::smallvec::nonzero_delta;
use core::cmp::Ordering;
use crate::protocol::Timely::order::{PO, frontier};
use crate::protocol::Timely::propagate::frontier_mset;
use crate::protocol::Timely::zmset::{ZMset, lemma_zcount_add, lemma_zcount_single, lemma_zcount_empty, lemma_ext};
use crate::protocol::Timely::graph::{Dataflow, Summaries};
use crate::protocol::Timely::propagate::PConfig;

verus! {

// ---------------------------------------------------------------------
// Part 1: the timestamp laws
// ---------------------------------------------------------------------

/// The spec's partial order on `T`: `spec_less_equal`.
pub open spec fn po_of<T: PartialOrder>() -> PO<T> {
    PO { le: |a: T, b: T| a.spec_less_equal(&b) }
}

/// The spec's summary monoid of `T::Summary`: `spec_less_equal`, `spec_zero`, `spec_followed_by`.
pub open spec fn sm_of<T: Timestamp>() -> Summaries<T::Summary> {
    Summaries {
        le: |a: T::Summary, b: T::Summary| a.spec_less_equal(&b),
        zero: T::Summary::spec_zero(),
        plus: |a: T::Summary, b: T::Summary| a.spec_followed_by(&b),
    }
}

/// The spec's `results_in`: the summary's action, total.
pub open spec fn results_in_of<T: Timestamp>() -> spec_fn(T, T::Summary) -> T {
    |t: T, s: T::Summary| s.spec_results_in(t)
}

/// The laws the dataflow needs of a timestamp type, stated on the spec functions of its traits.
/// Opaque: fifteen quantified clauses, revealed where a proof needs them.
#[verifier::opaque]
pub open spec fn laws_hold<T: Timestamp>() -> bool {
    &&& <T as PartialOrder>::obeys_order_spec()
    &&& <T::Summary as PartialOrder>::obeys_order_spec()
    &&& T::Summary::obeys_summary_spec()
    // equality is specified (what `less_than`'s `!=` needs; vstd for the integers, G9 for the rest)
    &&& <T as PartialEqSpec>::obeys_eq_spec()
    &&& <T::Summary as PartialEqSpec>::obeys_eq_spec()
    // the timestamps are lawful keys (`==` / `cmp` are their specs, `cmp` a total order consistent
    // with `==`), `Ord` extends the partial order (G4), `less_than` is the strict order
    &&& key_laws::<T>()
    &&& ord_compat::<T>()
    &&& forall|a: T, b: T| #[trigger] a.spec_less_than(&b) <==> a.spec_less_equal(&b) && a != b
    // the timestamp order is a partial order
    &&& forall|a: T| #[trigger] a.spec_less_equal(&a)
    &&& forall|a: T, b: T| #[trigger] a.spec_less_equal(&b) && #[trigger] b.spec_less_equal(&a) ==> a == b
    &&& forall|a: T, b: T, c: T| #[trigger] a.spec_less_equal(&b) && #[trigger] b.spec_less_equal(&c) ==> a.spec_less_equal(&c)
    // the summary order is a partial order
    &&& forall|a: T::Summary| #[trigger] a.spec_less_equal(&a)
    &&& forall|a: T::Summary, b: T::Summary| #[trigger] a.spec_less_equal(&b) && #[trigger] b.spec_less_equal(&a) ==> a == b
    &&& forall|a: T::Summary, b: T::Summary, c: T::Summary| #[trigger] a.spec_less_equal(&b) && #[trigger] b.spec_less_equal(&c) ==> a.spec_less_equal(&c)
    // zero is least; composition is monotone, associative, with zero neutral
    &&& forall|s: T::Summary| #[trigger] T::Summary::spec_zero().spec_less_equal(&s)
    // (triggered on the composed terms: a trigger on `spec_less_equal` matches the conclusion
    // and the solver loops)
    &&& forall|s1: T::Summary, s2: T::Summary, s3: T::Summary, s4: T::Summary|
        #![trigger s1.spec_followed_by(&s3), s2.spec_followed_by(&s4)]
        s1.spec_less_equal(&s2) && s3.spec_less_equal(&s4) ==> s1.spec_followed_by(&s3).spec_less_equal(&s2.spec_followed_by(&s4))
    &&& forall|s: T::Summary| #[trigger] s.spec_followed_by(&T::Summary::spec_zero()) == s
    &&& forall|s: T::Summary| #[trigger] T::Summary::spec_zero().spec_followed_by(&s) == s
    &&& forall|a: T::Summary, b: T::Summary, c: T::Summary| #[trigger] a.spec_followed_by(&b).spec_followed_by(&c) == a.spec_followed_by(&b.spec_followed_by(&c))
    // the action: zero acts as the identity, is monotone in both arguments, and composes
    &&& forall|t: T| #[trigger] T::Summary::spec_zero().spec_results_in(t) == t
    &&& forall|t1: T, t2: T, s1: T::Summary, s2: T::Summary|
        #![trigger s1.spec_results_in(t1), s2.spec_results_in(t2)]
        t1.spec_less_equal(&t2) && s1.spec_less_equal(&s2) ==> s1.spec_results_in(t1).spec_less_equal(&s2.spec_results_in(t2))
    &&& forall|t: T, s1: T::Summary, s2: T::Summary| #[trigger] s2.spec_results_in(s1.spec_results_in(t)) == s1.spec_followed_by(&s2).spec_results_in(t)
}

/// The laws give what `MutableAntichain`'s contract and the heap's minimality need.
pub proof fn lemma_laws_antichain<T: Timestamp>()
    requires laws_hold::<T>(),
    ensures antichain_laws::<T>(),
{
    reveal(laws_hold);
    assert(po_of::<T>().wf()) by {
        assert forall|a: T| #[trigger] (po_of::<T>().le)(a, a) by {}
    }
}

/// A timestamp type whose traits' specifications satisfy the dataflow's laws.
pub trait TimestampLaws: Timestamp {
    proof fn lemma_laws()
        ensures laws_hold::<Self>();
}

/// The laws, in the dataflow's terms: the order, the monoid and the action of `g` are those of
/// `T` (`po_of`, `sm_of`, `results_in_of`), so the law parts of `g.wf()` hold.
pub proof fn lemma_laws_dataflow<T: TimestampLaws>(g: Dataflow<T, T::Summary>)
    requires g.po == po_of::<T>(), g.sm == sm_of::<T>(), g.results_in == results_in_of::<T>(),
    ensures g.po.wf(), g.sm.wf(), g.results_in_zero_law(), g.results_in_mono_law(), g.results_in_compose_law(),
{
    T::lemma_laws();
    reveal(laws_hold);
    assert(g.po.wf());
    reveal(Summaries::order_law);
    reveal(Summaries::zero_le_law);
    reveal(Summaries::plus_mono_law);
    reveal(Summaries::monoid_law);
    assert(g.sm.po().wf());
    assert(g.sm.order_law());
    assert(g.sm.zero_le_law());
    assert(g.sm.plus_mono_law());
    assert(g.sm.monoid_law());
    reveal(Dataflow::results_in_zero_law);
    reveal(Dataflow::results_in_mono_law);
    reveal(Dataflow::results_in_compose_law);
    assert forall|s1: T::Summary, s2: T::Summary, s3: T::Summary, s4: T::Summary|
        #[trigger] (g.sm.le)(s1, s2) && #[trigger] (g.sm.le)(s3, s4) implies (g.sm.le)((g.sm.plus)(s1, s3), (g.sm.plus)(s2, s4)) by {
        assert(s1.spec_followed_by(&s3).spec_less_equal(&s2.spec_followed_by(&s4)));
    }
    assert forall|t1: T, t2: T, s1: T::Summary, s2: T::Summary|
        #[trigger] (g.po.le)(t1, t2) && #[trigger] (g.sm.le)(s1, s2) implies (g.po.le)((g.results_in)(t1, s1), (g.results_in)(t2, s2)) by {
        assert(s1.spec_results_in(t1).spec_less_equal(&s2.spec_results_in(t2)));
    }
}

// ---- the instances

impl TimestampLaws for u64 {
    proof fn lemma_laws() {
        reveal(laws_hold);
    }
}

impl TimestampLaws for u32 {
    proof fn lemma_laws() {
        reveal(laws_hold);
    }
}

impl TimestampLaws for usize {
    proof fn lemma_laws() {
        reveal(laws_hold);
    }
}

impl TimestampLaws for Root {
    proof fn lemma_laws() {
        reveal(laws_hold);
        assert forall|a: Root, b: Root| (#[trigger] a.cmp_spec(&b)) == Ordering::Equal <==> a == b by {}
    }
}

/// The pair timestamp and its summary type, named (the method syntax on them is ambiguous for
/// rustc: `PathSummary<T>` is generic in `T`).
pub type PT<A, B> = Product<A, B>;
pub type PS<A, B> = Product<<A as Timestamp>::Summary, <B as Timestamp>::Summary>;

/// Every law of the pair holds componentwise. One lemma per clause of `laws_hold`, each
/// proving its clause from the component laws alone (the whole conjunction at once exhausts the
/// solver), and one lemma assembling them without the component laws in its context.

// -- single-clause accessors of `laws_hold` (a proof that needs one law should not carry
// the other fourteen: the four-variable monotonicity laws make the solver's matching explode)

proof fn law_sum_antisym<T: TimestampLaws>()
    ensures forall|a: <T as Timestamp>::Summary, b: <T as Timestamp>::Summary|
        #[trigger] <<T as Timestamp>::Summary as PartialOrder>::spec_less_equal(&a, &b) && #[trigger] <<T as Timestamp>::Summary as PartialOrder>::spec_less_equal(&b, &a) ==> a == b,
{
    T::lemma_laws();
    reveal(laws_hold);
}

proof fn law_sum_plus_mono<T: TimestampLaws>()
    ensures forall|s1: <T as Timestamp>::Summary, s2: <T as Timestamp>::Summary, s3: <T as Timestamp>::Summary, s4: <T as Timestamp>::Summary|
        #![trigger <<T as Timestamp>::Summary as PathSummary<T>>::spec_followed_by(&s1, &s3), <<T as Timestamp>::Summary as PathSummary<T>>::spec_followed_by(&s2, &s4)]
        <<T as Timestamp>::Summary as PartialOrder>::spec_less_equal(&s1, &s2) && <<T as Timestamp>::Summary as PartialOrder>::spec_less_equal(&s3, &s4)
        ==> <<T as Timestamp>::Summary as PartialOrder>::spec_less_equal(&<<T as Timestamp>::Summary as PathSummary<T>>::spec_followed_by(&s1, &s3), &<<T as Timestamp>::Summary as PathSummary<T>>::spec_followed_by(&s2, &s4)),
{
    T::lemma_laws();
    reveal(laws_hold);
}

proof fn law_action_mono<T: TimestampLaws>()
    ensures forall|t1: T, t2: T, s1: <T as Timestamp>::Summary, s2: <T as Timestamp>::Summary|
        #![trigger <<T as Timestamp>::Summary as PathSummary<T>>::spec_results_in(&s1, t1), <<T as Timestamp>::Summary as PathSummary<T>>::spec_results_in(&s2, t2)]
        <T as PartialOrder>::spec_less_equal(&t1, &t2) && <<T as Timestamp>::Summary as PartialOrder>::spec_less_equal(&s1, &s2)
        ==> <T as PartialOrder>::spec_less_equal(&<<T as Timestamp>::Summary as PathSummary<T>>::spec_results_in(&s1, t1), &<<T as Timestamp>::Summary as PathSummary<T>>::spec_results_in(&s2, t2)),
{
    T::lemma_laws();
    reveal(laws_hold);
}

proof fn lemma_pt_refl<A: TimestampLaws, B: TimestampLaws>()
    ensures
        forall|a: PT<A, B>| #[trigger] <PT<A, B> as PartialOrder>::spec_less_equal(&a, &a),
{
    A::lemma_laws();
    B::lemma_laws();
    reveal(laws_hold);
}

proof fn lemma_pt_antisym<A: TimestampLaws, B: TimestampLaws>()
    ensures
        forall|a: PT<A, B>, b: PT<A, B>| #[trigger] <PT<A, B> as PartialOrder>::spec_less_equal(&a, &b) && #[trigger] <PT<A, B> as PartialOrder>::spec_less_equal(&b, &a) ==> a == b,
{
    A::lemma_laws();
    B::lemma_laws();
    reveal(laws_hold);
    assert forall|a: PT<A, B>, b: PT<A, B>| #[trigger] <PT<A, B> as PartialOrder>::spec_less_equal(&a, &b) && #[trigger] <PT<A, B> as PartialOrder>::spec_less_equal(&b, &a) implies a == b by {
        assert(a.outer == b.outer);
        assert(a.inner == b.inner);
    }
}

proof fn lemma_pt_trans<A: TimestampLaws, B: TimestampLaws>()
    ensures
        forall|a: PT<A, B>, b: PT<A, B>, c: PT<A, B>| #[trigger] <PT<A, B> as PartialOrder>::spec_less_equal(&a, &b) && #[trigger] <PT<A, B> as PartialOrder>::spec_less_equal(&b, &c) ==> <PT<A, B> as PartialOrder>::spec_less_equal(&a, &c),
{
    A::lemma_laws();
    B::lemma_laws();
    reveal(laws_hold);
}

proof fn lemma_ps_refl<A: TimestampLaws, B: TimestampLaws>()
    ensures
        forall|a: PS<A, B>| #[trigger] <PS<A, B> as PartialOrder>::spec_less_equal(&a, &a),
{
    A::lemma_laws();
    B::lemma_laws();
    reveal(laws_hold);
}

proof fn lemma_ps_antisym<A: TimestampLaws, B: TimestampLaws>()
    ensures
        forall|a: PS<A, B>, b: PS<A, B>| #[trigger] <PS<A, B> as PartialOrder>::spec_less_equal(&a, &b) && #[trigger] <PS<A, B> as PartialOrder>::spec_less_equal(&b, &a) ==> a == b,
{
    law_sum_antisym::<A>();
    law_sum_antisym::<B>();
    assert forall|a: PS<A, B>, b: PS<A, B>| #[trigger] <PS<A, B> as PartialOrder>::spec_less_equal(&a, &b) && #[trigger] <PS<A, B> as PartialOrder>::spec_less_equal(&b, &a) implies a == b by {
        assert(a.outer == b.outer);
        assert(a.inner == b.inner);
    }
}

proof fn lemma_ps_trans<A: TimestampLaws, B: TimestampLaws>()
    ensures
        forall|a: PS<A, B>, b: PS<A, B>, c: PS<A, B>| #[trigger] <PS<A, B> as PartialOrder>::spec_less_equal(&a, &b) && #[trigger] <PS<A, B> as PartialOrder>::spec_less_equal(&b, &c) ==> <PS<A, B> as PartialOrder>::spec_less_equal(&a, &c),
{
    A::lemma_laws();
    B::lemma_laws();
    reveal(laws_hold);
}

proof fn lemma_ps_zero_le<A: TimestampLaws, B: TimestampLaws>()
    ensures
        forall|s: PS<A, B>| #[trigger] <PS<A, B> as PartialOrder>::spec_less_equal(&<PS<A, B> as PathSummary<PT<A, B>>>::spec_zero(), &s),
{
    A::lemma_laws();
    B::lemma_laws();
    reveal(laws_hold);
}

/// Monotonicity of the pair's composition at one instance, from the components' (a four-variable
/// quantifier with two trigger terms is what exhausts the solver; instantiated, it is one step).
proof fn lemma_ps_plus_mono_at<A: Timestamp, B: Timestamp>(s1: PS<A, B>, s2: PS<A, B>, s3: PS<A, B>, s4: PS<A, B>)
    requires
        <<A as Timestamp>::Summary as PartialOrder>::spec_less_equal(&<<A as Timestamp>::Summary as PathSummary<A>>::spec_followed_by(&s1.outer, &s3.outer), &<<A as Timestamp>::Summary as PathSummary<A>>::spec_followed_by(&s2.outer, &s4.outer)),
        <<B as Timestamp>::Summary as PartialOrder>::spec_less_equal(&<<B as Timestamp>::Summary as PathSummary<B>>::spec_followed_by(&s1.inner, &s3.inner), &<<B as Timestamp>::Summary as PathSummary<B>>::spec_followed_by(&s2.inner, &s4.inner)),
    ensures
        <PS<A, B> as PartialOrder>::spec_less_equal(&<PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&s1, &s3), &<PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&s2, &s4)),
{
}

proof fn lemma_ps_plus_mono<A: TimestampLaws, B: TimestampLaws>()
    ensures
        forall|s1: PS<A, B>, s2: PS<A, B>, s3: PS<A, B>, s4: PS<A, B>|
            #![trigger <PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&s1, &s3), <PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&s2, &s4)]
            <PS<A, B> as PartialOrder>::spec_less_equal(&s1, &s2) && <PS<A, B> as PartialOrder>::spec_less_equal(&s3, &s4)
            ==> <PS<A, B> as PartialOrder>::spec_less_equal(&<PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&s1, &s3), &<PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&s2, &s4)),
{
    law_sum_plus_mono::<A>();
    law_sum_plus_mono::<B>();
    assert forall|s1: PS<A, B>, s2: PS<A, B>, s3: PS<A, B>, s4: PS<A, B>|
        #![trigger <PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&s1, &s3), <PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&s2, &s4)]
        <PS<A, B> as PartialOrder>::spec_less_equal(&s1, &s2) && <PS<A, B> as PartialOrder>::spec_less_equal(&s3, &s4)
        implies <PS<A, B> as PartialOrder>::spec_less_equal(&<PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&s1, &s3), &<PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&s2, &s4)) by {
        assert(<<A as Timestamp>::Summary as PartialOrder>::spec_less_equal(&s1.outer, &s2.outer) && <<A as Timestamp>::Summary as PartialOrder>::spec_less_equal(&s3.outer, &s4.outer));
        assert(<<B as Timestamp>::Summary as PartialOrder>::spec_less_equal(&s1.inner, &s2.inner) && <<B as Timestamp>::Summary as PartialOrder>::spec_less_equal(&s3.inner, &s4.inner));
        lemma_ps_plus_mono_at::<A, B>(s1, s2, s3, s4);
    }
}

proof fn lemma_ps_zero_right<A: TimestampLaws, B: TimestampLaws>()
    ensures
        forall|s: PS<A, B>| #[trigger] <PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&s, &<PS<A, B> as PathSummary<PT<A, B>>>::spec_zero()) == s,
{
    A::lemma_laws();
    B::lemma_laws();
    reveal(laws_hold);
}

proof fn lemma_ps_zero_left<A: TimestampLaws, B: TimestampLaws>()
    ensures
        forall|s: PS<A, B>| #[trigger] <PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&<PS<A, B> as PathSummary<PT<A, B>>>::spec_zero(), &s) == s,
{
    A::lemma_laws();
    B::lemma_laws();
    reveal(laws_hold);
}

proof fn lemma_ps_assoc<A: TimestampLaws, B: TimestampLaws>()
    ensures
        forall|a: PS<A, B>, b: PS<A, B>, c: PS<A, B>|
            #[trigger] <PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&<PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&a, &b), &c) == <PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&a, &<PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&b, &c)),
{
    A::lemma_laws();
    B::lemma_laws();
    reveal(laws_hold);
}

proof fn lemma_ps_zero_action<A: TimestampLaws, B: TimestampLaws>()
    ensures
        forall|t: PT<A, B>| #[trigger] <PS<A, B> as PathSummary<PT<A, B>>>::spec_results_in(&<PS<A, B> as PathSummary<PT<A, B>>>::spec_zero(), t) == t,
{
    A::lemma_laws();
    B::lemma_laws();
    reveal(laws_hold);
}

proof fn lemma_ps_action_mono<A: TimestampLaws, B: TimestampLaws>()
    ensures
        forall|t1: PT<A, B>, t2: PT<A, B>, s1: PS<A, B>, s2: PS<A, B>|
            #![trigger <PS<A, B> as PathSummary<PT<A, B>>>::spec_results_in(&s1, t1), <PS<A, B> as PathSummary<PT<A, B>>>::spec_results_in(&s2, t2)]
            <PT<A, B> as PartialOrder>::spec_less_equal(&t1, &t2) && <PS<A, B> as PartialOrder>::spec_less_equal(&s1, &s2)
            ==> <PT<A, B> as PartialOrder>::spec_less_equal(&<PS<A, B> as PathSummary<PT<A, B>>>::spec_results_in(&s1, t1), &<PS<A, B> as PathSummary<PT<A, B>>>::spec_results_in(&s2, t2)),
{
    law_action_mono::<A>();
    law_action_mono::<B>();
    assert forall|t1: PT<A, B>, t2: PT<A, B>, s1: PS<A, B>, s2: PS<A, B>|
        #![trigger <PS<A, B> as PathSummary<PT<A, B>>>::spec_results_in(&s1, t1), <PS<A, B> as PathSummary<PT<A, B>>>::spec_results_in(&s2, t2)]
        <PT<A, B> as PartialOrder>::spec_less_equal(&t1, &t2) && <PS<A, B> as PartialOrder>::spec_less_equal(&s1, &s2)
        implies <PT<A, B> as PartialOrder>::spec_less_equal(&<PS<A, B> as PathSummary<PT<A, B>>>::spec_results_in(&s1, t1), &<PS<A, B> as PathSummary<PT<A, B>>>::spec_results_in(&s2, t2)) by {
        assert(<A as PartialOrder>::spec_less_equal(&t1.outer, &t2.outer) && <<A as Timestamp>::Summary as PartialOrder>::spec_less_equal(&s1.outer, &s2.outer));
        assert(<A as PartialOrder>::spec_less_equal(&<<A as Timestamp>::Summary as PathSummary<A>>::spec_results_in(&s1.outer, t1.outer), &<<A as Timestamp>::Summary as PathSummary<A>>::spec_results_in(&s2.outer, t2.outer)));
        assert(<B as PartialOrder>::spec_less_equal(&t1.inner, &t2.inner) && <<B as Timestamp>::Summary as PartialOrder>::spec_less_equal(&s1.inner, &s2.inner));
        assert(<B as PartialOrder>::spec_less_equal(&<<B as Timestamp>::Summary as PathSummary<B>>::spec_results_in(&s1.inner, t1.inner), &<<B as Timestamp>::Summary as PathSummary<B>>::spec_results_in(&s2.inner, t2.inner)));
    }
}

proof fn lemma_ps_action_compose<A: TimestampLaws, B: TimestampLaws>()
    ensures
        forall|t: PT<A, B>, s1: PS<A, B>, s2: PS<A, B>|
            #[trigger] <PS<A, B> as PathSummary<PT<A, B>>>::spec_results_in(&s2, <PS<A, B> as PathSummary<PT<A, B>>>::spec_results_in(&s1, t)) == <PS<A, B> as PathSummary<PT<A, B>>>::spec_results_in(&<PS<A, B> as PathSummary<PT<A, B>>>::spec_followed_by(&s1, &s2), t),
{
    A::lemma_laws();
    B::lemma_laws();
    reveal(laws_hold);
}

proof fn lemma_ps_obeys<A: TimestampLaws, B: TimestampLaws>()
    ensures
        <PT<A, B> as PartialOrder>::obeys_order_spec(),
        <PS<A, B> as PartialOrder>::obeys_order_spec(),
        <PS<A, B> as PathSummary<PT<A, B>>>::obeys_summary_spec(),
{
    A::lemma_laws();
    B::lemma_laws();
    reveal(laws_hold);
}

/// The assembly: every clause is a lemma above; the component laws stay out of this context.
pub proof fn lemma_product_laws<A: TimestampLaws, B: TimestampLaws>()
    ensures laws_hold::<PT<A, B>>(),
{
    A::lemma_laws();
    B::lemma_laws();
    lemma_laws_antichain::<A>();
    lemma_laws_antichain::<B>();
    lemma_antichain_laws_product::<A, B>();
    lemma_ps_obeys::<A, B>();
    lemma_pt_refl::<A, B>();
    lemma_pt_antisym::<A, B>();
    lemma_pt_trans::<A, B>();
    lemma_ps_refl::<A, B>();
    lemma_ps_antisym::<A, B>();
    lemma_ps_trans::<A, B>();
    lemma_ps_zero_le::<A, B>();
    lemma_ps_plus_mono::<A, B>();
    lemma_ps_zero_right::<A, B>();
    lemma_ps_zero_left::<A, B>();
    lemma_ps_assoc::<A, B>();
    lemma_ps_zero_action::<A, B>();
    lemma_ps_action_mono::<A, B>();
    lemma_ps_action_compose::<A, B>();
    reveal(laws_hold);
}

impl<TOuter: TimestampLaws, TInner: TimestampLaws> TimestampLaws for Product<TOuter, TInner> {
    proof fn lemma_laws() {
        lemma_product_laws::<TOuter, TInner>();
    }
}


// ---------------------------------------------------------------------
// Part 2: locations, views, the dataflow of a tracker
// ---------------------------------------------------------------------

// -- locations: numbered `0..nl` by operator, each operator's targets then its sources (the
//    order `Builder::is_acyclic` uses); `shape[n] = (inputs, outputs)` of operator `n`

/// The index of operator `n`'s first location.
pub open spec fn node_offset(shape: Seq<(int, int)>, n: int) -> int
    decreases n,
{
    if n <= 0 { 0 } else { node_offset(shape, n - 1) + shape[n - 1].0 + shape[n - 1].1 }
}

/// The number of locations.
pub open spec fn num_locations(shape: Seq<(int, int)>) -> int {
    node_offset(shape, shape.len() as int)
}

/// The location's index.
pub open spec fn loc_index(shape: Seq<(int, int)>, l: Location) -> int {
    node_offset(shape, l.node as int) + match l.port {
        Port::Target(p) => p as int,
        Port::Source(p) => shape[l.node as int].0 + p as int,
    }
}

/// The operator whose locations hold index `i`: the first `n` (from `from`) with
/// `i < node_offset(n + 1)`.
pub open spec fn node_of_index_from(shape: Seq<(int, int)>, i: int, from: int) -> int
    decreases shape.len() - from,
{
    if from >= shape.len() { from } else if i < node_offset(shape, from + 1) { from } else { node_of_index_from(shape, i, from + 1) }
}

pub open spec fn node_of_index(shape: Seq<(int, int)>, i: int) -> int {
    node_of_index_from(shape, i, 0)
}

/// The location at index `i`.
pub open spec fn loc_of_index(shape: Seq<(int, int)>, i: int) -> Location {
    let n = node_of_index(shape, i);
    let off = i - node_offset(shape, n);
    if off < shape[n].0 {
        Location { node: n as usize, port: Port::Target(off as usize) }
    } else {
        Location { node: n as usize, port: Port::Source((off - shape[n].0) as usize) }
    }
}

/// A shape whose counts are non-negative (every shape of a tracker is).
pub open spec fn shape_nonneg(shape: Seq<(int, int)>) -> bool {
    forall|n: int| 0 <= n < shape.len() ==> (#[trigger] shape[n]).0 >= 0 && shape[n].1 >= 0
}

pub proof fn lemma_node_offset_mono(shape: Seq<(int, int)>, a: int, b: int)
    requires shape_nonneg(shape), 0 <= a <= b <= shape.len(),
    ensures node_offset(shape, a) <= node_offset(shape, b),
    decreases b - a,
{
    if a < b {
        lemma_node_offset_mono(shape, a, b - 1);
    }
}

/// The index of a location in range is in `0..nl`, and the location is read back from it.
pub proof fn lemma_loc_index_inverse(shape: Seq<(int, int)>, l: Location)
    requires shape_nonneg(shape), Tracker::<u64>::loc_ok(shape, l),
    ensures
        0 <= loc_index(shape, l) < num_locations(shape),
        loc_of_index(shape, loc_index(shape, l)) == l,
{
    let n = l.node as int;
    let i = loc_index(shape, l);
    lemma_node_offset_mono(shape, 0, n);
    lemma_node_offset_mono(shape, n + 1, shape.len() as int);
    assert(node_offset(shape, n + 1) == node_offset(shape, n) + shape[n].0 + shape[n].1);
    lemma_node_of_index_from_found(shape, i, 0, n);
}

/// `node_of_index_from(i, from) == n` when `from <= n` and `i` lies in operator `n`'s range.
proof fn lemma_node_of_index_from_found(shape: Seq<(int, int)>, i: int, from: int, n: int)
    requires
        shape_nonneg(shape), 0 <= from <= n < shape.len(),
        node_offset(shape, n) <= i < node_offset(shape, n + 1),
    ensures node_of_index_from(shape, i, from) == n,
    decreases n - from,
{
    if from < n {
        lemma_node_offset_mono(shape, from + 1, n);
        lemma_node_of_index_from_found(shape, i, from + 1, n);
    }
}

/// An index in `0..nl` names a location in range, and reads back to itself.
pub proof fn lemma_index_loc_inverse(shape: Seq<(int, int)>, i: int)
    requires shape_nonneg(shape), 0 <= i < num_locations(shape), num_locations(shape) <= usize::MAX, shape.len() <= usize::MAX,
    ensures
        Tracker::<u64>::loc_ok(shape, loc_of_index(shape, i)),
        loc_index(shape, loc_of_index(shape, i)) == i,
{
    let n = node_of_index(shape, i);
    lemma_node_of_index_in_range(shape, i, 0);
    assert(0 <= n < shape.len());
    assert(node_offset(shape, n) <= i < node_offset(shape, n + 1));
    assert(node_offset(shape, n + 1) == node_offset(shape, n) + shape[n].0 + shape[n].1);
    let off = i - node_offset(shape, n);
    assert(0 <= off < shape[n].0 + shape[n].1);
    lemma_node_offset_mono(shape, 0, n);
    assert(node_offset(shape, n) >= 0);
    assert(off <= i);
    let l = loc_of_index(shape, i);
    assert(l.node as int == n);
    if off < shape[n].0 {
        assert(l.port == Port::Target(off as usize));
        assert((off as usize) as int == off);
    } else {
        assert(l.port == Port::Source((off - shape[n].0) as usize));
        assert(((off - shape[n].0) as usize) as int == off - shape[n].0);
    }
}

/// `node_of_index_from(i, from)` lands on the operator whose range holds `i`, when `i` is at or
/// past operator `from`'s start.
proof fn lemma_node_of_index_in_range(shape: Seq<(int, int)>, i: int, from: int)
    requires
        shape_nonneg(shape), 0 <= from <= shape.len(),
        node_offset(shape, from) <= i < num_locations(shape),
    ensures
        ({
            let n = node_of_index_from(shape, i, from);
            &&& 0 <= n < shape.len()
            &&& node_offset(shape, n) <= i < node_offset(shape, n + 1)
        }),
    decreases shape.len() - from,
{
    if from >= shape.len() {
        assert(false);
    } else if i < node_offset(shape, from + 1) {
    } else {
        lemma_node_of_index_in_range(shape, i, from + 1);
    }
}

// -- views: signed multisets

/// One entry folded into a signed multiset.
pub open spec fn zmset_step<K>(acc: ZMset<K>, e: (K, i64)) -> ZMset<K> {
    acc.add(ZMset::single(e.0, e.1 as int))
}

/// The signed multiset a list of `(key, delta)` entries folds to (a `fold_left`, so vstd's
/// permutation lemma applies: compaction permutes the entries).
pub open spec fn zmset_of<K>(s: Seq<(K, i64)>) -> ZMset<K> {
    s.fold_left(ZMset::<K>::empty(), |acc: ZMset<K>, e: (K, i64)| zmset_step(acc, e))
}

/// The count of `t` among the entries: the sum of the deltas at key `t`.
pub open spec fn key_sum<K>(s: Seq<(K, i64)>, t: K) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { key_sum(s.drop_last(), t) + contrib(s.last(), t) }
}

/// The total absolute delta of the entries (the bound under which `i64` arithmetic on them is
/// exact: every partial sum of a subset is within it).
pub open spec fn abs_sum<K>(s: Seq<(K, i64)>) -> int
    decreases s.len(),
{
    if s.len() == 0 { 0 } else { abs_sum(s.drop_last()) + abs_i64(s.last().1) }
}

/// `|x|` of a delta, as an integer (`|i64::MIN|` is `i64::MAX + 1`).
pub open spec fn abs_i64(x: i64) -> int {
    if x >= 0 { x as int } else { -(x as int) }
}

/// What one entry contributes to the count of `t`.
pub open spec fn contrib<K>(e: (K, i64), t: K) -> int {
    if e.0 == t { e.1 as int } else { 0 }
}

/// The fold's count is the key sum.
pub proof fn lemma_zmset_of_zcount<K>(s: Seq<(K, i64)>, t: K)
    ensures zmset_of(s).zcount(t) == key_sum(s, t),
    decreases s.len(),
{
    if s.len() == 0 {
        lemma_zcount_empty::<K>(t);
    } else {
        lemma_zmset_of_zcount(s.drop_last(), t);
        let e = s.last();
        assert(zmset_of(s) == zmset_step(zmset_of(s.drop_last()), e));
        lemma_zcount_add(zmset_of(s.drop_last()), ZMset::single(e.0, e.1 as int), t);
        lemma_zcount_single(e.0, e.1 as int, t);
    }
}

/// Two folds with the same key sums are the same multiset (the fold's maps are canonical).
pub proof fn lemma_zmset_of_ext<K>(s1: Seq<(K, i64)>, s2: Seq<(K, i64)>)
    requires forall|t: K| key_sum(s1, t) == key_sum(s2, t),
    ensures zmset_of(s1) == zmset_of(s2),
{
    lemma_zmset_of_wf(s1);
    lemma_zmset_of_wf(s2);
    assert forall|t: K| zmset_of(s1).zcount(t) == zmset_of(s2).zcount(t) by {
        lemma_zmset_of_zcount(s1, t);
        lemma_zmset_of_zcount(s2, t);
    }
    lemma_ext(zmset_of(s1), zmset_of(s2));
}

/// The fold is canonical (its domain is its support).
pub proof fn lemma_zmset_of_wf<K>(s: Seq<(K, i64)>)
    ensures zmset_of(s).wf(),
    decreases s.len(),
{
    if s.len() == 0 {
        crate::protocol::Timely::zmset::lemma_empty_wf::<K>();
    } else {
        lemma_zmset_of_wf(s.drop_last());
        let e = s.last();
        crate::protocol::Timely::zmset::lemma_single_wf(e.0, e.1 as int);
        crate::protocol::Timely::zmset::lemma_add_wf(zmset_of(s.drop_last()), ZMset::single(e.0, e.1 as int));
    }
}

/// Folding is insensitive to the order of the entries.
pub proof fn lemma_zmset_of_perm<K>(s1: Seq<(K, i64)>, s2: Seq<(K, i64)>)
    requires s1.to_multiset() == s2.to_multiset(),
    ensures zmset_of(s1) == zmset_of(s2),
{
    let f = |acc: ZMset<K>, e: (K, i64)| zmset_step(acc, e);
    assert forall|x: (K, i64), y: (K, i64), v: ZMset<K>| #[trigger] f(f(v, x), y) == f(f(v, y), x) by {
        let a = f(f(v, x), y);
        let b = f(f(v, y), x);
        lemma_zmset_of_wf_step(v, x, y);
        assert forall|t: K| a.zcount(t) == b.zcount(t) by {
            lemma_zcount_add(f(v, x), ZMset::single(y.0, y.1 as int), t);
            lemma_zcount_add(v, ZMset::single(x.0, x.1 as int), t);
            lemma_zcount_add(f(v, y), ZMset::single(x.0, x.1 as int), t);
            lemma_zcount_add(v, ZMset::single(y.0, y.1 as int), t);
        }
        lemma_ext(a, b);
    }
    assert(commutative_foldl(f));
    lemma_fold_left_permutation(s1, s2, f, ZMset::<K>::empty());
}

/// Two steps of the fold are canonical multisets (what `lemma_ext` needs).
proof fn lemma_zmset_of_wf_step<K>(v: ZMset<K>, x: (K, i64), y: (K, i64))
    ensures zmset_step(zmset_step(v, x), y).wf(), zmset_step(zmset_step(v, y), x).wf(),
{
    crate::protocol::Timely::zmset::lemma_single_wf(x.0, x.1 as int);
    crate::protocol::Timely::zmset::lemma_single_wf(y.0, y.1 as int);
    crate::protocol::Timely::zmset::lemma_add_wf(v, ZMset::single(x.0, x.1 as int));
    crate::protocol::Timely::zmset::lemma_add_wf(zmset_step(v, x), ZMset::single(y.0, y.1 as int));
    crate::protocol::Timely::zmset::lemma_add_wf(v, ZMset::single(y.0, y.1 as int));
    crate::protocol::Timely::zmset::lemma_add_wf(zmset_step(v, y), ZMset::single(x.0, x.1 as int));
}

/// The key sums of a permutation agree (through the folds).
pub proof fn lemma_key_sum_perm<K>(s1: Seq<(K, i64)>, s2: Seq<(K, i64)>, t: K)
    requires s1.to_multiset() == s2.to_multiset(),
    ensures key_sum(s1, t) == key_sum(s2, t),
{
    lemma_zmset_of_perm(s1, s2);
    lemma_zmset_of_zcount(s1, t);
    lemma_zmset_of_zcount(s2, t);
}

/// `abs_sum` as a commutative fold, hence insensitive to order too.
pub open spec fn abs_step<K>(acc: int, e: (K, i64)) -> int {
    acc + abs_i64(e.1)
}

pub proof fn lemma_abs_sum_fold<K>(s: Seq<(K, i64)>)
    ensures abs_sum(s) == s.fold_left(0int, |acc: int, e: (K, i64)| abs_step(acc, e)),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_abs_sum_fold(s.drop_last());
    }
}

pub proof fn lemma_abs_sum_perm<K>(s1: Seq<(K, i64)>, s2: Seq<(K, i64)>)
    requires s1.to_multiset() == s2.to_multiset(),
    ensures abs_sum(s1) == abs_sum(s2),
{
    let f = |acc: int, e: (K, i64)| abs_step(acc, e);
    assert(commutative_foldl(f));
    lemma_fold_left_permutation(s1, s2, f, 0int);
    lemma_abs_sum_fold(s1);
    lemma_abs_sum_fold(s2);
}

pub proof fn lemma_abs_sum_nonneg<K>(s: Seq<(K, i64)>)
    ensures abs_sum(s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 { lemma_abs_sum_nonneg(s.drop_last()); }
}

/// A key's sum is bounded by the total absolute delta.
pub proof fn lemma_key_sum_bound<K>(s: Seq<(K, i64)>, t: K)
    ensures -abs_sum(s) <= key_sum(s, t) <= abs_sum(s),
    decreases s.len(),
{
    if s.len() > 0 { lemma_key_sum_bound(s.drop_last(), t); }
}

// -------------------------------------------------------------------------------------------
// Keys: the laws of `Eq`/`Ord` the batch's compaction relies on
// -------------------------------------------------------------------------------------------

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

pub proof fn lemma_key_laws_u64() ensures key_laws::<u64>() {}
pub proof fn lemma_key_laws_u32() ensures key_laws::<u32>() {}
pub proof fn lemma_key_laws_usize() ensures key_laws::<usize>() {}

/// The product of two lawful key types is lawful (lexicographic `cmp`).
pub proof fn lemma_key_laws_product<A: Ord, B: Ord>()
    requires key_laws::<A>(), key_laws::<B>(),
    ensures key_laws::<crate::ports::timely::order::Product<A, B>>(),
{
    assert forall|a: PT<A, B>, b: PT<A, B>| (#[trigger] a.cmp_spec(&b)) == Ordering::Less
        <==> b.cmp_spec(&a) == Ordering::Greater by {
        let _ = a.outer.cmp_spec(&b.outer);
        let _ = b.outer.cmp_spec(&a.outer);
        let _ = a.inner.cmp_spec(&b.inner);
        let _ = b.inner.cmp_spec(&a.inner);
    }
}

pub proof fn lemma_key_laws_port() ensures key_laws::<Port>() {
    assert forall|a: Port, b: Port| (#[trigger] a.cmp_spec(&b)) == Ordering::Equal <==> a == b by {
        match (a, b) { (Port::Target(x), Port::Target(y)) => {}, (Port::Source(x), Port::Source(y)) => {}, _ => {} }
    }
    assert forall|a: Port, b: Port| (#[trigger] a.cmp_spec(&b)) == Ordering::Less <==> b.cmp_spec(&a) == Ordering::Greater by {
        match (a, b) { (Port::Target(x), Port::Target(y)) => {}, (Port::Source(x), Port::Source(y)) => {}, _ => {} }
    }
}

pub proof fn lemma_key_laws_location() ensures key_laws::<Location>() {
    lemma_key_laws_port();
}

pub proof fn lemma_key_laws_target() ensures key_laws::<Target>() {}
pub proof fn lemma_key_laws_source() ensures key_laws::<Source>() {}

/// A pair of lawful key types is lawful (vstd's lexicographic tuple specs).
pub proof fn lemma_key_laws_pair<A: Ord, B: Ord>()
    requires key_laws::<A>(), key_laws::<B>(),
    ensures key_laws::<(A, B)>(),
{
    assert forall|a: (A, B), b: (A, B)| (#[trigger] a.cmp_spec(&b)) == Ordering::Less <==> b.cmp_spec(&a) == Ordering::Greater by {
        let _ = a.0.cmp_spec(&b.0);
        let _ = b.0.cmp_spec(&a.0);
        let _ = a.1.cmp_spec(&b.1);
        let _ = b.1.cmp_spec(&a.1);
    }
}

/// Keys sorted non-decreasingly (what `sort_by_first_key` leaves).
pub open spec fn sorted_le<K: Ord>(s: Seq<(K, i64)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]).0.cmp_spec(&(#[trigger] s[j]).0) != Ordering::Greater
}

/// Of two entries with the same key only the later may be non-zero (what the merge loop leaves).
pub open spec fn only_last<K>(s: Seq<(K, i64)>) -> bool {
    forall|j: int, k: int| 0 <= j < k < s.len() && (#[trigger] s[j]).0 == (#[trigger] s[k]).0 ==> s[j].1 == 0
}

/// The canonical form `ChangeBatch::compact` leaves: keys strictly sorted (by `Ord`), hence
/// distinct, so each entry carries exactly its key's count (`lemma_canonical_exact`). Deltas
/// are non-zero except in a batch of one entry, which `compact` leaves alone (finding D3-1).
pub open spec fn canonical<K: Ord>(s: Seq<(K, i64)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]).0.cmp_spec(&(#[trigger] s[j]).0) == Ordering::Less
}

proof fn lemma_ordering_third(o: Ordering)
    requires o != Ordering::Greater, o != Ordering::Equal,
    ensures o == Ordering::Less,
{
    match o { Ordering::Less => {}, Ordering::Equal => {}, Ordering::Greater => {} }
}

/// Under the laws, canonical keys are distinct.
pub proof fn lemma_canonical_distinct<K: Ord>(s: Seq<(K, i64)>, i: int, j: int)
    requires key_laws::<K>(), canonical(s), 0 <= i < s.len(), 0 <= j < s.len(), i != j,
    ensures s[i].0 != s[j].0,
{
    if i < j { assert(s[i].0.cmp_spec(&s[j].0) == Ordering::Less); }
    else { assert(s[j].0.cmp_spec(&s[i].0) == Ordering::Less); }
}

// --- key_sum / abs_sum algebra ---

pub proof fn lemma_key_sum_push<K>(s: Seq<(K, i64)>, e: (K, i64), t: K)
    ensures key_sum(s.push(e), t) == key_sum(s, t) + contrib(e, t),
{
    assert(s.push(e).drop_last() =~= s);
}

pub proof fn lemma_abs_sum_push<K>(s: Seq<(K, i64)>, e: (K, i64))
    ensures abs_sum(s.push(e)) == abs_sum(s) + abs_i64(e.1),
{
    assert(s.push(e).drop_last() =~= s);
}

pub proof fn lemma_zmset_of_push<K>(s: Seq<(K, i64)>, e: (K, i64))
    ensures zmset_of(s.push(e)) == zmset_step(zmset_of(s), e),
{
    assert(s.push(e).drop_last() =~= s);
}

pub proof fn lemma_key_sum_add<K>(a: Seq<(K, i64)>, b: Seq<(K, i64)>, t: K)
    ensures key_sum(a + b, t) == key_sum(a, t) + key_sum(b, t),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_key_sum_add(a, b.drop_last(), t);
    }
}

pub proof fn lemma_abs_sum_add<K>(a: Seq<(K, i64)>, b: Seq<(K, i64)>)
    ensures abs_sum(a + b) == abs_sum(a) + abs_sum(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_abs_sum_add(a, b.drop_last());
    }
}

/// The fold of a concatenation is the sum of the folds.
pub proof fn lemma_zmset_of_add<K>(a: Seq<(K, i64)>, b: Seq<(K, i64)>)
    ensures zmset_of(a + b) == zmset_of(a).add(zmset_of(b)),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        lemma_zmset_of_wf(a);
        crate::protocol::Timely::zmset::lemma_add_empty(zmset_of(a));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_zmset_of_add(a, b.drop_last());
        let e = b.last();
        crate::protocol::Timely::zmset::lemma_add_assoc(zmset_of(a), zmset_of(b.drop_last()), ZMset::single(e.0, e.1 as int));
    }
}

pub proof fn lemma_key_sum_update<K>(s: Seq<(K, i64)>, i: int, e: (K, i64), t: K)
    requires 0 <= i < s.len(),
    ensures key_sum(s.update(i, e), t) == key_sum(s, t) - contrib(s[i], t) + contrib(e, t),
    decreases s.len(),
{
    let u = s.update(i, e);
    if i == s.len() - 1 {
        assert(u.drop_last() =~= s.drop_last());
    } else {
        assert(u.drop_last() =~= s.drop_last().update(i, e));
        lemma_key_sum_update(s.drop_last(), i, e, t);
    }
}

pub proof fn lemma_abs_sum_update<K>(s: Seq<(K, i64)>, i: int, e: (K, i64))
    requires 0 <= i < s.len(),
    ensures abs_sum(s.update(i, e)) == abs_sum(s) - abs_i64(s[i].1) + abs_i64(e.1),
    decreases s.len(),
{
    let u = s.update(i, e);
    if i == s.len() - 1 {
        assert(u.drop_last() =~= s.drop_last());
    } else {
        assert(u.drop_last() =~= s.drop_last().update(i, e));
        lemma_abs_sum_update(s.drop_last(), i, e);
    }
}

pub proof fn lemma_abs_sum_one<K>(s: Seq<(K, i64)>, i: int)
    requires 0 <= i < s.len(),
    ensures abs_i64(s[i].1) <= abs_sum(s),
    decreases s.len(),
{
    if i == s.len() - 1 {
        lemma_abs_sum_nonneg(s.drop_last());
    } else {
        lemma_abs_sum_one(s.drop_last(), i);
    }
}

/// Two distinct entries' magnitudes fit together in the total.
pub proof fn lemma_abs_sum_pair<K>(s: Seq<(K, i64)>, i: int, j: int)
    requires 0 <= i < s.len(), 0 <= j < s.len(), i != j,
    ensures abs_i64(s[i].1) + abs_i64(s[j].1) <= abs_sum(s),
    decreases s.len(),
{
    if i == s.len() - 1 {
        lemma_abs_sum_one(s.drop_last(), j);
    } else if j == s.len() - 1 {
        lemma_abs_sum_one(s.drop_last(), i);
    } else {
        lemma_abs_sum_pair(s.drop_last(), i, j);
    }
}

pub proof fn lemma_key_sum_absent<K>(s: Seq<(K, i64)>, t: K)
    requires forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).0 != t,
    ensures key_sum(s, t) == 0,
    decreases s.len(),
{
    if s.len() > 0 { lemma_key_sum_absent(s.drop_last(), t); }
}

/// In canonical form each entry is its key's count.
pub proof fn lemma_canonical_exact<K: Ord>(s: Seq<(K, i64)>, i: int)
    requires key_laws::<K>(), canonical(s), 0 <= i < s.len(),
    ensures key_sum(s, s[i].0) == s[i].1,
    decreases s.len(),
{
    let t = s[i].0;
    if i == s.len() - 1 {
        assert forall|j: int| 0 <= j < s.drop_last().len() implies (#[trigger] s.drop_last()[j]).0 != t by {
            lemma_canonical_distinct(s, j, i);
        }
        lemma_key_sum_absent(s.drop_last(), t);
    } else {
        lemma_canonical_distinct(s, i, s.len() - 1);
        lemma_canonical_exact(s.drop_last(), i);
    }
}

// --- the compaction's two passes ---

/// Filtering the zero entries out keeps every count and the total magnitude.
pub proof fn lemma_filter_nonzero_sums<K>(s: Seq<(K, i64)>, t: K)
    ensures
        key_sum(s.filter(nonzero_delta::<K>()), t) == key_sum(s, t),
        abs_sum(s.filter(nonzero_delta::<K>())) == abs_sum(s),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        lemma_filter_nonzero_sums(s.drop_last(), t);
        let f = s.drop_last().filter(nonzero_delta::<K>());
        if nonzero_delta::<K>()(s.last()) {
            lemma_key_sum_push(f, s.last(), t);
            lemma_abs_sum_push(f, s.last());
        }
    }
}

/// Sorted, with only the last of each run non-zero: the non-zero entries are canonical.
pub proof fn lemma_filter_canonical<K: Ord>(s: Seq<(K, i64)>)
    requires key_laws::<K>(), sorted_le(s), only_last(s),
    ensures canonical(s.filter(nonzero_delta::<K>())),
    decreases s.len(),
{
    reveal(Seq::filter);
    if s.len() > 0 {
        let s1 = s.drop_last();
        assert(sorted_le(s1));
        assert(only_last(s1));
        lemma_filter_canonical(s1);
        let f1 = s1.filter(nonzero_delta::<K>());
        let last = s.last();
        if nonzero_delta::<K>()(last) {
            let f = f1.push(last);
            assert forall|p: int, q: int| 0 <= p < q < f.len()
                implies (#[trigger] f[p]).0.cmp_spec(&(#[trigger] f[q]).0) == Ordering::Less by {
                if q < f1.len() {
                    assert(f[p] == f1[p] && f[q] == f1[q]);
                } else {
                    assert(f[q] == last);
                    assert(f[p] == f1[p]);
                    s1.lemma_filter_contains_rev(nonzero_delta::<K>(), f1[p]);
                    let j = choose|j: int| 0 <= j < s1.len() && s1[j] == f1[p];
                    assert(s[j] == f1[p]);
                    s1.lemma_filter_pred(nonzero_delta::<K>(), p);
                    assert(s[j].1 != 0);
                    assert(s[j].0.cmp_spec(&last.0) != Ordering::Greater);
                    if s[j].0 == s[s.len() - 1].0 { assert(s[j].1 == 0); }
                    assert(s[j].0.cmp_spec(&last.0) != Ordering::Equal);
                    lemma_ordering_third(s[j].0.cmp_spec(&last.0));
                }
            }
        }
    }
}

/// Sorted with the merge loop's adjacent property: whole runs are zero but for their last.
pub proof fn lemma_sorted_only_last<K: Ord>(s: Seq<(K, i64)>)
    requires
        key_laws::<K>(), sorted_le(s),
        forall|i: int| 0 <= i < s.len() - 1 && (#[trigger] s[i]).0 == s[i + 1].0 ==> s[i].1 == 0,
    ensures only_last(s),
{
    assert forall|j: int, k: int| 0 <= j < k < s.len() && (#[trigger] s[j]).0 == (#[trigger] s[k]).0 implies s[j].1 == 0 by {
        if k == j + 1 {
        } else {
            assert(s[j].0.cmp_spec(&s[j + 1].0) != Ordering::Greater);
            assert(s[j + 1].0.cmp_spec(&s[k].0) != Ordering::Greater);
            assert(s[j + 1].0.cmp_spec(&s[j].0) != Ordering::Greater);
            assert(s[j].0.cmp_spec(&s[j + 1].0) != Ordering::Less);
            assert(s[j].0.cmp_spec(&s[j + 1].0) == Ordering::Equal) by {
                match s[j].0.cmp_spec(&s[j + 1].0) { Ordering::Less => {}, Ordering::Equal => {}, Ordering::Greater => {} }
            }
            assert(s[j].0 == s[j + 1].0);
        }
    }
}

/// The compacted prefix of a batch is canonical (the `ChangeBatch` invariant's D3 clause).
pub open spec fn clean_canonical<K: Ord>(s: Seq<(K, i64)>, clean: int) -> bool {
    key_laws::<K>() ==> canonical(s.take(clean))
}

/// A change batch, as the multiset of its entries (compaction, the `clean` prefix and
/// `maintain_bounds` are representation).
pub open spec fn batch_view<K>(b: ChangeBatch<K>) -> ZMset<K> {
    zmset_of(b@)
}

/// A mutable antichain, as the multiset of its accumulated updates (`frontier` and `changes`
/// are derived from it).
pub open spec fn antichain_view<T>(ma: MutableAntichain<T>) -> ZMset<T> {
    zmset_of(ma.spec_updates())
}

/// Pointstamp entries with their locations numbered.
pub open spec fn relocate<T>(shape: Seq<(int, int)>, s: Seq<((Location, T), i64)>) -> Seq<((int, T), i64)> {
    s.map(|i: int, e: ((Location, T), i64)| ((loc_index(shape, e.0.0), e.0.1), e.1))
}

/// A batch of pointstamp changes, as a multiset over the spec's `(location, time)`.
pub open spec fn pointstamps_view<T>(shape: Seq<(int, int)>, b: ChangeBatch<(Location, T)>) -> ZMset<(int, T)> {
    zmset_of(relocate(shape, b@))
}

/// The worklist entries at one location, as a multiset of times.
pub open spec fn worklist_at<T>(w: Seq<Reverse<(T, Location, i64)>>, l: Location) -> ZMset<T>
    decreases w.len(),
{
    if w.len() == 0 {
        ZMset::empty()
    } else {
        let e = w.last().0;
        let rest = worklist_at(w.drop_last(), l);
        if e.1 == l { rest.add(ZMset::single(e.0, e.2 as int)) } else { rest }
    }
}

// -- the tracker

/// The tracked pointstamps at a location (the spec's `pts`, which is `glob`).
pub open spec fn glob_at<T: Timestamp>(tr: Tracker<T>, l: Location) -> ZMset<T> {
    antichain_view(tr.spec_port(l).pointstamps)
}

/// The implications at a location (the spec's `imp`).
pub open spec fn imp_at<T: Timestamp>(tr: Tracker<T>, l: Location) -> ZMset<T> {
    antichain_view(tr.spec_port(l).implications)
}

/// The worklist at a location (the spec's `work`).
pub open spec fn work_at<T: Timestamp>(tr: Tracker<T>, l: Location) -> ZMset<T> {
    worklist_at(tr.spec_worklist(), l)
}

/// The propagation configuration with nothing tracked (a fresh tracker's: G11).
pub open spec fn init_pconfig<T, S>(g: Dataflow<T, S>) -> PConfig<T> {
    PConfig {
        nl: g.nl,
        pts: Seq::new(g.nl as nat, |l: int| ZMset::<T>::empty()),
        imp: Seq::new(g.nl as nat, |l: int| ZMset::<T>::empty()),
        work: Seq::new(g.nl as nat, |l: int| ZMset::<T>::empty()),
    }
}

/// A tracker, as the spec's propagation configuration.
pub open spec fn pconfig_of<T: Timestamp>(tr: Tracker<T>) -> PConfig<T> {
    let shape = tr.shape();
    let nl = num_locations(shape);
    PConfig {
        nl,
        pts: Seq::new(nl as nat, |i: int| glob_at(tr, loc_of_index(shape, i))),
        imp: Seq::new(nl as nat, |i: int| imp_at(tr, loc_of_index(shape, i))),
        work: Seq::new(nl as nat, |i: int| work_at(tr, loc_of_index(shape, i))),
    }
}

/// The summaries recorded for output `o` in an operator's connectivity entries.
pub open spec fn summaries_to<S>(entries: Seq<(usize, S)>, o: int) -> Set<S>
    decreases entries.len(),
{
    if entries.len() == 0 {
        Set::empty()
    } else {
        let rest = summaries_to(entries.drop_last(), o);
        if entries.last().0 == o { rest.insert(entries.last().1) } else { rest }
    }
}

/// Whether the edge list holds a target.
pub open spec fn edge_to(targets: Seq<Target>, l: Location) -> bool {
    exists|k: int| 0 <= k < targets.len() && (#[trigger] targets[k]).node == l.node && Port::Target(targets[k].port) == l.port
}

/// The spec's `summary(l1, l2)`: inside an operator, from an input to an output, the
/// connectivity's summaries; along an edge, from an output to the input it feeds, the zero
/// summary; nothing otherwise.
pub open spec fn summary_between_parts<T: Timestamp>(nodes: Nodes<T>, edges: Edges, l1: Location, l2: Location) -> Set<T::Summary> {
    match (l1.port, l2.port) {
        (Port::Target(p), Port::Source(o)) => if l1.node == l2.node { summaries_to(nodes.spec_entries(l1.node as int, p as int), o as int) } else { Set::empty() },
        (Port::Source(o), Port::Target(q)) => if edge_to(edges.spec_entries(l1.node as int, o as int), l2) { Set::empty().insert(T::Summary::spec_zero()) } else { Set::empty() },
        _ => Set::empty(),
    }
}

pub open spec fn summary_between<T: Timestamp>(tr: Tracker<T>, l1: Location, l2: Location) -> Set<T::Summary> {
    summary_between_parts::<T>(tr.spec_nodes(), tr.spec_edges(), l1, l2)
}

/// The tracker's connectivity tables (`Tracker::spec_nodes` / `spec_edges`).
pub type Nodes<T> = Vecs<Vecs<Vec<(usize, <T as Timestamp>::Summary)>>>;
pub type Edges = Vecs<Vecs<Vec<Target>>>;

/// The spec's dataflow from a tracker's fixed parts (shape and connectivity tables): its
/// locations, its summaries, and the timestamp type's order, monoid and action. Built from
/// the parts, not the tracker, so that it is one value across the tracker's states.
pub open spec fn dataflow_of_parts<T: Timestamp>(shape: Seq<(int, int)>, nodes: Nodes<T>, edges: Edges) -> Dataflow<T, T::Summary> {
    let nl = num_locations(shape);
    Dataflow {
        nl,
        // Empty outside the location range, so that the dataflow is a function of the shape and
        // the in-range summaries alone (`lemma_builder_dataflow` compares it to the builder's).
        summary: |i1: int, i2: int| if 0 <= i1 < nl && 0 <= i2 < nl { summary_between_parts::<T>(nodes, edges, loc_of_index(shape, i1), loc_of_index(shape, i2)) } else { Set::empty() },
        results_in: results_in_of::<T>(),
        po: po_of::<T>(),
        sm: sm_of::<T>(),
    }
}

/// A tracker, as the spec's dataflow.
pub open spec fn dataflow_of<T: Timestamp>(tr: Tracker<T>) -> Dataflow<T, T::Summary> {
    dataflow_of_parts::<T>(tr.shape(), tr.spec_nodes(), tr.spec_edges())
}

/// The dataflow of a tracker is well-formed: the laws come from the timestamp type, and a
/// location has no summary to itself (an input is never an output).
pub proof fn lemma_dataflow_wf<T: TimestampLaws>(tr: Tracker<T>)
    requires num_locations(tr.shape()) > 0,
    ensures dataflow_of(tr).wf(),
{
    let g = dataflow_of(tr);
    lemma_laws_dataflow::<T>(g);
    reveal(Dataflow::no_self_edge_law);
    assert forall|l: int| #[trigger] (g.summary)(l, l) =~= Set::<T::Summary>::empty() by {
        let loc = loc_of_index(tr.shape(), l);
        match loc.port {
            Port::Target(p) => {},
            Port::Source(o) => {},
        }
    }
}


// -------------------------------------------------------------------------------------------
// The builder's graph: what `Builder::build` / `Tracker::allocate_from` deliver (D3, the
// constructors' contract)
// -------------------------------------------------------------------------------------------

/// `(port, s)` for each `s`, in order.
pub open spec fn tagged<S>(port: usize, ss: Seq<S>) -> Seq<(usize, S)> {
    ss.map_values(|s: S| (port, s))
}

/// An input's connectivity flattened to `(output, summary)` pairs, in order: what
/// `allocate_from`'s `flat_map` builds for the tracker's `nodes` table.
pub open spec fn conn_flat<S>(entries: Seq<(usize, Antichain<S>)>) -> Seq<(usize, S)>
    decreases entries.len(),
{
    if entries.len() == 0 {
        Seq::empty()
    } else {
        conn_flat(entries.drop_last()) + tagged(entries.last().0, entries.last().1@)
    }
}

/// The summaries an input's connectivity records for output `o`.
pub open spec fn conn_summaries<S>(entries: Seq<(usize, Antichain<S>)>, o: int) -> Set<S>
    decreases entries.len(),
{
    if entries.len() == 0 {
        Set::empty()
    } else {
        let rest = conn_summaries(entries.drop_last(), o);
        if entries.last().0 == o { rest.union(entries.last().1@.to_set()) } else { rest }
    }
}

/// The targets the stashed edges (`SubgraphBuilder::connect`) name from output `o` of operator
/// `n`, in stash order.
pub open spec fn stash_edges(stash: Seq<(Source, Target)>, n: int, o: int) -> Seq<Target>
    decreases stash.len(),
{
    if stash.len() == 0 {
        Seq::empty()
    } else {
        let rest = stash_edges(stash.drop_last(), n, o);
        let e = stash.last();
        if e.0.node == n && e.0.port == o { rest.push(e.1) } else { rest }
    }
}

/// The builder's shape, as the tracker's.
pub open spec fn builder_shape<T: Timestamp>(b: Builder<T>) -> Seq<(int, int)> {
    Seq::new(b.shape@.len(), |n: int| (b.shape@[n].0 as int, b.shape@[n].1 as int))
}

/// The spec's `summary(l1, l2)` in the builder's terms (cf. `summary_between_parts`): inside
/// an operator the declared connectivity, along a stashed edge the zero summary.
pub open spec fn builder_summary<T: Timestamp>(b: Builder<T>, l1: Location, l2: Location) -> Set<T::Summary> {
    match (l1.port, l2.port) {
        (Port::Target(p), Port::Source(o)) => if l1.node == l2.node { conn_summaries(b.nodes@[l1.node as int]@[p as int].spec_entries(), o as int) } else { Set::empty() },
        (Port::Source(o), Port::Target(q)) => if b.edges@[l1.node as int]@[o as int]@.contains(Target { node: l2.node, port: q }) { Set::empty().insert(T::Summary::spec_zero()) } else { Set::empty() },
        _ => Set::empty(),
    }
}

/// The graph a builder describes: the spec's dataflow built from the builder's tables.
pub open spec fn builder_dataflow<T: Timestamp>(b: Builder<T>) -> Dataflow<T, T::Summary> {
    let shape = builder_shape(b);
    let nl = num_locations(shape);
    Dataflow {
        nl,
        summary: |i1: int, i2: int| if 0 <= i1 < nl && 0 <= i2 < nl { builder_summary(b, loc_of_index(shape, i1), loc_of_index(shape, i2)) } else { Set::empty() },
        results_in: results_in_of::<T>(),
        po: po_of::<T>(),
        sm: sm_of::<T>(),
    }
}

/// What the constructor delivers about the tracker's fixed tables, in the builder's terms: the
/// shape is the builder's, each input's `nodes` row is its connectivity flattened, each output's
/// `edges` row is its target list.
pub open spec fn tables_of<T: Timestamp>(tr: Tracker<T>, b: Builder<T>) -> bool {
    let shape = builder_shape(b);
    &&& tr.shape() == shape
    &&& forall|n: int, p: int| 0 <= n < shape.len() && 0 <= p < shape[n].0
        ==> #[trigger] tr.spec_nodes().spec_entries(n, p) == conn_flat(b.nodes@[n]@[p].spec_entries())
    &&& forall|n: int, o: int| 0 <= n < shape.len() && 0 <= o < shape[n].1
        ==> #[trigger] tr.spec_edges().spec_entries(n, o) == b.edges@[n]@[o]@
}

pub proof fn lemma_summaries_to_concat<S>(a: Seq<(usize, S)>, b: Seq<(usize, S)>, o: int)
    ensures summaries_to(a + b, o) =~= summaries_to(a, o).union(summaries_to(b, o)),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        lemma_summaries_to_concat(a, b.drop_last(), o);
    }
}

pub proof fn lemma_summaries_to_tagged<S>(port: usize, ss: Seq<S>, o: int)
    ensures summaries_to(tagged(port, ss), o) =~= if port == o { ss.to_set() } else { Set::<S>::empty() },
    decreases ss.len(),
{
    let t = tagged(port, ss);
    if ss.len() == 0 {
        assert(ss.to_set() =~= Set::<S>::empty());
    } else {
        assert(t.drop_last() =~= tagged(port, ss.drop_last()));
        assert(t.last() == (port, ss.last()));
        lemma_summaries_to_tagged(port, ss.drop_last(), o);
        assert(ss.to_set() =~= ss.drop_last().to_set().insert(ss.last())) by {
            assert forall|x: S| #[trigger] ss.to_set().contains(x) implies ss.drop_last().to_set().insert(ss.last()).contains(x) by {
                let i = choose|i: int| 0 <= i < ss.len() && ss[i] == x;
                if i < ss.len() - 1 {
                    assert(ss.drop_last()[i] == x);
                }
            }
            assert forall|x: S| #[trigger] ss.drop_last().to_set().insert(ss.last()).contains(x) implies ss.to_set().contains(x) by {
                if ss.drop_last().contains(x) {
                    let i = choose|i: int| 0 <= i < ss.drop_last().len() && ss.drop_last()[i] == x;
                    assert(ss[i] == x);
                } else {
                    assert(ss[ss.len() - 1] == x);
                }
            }
        }
    }
}

/// The tracker's row for an input lists exactly the summaries its connectivity declares.
pub proof fn lemma_summaries_to_flat<S>(entries: Seq<(usize, Antichain<S>)>, o: int)
    ensures summaries_to(conn_flat(entries), o) =~= conn_summaries(entries, o),
    decreases entries.len(),
{
    if entries.len() > 0 {
        lemma_summaries_to_flat(entries.drop_last(), o);
        let last = entries.last();
        lemma_summaries_to_concat(conn_flat(entries.drop_last()), tagged(last.0, last.1@), o);
        lemma_summaries_to_tagged(last.0, last.1@, o);
    }
}

/// The tracker's dataflow is the builder's graph, given the tables (`tables_of`).
pub proof fn lemma_builder_dataflow<T: Timestamp>(tr: Tracker<T>, b: Builder<T>)
    requires
        tables_of(tr, b),
        shape_nonneg(tr.shape()), num_locations(tr.shape()) <= usize::MAX, tr.shape().len() <= usize::MAX,
    ensures dataflow_of(tr) == builder_dataflow(b),
{
    let shape = tr.shape();
    let nl = num_locations(shape);
    let g1 = dataflow_of(tr);
    let g2 = builder_dataflow(b);
    assert forall|i1: int, i2: int| #[trigger] (g1.summary)(i1, i2) =~= (g2.summary)(i1, i2) by {
        if 0 <= i1 < nl && 0 <= i2 < nl {
            lemma_index_loc_inverse(shape, i1);
            lemma_index_loc_inverse(shape, i2);
            let l1 = loc_of_index(shape, i1);
            let l2 = loc_of_index(shape, i2);
            let n = l1.node as int;
            match (l1.port, l2.port) {
                (Port::Target(p), Port::Source(o)) => {
                    if l1.node == l2.node {
                        assert(tr.spec_nodes().spec_entries(n, p as int) == conn_flat(b.nodes@[n]@[p as int].spec_entries()));
                        lemma_summaries_to_flat(b.nodes@[n]@[p as int].spec_entries(), o as int);
                    }
                }
                (Port::Source(o), Port::Target(q)) => {
                    let ts = tr.spec_edges().spec_entries(n, o as int);
                    assert(ts == b.edges@[n]@[o as int]@);
                    let t = Target { node: l2.node, port: q };
                    if edge_to(ts, l2) {
                        let k = choose|k: int| 0 <= k < ts.len() && (#[trigger] ts[k]).node == l2.node && Port::Target(ts[k].port) == l2.port;
                        assert(ts[k] == t);
                        assert(ts.contains(t));
                    }
                    if ts.contains(t) {
                        let k = choose|k: int| 0 <= k < ts.len() && ts[k] == t;
                        assert(edge_to(ts, l2));
                    }
                }
                _ => {}
            }
        }
    }
    assert(g1.summary =~= g2.summary);
    assert(g1 == g2);
}


// -------------------------------------------------------------------------------------------
// Antichains: the laws `MutableAntichain` relies on, and the frontier of a multiset
// -------------------------------------------------------------------------------------------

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

pub proof fn lemma_antichain_laws_u64() ensures antichain_laws::<u64>() {
    assert(po_of::<u64>().wf()) by {
        assert forall|a: u64| #[trigger] (po_of::<u64>().le)(a, a) by {}
    }
}
pub proof fn lemma_antichain_laws_u32() ensures antichain_laws::<u32>() {
    assert(po_of::<u32>().wf()) by {
        assert forall|a: u32| #[trigger] (po_of::<u32>().le)(a, a) by {}
    }
}
pub proof fn lemma_antichain_laws_usize() ensures antichain_laws::<usize>() {
    assert(po_of::<usize>().wf()) by {
        assert forall|a: usize| #[trigger] (po_of::<usize>().le)(a, a) by {}
    }
}

/// The product of two lawful element types is lawful (componentwise order, lexicographic `Ord`).
pub proof fn lemma_antichain_laws_product<A: PartialOrder + Ord, B: PartialOrder + Ord>()
    requires antichain_laws::<A>(), antichain_laws::<B>(),
    ensures antichain_laws::<PT<A, B>>(),
{
    lemma_key_laws_product::<A, B>();
    let po = po_of::<PT<A, B>>();
    let pa = po_of::<A>();
    let pb = po_of::<B>();
    assert forall|a: PT<A, B>| #[trigger] (po.le)(a, a) by {
        assert((pa.le)(a.outer, a.outer));
        assert((pb.le)(a.inner, a.inner));
    }
    assert forall|a: PT<A, B>, b: PT<A, B>| #[trigger] (po.le)(a, b) && #[trigger] (po.le)(b, a) implies a == b by {
        assert((pa.le)(a.outer, b.outer) && (pa.le)(b.outer, a.outer));
        assert((pb.le)(a.inner, b.inner) && (pb.le)(b.inner, a.inner));
    }
    assert forall|a: PT<A, B>, b: PT<A, B>, c: PT<A, B>| #[trigger] (po.le)(a, b) && #[trigger] (po.le)(b, c) implies (po.le)(a, c) by {
        assert((pa.le)(a.outer, b.outer) && (pa.le)(b.outer, c.outer));
        assert((pb.le)(a.inner, b.inner) && (pb.le)(b.inner, c.inner));
    }
    assert forall|a: PT<A, B>, b: PT<A, B>| #[trigger] a.spec_less_equal(&b) implies a.cmp_spec(&b) != Ordering::Greater by {
        assert(a.outer.spec_less_equal(&b.outer));
        assert(a.inner.spec_less_equal(&b.inner));
    }
    assert forall|a: PT<A, B>, b: PT<A, B>| #[trigger] a.spec_less_than(&b) <==> a.spec_less_equal(&b) && a != b by {
        assert(a.outer.eq_spec(&b.outer) <==> a.outer == b.outer);
        assert(a.inner.eq_spec(&b.inner) <==> a.inner == b.inner);
    }
}

/// `t` is in the frontier of `m`: a minimal element among those with positive count.
pub open spec fn in_frontier<T: PartialOrder>(m: ZMset<T>, t: T) -> bool {
    m.zcount(t) > 0 && !(exists|s: T| #[trigger] po_of::<T>().lt(s, t) && m.zcount(s) > 0)
}

/// … which is the spec's `frontier` (a set over the support).
pub proof fn lemma_in_frontier_iff<T: PartialOrder>(m: ZMset<T>, t: T)
    ensures in_frontier(m, t) <==> frontier(po_of::<T>(), m).contains(t),
{
    if m.zcount(t) > 0 {
        crate::protocol::Timely::zmset::lemma_zcount_in_dom(m, t);
    }
}

/// `fr` lists the frontier of `m`, each element once (the `frontier` field of a
/// `MutableAntichain` against the multiset of its updates).
pub open spec fn is_frontier_of<T: PartialOrder>(fr: Seq<T>, m: ZMset<T>) -> bool {
    &&& fr.no_duplicates()
    &&& forall|t: T| #![trigger fr.contains(t)] #![trigger in_frontier(m, t)] fr.contains(t) <==> in_frontier(m, t)
}

pub proof fn lemma_frontier_of_empty<T: PartialOrder>()
    ensures is_frontier_of(Seq::<T>::empty(), ZMset::<T>::empty()),
{
    assert forall|t: T| !(#[trigger] in_frontier(ZMset::<T>::empty(), t)) by { lemma_zcount_empty::<T>(t); }
}

/// Two multisets with the same positive elements have the same frontier.
pub proof fn lemma_frontier_same_positives<T: PartialOrder>(m1: ZMset<T>, m2: ZMset<T>)
    requires forall|t: T| #[trigger] m1.zcount(t) > 0 <==> #[trigger] m2.zcount(t) > 0,
    ensures forall|t: T| #[trigger] in_frontier(m1, t) <==> #[trigger] in_frontier(m2, t),
{
    let po = po_of::<T>();
    assert forall|t: T| #[trigger] in_frontier(m1, t) <==> #[trigger] in_frontier(m2, t) by {
        if in_frontier(m1, t) && !in_frontier(m2, t) {
            let s = choose|s: T| #[trigger] po.lt(s, t) && m2.zcount(s) > 0;
            assert(m1.zcount(s) > 0);
        }
        if in_frontier(m2, t) && !in_frontier(m1, t) {
            let s = choose|s: T| #[trigger] po.lt(s, t) && m1.zcount(s) > 0;
            assert(m2.zcount(s) > 0);
        }
    }
}

/// A listing of one multiset's frontier lists another's when memberships agree.
pub proof fn lemma_is_frontier_of_same<T: PartialOrder>(fr: Seq<T>, m1: ZMset<T>, m2: ZMset<T>)
    requires is_frontier_of(fr, m1), forall|t: T| #[trigger] in_frontier(m2, t) <==> in_frontier(m1, t),
    ensures is_frontier_of(fr, m2),
{
}

/// Two listings of the same multiset's frontier, or one listing of two multisets, give the same
/// `frontier_mset`.
pub proof fn lemma_frontier_mset_same<T: PartialOrder>(fr: Seq<T>, m1: ZMset<T>, m2: ZMset<T>)
    requires is_frontier_of(fr, m1), is_frontier_of(fr, m2),
    ensures frontier_mset(po_of::<T>(), m1) == frontier_mset(po_of::<T>(), m2),
{
    lemma_units_frontier_mset(fr, m1);
    lemma_units_frontier_mset(fr, m2);
}

/// Adding `(time, d)` where `time` stays non-positive changes no frontier membership.
pub proof fn lemma_frontier_keeps_nonpos<T: PartialOrder>(m: ZMset<T>, time: T, d: int)
    requires m.zcount(time) <= 0, m.zcount(time) + d <= 0,
    ensures forall|t: T| #[trigger] in_frontier(m.add(ZMset::single(time, d)), t) <==> in_frontier(m, t),
{
    let m2 = m.add(ZMset::single(time, d));
    assert forall|t: T| #[trigger] m.zcount(t) > 0 <==> #[trigger] m2.zcount(t) > 0 by {
        lemma_zcount_add(m, ZMset::single(time, d), t);
        lemma_zcount_single(time, d, t);
    }
    lemma_frontier_same_positives(m, m2);
}

/// Adding `(time, d)` at a `time` strictly above a frontier element changes no frontier
/// membership (the shortcut `update_iter` takes when `beyond_frontier`).
pub proof fn lemma_frontier_keeps_dominated<T: PartialOrder>(m: ZMset<T>, time: T, d: int, f: T)
    requires order_laws::<T>(), in_frontier(m, f), po_of::<T>().lt(f, time),
    ensures forall|t: T| #[trigger] in_frontier(m.add(ZMset::single(time, d)), t) <==> in_frontier(m, t),
{
    let po = po_of::<T>();
    let m2 = m.add(ZMset::single(time, d));
    assert forall|t: T| #[trigger] m2.zcount(t) == m.zcount(t) + (if t == time { d } else { 0 }) by {
        lemma_zcount_add(m, ZMset::single(time, d), t);
        lemma_zcount_single(time, d, t);
    }
    assert(f != time);
    assert forall|t: T| #[trigger] in_frontier(m2, t) <==> in_frontier(m, t) by {
        if in_frontier(m2, t) {
            // `time` itself is not minimal in `m2`: `f` is positive and below it
            if t == time { assert(po.lt(f, t) && m2.zcount(f) > 0); }
            assert(t != time);
            if exists|s: T| #[trigger] po.lt(s, t) && m.zcount(s) > 0 {
                let s = choose|s: T| #[trigger] po.lt(s, t) && m.zcount(s) > 0;
                if s == time {
                    crate::protocol::Timely::order::lemma_lt_le_trans(po, f, time, t);
                    assert(po.lt(f, t) && m2.zcount(f) > 0);
                } else {
                    assert(m2.zcount(s) > 0);
                }
            }
            assert(in_frontier(m, t));
        }
        if in_frontier(m, t) {
            if t == time { assert(po.lt(f, t) && m.zcount(f) > 0); }
            assert(t != time);
            if exists|s: T| #[trigger] po.lt(s, t) && m2.zcount(s) > 0 {
                let s = choose|s: T| #[trigger] po.lt(s, t) && m2.zcount(s) > 0;
                if s == time {
                    crate::protocol::Timely::order::lemma_lt_le_trans(po, f, time, t);
                    assert(po.lt(f, t) && m.zcount(f) > 0);
                } else {
                    assert(m.zcount(s) > 0);
                }
            }
            assert(in_frontier(m2, t));
        }
    }
}

/// Removing count at a `time` no frontier element is below changes no frontier membership
/// (the shortcut `update_iter` takes when `delta < 0 && before_frontier`).
pub proof fn lemma_frontier_keeps_outside<T: PartialOrder>(m: ZMset<T>, time: T, d: int)
    requires order_laws::<T>(), d < 0,
        !(exists|f: T| #[trigger] in_frontier(m, f) && po_of::<T>().le(f, time)),
    ensures forall|t: T| #[trigger] in_frontier(m.add(ZMset::single(time, d)), t) <==> in_frontier(m, t),
{
    let po = po_of::<T>();
    if m.zcount(time) > 0 {
        crate::protocol::Timely::order::lemma_frontier_below(po, m, time);
        let x = choose|x: T| #[trigger] frontier(po, m).contains(x) && po.le(x, time);
        lemma_in_frontier_iff(m, x);
        assert(in_frontier(m, x) && po.le(x, time));
    }
    lemma_frontier_keeps_nonpos(m, time, d);
}

/// The greedy step of `rebuild`: a positive `time` no frontier element is below, and above
/// (by `Ord`) every frontier element, joins the frontier of the extended multiset.
pub proof fn lemma_frontier_insert<T: PartialOrder + Ord>(m: ZMset<T>, fr: Seq<T>, time: T, d: int)
    requires antichain_laws::<T>(), is_frontier_of(fr, m), m.zcount(time) == 0, d > 0,
        forall|i: int| 0 <= i < fr.len() ==> !(#[trigger] fr[i]).spec_less_equal(&time),
        forall|i: int| 0 <= i < fr.len() ==> (#[trigger] fr[i]).cmp_spec(&time) == Ordering::Less,
    ensures is_frontier_of(fr.push(time), m.add(ZMset::single(time, d))),
{
    let po = po_of::<T>();
    let m2 = m.add(ZMset::single(time, d));
    let fr2 = fr.push(time);
    assert forall|t: T| #[trigger] m2.zcount(t) == m.zcount(t) + (if t == time { d } else { 0 }) by {
        lemma_zcount_add(m, ZMset::single(time, d), t);
        lemma_zcount_single(time, d, t);
    }
    // `time` is new to `fr` (its count in `m` is zero)
    assert(!fr.contains(time));
    assert forall|i: int, j: int| 0 <= i < fr2.len() && 0 <= j < fr2.len() && i != j implies fr2[i] != fr2[j] by {
        if i < fr.len() && j < fr.len() {
        } else if i == fr.len() {
            assert(fr2[j] == fr[j]);
            if fr[j] == time { assert(fr.contains(time)); }
        } else {
            assert(fr2[i] == fr[i]);
            if fr[i] == time { assert(fr.contains(time)); }
        }
    }
    // no frontier element is below `time`, strictly or not; and `time` is below none of them
    assert forall|i: int| 0 <= i < fr.len() implies !po.le(fr[i], time) && !(#[trigger] po.le(time, fr[i])) by {
        if po.le(time, fr[i]) {
            assert(time.spec_less_equal(&fr[i]));
            assert(time.cmp_spec(&fr[i]) != Ordering::Greater);
            assert(fr[i].cmp_spec(&time) == Ordering::Less);
        }
    }
    assert forall|t: T| #![trigger fr2.contains(t)] #![trigger in_frontier(m2, t)] fr2.contains(t) <==> in_frontier(m2, t) by {
        if t == time {
            assert(fr2[fr.len() as int] == time);
            assert(fr2.contains(time));
            // minimal: anything positive below `time` would put a frontier element below `time`
            if exists|s: T| #[trigger] po.lt(s, time) && m2.zcount(s) > 0 {
                let s = choose|s: T| #[trigger] po.lt(s, time) && m2.zcount(s) > 0;
                assert(s != time);
                assert(m.zcount(s) > 0);
                crate::protocol::Timely::order::lemma_frontier_below(po, m, s);
                let x = choose|x: T| #[trigger] frontier(po, m).contains(x) && po.le(x, s);
                lemma_in_frontier_iff(m, x);
                assert(fr.contains(x));
                let i = choose|i: int| 0 <= i < fr.len() && fr[i] == x;
                crate::protocol::Timely::order::lemma_le_lt_trans(po, x, s, time);
                assert(po.le(fr[i], time));
            }
            assert(in_frontier(m2, time));
        } else {
            if fr2.contains(t) {
                let i = choose|i: int| 0 <= i < fr2.len() && fr2[i] == t;
                assert(fr2[i] == fr[i]);
                assert(fr.contains(t));
            }
            if fr.contains(t) {
                let i = choose|i: int| 0 <= i < fr.len() && fr[i] == t;
                assert(fr2[i] == t);
                assert(fr2.contains(t));
            }
            assert(fr2.contains(t) <==> fr.contains(t));
            // membership of `t != time` is unchanged: `time` is below no old frontier element,
            // and anything else positive is positive in both
            if in_frontier(m, t) {
                if exists|s: T| #[trigger] po.lt(s, t) && m2.zcount(s) > 0 {
                    let s = choose|s: T| #[trigger] po.lt(s, t) && m2.zcount(s) > 0;
                    if s == time {
                        let i = choose|i: int| 0 <= i < fr.len() && fr[i] == t;
                        assert(po.le(time, fr[i]));
                    } else {
                        assert(m.zcount(s) > 0);
                    }
                }
                assert(in_frontier(m2, t));
            }
            if in_frontier(m2, t) {
                if exists|s: T| #[trigger] po.lt(s, t) && m.zcount(s) > 0 {
                    let s = choose|s: T| #[trigger] po.lt(s, t) && m.zcount(s) > 0;
                    assert(m2.zcount(s) > 0);
                }
                assert(in_frontier(m, t));
            }
        }
    }
}

/// The rebuild's other case: a positive `time` some frontier element is below is dominated.
pub proof fn lemma_frontier_skip<T: PartialOrder + Ord>(m: ZMset<T>, fr: Seq<T>, time: T, d: int, i: int)
    requires antichain_laws::<T>(), is_frontier_of(fr, m), m.zcount(time) == 0, d > 0,
        0 <= i < fr.len(), fr[i].spec_less_equal(&time),
    ensures is_frontier_of(fr, m.add(ZMset::single(time, d))),
{
    let po = po_of::<T>();
    assert(fr.contains(fr[i]));
    assert(in_frontier(m, fr[i]));
    assert(fr[i] != time);
    assert(po.lt(fr[i], time));
    lemma_frontier_keeps_dominated(m, time, d, fr[i]);
}

/// Every listed frontier element is the key of a positive entry among the first `k` (the
/// greedy pass of `rebuild`: so every listed element is below the current key by `Ord`).
/// `t` is the key of a positive entry among the first `k`.
pub open spec fn positive_key<T>(ups: Seq<(T, i64)>, k: int, t: T) -> bool {
    exists|i: int| 0 <= i < k && (#[trigger] ups[i]).0 == t && ups[i].1 > 0
}

// (triggered on the predicate application, which carries `fr[j]`: a bare `fr[j]` trigger is
// never a ground term when the quantifier is the goal)
pub open spec fn keys_among<T>(fr: Seq<T>, ups: Seq<(T, i64)>, k: int) -> bool {
    forall|j: int| 0 <= j < fr.len() ==> #[trigger] positive_key(ups, k, fr[j])
}

pub proof fn lemma_keys_among_weaken<T>(fr: Seq<T>, ups: Seq<(T, i64)>, k: int)
    requires keys_among(fr, ups, k),
    ensures keys_among(fr, ups, k + 1),
{
    assert forall|j: int| 0 <= j < fr.len() implies #[trigger] positive_key(ups, k + 1, fr[j]) by {
        assert(positive_key(ups, k, fr[j]));
        let i = choose|i: int| 0 <= i < k && (#[trigger] ups[i]).0 == fr[j] && ups[i].1 > 0;
        assert(0 <= i < k + 1 && ups[i].0 == fr[j] && ups[i].1 > 0);
    }
}

pub proof fn lemma_keys_among_push<T>(fr: Seq<T>, ups: Seq<(T, i64)>, k: int)
    requires keys_among(fr, ups, k), 0 <= k < ups.len(), ups[k].1 > 0,
    ensures keys_among(fr.push(ups[k].0), ups, k + 1),
{
    let fr2 = fr.push(ups[k].0);
    assert forall|j: int| 0 <= j < fr2.len() implies #[trigger] positive_key(ups, k + 1, fr2[j]) by {
        if j < fr.len() {
            assert(fr2[j] == fr[j]);
            assert(positive_key(ups, k, fr[j]));
            let i = choose|i: int| 0 <= i < k && (#[trigger] ups[i]).0 == fr[j] && ups[i].1 > 0;
            assert(0 <= i < k + 1 && ups[i].0 == fr2[j] && ups[i].1 > 0);
        } else {
            assert(fr2[j] == ups[k].0);
            assert(0 <= k < k + 1 && ups[k].0 == fr2[j] && ups[k].1 > 0);
        }
    }
}

/// The frontier elements as unit entries (what `rebuild` pushes into `changes`).
pub open spec fn units<T>(fr: Seq<T>, d: i64) -> Seq<(T, i64)> {
    fr.map(|i: int, t: T| (t, d))
}

pub proof fn lemma_zmset_of_units<T>(fr: Seq<T>, d: i64, t: T)
    requires fr.no_duplicates(),
    ensures zmset_of(units(fr, d)).zcount(t) == if fr.contains(t) { d as int } else { 0 },
    decreases fr.len(),
{
    if fr.len() == 0 {
        assert(units(fr, d) =~= Seq::<(T, i64)>::empty());
        lemma_zcount_empty::<T>(t);
        assert(!fr.contains(t));
    } else {
        let fr1 = fr.drop_last();
        let last = fr.last();
        assert(fr1.no_duplicates());
        assert(units(fr, d) =~= units(fr1, d).push((last, d)));
        lemma_zmset_of_units(fr1, d, t);
        lemma_zmset_of_push(units(fr1, d), (last, d));
        lemma_zcount_add(zmset_of(units(fr1, d)), ZMset::single(last, d as int), t);
        lemma_zcount_single(last, d as int, t);
        // `fr` contains `t` iff `fr1` does or `t` is the last, and not both
        if fr1.contains(t) {
            let i = choose|i: int| 0 <= i < fr1.len() && fr1[i] == t;
            assert(fr[i] == t);
            assert(fr.contains(t));
            if t == last { assert(fr[i] == fr[fr.len() - 1]); }
            assert(t != last);
        } else if t == last {
            assert(fr[fr.len() - 1] == t);
            assert(fr.contains(t));
        } else {
            if fr.contains(t) {
                let i = choose|i: int| 0 <= i < fr.len() && fr[i] == t;
                assert(i < fr.len() - 1);
                assert(fr1[i] == t);
            }
            assert(!fr.contains(t));
        }
    }
}

/// A frontier listing's unit entries fold to the spec's `frontier_mset` (and the `-1` entries
/// to its negation): `rebuild`'s `changes` are `frontier_changes`.
pub proof fn lemma_units_frontier_mset<T: PartialOrder>(fr: Seq<T>, m: ZMset<T>)
    requires is_frontier_of(fr, m),
    ensures
        zmset_of(units(fr, 1i64)) == frontier_mset(po_of::<T>(), m),
        zmset_of(units(fr, -1i64)) == frontier_mset(po_of::<T>(), m).neg(),
{
    let po = po_of::<T>();
    let fm = frontier_mset(po, m);
    lemma_zmset_of_wf(units(fr, 1i64));
    lemma_zmset_of_wf(units(fr, -1i64));
    crate::protocol::Timely::zmset::lemma_from_counts_wf(frontier(po, m), |t: T| 1int);
    crate::protocol::Timely::zmset::lemma_neg_wf(fm);
    assert forall|t: T| #[trigger] zmset_of(units(fr, 1i64)).zcount(t) == fm.zcount(t) by {
        lemma_zmset_of_units(fr, 1i64, t);
        crate::protocol::Timely::propagate::lemma_zcount_frontier_mset(po, m, t);
        lemma_in_frontier_iff(m, t);
    }
    assert forall|t: T| #[trigger] zmset_of(units(fr, -1i64)).zcount(t) == fm.neg().zcount(t) by {
        lemma_zmset_of_units(fr, -1i64, t);
        crate::protocol::Timely::propagate::lemma_zcount_frontier_mset(po, m, t);
        crate::protocol::Timely::zmset::lemma_zcount_neg(fm, t);
        lemma_in_frontier_iff(m, t);
    }
    lemma_ext(zmset_of(units(fr, 1i64)), fm);
    lemma_ext(zmset_of(units(fr, -1i64)), fm.neg());
}

} // verus!
