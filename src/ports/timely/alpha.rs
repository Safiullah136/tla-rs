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
use crate::ports::timely::progress::{ChangeBatch, Location, Port, Target};
use crate::ports::timely::progress::frontier::MutableAntichain;
use crate::ports::timely::progress::reachability::Tracker;
use crate::ports::timely::shims::collections::Reverse;
use crate::protocol::Timely::order::PO;
use crate::protocol::Timely::zmset::ZMset;
use crate::protocol::Timely::graph::{Dataflow, Summaries};
use crate::protocol::Timely::propagate::PConfig;

verus! {

// ---------------------------------------------------------------------
// Part 1: the timestamp laws
// ---------------------------------------------------------------------

/// The spec's partial order on `T`: `spec_less_equal`.
pub open spec fn po_of<T: Timestamp>() -> PO<T> {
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

/// The signed multiset a list of `(key, delta)` entries folds to.
pub open spec fn zmset_of<K>(s: Seq<(K, i64)>) -> ZMset<K>
    decreases s.len(),
{
    if s.len() == 0 { ZMset::empty() } else { zmset_of(s.drop_last()).add(ZMset::single(s.last().0, s.last().1 as int)) }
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
pub open spec fn summary_between<T: Timestamp>(tr: Tracker<T>, l1: Location, l2: Location) -> Set<T::Summary> {
    match (l1.port, l2.port) {
        (Port::Target(p), Port::Source(o)) => if l1.node == l2.node { summaries_to(tr.spec_node_entries(l1.node as int, p as int), o as int) } else { Set::empty() },
        (Port::Source(o), Port::Target(q)) => if edge_to(tr.spec_edge_entries(l1.node as int, o as int), l2) { Set::empty().insert(T::Summary::spec_zero()) } else { Set::empty() },
        _ => Set::empty(),
    }
}

/// A tracker, as the spec's dataflow: its locations, its summaries, and the timestamp type's
/// order, monoid and action.
pub open spec fn dataflow_of<T: Timestamp>(tr: Tracker<T>) -> Dataflow<T, T::Summary> {
    let shape = tr.shape();
    Dataflow {
        nl: num_locations(shape),
        summary: |i1: int, i2: int| summary_between(tr, loc_of_index(shape, i1), loc_of_index(shape, i2)),
        results_in: results_in_of::<T>(),
        po: po_of::<T>(),
        sm: sm_of::<T>(),
    }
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

} // verus!
