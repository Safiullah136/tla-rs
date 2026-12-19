//! Lock handoff contracts, independent of service effects and thread count.
use vstd::prelude::*;
use crate::framework as f;

verus! {

pub open spec fn extends<E>(old: Seq<E>, new: Seq<E>) -> bool {
    old.len() <= new.len() && new.take(old.len() as int) == old
}

/// Interference may append only events admitted by the caller's rely predicate.
pub open spec fn interference<E>(a: Seq<E>, b: Seq<E>, allowed: spec_fn(E) -> bool) -> bool {
    extends(a, b) && forall|i: int| a.len() <= i < b.len() ==> allowed(#[trigger] b[i])
}

pub proof fn interference_refl<E>(h: Seq<E>, allowed: spec_fn(E) -> bool)
    ensures
        interference(h, h, allowed),
{
    assert(h.take(h.len() as int) =~= h);
}

pub proof fn interference_transitive<E>(
    a: Seq<E>,
    b: Seq<E>,
    c: Seq<E>,
    allowed: spec_fn(E) -> bool,
)
    requires
        interference(a, b, allowed),
        interference(b, c, allowed),
    ensures
        interference(a, c, allowed),
{
    extends_transitive(a, b, c);
    assert forall|i: int| a.len() <= i < c.len() implies allowed(#[trigger] c[i]) by {
        if i < b.len() {
            assert(c[i] == b[i]);
        }
    }
}

/// One atomic log commit sees permitted interference, then appends exact effects.
/// A coarse lock makes the entire critical section such a commit. With row
/// locks, other rows may commit while this row is held; `acquired` below is the
/// history at the log commit point, not necessarily at row-lock acquisition.
pub open spec fn operation<E>(
    before: Seq<E>,
    after: Seq<E>,
    delta: Seq<E>,
    allowed: spec_fn(E) -> bool,
) -> bool {
    exists|acquired: Seq<E>|
        #![auto]
        interference(before, acquired, allowed) && after == acquired + delta
}

/// Composition of log commits. Each commit may be preceded by allowed
/// interference; only that commit's delta must be contiguous in the history.
pub open spec fn operations<E>(
    before: Seq<E>,
    after: Seq<E>,
    steps: Seq<Seq<E>>,
    allowed: spec_fn(E) -> bool,
) -> bool
    decreases steps.len(),
{
    if steps.len() == 0 {
        before == after
    } else {
        exists|middle: Seq<E>|
            #![auto]
            operations(before, middle, steps.drop_last(), allowed) && operation(
                middle,
                after,
                steps.last(),
                allowed,
            )
    }
}

pub proof fn operations_one<E>(
    before: Seq<E>,
    after: Seq<E>,
    delta: Seq<E>,
    allowed: spec_fn(E) -> bool,
)
    ensures
        operations(before, after, seq![delta], allowed) == operation(before, after, delta, allowed),
{
    let steps = seq![delta];
    assert(steps.drop_last() =~= Seq::<Seq<E>>::empty());
    if operations(before, after, steps, allowed) {
        let middle = choose|h: Seq<E>|
            #![auto]
            operations(before, h, steps.drop_last(), allowed) && operation(
                h,
                after,
                steps.last(),
                allowed,
            );
        assert(middle == before);
    }
    if operation(before, after, delta, allowed) {
        operations_push(before, before, after, Seq::<Seq<E>>::empty(), delta, allowed);
    }
}

pub proof fn operations_push<E>(
    before: Seq<E>,
    middle: Seq<E>,
    after: Seq<E>,
    steps: Seq<Seq<E>>,
    delta: Seq<E>,
    allowed: spec_fn(E) -> bool,
)
    requires
        operations(before, middle, steps, allowed),
        operation(middle, after, delta, allowed),
    ensures
        operations(before, after, steps.push(delta), allowed),
{
    let next = steps.push(delta);
    assert(next.drop_last() =~= steps);
    assert(operations(before, middle, next.drop_last(), allowed));
    assert(operation(middle, after, next.last(), allowed));
}

pub proof fn operation_extends<E>(
    before: Seq<E>,
    after: Seq<E>,
    delta: Seq<E>,
    allowed: spec_fn(E) -> bool,
)
    requires
        operation(before, after, delta, allowed),
    ensures
        extends(before, after),
{
    let acquired = choose|h: Seq<E>|
        #![auto]
        interference(before, h, allowed) && after == h + delta;
    assert(after.take(acquired.len() as int) =~= acquired);
    extends_transitive(before, acquired, after);
}

pub proof fn extends_transitive<E>(a: Seq<E>, b: Seq<E>, c: Seq<E>)
    requires
        extends(a, b),
        extends(b, c),
    ensures
        extends(a, c),
{
    assert(c.take(a.len() as int) =~= b.take(a.len() as int));
}

/// Facts about recorded prefixes survive interference; equalities about the
/// current state generally do not. No new Close is required for this fact.
pub proof fn certified_prefix_stable<M: f::Model>(s0: M::S, h: Seq<M::E>, k: Seq<M::E>)
    requires
        extends(h, k),
    ensures
        k.take(f::last_boundary::<M>(h)) == h.take(f::last_boundary::<M>(h)),
        f::replay::<M>(s0, k.take(f::last_boundary::<M>(h))) == f::replay::<M>(
            s0,
            h.take(f::last_boundary::<M>(h)),
        ),
{
    f::boundary_range::<M>(s0, h);
    assert(k.take(f::last_boundary::<M>(h)) =~= h.take(f::last_boundary::<M>(h)));
}

/// Finite schedules contain any number of log commits, by any threads.
/// Every adjacent pair discharges the same append-only handoff obligation.
pub open spec fn schedule_ok<M: f::Model>(s0: M::S, histories: Seq<Seq<M::E>>) -> bool {
    &&& histories.len() > 0
    &&& forall|i: int|
        0 <= i < histories.len() ==> f::valid::<M>(s0, #[trigger] histories[i]) && f::log_inv::<M>(
            s0,
            histories[i],
        )
    &&& forall|i: int|
        0 < i < histories.len() ==> #[trigger] extends(histories[i - 1], histories[i])
}

pub proof fn schedule_prefix<M: f::Model>(s0: M::S, hs: Seq<Seq<M::E>>)
    requires
        schedule_ok::<M>(s0, hs),
    ensures
        extends(hs[0], hs.last()),
    decreases hs.len(),
{
    if hs.len() > 1 {
        assert(schedule_ok::<M>(s0, hs.drop_last()));
        schedule_prefix::<M>(s0, hs.drop_last());
        assert(hs.drop_last()[0] == hs[0]);
        assert(hs.drop_last().last() == hs[hs.len() - 2]);
        extends_transitive(hs[0], hs[hs.len() - 2], hs.last());
    } else {
        assert(hs[0].take(hs[0].len() as int) =~= hs[0]);
    }
}

/// The final observation includes the whole client history. Open tails are
/// allowed whenever they have not changed that observation.
pub proof fn interleaving_refines<M: f::Model>(s0: M::S, hs: Seq<Seq<M::E>>) -> (path: Seq<M::A>)
    requires
        schedule_ok::<M>(s0, hs),
        M::observe(f::replay::<M>(s0, hs.last())) == M::observe(
            f::replay::<M>(s0, hs.last().take(f::last_boundary::<M>(hs.last()))),
        ),
    ensures
        f::next_seq::<M>(
            s0,
            path,
            f::replay::<M>(s0, hs.last().take(f::last_boundary::<M>(hs.last()))),
        ),
        f::spec_valid::<M>(s0, path),
        M::observe(f::spec_run::<M>(s0, path)) == M::observe(f::replay::<M>(s0, hs.last())),
        extends(hs[0], hs.last()),
{
    schedule_prefix::<M>(s0, hs);
    assert(0 <= hs.len() - 1 < hs.len());
    assert(f::valid::<M>(s0, hs[hs.len() - 1]));
    assert(f::log_inv::<M>(s0, hs[hs.len() - 1]));
    assert(hs.last() == hs[hs.len() - 1]);
    f::closed_prefix_refines::<M>(s0, hs.last())
}

/// Optional cross-step contract. Each rule proves its implication; no new axiom.
pub trait ResumeRule {
    type Context;

    type State;

    type Event;

    spec fn inv(c: Self::State, h: Seq<Self::Event>) -> bool;

    spec fn past(ctx: Self::Context, h0: Seq<Self::Event>) -> bool;

    spec fn check(
        ctx: Self::Context,
        h0: Seq<Self::Event>,
        c: Self::State,
        h: Seq<Self::Event>,
    ) -> bool;

    spec fn next_pre(ctx: Self::Context, c: Self::State, h: Seq<Self::Event>) -> bool;

    proof fn establish(
        ctx: Self::Context,
        h0: Seq<Self::Event>,
        c: Self::State,
        h: Seq<Self::Event>,
    )
        requires
            Self::inv(c, h),
            extends(h0, h),
            Self::past(ctx, h0),
            Self::check(ctx, h0, c, h),
        ensures
            Self::next_pre(ctx, c, h),
    ;
}

pub proof fn resume<R: ResumeRule>(
    ctx: R::Context,
    h0: Seq<R::Event>,
    c: R::State,
    h: Seq<R::Event>,
)
    requires
        R::inv(c, h),
        extends(h0, h),
        R::past(ctx, h0),
        R::check(ctx, h0, c, h),
    ensures
        R::next_pre(ctx, c, h),
{
    R::establish(ctx, h0, c, h);
}

} // verus!
