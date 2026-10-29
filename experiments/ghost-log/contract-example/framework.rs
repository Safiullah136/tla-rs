//! Generic contracts: typed Exchange and Segment rules, Close, and closed-prefix refinement.
//! This file has no service-specific events or implementation representations.
use vstd::prelude::*;

verus! {

pub trait Model: Sized {
    type S;
    type E;
    type A;
    type O;
    spec fn enabled(s: Self::S, e: Self::E) -> bool;
    spec fn effect(s: Self::S, e: Self::E) -> Self::S;
    spec fn action_enabled(s: Self::S, a: Self::A) -> bool;
    spec fn action(s: Self::S, a: Self::A) -> Self::S;
    /// Must include the entire observable history, not merely the last output.
    spec fn observe(s: Self::S) -> Self::O;
    /// A ghost certification marker, with no executable effect.
    spec fn close_event() -> Self::E;
    proof fn close_laws(s: Self::S)
        ensures Self::enabled(s, Self::close_event()),
            Self::effect(s, Self::close_event()) == s;
}

pub open spec fn replay<M: Model>(s: M::S, log: Seq<M::E>) -> M::S
    decreases log.len(),
{
    if log.len() == 0 { s }
    else { M::effect(replay::<M>(s, log.drop_last()), log.last()) }
}

pub open spec fn valid<M: Model>(s: M::S, log: Seq<M::E>) -> bool
    decreases log.len(),
{
    log.len() == 0 || (valid::<M>(s, log.drop_last())
        && M::enabled(replay::<M>(s, log.drop_last()), log.last()))
}

pub proof fn append<M: Model>(s: M::S, log: Seq<M::E>, e: M::E)
    requires valid::<M>(s, log), M::enabled(replay::<M>(s, log), e),
    ensures valid::<M>(s, log.push(e)),
        replay::<M>(s, log.push(e)) == M::effect(replay::<M>(s, log), e),
{
    assert(log.push(e).drop_last() =~= log);
}

pub proof fn concat<M: Model>(s: M::S, xs: Seq<M::E>, ys: Seq<M::E>)
    ensures
        replay::<M>(s, xs + ys) == replay::<M>(replay::<M>(s, xs), ys),
        valid::<M>(s, xs + ys) == (valid::<M>(s, xs)
            && valid::<M>(replay::<M>(s, xs), ys)),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
    } else {
        concat::<M>(s, xs, ys.drop_last());
        assert((xs + ys).drop_last() =~= xs + ys.drop_last());
    }
}

pub open spec fn swap<E>(log: Seq<E>, k: int) -> Seq<E> {
    log.take(k) + seq![log[k + 1], log[k]] + log.skip(k + 2)
}

/// A local diamond: reversing the pair is enabled and preserves the state.
/// Existing validity supplies the forward-order preconditions.
pub open spec fn swappable<M: Model>(s: M::S, log: Seq<M::E>, k: int) -> bool {
    &&& 0 <= k && k + 1 < log.len()
    &&& {
        let p = replay::<M>(s, log.take(k));
        let a = log[k];
        let b = log[k + 1];
        &&& M::enabled(p, b)
        &&& M::enabled(M::effect(p, b), a)
        &&& M::effect(M::effect(p, a), b) == M::effect(M::effect(p, b), a)
    }
}

pub proof fn swap_preserves<M: Model>(s: M::S, log: Seq<M::E>, k: int)
    requires valid::<M>(s, log), swappable::<M>(s, log, k),
    ensures valid::<M>(s, swap(log, k)), replay::<M>(s, swap(log, k)) == replay::<M>(s, log),
{
    let prefix = log.take(k);
    let suffix = log.skip(k + 2);
    let forward = seq![log[k], log[k + 1]];
    let backward = seq![log[k + 1], log[k]];
    assert(log =~= prefix + forward + suffix);
    concat::<M>(s, prefix + forward, suffix);
    concat::<M>(s, prefix, forward);
    reveal_with_fuel(replay, 3);
    reveal_with_fuel(valid, 3);
    assert(valid::<M>(replay::<M>(s, prefix), backward));
    concat::<M>(s, prefix, backward);
    concat::<M>(s, prefix + backward, suffix);
}

pub open spec fn reorder<E>(log: Seq<E>, plan: Seq<int>) -> Seq<E>
    decreases plan.len(),
{
    if plan.len() == 0 { log }
    else { swap(reorder(log, plan.drop_last()), plan.last()) }
}

pub open spec fn plan_valid<M: Model>(s: M::S, log: Seq<M::E>, plan: Seq<int>) -> bool
    decreases plan.len(),
{
    plan.len() == 0 || (plan_valid::<M>(s, log, plan.drop_last())
        && swappable::<M>(s, reorder(log, plan.drop_last()), plan.last()))
}

pub proof fn reorder_correct<M: Model>(s: M::S, log: Seq<M::E>, plan: Seq<int>)
    requires valid::<M>(s, log), plan_valid::<M>(s, log, plan),
    ensures valid::<M>(s, reorder(log, plan)),
        replay::<M>(s, reorder(log, plan)) == replay::<M>(s, log),
    decreases plan.len(),
{
    if plan.len() > 0 {
        reorder_correct::<M>(s, log, plan.drop_last());
        swap_preserves::<M>(s, reorder(log, plan.drop_last()), plan.last());
    }
}

pub proof fn extend_plan<M: Model>(s: M::S, log: Seq<M::E>, plan: Seq<int>, k: int)
    requires plan_valid::<M>(s, log, plan), swappable::<M>(s, reorder(log, plan), k),
    ensures plan_valid::<M>(s, log, plan.push(k)),
        reorder(log, plan.push(k)) == swap(reorder(log, plan), k),
{
    assert(plan.push(k).drop_last() =~= plan);
}

/// A typed wrapper selects a proven rule without matching a global event enum.
pub trait TypedEvent<M: Model>: Sized {
    spec fn encode(self) -> M::E;
}

pub trait ExchangeWith<M: Model, T: TypedEvent<M>>: TypedEvent<M> {
    spec fn can_swap(s: M::S, e1: Self, e2: T) -> bool;
    proof fn prove_exchange(s: M::S, e1: Self, e2: T)
        requires
            valid::<M>(s, seq![e1.encode(), e2.encode()]),
            Self::can_swap(s, e1, e2),
        ensures
            valid::<M>(s, seq![e2.encode(), e1.encode()]),
            replay::<M>(s, seq![e1.encode(), e2.encode()])
                == replay::<M>(s, seq![e2.encode(), e1.encode()]);
}

pub proof fn exchange<M: Model, E1: ExchangeWith<M, E2>, E2: TypedEvent<M>>(
    s0: M::S, prefix: Seq<M::E>, e1: E1, e2: E2,
)
    requires
        valid::<M>(s0, prefix + seq![e1.encode(), e2.encode()]),
        E1::can_swap(replay::<M>(s0, prefix), e1, e2),
    ensures
        valid::<M>(s0, prefix + seq![e2.encode(), e1.encode()]),
        replay::<M>(s0, prefix + seq![e1.encode(), e2.encode()])
            == replay::<M>(s0, prefix + seq![e2.encode(), e1.encode()]),
{
    concat::<M>(s0, prefix, seq![e1.encode(), e2.encode()]);
    E1::prove_exchange(replay::<M>(s0, prefix), e1, e2);
    concat::<M>(s0, prefix, seq![e2.encode(), e1.encode()]);
}

/// Connect a typed Exchange instance to one step of a generic swap plan.
pub proof fn typed_swap<M: Model, E1: ExchangeWith<M, E2>, E2: TypedEvent<M>>(
    s0: M::S, log: Seq<M::E>, k: int, e1: E1, e2: E2,
)
    requires
        valid::<M>(s0, log),
        0 <= k && k + 1 < log.len(),
        log[k] == e1.encode(), log[k + 1] == e2.encode(),
        E1::can_swap(replay::<M>(s0, log.take(k)), e1, e2),
    ensures
        swappable::<M>(s0, log, k),
        valid::<M>(s0, swap(log, k)),
        replay::<M>(s0, swap(log, k)) == replay::<M>(s0, log),
{
    let prefix = log.take(k);
    valid_prefix::<M>(s0, log, k + 2);
    assert(log.take(k + 2) =~= prefix + seq![e1.encode(), e2.encode()]);
    exchange::<M, E1, E2>(s0, prefix, e1, e2);
    concat::<M>(s0, prefix, seq![e1.encode(), e2.encode()]);
    concat::<M>(s0, prefix, seq![e2.encode(), e1.encode()]);
    reveal_with_fuel(valid, 3);
    reveal_with_fuel(replay, 3);
    swap_preserves::<M>(s0, log, k);
}

pub enum Label<A> { Act(A), Tau }

pub struct CertifiedSegment<M: Model> {
    pub events: Seq<M::E>,
    pub label: Label<M::A>,
}

pub open spec fn label_ok<M: Model>(s: M::S, events: Seq<M::E>, label: Label<M::A>) -> bool {
    match label {
        Label::Act(a) => M::action_enabled(s, a) && replay::<M>(s, events) == M::action(s, a),
        Label::Tau => replay::<M>(s, events) == s,
    }
}

pub trait SegmentLabel<M: Model>: Sized {
    spec fn pre(s: M::S, events: Seq<M::E>, label: Self) -> bool;
    spec fn to_label(self) -> Label<M::A>;
    proof fn prove(s: M::S, events: Seq<M::E>, label: Self)
        requires valid::<M>(s, events), Self::pre(s, events, label),
        ensures label_ok::<M>(s, events, label.to_label());
}

pub open spec fn segment_ok<M: Model>(s: M::S, seg: CertifiedSegment<M>) -> bool {
    valid::<M>(s, seg.events) && label_ok::<M>(s, seg.events, seg.label)
}

pub proof fn segment<M: Model, L: SegmentLabel<M>>(
    s0: M::S, prefix: Seq<M::E>, events: Seq<M::E>, label: L,
) -> (seg: CertifiedSegment<M>)
    requires
        valid::<M>(s0, prefix + events),
        L::pre(replay::<M>(s0, prefix), events, label),
    ensures
        seg.events == events,
        seg.label == label.to_label(),
        segment_ok::<M>(replay::<M>(s0, prefix), seg),
{
    concat::<M>(s0, prefix, events);
    L::prove(replay::<M>(s0, prefix), events, label);
    CertifiedSegment { events, label: label.to_label() }
}

pub open spec fn flatten<M: Model>(groups: Seq<CertifiedSegment<M>>) -> Seq<M::E>
    decreases groups.len(),
{
    if groups.len() == 0 { Seq::empty() }
    else { flatten::<M>(groups.drop_last()) + groups.last().events }
}

pub open spec fn actions<M: Model>(groups: Seq<CertifiedSegment<M>>) -> Seq<M::A>
    decreases groups.len(),
{
    if groups.len() == 0 { Seq::empty() }
    else {
        let previous = actions::<M>(groups.drop_last());
        match groups.last().label {
            Label::Act(a) => previous.push(a),
            Label::Tau => previous,
        }
    }
}

pub open spec fn groups_ok<M: Model>(s: M::S, groups: Seq<CertifiedSegment<M>>) -> bool
    decreases groups.len(),
{
    groups.len() == 0 || (groups_ok::<M>(s, groups.drop_last())
        && segment_ok::<M>(replay::<M>(s, flatten::<M>(groups.drop_last())), groups.last()))
}

pub open spec fn spec_run<M: Model>(s: M::S, acts: Seq<M::A>) -> M::S
    decreases acts.len(),
{
    if acts.len() == 0 { s }
    else { M::action(spec_run::<M>(s, acts.drop_last()), acts.last()) }
}

pub open spec fn spec_valid<M: Model>(s: M::S, acts: Seq<M::A>) -> bool
    decreases acts.len(),
{
    acts.len() == 0 || (spec_valid::<M>(s, acts.drop_last())
        && M::action_enabled(spec_run::<M>(s, acts.drop_last()), acts.last()))
}

pub open spec fn next_seq<M: Model>(s: M::S, acts: Seq<M::A>, t: M::S) -> bool {
    spec_valid::<M>(s, acts) && spec_run::<M>(s, acts) == t
}

pub proof fn spec_concat<M: Model>(s: M::S, xs: Seq<M::A>, ys: Seq<M::A>)
    ensures
        spec_run::<M>(s, xs + ys) == spec_run::<M>(spec_run::<M>(s, xs), ys),
        spec_valid::<M>(s, xs + ys) == (spec_valid::<M>(s, xs)
            && spec_valid::<M>(spec_run::<M>(s, xs), ys)),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
    } else {
        spec_concat::<M>(s, xs, ys.drop_last());
        assert((xs + ys).drop_last() =~= xs + ys.drop_last());
    }
}

pub proof fn collapse<M: Model>(s: M::S, groups: Seq<CertifiedSegment<M>>)
    requires groups_ok::<M>(s, groups),
    ensures valid::<M>(s, flatten::<M>(groups)),
        next_seq::<M>(s, actions::<M>(groups), replay::<M>(s, flatten::<M>(groups))),
    decreases groups.len(),
{
    if groups.len() > 0 {
        let gs = groups.drop_last();
        collapse::<M>(s, gs);
        concat::<M>(s, flatten::<M>(gs), groups.last().events);
        match groups.last().label {
            Label::Act(a) => {
                assert(actions::<M>(groups).drop_last() =~= actions::<M>(gs));
            },
            Label::Tau => {},
        }
    }
}

pub proof fn valid_prefix<M: Model>(s: M::S, log: Seq<M::E>, n: int)
    requires valid::<M>(s, log), 0 <= n <= log.len(),
    ensures valid::<M>(s, log.take(n)),
{
    assert(log =~= log.take(n) + log.skip(n));
    concat::<M>(s, log.take(n), log.skip(n));
}

/// Boundaries are derived solely from Close markers in the actual ghost log.
pub open spec fn boundaries<M: Model>(log: Seq<M::E>) -> Seq<int>
    decreases log.len(),
{
    if log.len() == 0 { seq![0int] }
    else if log.last() == M::close_event() {
        boundaries::<M>(log.drop_last()).push(log.len() as int)
    } else { boundaries::<M>(log.drop_last()) }
}

pub open spec fn last_boundary<M: Model>(log: Seq<M::E>) -> int {
    boundaries::<M>(log).last()
}

pub proof fn boundaries_append_event<M: Model>(log: Seq<M::E>, e: M::E)
    ensures boundaries::<M>(log.push(e)) ==
        if e == M::close_event() {
            boundaries::<M>(log).push((log.len() + 1) as int)
        } else { boundaries::<M>(log) },
{
    assert(log.push(e).drop_last() =~= log);
}

/// These structural facts hold independently of a refinement certificate.
pub proof fn boundaries_shape<M: Model>(log: Seq<M::E>)
    ensures boundaries::<M>(log).len() > 0,
        boundaries::<M>(log)[0] == 0,
        0 <= last_boundary::<M>(log) <= log.len(),
        forall|k: int| 0 <= k < boundaries::<M>(log).len() - 1 ==>
            0 <= #[trigger] boundaries::<M>(log)[k]
                < boundaries::<M>(log)[k + 1] <= log.len(),
    decreases log.len(),
{
    if log.len() > 0 {
        boundaries_shape::<M>(log.drop_last());
        if log.last() == M::close_event() {
            let old = boundaries::<M>(log.drop_last());
            let bs = boundaries::<M>(log);
            assert forall|k: int| 0 <= k < bs.len() - 1 implies
                0 <= #[trigger] bs[k] < bs[k + 1] <= log.len() by {
                if k == old.len() - 1 {
                    assert(bs[k] == old.last());
                } else {
                    assert(bs[k] == old[k]);
                    assert(bs[k + 1] == old[k + 1]);
                }
            }
        }
    }
}

pub proof fn boundaries_ordinary_append<M: Model>(log: Seq<M::E>, delta: Seq<M::E>)
    requires forall|i: int| 0 <= i < delta.len() ==>
        #[trigger] delta[i] != M::close_event(),
    ensures boundaries::<M>(log + delta) == boundaries::<M>(log),
    decreases delta.len(),
{
    if delta.len() == 0 {
        assert(log + delta =~= log);
    } else {
        assert forall|i: int| 0 <= i < delta.drop_last().len() implies
            #[trigger] delta.drop_last()[i] != M::close_event() by {
            assert(delta.drop_last()[i] == delta[i]);
        }
        boundaries_ordinary_append::<M>(log, delta.drop_last());
        assert(delta.last() != M::close_event());
        assert(log + delta =~= (log + delta.drop_last()).push(delta.last()));
        boundaries_append_event::<M>(log + delta.drop_last(), delta.last());
    }
}

/// Appending a marker preserves replay and validity, but does not by itself
/// certify the interval it closes: that is the separate Close obligation.
pub proof fn marker_append<M: Model>(s0: M::S, log: Seq<M::E>)
    requires valid::<M>(s0, log),
    ensures valid::<M>(s0, log.push(M::close_event())),
        replay::<M>(s0, log.push(M::close_event())) == replay::<M>(s0, log),
        boundaries::<M>(log.push(M::close_event())) ==
            boundaries::<M>(log).push((log.len() + 1) as int),
        last_boundary::<M>(log.push(M::close_event())) == log.len() + 1,
{
    M::close_laws(replay::<M>(s0, log));
    append::<M>(s0, log, M::close_event());
    boundaries_append_event::<M>(log, M::close_event());
}

/// Every interval between adjacent derived boundaries has a legal spec path.
pub open spec fn log_inv<M: Model>(s0: M::S, log: Seq<M::E>) -> bool {
    let bs = boundaries::<M>(log);
    &&& bs.len() > 0
    &&& bs[0] == 0
    &&& forall|k: int| 0 <= k < bs.len() - 1 ==> {
        &&& 0 <= #[trigger] bs[k] < bs[k + 1] <= log.len()
        &&& exists|acts: Seq<M::A>| #[trigger] next_seq::<M>(
            replay::<M>(s0, log.take(bs[k])), acts,
            replay::<M>(s0, log.take(bs[k + 1])))
    }
}

pub proof fn boundary_range<M: Model>(s0: M::S, log: Seq<M::E>)
    ensures boundaries::<M>(log).len() > 0,
        boundaries::<M>(log)[0] == 0,
        0 <= last_boundary::<M>(log) <= log.len(),
{
    boundaries_shape::<M>(log);
}

pub proof fn log_inv_init<M: Model>(s0: M::S)
    ensures log_inv::<M>(s0, Seq::empty()),
{}

/// Ordinary effects cannot alter already-certified intervals. Close markers
/// are excluded: appending one requires the Close proof below.
pub proof fn log_inv_append<M: Model>(s0: M::S, log: Seq<M::E>, delta: Seq<M::E>)
    requires log_inv::<M>(s0, log),
        forall|i: int| 0 <= i < delta.len() ==> #[trigger] delta[i] != M::close_event(),
    ensures log_inv::<M>(s0, log + delta),
        boundaries::<M>(log + delta) == boundaries::<M>(log),
        last_boundary::<M>(log + delta) == last_boundary::<M>(log),
{
    boundaries_ordinary_append::<M>(log, delta);
    let bs = boundaries::<M>(log);
    assert forall|k: int| 0 <= k < bs.len() - 1 implies {
        &&& 0 <= #[trigger] bs[k] < bs[k + 1] <= (log + delta).len()
        &&& exists|acts: Seq<M::A>| #[trigger] next_seq::<M>(
            replay::<M>(s0, (log + delta).take(bs[k])), acts,
            replay::<M>(s0, (log + delta).take(bs[k + 1])))
    } by {
        assert((log + delta).take(bs[k]) =~= log.take(bs[k]));
        assert((log + delta).take(bs[k + 1]) =~= log.take(bs[k + 1]));
    }
}

/// Certify the whole open tail, permitting the caller to append Close.
pub proof fn close_with_path<M: Model>(s0: M::S, log: Seq<M::E>, acts: Seq<M::A>)
    requires
        log_inv::<M>(s0, log), valid::<M>(s0, log),
        last_boundary::<M>(log) < log.len(),
        next_seq::<M>(replay::<M>(s0, log.take(last_boundary::<M>(log))), acts,
            replay::<M>(s0, log)),
    ensures
        log_inv::<M>(s0, log.push(M::close_event())),
        valid::<M>(s0, log.push(M::close_event())),
        replay::<M>(s0, log.push(M::close_event())) == replay::<M>(s0, log),
        boundaries::<M>(log.push(M::close_event())) ==
            boundaries::<M>(log).push((log.len() + 1) as int),
        last_boundary::<M>(log.push(M::close_event())) == log.len() + 1,
{
    boundary_range::<M>(s0, log);
    marker_append::<M>(s0, log);
    let new_log = log.push(M::close_event());
    let bs = boundaries::<M>(log);
    let result = boundaries::<M>(new_log);
    assert(new_log.take(new_log.len() as int) =~= new_log);
    assert forall|k: int| 0 <= k < result.len() - 1 implies {
        &&& 0 <= #[trigger] result[k] < result[k + 1] <= new_log.len()
        &&& exists|path: Seq<M::A>| #[trigger] next_seq::<M>(
            replay::<M>(s0, new_log.take(result[k])), path,
            replay::<M>(s0, new_log.take(result[k + 1])))
    } by {
        if k == bs.len() - 1 {
            assert(result[k] == last_boundary::<M>(log));
            assert(new_log.take(result[k]) =~= log.take(result[k]));
            assert(next_seq::<M>(replay::<M>(s0, new_log.take(result[k])), acts,
                replay::<M>(s0, new_log.take(result[k + 1]))));
        } else {
            assert(result[k] == bs[k]);
            assert(result[k + 1] == bs[k + 1]);
            assert(new_log.take(result[k]) =~= log.take(result[k]));
            assert(new_log.take(result[k + 1]) =~= log.take(result[k + 1]));
        }
    }
}

/// One shared Close: reorder the whole open tail and compose its segments.
/// The proof returns no data; its postcondition certifies the appended marker.
pub proof fn close<M: Model>(
    s0: M::S, log: Seq<M::E>, plan: Seq<int>, groups: Seq<CertifiedSegment<M>>,
)
    requires
        log_inv::<M>(s0, log),
        last_boundary::<M>(log) < log.len(),
        valid::<M>(s0, log),
        plan_valid::<M>(replay::<M>(s0, log.take(last_boundary::<M>(log))),
            log.skip(last_boundary::<M>(log)), plan),
        reorder(log.skip(last_boundary::<M>(log)), plan) == flatten::<M>(groups),
        groups_ok::<M>(replay::<M>(s0, log.take(last_boundary::<M>(log))), groups),
    ensures
        log_inv::<M>(s0, log.push(M::close_event())),
        valid::<M>(s0, log.push(M::close_event())),
        replay::<M>(s0, log.push(M::close_event())) == replay::<M>(s0, log),
        boundaries::<M>(log.push(M::close_event())) ==
            boundaries::<M>(log).push((log.len() + 1) as int),
        last_boundary::<M>(log.push(M::close_event())) == log.len() + 1,
        next_seq::<M>(replay::<M>(s0, log.take(last_boundary::<M>(log))), actions::<M>(groups),
            replay::<M>(s0, log)),
{
    boundary_range::<M>(s0, log);
    let b = last_boundary::<M>(log);
    let prefix = log.take(b);
    let interval = log.skip(b);
    let s = replay::<M>(s0, prefix);
    assert(prefix + interval =~= log);
    concat::<M>(s0, prefix, interval);
    reorder_correct::<M>(s, interval, plan);
    collapse::<M>(s, groups);
    close_with_path::<M>(s0, log, actions::<M>(groups));
}

/// A common convenience wrapper for a single ordinary effect and typed label.
pub proof fn close_one<M: Model, L: SegmentLabel<M>>(
    s0: M::S, log: Seq<M::E>, label: L,
)
    requires
        log_inv::<M>(s0, log), valid::<M>(s0, log),
        last_boundary::<M>(log) + 1 == log.len(),
        L::pre(replay::<M>(s0, log.take(last_boundary::<M>(log))),
            log.skip(last_boundary::<M>(log)), label),
    ensures
        log_inv::<M>(s0, log.push(M::close_event())),
        valid::<M>(s0, log.push(M::close_event())),
        replay::<M>(s0, log.push(M::close_event())) == replay::<M>(s0, log),
        boundaries::<M>(log.push(M::close_event())) ==
            boundaries::<M>(log).push((log.len() + 1) as int),
        last_boundary::<M>(log.push(M::close_event())) == log.len() + 1,
{
    boundary_range::<M>(s0, log);
    let b = last_boundary::<M>(log);
    let prefix = log.take(b);
    let events = log.skip(b);
    assert(prefix + events =~= log);
    let seg = segment::<M, L>(s0, prefix, events, label);
    let groups = seq![seg];
    assert(groups.drop_last() =~= Seq::<CertifiedSegment<M>>::empty());
    reveal_with_fuel(groups_ok, 2);
    reveal_with_fuel(flatten, 2);
    assert(flatten::<M>(groups) =~= events);
    close::<M>(s0, log, Seq::empty(), groups);
}

/// Compose the first k certified intervals; k indexes derived boundaries.
proof fn compose_closed<M: Model>(s0: M::S, log: Seq<M::E>, k: int)
    -> (acts: Seq<M::A>)
    requires log_inv::<M>(s0, log), 0 <= k < boundaries::<M>(log).len(),
    ensures next_seq::<M>(s0, acts, replay::<M>(s0, log.take(boundaries::<M>(log)[k]))),
    decreases k,
{
    let bs = boundaries::<M>(log);
    if k == 0 {
        assert(log.take(0) =~= Seq::<M::E>::empty());
        Seq::empty()
    } else {
        let first = compose_closed::<M>(s0, log, k - 1);
        let from = replay::<M>(s0, log.take(bs[k - 1]));
        let to = replay::<M>(s0, log.take(bs[k]));
        assert(exists|path: Seq<M::A>| #[trigger] next_seq::<M>(from, path, to));
        let last = choose|path: Seq<M::A>| #[trigger] next_seq::<M>(from, path, to);
        spec_concat::<M>(s0, first, last);
        first + last
    }
}

/// All closed intervals compose, even when an unclosed tail remains.
pub proof fn closed_prefix_refines<M: Model>(s0: M::S, log: Seq<M::E>)
    -> (acts: Seq<M::A>)
    requires log_inv::<M>(s0, log),
    ensures next_seq::<M>(s0, acts, replay::<M>(s0, log.take(last_boundary::<M>(log)))),
{
    compose_closed::<M>(s0, log, boundaries::<M>(log).len() - 1)
}

/// Full execution observations require the open tail to add no observations.
pub proof fn observed_refinement<M: Model>(s0: M::S, log: Seq<M::E>)
    -> (acts: Seq<M::A>)
    requires
        log_inv::<M>(s0, log),
        M::observe(replay::<M>(s0, log))
            == M::observe(replay::<M>(s0, log.take(last_boundary::<M>(log)))),
    ensures
        spec_valid::<M>(s0, acts),
        M::observe(spec_run::<M>(s0, acts)) == M::observe(replay::<M>(s0, log)),
{
    closed_prefix_refines::<M>(s0, log)
}

} // verus!
