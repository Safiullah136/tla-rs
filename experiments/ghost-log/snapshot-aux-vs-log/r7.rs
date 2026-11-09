//! R7, retroactive placement, as a library (`docs/ghost-log/theory/log-abstraction.md` §8.11).
//!
//! A log is a sequence of entries. Some entries stand for a spec step on their own (`direct`); some are
//! **marks**: candidate positions for a participant's deferred step; one entry per participant's segment is its
//! **end**. The explanation of a log (`explain`) maps every direct entry to its step, and a mark of participant p
//! to p's deferred step exactly when p's next mark-or-end after it is an end (`will_end`): the segment closed,
//! and this mark is where its step goes. Marks that a later mark supersedes, or that no end follows, map to
//! nothing.
//!
//! What the library proves once:
//! - appending an entry that ends no segment adds at most one step at the end of the explanation
//!   (`lemma_push_neutral`);
//! - appending the end of p's segment turns p's last mark into p's deferred step and nothing else
//!   (`lemma_push_end`);
//! - inserting p's deferred step after a prefix keeps the suffix valid when nothing in the suffix mentions p
//!   (`lemma_insert`): the suffix's steps see the same state outside p's private part, and p's part stays what the
//!   deferred step made it;
//! - the explanation's state, projected away from the participants' private parts, is the log's replay
//!   (`lemma_projection`), and its visible events are the log's (`lemma_trace`).
//!
//! What an instance provides (`trait R7`): the classification of entries, the spec's step relation, the split of a
//! spec state into a participant's private part and the rest, and five obligations (O1-O5) that are checked, not
//! reviewed: steps that do not mention p neither read nor write p's part (O1); the deferred step writes only p's
//! part (O2); the projection commutes with steps (O3); visible events agree (O4); the classification is consistent
//! (O5).
use vstd::prelude::*;

verus! {

pub trait R7: Sized {
    type C;  // configuration
    type E;  // log entry
    type L;  // spec label
    type S;  // spec state
    type P;  // participant
    type Part;  // a participant's private part of the spec state
    type Rest;  // the spec state without it
    type PS;  // the replay state: the spec state without every private part
    type Ev;  // visible event

    // --- the classification of entries
    spec fn is_mark(e: Self::E) -> Option<Self::P>;
    spec fn is_end(e: Self::E) -> Option<Self::P>;
    spec fn direct(e: Self::E) -> Option<Self::L>;
    spec fn deferred(p: Self::P) -> Self::L;
    spec fn mentions(l: Self::L, p: Self::P) -> bool;

    // --- the spec
    spec fn wf(c: Self::C, s: Self::S) -> bool;
    spec fn is_part(c: Self::C, p: Self::P) -> bool;
    spec fn init(c: Self::C) -> Self::S;
    spec fn enabled(c: Self::C, s: Self::S, l: Self::L) -> bool;
    spec fn apply(c: Self::C, s: Self::S, l: Self::L) -> Self::S;
    spec fn vis_l(l: Self::L) -> Seq<Self::Ev>;

    // --- the split of a spec state: one participant's private part and the rest; every part removed (`proj`)
    spec fn part(s: Self::S, p: Self::P) -> Self::Part;
    spec fn rest(s: Self::S, p: Self::P) -> Self::Rest;
    spec fn proj(s: Self::S) -> Self::PS;
    spec fn vis_e(e: Self::E) -> Seq<Self::Ev>;

    /// O1: a step that does not mention p neither reads nor writes p's part.
    proof fn o1_frame(c: Self::C, s1: Self::S, s2: Self::S, l: Self::L, p: Self::P)
        requires
            Self::wf(c, s1),
            Self::wf(c, s2),
            Self::is_part(c, p),
            Self::rest(s1, p) == Self::rest(s2, p),
            !Self::mentions(l, p),
        ensures
            Self::enabled(c, s1, l) == Self::enabled(c, s2, l),
            Self::rest(Self::apply(c, s1, l), p) == Self::rest(Self::apply(c, s2, l), p),
            Self::part(Self::apply(c, s1, l), p) == Self::part(s1, p),
    ;

    /// O2: p's deferred step writes only p's part.
    proof fn o2_deferred(c: Self::C, s: Self::S, p: Self::P)
        requires
            Self::wf(c, s),
            Self::is_part(c, p),
        ensures
            Self::rest(Self::apply(c, s, Self::deferred(p)), p) == Self::rest(s, p),
    ;

    /// O3: a step's effect outside the private parts depends only on the state outside them; a deferred step
    /// changes nothing outside them.
    proof fn o3_proj(c: Self::C, s1: Self::S, s2: Self::S, l: Self::L, p: Self::P)
        ensures
            Self::proj(s1) == Self::proj(s2) ==> Self::proj(Self::apply(c, s1, l)) == Self::proj(Self::apply(c, s2, l)),
            Self::proj(Self::apply(c, s1, Self::deferred(p))) == Self::proj(s1),
    ;

    /// O4: the visible events of an entry are those of its step; marks and deferred steps are silent.
    proof fn o4_vis(e: Self::E, p: Self::P)
        ensures
            Self::direct(e) is Some ==> Self::vis_l(Self::direct(e)->Some_0) == Self::vis_e(e),
            Self::direct(e) is None ==> Self::vis_e(e) == Seq::<Self::Ev>::empty(),
            Self::vis_l(Self::deferred(p)) == Seq::<Self::Ev>::empty(),
    ;

    /// O6: the initial state is well formed and enabled steps keep it so.
    proof fn o6_wf(c: Self::C, s: Self::S, l: Self::L)
        ensures
            Self::wf(c, Self::init(c)),
            Self::wf(c, s) && Self::enabled(c, s, l) ==> Self::wf(c, Self::apply(c, s, l)),
    ;

    /// O5: a mark is neither direct nor an end; a deferred step mentions its participant and no other.
    proof fn o5_classes(e: Self::E, p: Self::P, q: Self::P)
        ensures
            Self::is_mark(e) is Some ==> Self::direct(e) is None && Self::is_end(e) is None,
            Self::mentions(Self::deferred(p), q) == (p == q),
    ;
}

// ------------------------------------------------------------------------------------------------
// Generic definitions over the log
// ------------------------------------------------------------------------------------------------

pub open spec fn last_of<E>(log: Seq<E>, e: E) -> int
    decreases log.len(),
{
    if log.len() == 0 {
        -1
    } else if log.last() == e {
        log.len() - 1
    } else {
        last_of(log.drop_last(), e)
    }
}

pub open spec fn count<E>(log: Seq<E>, e: E) -> nat
    decreases log.len(),
{
    if log.len() == 0 { 0 } else { count(log.drop_last(), e) + (if log.last() == e { 1nat } else { 0nat }) }
}

pub open spec fn mark_of<T: R7>(e: T::E, p: T::P) -> bool {
    T::is_mark(e) == Some(p)
}

pub open spec fn end_of<T: R7>(e: T::E, p: T::P) -> bool {
    T::is_end(e) == Some(p)
}

/// An entry that would put a step mentioning p into the explanation.
pub open spec fn touches<T: R7>(e: T::E, p: T::P) -> bool {
    ||| mark_of::<T>(e, p)
    ||| end_of::<T>(e, p)
    ||| (T::direct(e) is Some && T::mentions(T::direct(e)->Some_0, p))
}

/// After position k, p's next mark-or-end is an end.
pub open spec fn will_end<T: R7>(log: Seq<T::E>, k: int, p: T::P) -> bool
    decreases log.len() - k,
{
    if k < 0 || k + 1 >= log.len() {
        false
    } else if mark_of::<T>(log[k + 1], p) {
        false
    } else if end_of::<T>(log[k + 1], p) {
        true
    } else {
        will_end::<T>(log, k + 1, p)
    }
}

pub open spec fn no_stop<T: R7>(log: Seq<T::E>, k: int, p: T::P) -> bool {
    forall|x: int| k < x < log.len() ==> !mark_of::<T>(#[trigger] log[x], p) && !end_of::<T>(log[x], p)
}

pub open spec fn quiet<T: R7>(log: Seq<T::E>, k: int, p: T::P) -> bool {
    forall|x: int| k < x < log.len() ==> !touches::<T>(#[trigger] log[x], p)
}

pub open spec fn ex_label<T: R7>(log: Seq<T::E>, k: int) -> Option<T::L> {
    let e = log[k];
    match T::is_mark(e) {
        Some(p) => if will_end::<T>(log, k, p) { Some(T::deferred(p)) } else { None },
        None => T::direct(e),
    }
}

pub open spec fn opt_push<L>(s: Seq<L>, o: Option<L>) -> Seq<L> {
    match o {
        Some(l) => s.push(l),
        None => s,
    }
}

pub open spec fn ex_range<T: R7>(log: Seq<T::E>, a: int, b: int) -> Seq<T::L>
    decreases b - a,
{
    if b <= a { Seq::empty() } else { opt_push(ex_range::<T>(log, a, b - 1), ex_label::<T>(log, b - 1)) }
}

pub open spec fn explain<T: R7>(log: Seq<T::E>) -> Seq<T::L> {
    ex_range::<T>(log, 0, log.len() as int)
}

pub open spec fn run<T: R7>(c: T::C, ls: Seq<T::L>) -> T::S
    decreases ls.len(),
{
    if ls.len() == 0 { T::init(c) } else { T::apply(c, run::<T>(c, ls.drop_last()), ls.last()) }
}

pub open spec fn valid<T: R7>(c: T::C, ls: Seq<T::L>) -> bool
    decreases ls.len(),
{
    if ls.len() == 0 {
        true
    } else {
        valid::<T>(c, ls.drop_last()) && T::enabled(c, run::<T>(c, ls.drop_last()), ls.last())
    }
}

pub open spec fn trace_l<T: R7>(ls: Seq<T::L>) -> Seq<T::Ev>
    decreases ls.len(),
{
    if ls.len() == 0 { Seq::empty() } else { trace_l::<T>(ls.drop_last()) + T::vis_l(ls.last()) }
}

/// The direct steps of a log, marks ignored: what the log replays through.
pub open spec fn dex<T: R7>(log: Seq<T::E>) -> Seq<T::L>
    decreases log.len(),
{
    if log.len() == 0 { Seq::empty() } else { opt_push(dex::<T>(log.drop_last()), T::direct(log.last())) }
}

/// The replay of a log: the spec state its direct steps reach, outside the participants' private parts (which
/// the deferred steps, placed later, own).
pub open spec fn replay<T: R7>(c: T::C, log: Seq<T::E>) -> T::PS {
    T::proj(run::<T>(c, dex::<T>(log)))
}

pub open spec fn trace_e<T: R7>(log: Seq<T::E>) -> Seq<T::Ev>
    decreases log.len(),
{
    if log.len() == 0 { Seq::empty() } else { trace_e::<T>(log.drop_last()) + T::vis_e(log.last()) }
}

// ------------------------------------------------------------------------------------------------
// Sequence facts
// ------------------------------------------------------------------------------------------------

pub proof fn lemma_run_push<T: R7>(c: T::C, ls: Seq<T::L>, l: T::L)
    ensures
        run::<T>(c, ls.push(l)) == T::apply(c, run::<T>(c, ls), l),
        valid::<T>(c, ls.push(l)) == (valid::<T>(c, ls) && T::enabled(c, run::<T>(c, ls), l)),
        trace_l::<T>(ls.push(l)) == trace_l::<T>(ls) + T::vis_l(l),
{
    assert(ls.push(l).drop_last() =~= ls);
}

/// One more entry: the replay moves by the entry's direct step, applied to any state with the old replay.
pub proof fn lemma_replay_push<T: R7>(c: T::C, log: Seq<T::E>, e: T::E)
    ensures
        dex::<T>(log.push(e)) == opt_push(dex::<T>(log), T::direct(e)),
        T::direct(e) is Some ==> replay::<T>(c, log.push(e)) == T::proj(
            T::apply(c, run::<T>(c, dex::<T>(log)), T::direct(e)->Some_0),
        ),
        T::direct(e) is None ==> replay::<T>(c, log.push(e)) == replay::<T>(c, log),
        T::proj(run::<T>(c, dex::<T>(log))) == replay::<T>(c, log),
        trace_e::<T>(log.push(e)) == trace_e::<T>(log) + T::vis_e(e),
{
    assert(log.push(e).drop_last() =~= log);
    match T::direct(e) {
        Some(l) => {
            lemma_run_push::<T>(c, dex::<T>(log), l);
        },
        None => {},
    }
}

/// A step applied to two states with the same replay gives the same replay (O3, restated).
pub proof fn lemma_replay_step<T: R7>(c: T::C, s1: T::S, s2: T::S, l: T::L)
    requires
        T::proj(s1) == T::proj(s2),
    ensures
        T::proj(T::apply(c, s1, l)) == T::proj(T::apply(c, s2, l)),
{
    T::o3_proj(c, s1, s2, l, arbitrary());
}

pub proof fn lemma_trace_e_concat<T: R7>(a: Seq<T::E>, b: Seq<T::E>)
    ensures
        trace_e::<T>(a + b) == trace_e::<T>(a) + trace_e::<T>(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(trace_e::<T>(a) + Seq::<T::Ev>::empty() =~= trace_e::<T>(a));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_trace_e_concat::<T>(a, b.drop_last());
        assert(trace_e::<T>(a) + trace_e::<T>(b.drop_last()) + T::vis_e(b.last()) =~= trace_e::<T>(a) + (trace_e::<T>(
            b.drop_last(),
        ) + T::vis_e(b.last())));
    }
}

pub proof fn lemma_count_push<E>(log: Seq<E>, e: E, f: E)
    ensures
        count(log.push(e), f) == count(log, f) + (if e == f { 1nat } else { 0nat }),
{
    assert(log.push(e).drop_last() =~= log);
}

pub proof fn lemma_last_of_push<E>(log: Seq<E>, e: E, f: E)
    ensures
        last_of(log.push(e), f) == (if e == f { log.len() as int } else { last_of(log, f) }),
{
    assert(log.push(e).drop_last() =~= log);
}

pub proof fn lemma_last_of_bounds<E>(log: Seq<E>, f: E)
    ensures
        -1 <= last_of(log, f) < log.len(),
        last_of(log, f) >= 0 ==> log[last_of(log, f)] == f,
        forall|x: int| last_of(log, f) < x < log.len() ==> log[x] != f,
    decreases log.len(),
{
    if log.len() > 0 {
        let d = log.drop_last();
        lemma_last_of_bounds(d, f);
        if log.last() != f {
            assert forall|x: int| last_of(log, f) < x < log.len() implies log[x] != f by {
                if x < log.len() - 1 {
                    assert(log[x] == d[x]);
                }
            }
            if last_of(d, f) >= 0 {
                assert(log[last_of(d, f)] == d[last_of(d, f)]);
            }
        }
    }
}

pub proof fn lemma_take_push<E>(log: Seq<E>, e: E, x: int)
    requires
        0 <= x <= log.len(),
    ensures
        log.push(e).take(x) == log.take(x),
{
    assert(log.push(e).take(x) =~= log.take(x));
}

pub proof fn lemma_take_step<E>(log: Seq<E>, b: int)
    requires
        0 < b <= log.len(),
    ensures
        log.take(b) == log.take(b - 1).push(log[b - 1]),
        log.take(b).drop_last() == log.take(b - 1),
        log.take(b).last() == log[b - 1],
{
    assert(log.take(b) =~= log.take(b - 1).push(log[b - 1]));
    assert(log.take(b).drop_last() =~= log.take(b - 1));
}

/// Counts only grow along the log.
pub proof fn lemma_count_mono<E>(log: Seq<E>, a: int, b: int, f: E)
    requires
        0 <= a <= b <= log.len(),
    ensures
        count(log.take(a), f) <= count(log.take(b), f),
    decreases b - a,
{
    if a < b {
        lemma_count_mono(log, a, b - 1, f);
        lemma_take_step(log, b);
    }
}

// ------------------------------------------------------------------------------------------------
// The explanation
// ------------------------------------------------------------------------------------------------

pub proof fn lemma_ex_range_concat<T: R7>(log: Seq<T::E>, a: int, b: int, n: int)
    requires
        a <= b <= n,
    ensures
        ex_range::<T>(log, a, n) == ex_range::<T>(log, a, b) + ex_range::<T>(log, b, n),
    decreases n - b,
{
    if b == n {
        assert(ex_range::<T>(log, a, b) + ex_range::<T>(log, b, n) =~= ex_range::<T>(log, a, b));
    } else {
        lemma_ex_range_concat::<T>(log, a, b, n - 1);
        match ex_label::<T>(log, n - 1) {
            Some(l) => {
                assert((ex_range::<T>(log, a, b) + ex_range::<T>(log, b, n - 1)).push(l) =~= ex_range::<T>(
                    log,
                    a,
                    b,
                ) + ex_range::<T>(log, b, n - 1).push(l));
            },
            None => {},
        }
    }
}

pub proof fn lemma_ex_range_frame<T: R7>(log1: Seq<T::E>, log2: Seq<T::E>, a: int, b: int)
    requires
        forall|x: int| a <= x < b ==> ex_label::<T>(log1, x) == ex_label::<T>(log2, x),
    ensures
        ex_range::<T>(log1, a, b) == ex_range::<T>(log2, a, b),
    decreases b - a,
{
    if a < b {
        lemma_ex_range_frame::<T>(log1, log2, a, b - 1);
    }
}

/// The steps of a range nobody's entry touches p in mention nobody.
pub proof fn lemma_ex_range_quiet<T: R7>(log: Seq<T::E>, a: int, b: int, p: T::P)
    requires
        0 <= a,
        b <= log.len(),
        forall|x: int| a <= x < b ==> !touches::<T>(#[trigger] log[x], p),
    ensures
        forall|y: int|
            0 <= y < ex_range::<T>(log, a, b).len() ==> !T::mentions(#[trigger] ex_range::<T>(log, a, b)[y], p),
    decreases b - a,
{
    if a < b {
        lemma_ex_range_quiet::<T>(log, a, b - 1, p);
        let e = log[b - 1];
        let prev = ex_range::<T>(log, a, b - 1);
        match ex_label::<T>(log, b - 1) {
            Some(l) => {
                assert(!T::mentions(l, p)) by {
                    match T::is_mark(e) {
                        Some(q) => {
                            T::o5_classes(e, q, p);
                            assert(q != p);
                        },
                        None => {},
                    }
                }
                assert forall|y: int| 0 <= y < prev.push(l).len() implies !T::mentions(#[trigger] prev.push(l)[y], p) by {
                    if y < prev.len() {
                        assert(prev.push(l)[y] == prev[y]);
                    }
                }
            },
            None => {},
        }
    }
}

pub proof fn lemma_no_stop_not_end<T: R7>(log: Seq<T::E>, k: int, p: T::P)
    requires
        0 <= k < log.len(),
        no_stop::<T>(log, k, p),
    ensures
        !will_end::<T>(log, k, p),
    decreases log.len() - k,
{
    if k + 1 < log.len() {
        assert(!mark_of::<T>(log[k + 1], p) && !end_of::<T>(log[k + 1], p));
        lemma_no_stop_not_end::<T>(log, k + 1, p);
    }
}

pub proof fn lemma_quiet_no_stop<T: R7>(log: Seq<T::E>, k: int, p: T::P)
    requires
        quiet::<T>(log, k, p),
    ensures
        no_stop::<T>(log, k, p),
{
    assert forall|x: int| k < x < log.len() implies !mark_of::<T>(#[trigger] log[x], p) && !end_of::<T>(log[x], p) by {
        assert(!touches::<T>(log[x], p));
    }
}

pub proof fn lemma_will_end_push<T: R7>(log: Seq<T::E>, e: T::E, k: int, p: T::P)
    requires
        0 <= k < log.len(),
    ensures
        will_end::<T>(log.push(e), k, p) == (if no_stop::<T>(log, k, p) {
            end_of::<T>(e, p)
        } else {
            will_end::<T>(log, k, p)
        }),
    decreases log.len() - k,
{
    let log2 = log.push(e);
    T::o5_classes(e, p, p);
    if k + 1 == log.len() {
        assert(log2[k + 1] == e);
        if !mark_of::<T>(e, p) && !end_of::<T>(e, p) {
            assert(!will_end::<T>(log2, k + 1, p));
        }
    } else {
        assert(log2[k + 1] == log[k + 1]);
        if !mark_of::<T>(log[k + 1], p) && !end_of::<T>(log[k + 1], p) {
            lemma_will_end_push::<T>(log, e, k + 1, p);
            if no_stop::<T>(log, k + 1, p) {
                assert forall|x: int| k < x < log.len() implies !mark_of::<T>(#[trigger] log[x], p) && !end_of::<T>(
                    log[x],
                    p,
                ) by {
                    if x > k + 1 {
                        assert(!mark_of::<T>(log[x], p) && !end_of::<T>(log[x], p));
                    }
                }
            } else {
                assert(!no_stop::<T>(log, k, p));
            }
        } else {
            assert(!no_stop::<T>(log, k, p));
        }
    }
}

/// The step a newly appended entry that ends no segment stands for: its direct step.
pub proof fn lemma_push_neutral<T: R7>(log: Seq<T::E>, e: T::E)
    requires
        T::is_end(e) is None,
    ensures
        explain::<T>(log.push(e)) == opt_push(explain::<T>(log), T::direct(e)),
{
    let log2 = log.push(e);
    let n = log.len() as int;
    assert forall|x: int| 0 <= x < n implies ex_label::<T>(log2, x) == ex_label::<T>(log, x) by {
        assert(log2[x] == log[x]);
        match T::is_mark(log[x]) {
            Some(p) => {
                lemma_will_end_push::<T>(log, e, x, p);
                if no_stop::<T>(log, x, p) {
                    assert(!end_of::<T>(e, p));
                    if will_end::<T>(log, x, p) {
                        lemma_no_stop_not_end::<T>(log, x, p);
                    }
                }
            },
            None => {},
        }
    }
    lemma_ex_range_frame::<T>(log2, log, 0, n);
    assert(log2[n] == e);
    match T::is_mark(e) {
        Some(p) => {
            assert(!will_end::<T>(log2, n, p));
            T::o5_classes(e, p, p);
        },
        None => {},
    }
}

/// Appending the end of p's segment turns p's last mark into p's deferred step; nothing else changes.
pub proof fn lemma_push_end<T: R7>(log: Seq<T::E>, e: T::E, p: T::P, k: int)
    requires
        T::is_end(e) == Some(p),
        0 <= k < log.len(),
        mark_of::<T>(log[k], p),
        quiet::<T>(log, k, p),
    ensures
        explain::<T>(log) == ex_range::<T>(log, 0, k) + ex_range::<T>(log, k + 1, log.len() as int),
        explain::<T>(log.push(e)) == opt_push(
            ex_range::<T>(log, 0, k).push(T::deferred(p)) + ex_range::<T>(log, k + 1, log.len() as int),
            T::direct(e),
        ),
        forall|y: int|
            0 <= y < ex_range::<T>(log, k + 1, log.len() as int).len() ==> !T::mentions(
                #[trigger] ex_range::<T>(log, k + 1, log.len() as int)[y],
                p,
            ),
{
    let log2 = log.push(e);
    let n = log.len() as int;
    lemma_quiet_no_stop::<T>(log, k, p);
    assert forall|x: int| 0 <= x < n && x != k implies ex_label::<T>(log2, x) == ex_label::<T>(log, x) by {
        assert(log2[x] == log[x]);
        match T::is_mark(log[x]) {
            Some(q) => {
                lemma_will_end_push::<T>(log, e, x, q);
                if no_stop::<T>(log, x, q) {
                    if q == p {
                        if x < k {
                            assert(mark_of::<T>(log[k], p));
                            assert(!no_stop::<T>(log, x, q));
                        } else {
                            assert(touches::<T>(log[x], p));
                        }
                    } else {
                        assert(!end_of::<T>(e, q));
                        if will_end::<T>(log, x, q) {
                            lemma_no_stop_not_end::<T>(log, x, q);
                        }
                    }
                }
            },
            None => {},
        }
    }
    lemma_no_stop_not_end::<T>(log, k, p);
    lemma_will_end_push::<T>(log, e, k, p);
    assert(ex_label::<T>(log, k) == None::<T::L>);
    assert(ex_label::<T>(log2, k) == Some(T::deferred(p)));
    lemma_ex_range_frame::<T>(log2, log, 0, k);
    lemma_ex_range_frame::<T>(log2, log, k + 1, n);
    lemma_ex_range_concat::<T>(log, 0, k + 1, n);
    lemma_ex_range_concat::<T>(log2, 0, k + 1, n);
    lemma_ex_range_concat::<T>(log2, 0, n, n + 1);
    assert(ex_range::<T>(log, 0, k + 1) == ex_range::<T>(log, 0, k));
    assert(ex_range::<T>(log2, 0, k + 1) == ex_range::<T>(log2, 0, k).push(T::deferred(p)));
    assert(log2[n] == e);
    assert(ex_label::<T>(log2, n) == T::direct(e)) by {
        T::o5_classes(e, p, p);
    }
    assert(ex_range::<T>(log2, n, n) == Seq::<T::L>::empty());
    assert(ex_range::<T>(log2, n, n + 1) == opt_push(Seq::<T::L>::empty(), T::direct(e)));
    match T::direct(e) {
        Some(l) => {
            assert(ex_range::<T>(log2, 0, n) + Seq::<T::L>::empty().push(l) =~= ex_range::<T>(log2, 0, n).push(l));
        },
        None => {
            assert(ex_range::<T>(log2, 0, n) + Seq::<T::L>::empty() =~= ex_range::<T>(log2, 0, n));
        },
    }
    assert forall|x: int| k + 1 <= x < n implies !touches::<T>(#[trigger] log[x], p) by {}
    lemma_ex_range_quiet::<T>(log, k + 1, n, p);
}

// ------------------------------------------------------------------------------------------------
// Insertion in the past
// ------------------------------------------------------------------------------------------------

/// Reachable states are well formed.
pub proof fn lemma_run_wf<T: R7>(c: T::C, ls: Seq<T::L>)
    requires
        valid::<T>(c, ls),
    ensures
        T::wf(c, run::<T>(c, ls)),
    decreases ls.len(),
{
    if ls.len() == 0 {
        T::o6_wf(c, T::init(c), T::deferred(arbitrary()));
    } else {
        lemma_run_wf::<T>(c, ls.drop_last());
        T::o6_wf(c, run::<T>(c, ls.drop_last()), ls.last());
    }
}

/// R7's placement: p's deferred step, enabled after `pre`, can be inserted there when nothing in `post` mentions
/// p. The suffix stays valid and leaves p's part as the deferred step made it; outside p's part the final
/// state is the one without the insertion.
pub proof fn lemma_insert<T: R7>(c: T::C, pre: Seq<T::L>, post: Seq<T::L>, p: T::P)
    requires
        T::is_part(c, p),
        valid::<T>(c, pre + post),
        T::enabled(c, run::<T>(c, pre), T::deferred(p)),
        forall|y: int| 0 <= y < post.len() ==> !T::mentions(#[trigger] post[y], p),
    ensures
        valid::<T>(c, pre.push(T::deferred(p)) + post),
        T::rest(run::<T>(c, pre.push(T::deferred(p)) + post), p) == T::rest(run::<T>(c, pre + post), p),
        T::part(run::<T>(c, pre.push(T::deferred(p)) + post), p) == T::part(
            T::apply(c, run::<T>(c, pre), T::deferred(p)),
            p,
        ),
    decreases post.len(),
{
    let d = T::deferred(p);
    if post.len() == 0 {
        assert(pre + post =~= pre);
        assert(pre.push(d) + post =~= pre.push(d));
        lemma_run_push::<T>(c, pre, d);
        lemma_run_wf::<T>(c, pre);
        T::o2_deferred(c, run::<T>(c, pre), p);
    } else {
        let post1 = post.drop_last();
        let x = post.last();
        assert(pre + post =~= (pre + post1).push(x));
        assert(pre.push(d) + post =~= (pre.push(d) + post1).push(x));
        lemma_run_push::<T>(c, pre + post1, x);
        lemma_run_push::<T>(c, pre.push(d) + post1, x);
        assert(!T::mentions(x, p)) by {
            assert(x == post[post.len() - 1]);
        }
        assert forall|y: int| 0 <= y < post1.len() implies !T::mentions(#[trigger] post1[y], p) by {
            assert(post1[y] == post[y]);
        }
        lemma_run_concat::<T>(c, pre + post1, seq![x]);
        assert((pre + post1) + seq![x] =~= pre + post);
        lemma_insert::<T>(c, pre, post1, p);
        let s1 = run::<T>(c, pre + post1);
        let s2 = run::<T>(c, pre.push(d) + post1);
        lemma_run_wf::<T>(c, pre + post1);
        lemma_run_wf::<T>(c, pre.push(d) + post1);
        T::o1_frame(c, s2, s1, x, p);
    }
}

/// A suffix that mentions nobody's p leaves p's part alone.
pub proof fn lemma_part_stable<T: R7>(c: T::C, pre: Seq<T::L>, post: Seq<T::L>, p: T::P)
    requires
        T::is_part(c, p),
        valid::<T>(c, pre + post),
        forall|y: int| 0 <= y < post.len() ==> !T::mentions(#[trigger] post[y], p),
    ensures
        T::part(run::<T>(c, pre + post), p) == T::part(run::<T>(c, pre), p),
    decreases post.len(),
{
    if post.len() == 0 {
        assert(pre + post =~= pre);
    } else {
        let post1 = post.drop_last();
        let x = post.last();
        assert(pre + post =~= (pre + post1).push(x));
        lemma_run_push::<T>(c, pre + post1, x);
        assert(!T::mentions(x, p)) by {
            assert(x == post[post.len() - 1]);
        }
        assert forall|y: int| 0 <= y < post1.len() implies !T::mentions(#[trigger] post1[y], p) by {
            assert(post1[y] == post[y]);
        }
        lemma_run_concat::<T>(c, pre + post1, seq![x]);
        assert((pre + post1) + seq![x] =~= pre + post);
        lemma_part_stable::<T>(c, pre, post1, p);
        let s1 = run::<T>(c, pre + post1);
        lemma_run_wf::<T>(c, pre + post1);
        T::o1_frame(c, s1, s1, x, p);
    }
}

pub proof fn lemma_run_concat<T: R7>(c: T::C, a: Seq<T::L>, b: Seq<T::L>)
    ensures
        valid::<T>(c, a + b) ==> valid::<T>(c, a),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_run_concat::<T>(c, a, b.drop_last());
    }
}

// ------------------------------------------------------------------------------------------------
// Projection and trace
// ------------------------------------------------------------------------------------------------

/// The explanation's state, projected, is the log's replay, at every prefix: the deferred steps placed among the
/// direct ones change nothing outside the private parts.
pub proof fn lemma_projection<T: R7>(c: T::C, log: Seq<T::E>, n: int)
    requires
        0 <= n <= log.len(),
    ensures
        T::proj(run::<T>(c, ex_range::<T>(log, 0, n))) == replay::<T>(c, log.take(n)),
    decreases n,
{
    if n == 0 {
        assert(log.take(0) =~= Seq::<T::E>::empty());
    } else {
        lemma_projection::<T>(c, log, n - 1);
        lemma_take_step(log, n);
        let e = log[n - 1];
        let s = run::<T>(c, ex_range::<T>(log, 0, n - 1));
        let d = run::<T>(c, dex::<T>(log.take(n - 1)));
        lemma_replay_push::<T>(c, log.take(n - 1), e);
        match T::is_mark(e) {
            Some(p) => {
                T::o5_classes(e, p, p);
                if will_end::<T>(log, n - 1, p) {
                    lemma_run_push::<T>(c, ex_range::<T>(log, 0, n - 1), T::deferred(p));
                    T::o3_proj(c, s, s, T::deferred(p), p);
                }
            },
            None => {
                match T::direct(e) {
                    Some(l) => {
                        lemma_run_push::<T>(c, ex_range::<T>(log, 0, n - 1), l);
                        lemma_replay_step::<T>(c, s, d, l);
                    },
                    None => {},
                }
            },
        }
    }
}

/// The explanation's visible events are the log's.
pub proof fn lemma_trace<T: R7>(c: T::C, log: Seq<T::E>, n: int)
    requires
        0 <= n <= log.len(),
    ensures
        trace_l::<T>(ex_range::<T>(log, 0, n)) == trace_e::<T>(log.take(n)),
    decreases n,
{
    if n == 0 {
        assert(log.take(0) =~= Seq::<T::E>::empty());
    } else {
        lemma_trace::<T>(c, log, n - 1);
        lemma_take_step(log, n);
        let e = log[n - 1];
        let prev = ex_range::<T>(log, 0, n - 1);
        match T::is_mark(e) {
            Some(p) => {
                T::o5_classes(e, p, p);
                T::o4_vis(e, p);
                if will_end::<T>(log, n - 1, p) {
                    lemma_run_push::<T>(c, prev, T::deferred(p));
                }
                assert(trace_l::<T>(prev) + Seq::<T::Ev>::empty() =~= trace_l::<T>(prev));
            },
            None => {
                T::o4_vis(e, arbitrary());
                match T::direct(e) {
                    Some(l) => {
                        lemma_run_push::<T>(c, prev, l);
                    },
                    None => {
                        assert(trace_l::<T>(prev) + Seq::<T::Ev>::empty() =~= trace_l::<T>(prev));
                    },
                }
            },
        }
    }
}


// ------------------------------------------------------------------------------------------------
// The instrumented implementation and the theorem
// ------------------------------------------------------------------------------------------------

/// An instrumented implementation: its steps, what each appends to the log, and the coupling invariant. The
/// instance proves that the invariant holds initially (I1), that every step keeps it (I2), that it contains
/// LogRefines (I3), and that a step's entries carry its visible events (I4).
pub trait Instance: R7 {
    type AS;  // implementation state
    type AL;  // implementation step

    spec fn cfg_ok(c: Self::C) -> bool;
    spec fn a_init(c: Self::C) -> Self::AS;
    spec fn a_enabled(c: Self::C, s: Self::AS, l: Self::AL) -> bool;
    spec fn a_apply(c: Self::C, s: Self::AS, l: Self::AL) -> Self::AS;
    spec fn a_vis(l: Self::AL) -> Seq<Self::Ev>;
    spec fn entries(c: Self::C, s: Self::AS, l: Self::AL) -> Seq<Self::E>;
    spec fn inv(c: Self::C, s: Self::AS, log: Seq<Self::E>) -> bool;

    proof fn i1_init(c: Self::C)
        requires
            Self::cfg_ok(c),
        ensures
            Self::inv(c, Self::a_init(c), Seq::<Self::E>::empty()),
    ;

    proof fn i2_step(c: Self::C, s: Self::AS, log: Seq<Self::E>, l: Self::AL)
        requires
            Self::inv(c, s, log),
            Self::a_enabled(c, s, l),
        ensures
            Self::inv(c, Self::a_apply(c, s, l), log + Self::entries(c, s, l)),
    ;

    proof fn i3_refines(c: Self::C, s: Self::AS, log: Seq<Self::E>)
        requires
            Self::inv(c, s, log),
        ensures
            valid::<Self>(c, explain::<Self>(log)),
    ;

    proof fn i4_vis(c: Self::C, s: Self::AS, l: Self::AL)
        ensures
            trace_e::<Self>(Self::entries(c, s, l)) == Self::a_vis(l),
    ;
}

pub open spec fn a_run<T: Instance>(c: T::C, ls: Seq<T::AL>) -> T::AS
    decreases ls.len(),
{
    if ls.len() == 0 { T::a_init(c) } else { T::a_apply(c, a_run::<T>(c, ls.drop_last()), ls.last()) }
}

pub open spec fn a_valid<T: Instance>(c: T::C, ls: Seq<T::AL>) -> bool
    decreases ls.len(),
{
    if ls.len() == 0 {
        true
    } else {
        a_valid::<T>(c, ls.drop_last()) && T::a_enabled(c, a_run::<T>(c, ls.drop_last()), ls.last())
    }
}

pub open spec fn a_trace<T: Instance>(ls: Seq<T::AL>) -> Seq<T::Ev>
    decreases ls.len(),
{
    if ls.len() == 0 { Seq::empty() } else { a_trace::<T>(ls.drop_last()) + T::a_vis(ls.last()) }
}

pub open spec fn log_of<T: Instance>(c: T::C, als: Seq<T::AL>) -> Seq<T::E>
    decreases als.len(),
{
    if als.len() == 0 {
        Seq::empty()
    } else {
        log_of::<T>(c, als.drop_last()) + T::entries(c, a_run::<T>(c, als.drop_last()), als.last())
    }
}

pub proof fn lemma_run_inv<T: Instance>(c: T::C, als: Seq<T::AL>)
    requires
        T::cfg_ok(c),
        a_valid::<T>(c, als),
    ensures
        T::inv(c, a_run::<T>(c, als), log_of::<T>(c, als)),
        trace_e::<T>(log_of::<T>(c, als)) == a_trace::<T>(als),
    decreases als.len(),
{
    if als.len() == 0 {
        T::i1_init(c);
    } else {
        let prev = als.drop_last();
        let l = als.last();
        lemma_run_inv::<T>(c, prev);
        let s = a_run::<T>(c, prev);
        T::i2_step(c, s, log_of::<T>(c, prev), l);
        T::i4_vis(c, s, l);
        lemma_trace_e_concat::<T>(log_of::<T>(c, prev), T::entries(c, s, l));
    }
}

/// The theorem, once: every valid execution of the implementation has a valid execution of the spec, the
/// explanation of its log, with the same visible events.
pub proof fn theorem<T: Instance>(c: T::C, als: Seq<T::AL>) -> (lls: Seq<T::L>)
    requires
        T::cfg_ok(c),
        a_valid::<T>(c, als),
    ensures
        valid::<T>(c, lls),
        trace_l::<T>(lls) == a_trace::<T>(als),
{
    lemma_run_inv::<T>(c, als);
    let log = log_of::<T>(c, als);
    T::i3_refines(c, a_run::<T>(c, als), log);
    lemma_trace::<T>(c, log, log.len() as int);
    assert(log.take(log.len() as int) =~= log);
    explain::<T>(log)
}

} // verus!
