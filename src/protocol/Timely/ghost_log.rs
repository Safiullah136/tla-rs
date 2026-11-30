//! [R1, R7 2026-10-16] The worker's ghost log as an instance of the common core
//! (`crate::protocol::ghost_log_core`), the third after Raft and Kademlia; protocol-side since R7, over
//! the worker model of `worker.rs` and the spec's `Dataflow<T, S>` alone.
//!
//! The log is the core's `Entry<TimelyP<T, S>>`: a segment opens with a `Tick` (or the `Recv` of a
//! progress message), records the worker's two components as whole-field `Set`s (`Temp`, `Prop`), the
//! broadcast as a `Send`, and closes with the action as its label. `replay_from` folds the `Set`s over
//! the initial view; `log_inv` is the library's `group_ok_from` (every closed segment is one
//! `local_step`). Marks are the output coupling (`Told`: what each operator input was told) and the
//! environment events (`RecvCap`, `Deliver`: steps of the Combined model performed by components
//! outside the verified core, written by the port's trusted hooks; `ghost_log_compose.rs` schedules
//! them). The port's `glog.rs` is the bridge: the type aliases over its `Timestamp`, and the segments
//! of a batch of received progress messages (`recv_segs`), which name the port's message records.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry as CEntry, replay_from, fully_closed as cfully_closed, boundaries, is_close, is_mark};
use crate::protocol::ghost_log_local::{LocalInv, group_ok_from, seg_state_from, seg_sends, seg_dsts_ok,
    lemma_group_open_from, lemma_group_set_from, lemma_group_send_from, lemma_group_close_from};
use crate::protocol::ghost_log_compose::{node_cert_from, nsegs, seg_label, seg_lo, seg_hi, seg_pre_from, seg_post_from, lemma_seg_facts, ComposeProtocolEnv};
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_core::{lemma_boundaries_basic, lemma_replay_over_marks_from};
use crate::protocol::Timely::zmset::*;
use crate::protocol::Timely::propagate::PConfig;
use crate::protocol::Timely::worker::{LView, LAction, local_step, local_run};
use crate::protocol::Timely::graph::Dataflow;
use crate::protocol::Timely::exchange_ext::Ext;
use crate::protocol::ghost_log_core::lemma_empty_log_refines_from;
use crate::protocol::ghost_log_local::{lemma_routed_empty, lemma_push_mark_from, lemma_routed_push_non_close};
use crate::protocol::Timely::zmset::{lemma_add_wf, lemma_single_wf, lemma_empty_wf};

verus! {

/// One component of the worker's view, with its new value.
#[verifier::reject_recursive_types(T)]
pub enum LField<T> {
    Temp(ZMset<(int, T)>),
    Prop(PConfig<T>),
}

/// The run's constants: the dataflow and the scope's external pointstamps.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub struct LConsts<T, S> {
    pub g: Dataflow<T, S>,
    pub e: Ext<(int, T)>,
}

/// [R3] A host-boundary mark: a frontier change `(time, diff)` handed to a child at the input of
/// location `loc` (`shared_progress.frontiers`), the output the operator reads. Marks are passive
/// for the replay; `told_at` sums them: what each input has been told.
#[verifier::reject_recursive_types(T)]
pub enum LMark<T> {
    Told { loc: int, time: T, diff: int },
    /// [R5b] Environment events, recorded by a trusted hook where a component outside the verified
    /// progress core performs a step of the Combined model: a data message carrying the capability
    /// `x` reaches one of this worker's operators (`RecvCap`), the parent scope puts the record `x`
    /// on this worker's scope input (`Deliver`). The composition (`compose_env.rs`) schedules them.
    RecvCap { x: (int, T) },
    Deliver { x: (int, T) },
}

/// The protocol of the worker's log, for the core.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub struct TimelyP<T, S> {
    _t: core::marker::PhantomData<(T, S)>,
}

impl<T, S> LogProtocol for TimelyP<T, S> {
    type State = LView<T>;
    type Field = LField<T>;
    type Value = ();
    type Label = LAction<T>;
    type Msg = ZMset<(int, T)>;
    type Consts = LConsts<T, S>;
    type Mark = LMark<T>;
    /// [A26-6] `Expose`: what the scope tells its parent. `Confirm`: the environment's events (a capability
    /// received with a data message, a record the parent delivers).
    open spec fn mark_expose(m: LMark<T>) -> bool { m is Told }

    /// Runs start from `init_view(g, records)`, given explicitly to the `_from` forms; `init()` is
    /// only the trait's anchor.
    open spec fn init() -> LView<T> { LView { temp: ZMset::<(int, T)>::empty(), prop: arbitrary() } }
    open spec fn apply(s: LView<T>, f: LField<T>, v: ()) -> LView<T> {
        match f {
            LField::Temp(m) => LView { temp: m, prop: s.prop },
            LField::Prop(p) => LView { temp: s.temp, prop: p },
        }
    }
    open spec fn enabled(s: LView<T>, e: CEntry<Self>) -> bool { true }
    /// The label is the action; it holds when the action's local step relates the two views and the
    /// segment sent exactly what the action sends (a broadcast's message, nothing otherwise).
    open spec fn action_holds(label: LAction<T>, s: LView<T>, s_: LView<T>, c: LConsts<T, S>, sent: Seq<ZMset<(int, T)>>) -> bool {
        &&& local_step(c.g, c.e, s, label, s_)
        &&& match label { LAction::SendUpd { msg } => sent == seq![msg], _ => sent.len() == 0 }
    }
    open spec fn init_ok(s: LView<T>, c: LConsts<T, S>) -> bool { s.temp == ZMset::<(int, T)>::empty() }
    open spec fn next(s: LView<T>, s_: LView<T>, c: LConsts<T, S>) -> bool {
        exists|a: LAction<T>| local_step(c.g, c.e, s, a, s_)
    }
    proof fn lemma_init_ok(c: LConsts<T, S>) {}
    proof fn lemma_action_next(label: LAction<T>, s: LView<T>, s_: LView<T>, c: LConsts<T, S>, sent: Seq<ZMset<(int, T)>>) {
        assert(local_step(c.g, c.e, s, label, s_));
    }
}

/// The shape conditions: a receive's segment opens with the `Recv` of exactly the message the label
/// names (the FIFO position `seq` is the label's); every other action opens with a `Tick`. A
/// broadcast's destination is not a routing condition (the composition expands it).
impl<T, S> LocalInv for TimelyP<T, S> {
    open spec fn label_compatible(label: LAction<T>, trigger: Option<CEntry<Self>>) -> bool {
        match label {
            LAction::RecvUpd { from, seq, msg } => trigger == Some(CEntry::<Self>::Recv(from, msg)),
            _ => trigger == Some(CEntry::<Self>::Tick),
        }
    }
    open spec fn dst_ok(label: LAction<T>, trigger: Option<CEntry<Self>>, dst: int) -> bool { true }
}

/// A record of the worker's log.
pub type Entry<T, S> = CEntry<TimelyP<T, S>>;

/// The view the log reaches from `v0`.
pub open spec fn replay<T, S>(v0: LView<T>, log: Seq<Entry<T, S>>) -> LView<T> {
    replay_from::<TimelyP<T, S>>(v0, log)
}

/// What the worker certifies: every closed segment is one `local_step`, with the library's shape
/// conditions.
pub open spec fn log_inv<T, S>(c: LConsts<T, S>, v0: LView<T>, log: Seq<Entry<T, S>>) -> bool {
    group_ok_from::<TimelyP<T, S>>(v0, log, c)
}

/// No segment is in progress.
pub open spec fn fully_closed<T, S>(log: Seq<Entry<T, S>>) -> bool {
    cfully_closed::<TimelyP<T, S>>(log)
}

/// The opener of action `a`'s segment.
pub open spec fn opener_of<T, S>(a: LAction<T>) -> Entry<T, S> {
    match a {
        LAction::RecvUpd { from, seq, msg } => CEntry::<TimelyP<T, S>>::Recv(from, msg),
        _ => CEntry::<TimelyP<T, S>>::Tick,
    }
}

/// The log after one action's segment: the opener, both components written whole, the broadcast's
/// `Send` (to the worker's own rank, `me`: the composition expands it), the close.
pub open spec fn action_seg<T, S>(log: Seq<Entry<T, S>>, me: int, a: LAction<T>, v1: LView<T>) -> Seq<Entry<T, S>> {
    let l1 = log.push(opener_of(a)).push(CEntry::<TimelyP<T, S>>::Set(LField::Temp(v1.temp), ())).push(CEntry::<TimelyP<T, S>>::Set(LField::Prop(v1.prop), ()));
    let l2 = match a { LAction::SendUpd { msg } => l1.push(CEntry::<TimelyP<T, S>>::Send(me, msg)), _ => l1 };
    l2.push(CEntry::<TimelyP<T, S>>::Close(a))
}

/// Every send of a segment is admitted (routing is not a condition here).
proof fn lemma_dsts_ok<T, S>(log: Seq<Entry<T, S>>, label: LAction<T>)
    ensures seg_dsts_ok::<TimelyP<T, S>>(log, label),
{
}

/// An action whose local step takes the replayed view to `v1` closes as one segment: the log stays
/// certified and closed, and replays to `v1`.
pub proof fn lemma_action_seg<T, S>(c: LConsts<T, S>, v0: LView<T>, log: Seq<Entry<T, S>>, me: int, a: LAction<T>, v1: LView<T>)
    requires
        log_inv(c, v0, log), fully_closed(log),
        local_step(c.g, c.e, replay(v0, log), a, v1),
    ensures
        log_inv(c, v0, action_seg(log, me, a, v1)),
        fully_closed(action_seg(log, me, a, v1)),
        replay(v0, action_seg(log, me, a, v1)) == v1,
        action_seg(log, me, a, v1).len() > log.len(),
        forall|i: int| 0 <= i < log.len() ==> #[trigger] action_seg(log, me, a, v1)[i] == log[i],
{
    let s = replay(v0, log);
    let e = opener_of(a);
    lemma_group_open_from::<TimelyP<T, S>>(v0, log, e, c);
    let l1 = log.push(e);
    lemma_group_set_from::<TimelyP<T, S>>(v0, l1, LField::Temp(v1.temp), (), c);
    let l2 = l1.push(CEntry::<TimelyP<T, S>>::Set(LField::Temp(v1.temp), ()));
    lemma_group_set_from::<TimelyP<T, S>>(v0, l2, LField::Prop(v1.prop), (), c);
    let l3 = l2.push(CEntry::<TimelyP<T, S>>::Set(LField::Prop(v1.prop), ()));
    assert(replay_from::<TimelyP<T, S>>(v0, l3) == v1);
    let l4 = match a { LAction::SendUpd { msg } => l3.push(CEntry::<TimelyP<T, S>>::Send(me, msg)), _ => l3 };
    if let LAction::SendUpd { msg } = a {
        lemma_group_send_from::<TimelyP<T, S>>(v0, l3, me, msg, c);
        assert(seg_sends::<TimelyP<T, S>>(l4) =~= seq![msg]);
    }
    assert(seg_state_from::<TimelyP<T, S>>(v0, l4) == s);
    assert(TimelyP::<T, S>::action_holds(a, seg_state_from::<TimelyP<T, S>>(v0, l4), replay_from::<TimelyP<T, S>>(v0, l4), c, seg_sends::<TimelyP<T, S>>(l4)));
    lemma_dsts_ok(l4, a);
    lemma_group_close_from::<TimelyP<T, S>>(v0, l4, a, c);
}

// -------------------------------------------------------------------------------------------
// The bridge to the old shape: the actions and views a certified log carries
// -------------------------------------------------------------------------------------------

/// The actions of a closed log, in order: its segments' labels.
pub open spec fn actions_of<T, S>(log: Seq<Entry<T, S>>) -> Seq<LAction<T>> {
    Seq::new(nsegs::<TimelyP<T, S>>(log) as nat, |k: int| seg_label::<TimelyP<T, S>>(log, k))
}

/// The views along a closed log: the replay at each boundary (the first is `v0`).
pub open spec fn views_of<T, S>(v0: LView<T>, log: Seq<Entry<T, S>>) -> Seq<LView<T>> {
    Seq::new((nsegs::<TimelyP<T, S>>(log) + 1) as nat, |k: int| replay_from::<TimelyP<T, S>>(v0, log.take(boundaries::<TimelyP<T, S>>(log)[k])))
}

/// A certified, closed log carries the old `local_run`: its views run along its actions from `v0`
/// and end at its replay.
pub proof fn lemma_local_run_of_log<T, S>(c: LConsts<T, S>, v0: LView<T>, log: Seq<Entry<T, S>>)
    requires log_inv(c, v0, log), fully_closed(log),
    ensures
        local_run(c.g, c.e, views_of(v0, log), actions_of(log)),
        views_of(v0, log).len() >= 1,
        views_of(v0, log)[0] == v0,
        views_of(v0, log).last() == replay(v0, log),
        actions_of(log).len() == nsegs::<TimelyP<T, S>>(log),
{
    let vs = views_of(v0, log);
    let acts = actions_of(log);
    let bs = boundaries::<TimelyP<T, S>>(log);
    lemma_boundaries_basic::<TimelyP<T, S>>(log);
    assert(node_cert_from::<TimelyP<T, S>>(v0, log, c));
    assert(log.take(0) =~= Seq::<Entry<T, S>>::empty());
    assert forall|k: int| 0 <= k < acts.len() implies local_step(c.g, c.e, vs[k], #[trigger] acts[k], vs[k + 1]) by {
        lemma_seg_facts::<TimelyP<T, S>>(v0, log, c, k);
        assert(vs[k] == seg_pre_from::<TimelyP<T, S>>(v0, log, k));
        assert(vs[k + 1] == seg_post_from::<TimelyP<T, S>>(v0, log, k));
    }
    // the tail past the last boundary is marks only, which the replay ignores
    lemma_replay_over_marks_from::<TimelyP<T, S>>(v0, log, bs.last(), log.len() as int);
    assert(log.take(log.len() as int) =~= log);
}

// -------------------------------------------------------------------------------------------
// The empty log, closedness without certification, and a batch of receives
// -------------------------------------------------------------------------------------------

/// The empty log is certified and closed, and replays to its start.
pub proof fn lemma_empty_log<T, S>(c: LConsts<T, S>, v0: LView<T>)
    ensures log_inv(c, v0, Seq::<Entry<T, S>>::empty()), fully_closed(Seq::<Entry<T, S>>::empty()),
        replay(v0, Seq::<Entry<T, S>>::empty()) == v0,
{
    lemma_empty_log_refines_from::<TimelyP<T, S>>(v0, c);
    lemma_routed_empty::<TimelyP<T, S>>();
}

/// A segment closes the log and keeps it (no certification needed: the shape alone).
pub proof fn lemma_action_seg_closed<T, S>(log: Seq<Entry<T, S>>, me: int, a: LAction<T>, v1: LView<T>)
    ensures
        fully_closed(action_seg(log, me, a, v1)),
        log.is_prefix_of(action_seg(log, me, a, v1)),
        action_seg(log, me, a, v1).len() > log.len(),
{
    let seg = action_seg(log, me, a, v1);
    assert(is_close(seg.last()));
    assert(log =~= seg.subrange(0, log.len() as int));
}

// -------------------------------------------------------------------------------------------
// [R3] Marks: the frontier changes told, read off the log
// -------------------------------------------------------------------------------------------

/// What the input at location `i` has been told: the sum of the `Told` marks at `i`.
pub open spec fn told_at<T, S>(log: Seq<Entry<T, S>>, i: int) -> ZMset<T>
    decreases log.len(),
{
    if log.len() == 0 {
        ZMset::<T>::empty()
    } else {
        let rest = told_at(log.drop_last(), i);
        match log.last() {
            CEntry::<TimelyP<T, S>>::Expose(LMark::Told { loc, time, diff }) => if loc == i { rest.add(ZMset::<T>::single(time, diff)) } else { rest },
            _ => rest,
        }
    }
}

/// The frontiers told, per location.
pub open spec fn told_of<T, S>(log: Seq<Entry<T, S>>, nl: int) -> Seq<ZMset<T>> {
    Seq::new(nl as nat, |i: int| told_at(log, i))
}

/// What has been told is a well-formed multiset.
pub proof fn lemma_told_at_wf<T, S>(log: Seq<Entry<T, S>>, i: int)
    ensures told_at(log, i).wf(),
    decreases log.len(),
{
    if log.len() == 0 {
        lemma_empty_wf::<T>();
    } else {
        lemma_told_at_wf(log.drop_last(), i);
        if let CEntry::<TimelyP<T, S>>::Expose(LMark::Told { loc, time, diff }) = log.last() {
            if loc == i {
                lemma_single_wf::<T>(time, diff);
                lemma_add_wf(told_at(log.drop_last(), i), ZMset::<T>::single(time, diff));
            }
        }
    }
}

/// One record appended: a `Told` mark at `i` adds its change, anything else changes nothing.
pub broadcast proof fn lemma_told_at_push<T, S>(log: Seq<Entry<T, S>>, e: Entry<T, S>, i: int)
    ensures #[trigger] told_at(log.push(e), i) == match e {
        CEntry::<TimelyP<T, S>>::Expose(LMark::Told { loc, time, diff }) => if loc == i { told_at(log, i).add(ZMset::<T>::single(time, diff)) } else { told_at(log, i) },
        _ => told_at(log, i),
    },
{
    assert(log.push(e).drop_last() =~= log);
}

/// An action's segment tells nothing.
pub broadcast proof fn lemma_told_action_seg<T, S>(log: Seq<Entry<T, S>>, me: int, a: LAction<T>, v1: LView<T>, i: int)
    ensures #[trigger] told_at(action_seg(log, me, a, v1), i) == told_at(log, i),
{
    let l1 = log.push(opener_of(a));
    lemma_told_at_push(log, opener_of(a), i);
    let l2 = l1.push(CEntry::<TimelyP<T, S>>::Set(LField::Temp(v1.temp), ()));
    lemma_told_at_push(l1, CEntry::<TimelyP<T, S>>::Set(LField::Temp(v1.temp), ()), i);
    let l3 = l2.push(CEntry::<TimelyP<T, S>>::Set(LField::Prop(v1.prop), ()));
    lemma_told_at_push(l2, CEntry::<TimelyP<T, S>>::Set(LField::Prop(v1.prop), ()), i);
    let l4 = match a { LAction::SendUpd { msg } => l3.push(CEntry::<TimelyP<T, S>>::Send(me, msg)), _ => l3 };
    if let LAction::SendUpd { msg } = a { lemma_told_at_push(l3, CEntry::<TimelyP<T, S>>::Send(me, msg), i); }
    lemma_told_at_push(l4, CEntry::<TimelyP<T, S>>::Close(a), i);
}

/// [A26-6] A mark of either direction on a closed, certified log keeps it certified and closed, and the replay as
/// it was.
pub proof fn lemma_push_mark_entry<T, S>(c: LConsts<T, S>, v0: LView<T>, log: Seq<Entry<T, S>>, e: Entry<T, S>)
    requires log_inv(c, v0, log), fully_closed(log), crate::protocol::ghost_log_core::is_mark(e),
    ensures
        log_inv(c, v0, log.push(e)),
        fully_closed(log.push(e)),
        replay(v0, log.push(e)) == replay(v0, log),
        sends_of(log.push(e)) == sends_of(log),
        recv_msgs_of(log.push(e)) == recv_msgs_of(log),
        log.is_prefix_of(log.push(e)),
{
    crate::protocol::ghost_log_local::lemma_push_mark_entry_from::<TimelyP<T, S>>(v0, log, e, c);
    lemma_sends_of_push(log, e);
    lemma_recv_msgs_of_push(log, e);
    lemma_routed_push_non_close::<TimelyP<T, S>>(log, e);
    assert(log =~= log.push(e).subrange(0, log.len() as int));
}

/// A mark on a closed, certified log keeps it certified and closed, and the replay as it was.
pub proof fn lemma_push_mark<T, S>(c: LConsts<T, S>, v0: LView<T>, log: Seq<Entry<T, S>>, m: LMark<T>)
    requires log_inv(c, v0, log), fully_closed(log),
    ensures
        log_inv(c, v0, log.push(crate::protocol::ghost_log_core::mark_entry::<TimelyP<T, S>>(m))),
        fully_closed(log.push(crate::protocol::ghost_log_core::mark_entry::<TimelyP<T, S>>(m))),
        replay(v0, log.push(crate::protocol::ghost_log_core::mark_entry::<TimelyP<T, S>>(m))) == replay(v0, log),
        sends_of(log.push(crate::protocol::ghost_log_core::mark_entry::<TimelyP<T, S>>(m))) == sends_of(log),
        recv_msgs_of(log.push(crate::protocol::ghost_log_core::mark_entry::<TimelyP<T, S>>(m))) == recv_msgs_of(log), // [IOMatch-in]
        log.is_prefix_of(log.push(crate::protocol::ghost_log_core::mark_entry::<TimelyP<T, S>>(m))),
{
    lemma_push_mark_from::<TimelyP<T, S>>(v0, log, m, c);
    lemma_sends_of_push(log, crate::protocol::ghost_log_core::mark_entry::<TimelyP<T, S>>(m));
    lemma_recv_msgs_of_push(log, crate::protocol::ghost_log_core::mark_entry::<TimelyP<T, S>>(m));
    lemma_routed_push_non_close::<TimelyP<T, S>>(log, crate::protocol::ghost_log_core::mark_entry::<TimelyP<T, S>>(m));
    assert(log =~= log.push(crate::protocol::ghost_log_core::mark_entry::<TimelyP<T, S>>(m)).subrange(0, log.len() as int));
}

/// `l1` is `l0` followed by marks only.
pub open spec fn marks_after<T, S>(l0: Seq<Entry<T, S>>, l1: Seq<Entry<T, S>>) -> bool {
    &&& l0.is_prefix_of(l1)
    &&& forall|k: int| l0.len() <= k < l1.len() ==> crate::protocol::ghost_log_core::is_mark(#[trigger] l1[k])
}

/// Marks after a closed, certified log keep it certified and closed, with the same replay.
pub proof fn lemma_marks_keep<T, S>(c: LConsts<T, S>, v0: LView<T>, l0: Seq<Entry<T, S>>, l1: Seq<Entry<T, S>>)
    requires log_inv(c, v0, l0), fully_closed(l0), marks_after(l0, l1),
    ensures log_inv(c, v0, l1), fully_closed(l1), replay(v0, l1) == replay(v0, l0), sends_of(l1) == sends_of(l0),
        recv_msgs_of(l1) == recv_msgs_of(l0), // [IOMatch-in]
    decreases l1.len() - l0.len(),
{
    lemma_sends_of_marks(l0, l1);
    lemma_recv_msgs_of_marks(l0, l1);
    if l1.len() > l0.len() {
        let l1p = l1.drop_last();
        assert(l0.is_prefix_of(l1p)) by { assert(l0 =~= l1p.subrange(0, l0.len() as int)); }
        lemma_marks_keep(c, v0, l0, l1p);
        if crate::protocol::ghost_log_core::is_mark(l1.last()) {
            lemma_push_mark_entry(c, v0, l1p, l1.last());
            assert(l1 =~= l1p.push(l1.last()));
        }
    } else {
        assert(l1 =~= l0);
    }
}

/// Marks after a closed log keep it closed (no certification needed).
pub proof fn lemma_marks_keep_closed<T, S>(l0: Seq<Entry<T, S>>, l1: Seq<Entry<T, S>>)
    requires fully_closed(l0), marks_after(l0, l1),
    ensures fully_closed(l1),
    decreases l1.len() - l0.len(),
{
    if l1.len() > l0.len() {
        let l1p = l1.drop_last();
        assert(l0.is_prefix_of(l1p)) by { assert(l0 =~= l1p.subrange(0, l0.len() as int)); }
        lemma_marks_keep_closed(l0, l1p);
        assert(is_mark(l1.last()));
    } else {
        assert(l1 =~= l0);
    }
}

// -------------------------------------------------------------------------------------------
// [R5b] Environment marks sit at closed points (the composition's `env_ok`)
// -------------------------------------------------------------------------------------------

/// The composition's condition on a worker's log: every environment mark (`RecvCap`, `Deliver`) was
/// recorded between segments.
pub open spec fn env_ok<T, S>(log: Seq<Entry<T, S>>) -> bool {
    gc::env_ok::<TimelyP<T, S>>(log)
}

/// Appending records that are not environment marks keeps the condition.
pub proof fn lemma_env_ok_extend<T, S>(l0: Seq<Entry<T, S>>, l1: Seq<Entry<T, S>>)
    requires env_ok(l0), l0.is_prefix_of(l1), forall|k: int| l0.len() <= k < l1.len() ==> !gc::is_env_mark::<TimelyP<T, S>>(#[trigger] l1[k]),
    ensures env_ok(l1),
{
    assert forall|q: int| 0 <= q < l1.len() && gc::is_env_mark::<TimelyP<T, S>>(#[trigger] l1[q]) implies fully_closed(l1.take(q)) by {
        assert(q < l0.len());
        assert(l0[q] == l1[q]);
        assert(l1.take(q) =~= l0.take(q));
    }
}

/// An action's segment keeps the condition.
pub broadcast proof fn lemma_env_ok_action_seg<T, S>(log: Seq<Entry<T, S>>, me: int, a: LAction<T>, v1: LView<T>)
    requires env_ok(log),
    ensures #[trigger] env_ok(action_seg(log, me, a, v1)),
{
    lemma_action_seg_closed(log, me, a, v1);
    let seg = action_seg(log, me, a, v1);
    assert forall|k: int| log.len() <= k < seg.len() implies !gc::is_env_mark::<TimelyP<T, S>>(#[trigger] seg[k]) by {
        // the opener, two Sets, an optional Send and the Close: none is a mark
        let l1 = log.push(opener_of(a));
        let l2 = l1.push(CEntry::<TimelyP<T, S>>::Set(LField::Temp(v1.temp), ()));
        let l3 = l2.push(CEntry::<TimelyP<T, S>>::Set(LField::Prop(v1.prop), ()));
        if let LAction::SendUpd { msg } = a {
            let l4 = l3.push(CEntry::<TimelyP<T, S>>::Send(me, msg));
            assert(seg == l4.push(CEntry::<TimelyP<T, S>>::Close(a)));
        } else {
            assert(seg == l3.push(CEntry::<TimelyP<T, S>>::Close(a)));
        }
    }
    lemma_env_ok_extend(log, seg);
}

/// Marks after a closed log keep the condition: each sits at a closed point.
pub proof fn lemma_env_ok_marks<T, S>(l0: Seq<Entry<T, S>>, l1: Seq<Entry<T, S>>)
    requires env_ok(l0), fully_closed(l0), marks_after(l0, l1),
    ensures env_ok(l1),
    decreases l1.len() - l0.len(),
{
    if l1.len() > l0.len() {
        let l1p = l1.drop_last();
        assert(l0.is_prefix_of(l1p)) by { assert(l0 =~= l1p.subrange(0, l0.len() as int)); }
        lemma_env_ok_marks(l0, l1p);
        lemma_marks_keep_closed(l0, l1p);
        assert forall|q: int| 0 <= q < l1.len() && gc::is_env_mark::<TimelyP<T, S>>(#[trigger] l1[q]) implies fully_closed(l1.take(q)) by {
            if q < l1p.len() {
                assert(l1p[q] == l1[q]);
                assert(l1.take(q) =~= l1p.take(q));
            } else {
                assert(l1.take(q) =~= l1p);
            }
        }
    } else {
        assert(l1 =~= l0);
    }
}

// -------------------------------------------------------------------------------------------
// [R5b] The environment marks the trusted hooks write
// -------------------------------------------------------------------------------------------

/// `n` copies of the mark `m` (none for `n <= 0`).
pub open spec fn rep_mark<T, S>(m: LMark<T>, n: int) -> Seq<Entry<T, S>>
    decreases n,
{
    if n <= 0 { Seq::<Entry<T, S>>::empty() } else { rep_mark(m, n - 1).push(crate::protocol::ghost_log_core::mark_entry::<TimelyP<T, S>>(m)) }
}

/// `l1` is `l0` followed by environment marks only.
pub open spec fn env_marks_after<T, S>(l0: Seq<Entry<T, S>>, l1: Seq<Entry<T, S>>) -> bool {
    &&& l0.is_prefix_of(l1)
    &&& forall|k: int| l0.len() <= k < l1.len() ==> gc::is_env_mark::<TimelyP<T, S>>(#[trigger] l1[k])
}

pub proof fn lemma_env_marks_refl<T, S>(l0: Seq<Entry<T, S>>)
    ensures env_marks_after(l0, l0),
{
    assert(l0 =~= l0.subrange(0, l0.len() as int));
}

pub proof fn lemma_env_marks_trans<T, S>(l0: Seq<Entry<T, S>>, l1: Seq<Entry<T, S>>, l2: Seq<Entry<T, S>>)
    requires env_marks_after(l0, l1), env_marks_after(l1, l2),
    ensures env_marks_after(l0, l2),
{
    crate::ports::timely::refine::lemma_prefix_trans(l0, l1, l2);
    assert forall|k: int| l0.len() <= k < l2.len() implies gc::is_env_mark::<TimelyP<T, S>>(#[trigger] l2[k]) by {
        if k < l1.len() { assert(l1[k] == l2.subrange(0, l1.len() as int)[k]); }
    }
}

/// Appending copies of an environment mark.
pub proof fn lemma_rep_mark_env<T, S>(l0: Seq<Entry<T, S>>, m: LMark<T>, n: int)
    requires m is RecvCap || m is Deliver,
    ensures env_marks_after(l0, l0 + rep_mark(m, n)),
    decreases n,
{
    if n <= 0 {
        assert(l0 + rep_mark(m, n) =~= l0);
        lemma_env_marks_refl(l0);
    } else {
        lemma_rep_mark_env(l0, m, n - 1);
        let l1 = l0 + rep_mark(m, n - 1);
        let e = crate::protocol::ghost_log_core::mark_entry::<TimelyP<T, S>>(m);
        assert(l0 + rep_mark(m, n) =~= l1.push(e));
        assert(env_marks_after(l1, l1.push(e))) by { assert(l1 =~= l1.push(e).subrange(0, l1.len() as int)); }
        lemma_env_marks_trans(l0, l1, l1.push(e));
    }
}

/// Environment marks tell nothing.
pub proof fn lemma_told_env_marks<T, S>(l0: Seq<Entry<T, S>>, l1: Seq<Entry<T, S>>, i: int)
    requires env_marks_after(l0, l1),
    ensures told_at(l1, i) == told_at(l0, i),
    decreases l1.len() - l0.len(),
{
    if l1.len() > l0.len() {
        let l1p = l1.drop_last();
        assert(env_marks_after(l0, l1p)) by { assert(l0 =~= l1p.subrange(0, l0.len() as int)); }
        lemma_told_env_marks(l0, l1p, i);
        let e = l1[l1.len() - 1];
        assert(gc::is_env_mark::<TimelyP<T, S>>(e));
        assert(l1 =~= l1p.push(e));
        lemma_told_at_push(l1p, e, i);
        assert(told_at(l1, i) == told_at(l1p, i));
    } else {
        assert(l1 =~= l0);
    }
}

/// The hooks' marks keep a closed, admissible log closed and admissible, keep it certified with the
/// same replay when it was, and change nothing told.
pub proof fn lemma_env_marks_keep<T, S>(c: LConsts<T, S>, v0: LView<T>, l0: Seq<Entry<T, S>>, l1: Seq<Entry<T, S>>)
    requires env_marks_after(l0, l1), fully_closed(l0), env_ok(l0),
    ensures
        fully_closed(l1), env_ok(l1), l0.is_prefix_of(l1),
        log_inv(c, v0, l0) ==> log_inv(c, v0, l1) && replay(v0, l1) == replay(v0, l0),
        forall|i: int| #[trigger] told_at(l1, i) == told_at(l0, i),
        sends_of(l1) == sends_of(l0),
        recv_msgs_of(l1) == recv_msgs_of(l0), // [IOMatch-in]
{
    assert(marks_after(l0, l1));
    lemma_sends_of_marks(l0, l1);
    lemma_recv_msgs_of_marks(l0, l1);
    lemma_marks_keep_closed(l0, l1);
    lemma_env_ok_marks(l0, l1);
    if log_inv(c, v0, l0) { lemma_marks_keep(c, v0, l0, l1); }
    assert forall|i: int| #[trigger] told_at(l1, i) == told_at(l0, i) by { lemma_told_env_marks(l0, l1, i); }
}

/// An action's segment after the hooks' marks: what `activate_child` appends.
pub open spec fn action_after_marks<T, S>(l0: Seq<Entry<T, S>>, l2: Seq<Entry<T, S>>, me: int, a: LAction<T>, v1: LView<T>) -> bool {
    exists|l1: Seq<Entry<T, S>>| #[trigger] env_marks_after(l0, l1) && l2 == action_seg(l1, me, a, v1)
}

pub proof fn lemma_action_after_marks_prefix<T, S>(l0: Seq<Entry<T, S>>, l2: Seq<Entry<T, S>>, me: int, a: LAction<T>, v1: LView<T>)
    requires action_after_marks(l0, l2, me, a, v1),
    ensures l0.is_prefix_of(l2), fully_closed(l2),
{
    let l1 = choose|l1: Seq<Entry<T, S>>| #[trigger] env_marks_after(l0, l1) && l2 == action_seg(l1, me, a, v1);
    lemma_action_seg_closed(l1, me, a, v1);
    crate::ports::timely::refine::lemma_prefix_trans(l0, l1, l2);
}

/// A log of hook marks only (what precedes `initialize`'s first action): certified from any initial
/// view, closed, admissible, replaying to that view.
pub proof fn lemma_marks_only_log<T, S>(c: LConsts<T, S>, v0: LView<T>, l0: Seq<Entry<T, S>>, l1: Seq<Entry<T, S>>)
    requires env_marks_after(Seq::<Entry<T, S>>::empty(), l0), env_marks_after(l0, l1),
    ensures
        env_marks_after(Seq::<Entry<T, S>>::empty(), l1),
        log_inv(c, v0, l1), fully_closed(l1), env_ok(l1), replay(v0, l1) == v0,
        sends_of(l0) == Seq::<ZMset<(int, T)>>::empty(), sends_of(l1) == Seq::<ZMset<(int, T)>>::empty(),
        recv_msgs_of(l0) == Seq::<(int, int, ZMset<(int, T)>)>::empty(), // [IOMatch-in]
        recv_msgs_of(l1) == Seq::<(int, int, ZMset<(int, T)>)>::empty(),
{
    let empty = Seq::<Entry<T, S>>::empty();
    lemma_env_marks_trans(empty, l0, l1);
    lemma_empty_log(c, v0);
    assert(env_ok(empty));
    lemma_env_marks_keep(c, v0, empty, l1);
    lemma_env_marks_keep(c, v0, empty, l0);
}

// -------------------------------------------------------------------------------------------
// [R8] The sends projection: what a certified log says the worker handed its transport
// -------------------------------------------------------------------------------------------

/// The messages of the log's `Send` records, in order (the library's `sends_of`; the output binding reads the
/// transport's record against it: `Subgraph::logs_core`).
pub open spec fn sends_of<T, S>(log: Seq<Entry<T, S>>) -> Seq<ZMset<(int, T)>> {
    crate::protocol::ghost_log_bind::sends_of::<TimelyP<T, S>>(log)
}

/// One record appended: a `Send` adds its message, anything else adds nothing.
pub broadcast proof fn lemma_sends_of_push<T, S>(log: Seq<Entry<T, S>>, e: Entry<T, S>)
    ensures #[trigger] sends_of(log.push(e)) == match e {
        CEntry::<TimelyP<T, S>>::Send(d, m) => sends_of(log).push(m),
        _ => sends_of(log),
    },
{
    crate::protocol::ghost_log_bind::lemma_sends_of_push::<TimelyP<T, S>>(log, e);
}

/// An action's segment adds a `SendUpd`'s message and nothing else.
pub broadcast proof fn lemma_sends_of_action_seg<T, S>(log: Seq<Entry<T, S>>, me: int, a: LAction<T>, v1: LView<T>)
    ensures #[trigger] sends_of(action_seg(log, me, a, v1)) == match a {
        LAction::SendUpd { msg } => sends_of(log).push(msg),
        _ => sends_of(log),
    },
{
    let l1 = log.push(opener_of(a));
    lemma_sends_of_push(log, opener_of(a));
    let l2 = l1.push(CEntry::<TimelyP<T, S>>::Set(LField::Temp(v1.temp), ()));
    lemma_sends_of_push(l1, CEntry::<TimelyP<T, S>>::Set(LField::Temp(v1.temp), ()));
    let l3 = l2.push(CEntry::<TimelyP<T, S>>::Set(LField::Prop(v1.prop), ()));
    lemma_sends_of_push(l2, CEntry::<TimelyP<T, S>>::Set(LField::Prop(v1.prop), ()));
    let l4 = match a { LAction::SendUpd { msg } => l3.push(CEntry::<TimelyP<T, S>>::Send(me, msg)), _ => l3 };
    if let LAction::SendUpd { msg } = a { lemma_sends_of_push(l3, CEntry::<TimelyP<T, S>>::Send(me, msg)); }
    lemma_sends_of_push(l4, CEntry::<TimelyP<T, S>>::Close(a));
}

/// Marks add nothing (the library's lemma; `marks_after` is its `extends` plus the marks).
pub proof fn lemma_sends_of_marks<T, S>(l0: Seq<Entry<T, S>>, l1: Seq<Entry<T, S>>)
    requires marks_after(l0, l1),
    ensures sends_of(l1) == sends_of(l0),
{
    assert forall|i: int| 0 <= i < l0.len() implies l1[i] == #[trigger] l0[i] by { assert(l0[i] == l1.subrange(0, l0.len() as int)[i]); }
    crate::protocol::ghost_log_bind::lemma_sends_of_marks::<TimelyP<T, S>>(l0, l1);
}

// -------------------------------------------------------------------------------------------
// [IOMatch-in] The receives projection: what a certified log says the worker took from its transport
// -------------------------------------------------------------------------------------------

/// The messages the log's `RecvUpd` segments consumed, in order: the sender, the FIFO position and the
/// batch (the input binding reads the transport's record against it: `Subgraph::logs_core`).
pub open spec fn recv_msgs_of<T, S>(log: Seq<Entry<T, S>>) -> Seq<(int, int, ZMset<(int, T)>)>
    decreases log.len(),
{
    if log.len() == 0 { Seq::<(int, int, ZMset<(int, T)>)>::empty() } else {
        match log.last() {
            CEntry::<TimelyP<T, S>>::Close(LAction::RecvUpd { from, seq, msg }) => recv_msgs_of(log.drop_last()).push((from, seq, msg)),
            _ => recv_msgs_of(log.drop_last()),
        }
    }
}

/// One record appended: a `RecvUpd`'s close adds its message, anything else adds nothing.
pub broadcast proof fn lemma_recv_msgs_of_push<T, S>(log: Seq<Entry<T, S>>, e: Entry<T, S>)
    ensures #[trigger] recv_msgs_of(log.push(e)) == match e {
        CEntry::<TimelyP<T, S>>::Close(LAction::RecvUpd { from, seq, msg }) => recv_msgs_of(log).push((from, seq, msg)),
        _ => recv_msgs_of(log),
    },
{
    assert(log.push(e).drop_last() =~= log);
}

/// An action's segment adds a `RecvUpd`'s message and nothing else.
pub broadcast proof fn lemma_recv_msgs_of_action_seg<T, S>(log: Seq<Entry<T, S>>, me: int, a: LAction<T>, v1: LView<T>)
    ensures #[trigger] recv_msgs_of(action_seg(log, me, a, v1)) == match a {
        LAction::RecvUpd { from, seq, msg } => recv_msgs_of(log).push((from, seq, msg)),
        _ => recv_msgs_of(log),
    },
{
    let l1 = log.push(opener_of(a));
    lemma_recv_msgs_of_push(log, opener_of(a));
    let l2 = l1.push(CEntry::<TimelyP<T, S>>::Set(LField::Temp(v1.temp), ()));
    lemma_recv_msgs_of_push(l1, CEntry::<TimelyP<T, S>>::Set(LField::Temp(v1.temp), ()));
    let l3 = l2.push(CEntry::<TimelyP<T, S>>::Set(LField::Prop(v1.prop), ()));
    lemma_recv_msgs_of_push(l2, CEntry::<TimelyP<T, S>>::Set(LField::Prop(v1.prop), ()));
    let l4 = match a { LAction::SendUpd { msg } => l3.push(CEntry::<TimelyP<T, S>>::Send(me, msg)), _ => l3 };
    if let LAction::SendUpd { msg } = a { lemma_recv_msgs_of_push(l3, CEntry::<TimelyP<T, S>>::Send(me, msg)); }
    lemma_recv_msgs_of_push(l4, CEntry::<TimelyP<T, S>>::Close(a));
}

/// Marks add nothing.
pub proof fn lemma_recv_msgs_of_marks<T, S>(l0: Seq<Entry<T, S>>, l1: Seq<Entry<T, S>>)
    requires marks_after(l0, l1),
    ensures recv_msgs_of(l1) == recv_msgs_of(l0),
    decreases l1.len() - l0.len(),
{
    if l1.len() > l0.len() {
        let l1p = l1.drop_last();
        assert(l0.is_prefix_of(l1p)) by { assert(l0 =~= l1p.subrange(0, l0.len() as int)); }
        assert(marks_after(l0, l1p)) by {
            assert forall|k: int| l0.len() <= k < l1p.len() implies crate::protocol::ghost_log_core::is_mark(#[trigger] l1p[k]) by { assert(l1p[k] == l1[k]); }
        }
        lemma_recv_msgs_of_marks(l0, l1p);
        assert(l1 =~= l1p.push(l1.last()));
        assert(crate::protocol::ghost_log_core::is_mark(l1.last()));
        lemma_recv_msgs_of_push(l1p, l1.last());
    } else {
        assert(l0.is_prefix_of(l1));
        assert(l1 =~= l0);
    }
}

} // verus!
