//! [QD5d] The node's event log, as the paper's §4 builds it (host.md §4). The consensus thread records each storage
//! write of the operation it applies (`Act`) and closes the operation when it completes (`Close`). A partial
//! snapshot recovery, which runs on an API thread outside consensus, records one event (`Env`). Because an
//! operation's writes are separate critical sections, an `Env` event can fall between an operation's writes.
//!
//! [QD10, 2026-11-17] The log is read as a ticket history of the common library (`ghost_log_tickets`, through the
//! discipline `ghost_log_tickets_env`: one open action, the environment's stutters between its effects). The
//! operation is a ticket, opened at its first write; a recovery is a ticket of its own, opened and closed at once
//! as the environment's stutter. When the operation closes, the library puts its group at its ticket's place,
//! ahead of the recoveries certified since, and they hold again from the states after it. So the specification's
//! order is the order in which the actions began. The case's own grouping (`grp`, `group`, `log_legal` and their
//! lemmas, until QD10) is gone: that grouping only reorders is the ledger's invariant (every effect has one
//! owner; nothing is pending when no operation is open), that the replay is unchanged is the library's accounting,
//! and LogLegal is the library's `log_legal`, kept with the history's part of GroupValid in `log_refines_from`
//! (`theorem_events_refine`). Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::csm::Action;
use crate::ports::qdrant::deps::*;
use crate::protocol::Qdrant::model as qm;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, is_behavior};
use crate::protocol::ghost_log_local::LocalInv;
use crate::protocol::ghost_log_bind::{sends_of, lemma_sends_of_push};
use crate::protocol::ghost_log_tickets::{raw_replay_from, cert_groups, cert_trace};
use crate::protocol::ghost_log_tickets_env::{EnvStutter, Ev, tick, tick_ok, eraw, eopen, evs_ok, no_close_ev,
    lemma_tick_empty, lemma_tick_close, theorem_tick_refines};

verus! {

broadcast use {vstd::seq_lib::group_to_multiset_ensures, vstd::multiset::group_multiset_axioms};

/// An action of the environment: a partial snapshot recovery of a collection. It writes the shard's data and the
/// collection's payload index schema, which the model does not keep: a stutter of the model.
pub enum EnvOp {
    PartialRecovery(CollectionId),
}

pub enum Event {
    /// a storage write of the consensus thread (one `apply_action`)
    Act(Action),
    /// a write of the environment, a closed segment of its own
    Env(EnvOp),
    /// the consensus thread's open segment closes as this operation, with its reading
    Close(Seg),
}

/// The compared part after replaying events: an `Act` moves it as the action does; `Env` and `Close` leave it.
pub open spec fn ereplay(h: HView, ev: Seq<Event>) -> HView
    decreases ev.len(),
{
    if ev.len() == 0 {
        h
    } else {
        let r = ereplay(h, ev.drop_last());
        match ev.last() {
            Event::Act(a) => hstep(r, a),
            _ => r,
        }
    }
}

/// Replay composes.
pub proof fn lemma_ereplay_append(h: HView, a: Seq<Event>, b: Seq<Event>)
    ensures ereplay(h, a + b) == ereplay(ereplay(h, a), b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_ereplay_append(h, a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
    }
}

// ---------------------------------------------------------------------------------------------
// The node's log as the driver keeps it
// ---------------------------------------------------------------------------------------------

/// The node's event log and the compared part where it starts (a constant).
pub struct EventLog {
    pub h0: HView,
    /// [QD11] this peer's index among the nodes of the apply layer's distributed spec (a constant)
    pub me: int,
    pub ev: Seq<Event>,
}

// ---------------------------------------------------------------------------------------------
// [QD11] The model-level history, read off the log: the applications' closes
// ---------------------------------------------------------------------------------------------

/// The history: one segment per application of a committed operation, in order (the closes of the log). Every
/// application is closed, completed or not: one that did not complete (a service error) reads `Unknown`.
pub open spec fn hist(ev: Seq<Event>) -> Seq<Seg>
    decreases ev.len(),
{
    if ev.len() == 0 { Seq::empty() } else {
        match ev.last() {
            Event::Close(s) => hist(ev.drop_last()).push(s),
            _ => hist(ev.drop_last()),
        }
    }
}

/// A close adds its segment.
pub proof fn lemma_hist_close(ev: Seq<Event>, s: Seg)
    ensures hist(ev.push(Event::Close(s))) == hist(ev).push(s),
{
    assert(ev.push(Event::Close(s)).drop_last() =~= ev);
}

/// A stretch with no `Close` adds nothing.
pub proof fn lemma_hist_noclose(ev: Seq<Event>, e: Seq<Event>)
    requires no_close(e),
    ensures hist(ev + e) == hist(ev),
    decreases e.len(),
{
    if e.len() == 0 {
        assert(ev + e =~= ev);
    } else {
        let d = e.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies !(#[trigger] d[i] is Close) by { assert(d[i] == e[i]); }
        lemma_hist_noclose(ev, d);
        assert((ev + e).drop_last() =~= ev + d);
        assert((ev + e).last() == e.last());
        assert(!(e[e.len() - 1] is Close));
    }
}

/// The history of a longer log extends the history of a shorter one.
pub proof fn lemma_hist_grows(a: Seq<Event>, b: Seq<Event>)
    requires a.is_prefix_of(b),
    ensures hist(a).is_prefix_of(hist(b)),
    decreases b.len(),
{
    if a.len() == b.len() {
        assert(a =~= b);
    } else {
        let d = b.drop_last();
        assert(a.is_prefix_of(d)) by {
            assert forall|k: int| 0 <= k < a.len() implies a[k] == #[trigger] d[k] by { assert(a[k] == b[k]); }
        }
        lemma_hist_grows(a, d);
        assert forall|k: int| 0 <= k < hist(a).len() implies hist(a)[k] == #[trigger] hist(b)[k] by {
            assert(hist(a)[k] == hist(d)[k]);
        }
    }
}

/// No `Close` among the events.
pub open spec fn no_close(e: Seq<Event>) -> bool {
    forall|i: int| 0 <= i < e.len() ==> !(#[trigger] e[i] is Close)
}

/// The log reads as the model: every write is an action of the first slice, every closed operation has a reading.
pub open spec fn ev_ok(ev: Seq<Event>) -> bool {
    forall|i: int| 0 <= i < ev.len() ==> match #[trigger] ev[i] {
        Event::Act(a) => act_view_w(a) is Some,
        Event::Close(s) => !(s.label is Unknown),
        Event::Env(_) => true,
    }
}

/// The environment's events of a stretch, in order.
pub open spec fn env_part(e: Seq<Event>) -> Seq<Event>
    decreases e.len(),
{
    if e.len() == 0 { Seq::empty() } else if e.last() is Env { env_part(e.drop_last()).push(e.last()) } else { env_part(e.drop_last()) }
}

/// The environment's events leave the replay where it was.
pub proof fn lemma_ereplay_env(h: HView, e: Seq<Event>)
    ensures ereplay(h, env_part(e)) == h,
    decreases e.len(),
{
    if e.len() > 0 {
        lemma_ereplay_env(h, e.drop_last());
        if e.last() is Env {
            assert(env_part(e).drop_last() =~= env_part(e.drop_last()));
        }
    }
}

/// A prefix of a log that reads as the model reads as the model.
pub proof fn lemma_ev_ok_prefix(a: Seq<Event>, b: Seq<Event>)
    requires ev_ok(b), a.is_prefix_of(b),
    ensures ev_ok(a),
{
    assert forall|i: int| 0 <= i < a.len() implies match #[trigger] a[i] {
        Event::Act(x) => act_view_w(x) is Some,
        Event::Close(s) => !(s.label is Unknown),
        Event::Env(_) => true,
    } by { assert(a[i] == b[i]); }
}

// ---------------------------------------------------------------------------------------------
// [QD10] The model-level protocol of the event log, and the log's reading as a ticket history
// ---------------------------------------------------------------------------------------------

/// The protocol the event log refines: the compared part as state, a storage write as its one kind of field
/// write, and three actions.
pub struct MP;

pub enum MField {
    /// a storage write: the compared part moves as the action does
    Act(Action),
}

pub enum MLabel {
    /// a committed operation the model takes as this step
    Step(qm::Op),
    /// a committed operation the model does not see, or the plan's rejection
    Stutter,
    /// a write of the environment (a partial snapshot recovery)
    Env,
}

/// The labelled action between two compared parts.
pub open spec fn m_holds(label: MLabel, s: HView, s_: HView) -> bool {
    match label {
        MLabel::Step(op) => qm::step(s.0, op) is Some && s_.0 == qm::step(s.0, op).unwrap(),
        MLabel::Stutter => s_.0 == s.0,
        MLabel::Env => s_ == s,
    }
}

impl LogProtocol for MP {
    type State = HView;
    type Field = MField;
    type Value = ();
    type Label = MLabel;
    type Msg = ();
    type Consts = ();
    type Mark = ();
    open spec fn mark_expose(m: ()) -> bool { true }

    /// A node's log starts from its own compared part (`EventLog::h0`).
    open spec fn init() -> HView { arbitrary() }
    open spec fn apply(s: HView, f: MField, v: ()) -> HView { match f { MField::Act(a) => hstep(s, a) } }
    open spec fn enabled(s: HView, e: Entry<Self>) -> bool { true }
    open spec fn action_holds(label: MLabel, s: HView, s_: HView, c: (), sent: Seq<()>) -> bool {
        sent == Seq::<()>::empty() && m_holds(label, s, s_)
    }
    open spec fn init_ok(s: HView, c: ()) -> bool { true }
    open spec fn next(s: HView, s_: HView, c: ()) -> bool {
        exists|label: MLabel| #[trigger] m_holds(label, s, s_)
    }

    proof fn lemma_init_ok(c: ()) {
    }

    proof fn lemma_action_next(label: MLabel, s: HView, s_: HView, c: (), sent: Seq<()>) {
        assert(m_holds(label, s, s_));
    }
}

impl LocalInv for MP {
    /// Every action is opened by a tick (the consensus thread's own step, or the environment's).
    open spec fn label_compatible(label: MLabel, trigger: Option<Entry<Self>>) -> bool {
        trigger == Some(Entry::<Self>::Tick)
    }
    open spec fn dst_ok(label: MLabel, trigger: Option<Entry<Self>>, dst: int) -> bool { true }
}

impl EnvStutter for MP {
    open spec fn env_label() -> MLabel { MLabel::Env }

    proof fn lemma_env(s: HView, c: ()) {
    }
}

/// A segment's reading as the protocol's label (`Unknown` reads as nothing: `ev_ok` excludes it).
pub open spec fn mlabel(l: Label) -> MLabel {
    match l {
        Label::Step(op) => MLabel::Step(op),
        _ => MLabel::Stutter,
    }
}

/// An event as the discipline's.
pub open spec fn mev(e: Event) -> Ev<MP> {
    match e {
        Event::Act(a) => Ev::Eff(Entry::<MP>::Set(MField::Act(a), ())),
        Event::Env(_) => Ev::Env,
        Event::Close(s) => Ev::Close(mlabel(s.label)),
    }
}

pub open spec fn mevs(ev: Seq<Event>) -> Seq<Ev<MP>> {
    ev.map_values(|e: Event| mev(e))
}

/// The reading of the log is a legal ticket history whose raw replay is the log's.
pub open spec fn ev_tick_ok(h0: HView, ev: Seq<Event>) -> bool {
    tick_ok::<MP>(h0, mevs(ev), ())
}

/// No operation is open.
pub open spec fn ev_idle(h0: HView, ev: Seq<Event>) -> bool {
    tick::<MP>(h0, mevs(ev)).cur is None
}

/// A closed operation is legal for its reading, between the compared part where it began and where it ended.
pub open spec fn seg_legal(start: HView, end: HView, s: Seg) -> bool {
    match s.label {
        Label::Step(op) => qm::step(start.0, op) is Some && end.0 == qm::step(start.0, op).unwrap(),
        Label::Stutter => end.0 == start.0,
        Label::Unknown => true,
    }
}

/// The discipline's replay of the events is the log's.
pub proof fn lemma_mevs_replay(h: HView, ev: Seq<Event>)
    ensures eraw::<MP>(h, mevs(ev)) == ereplay(h, ev),
    decreases ev.len(),
{
    if ev.len() > 0 {
        lemma_mevs_replay(h, ev.drop_last());
        assert(mevs(ev).drop_last() =~= mevs(ev.drop_last()));
        assert(mevs(ev).last() == mev(ev.last()));
    }
}

/// The events' effects are writes; a stretch with no `Close` has none as the discipline reads it.
pub proof fn lemma_mevs_ok(ev: Seq<Event>)
    ensures evs_ok::<MP>(mevs(ev)), no_close(ev) ==> no_close_ev::<MP>(mevs(ev)),
{
    assert forall|k: int| 0 <= k < mevs(ev).len() implies (#[trigger] mevs(ev)[k] matches Ev::Eff(e) ==>
        crate::protocol::ghost_log_tickets::pendable::<MP>(e) && !crate::protocol::ghost_log_core::is_opener::<MP>(e)) by {
        assert(mevs(ev)[k] == mev(ev[k]));
    }
    if no_close(ev) {
        assert forall|k: int| 0 <= k < mevs(ev).len() implies !(#[trigger] mevs(ev)[k] is Close) by {
            assert(mevs(ev)[k] == mev(ev[k]));
            assert(!(ev[k] is Close));
        }
    }
}

/// The open operation's records send nothing.
proof fn lemma_eopen_no_sends(e: Seq<Event>)
    ensures
        sends_of::<MP>(eopen::<MP>(mevs(e))) == Seq::<()>::empty(),
        forall|k: int| 0 <= k < eopen::<MP>(mevs(e)).len() ==> !(#[trigger] eopen::<MP>(mevs(e))[k] is Send),
    decreases e.len(),
{
    let m = mevs(e);
    if e.len() == 0 {
        let z = Seq::<Entry<MP>>::empty();
        assert(eopen::<MP>(m) =~= z.push(Entry::<MP>::Tick));
        lemma_sends_of_push::<MP>(z, Entry::<MP>::Tick);
        assert(sends_of::<MP>(z) =~= Seq::<()>::empty());
    } else {
        lemma_eopen_no_sends(e.drop_last());
        assert(m.drop_last() =~= mevs(e.drop_last()));
        assert(m.last() == mev(e.last()));
        let d = eopen::<MP>(mevs(e.drop_last()));
        match e.last() {
            Event::Act(a) => {
                let x = Entry::<MP>::Set(MField::Act(a), ());
                assert(eopen::<MP>(m) == d.push(x));
                lemma_sends_of_push::<MP>(d, x);
                assert forall|k: int| 0 <= k < eopen::<MP>(m).len() implies !(#[trigger] eopen::<MP>(m)[k] is Send) by {
                    if k < d.len() { assert(eopen::<MP>(m)[k] == d[k]); }
                }
            },
            _ => {},
        }
    }
}

/// The empty log.
pub proof fn lemma_ev_empty(h0: HView)
    ensures ev_tick_ok(h0, Seq::<Event>::empty()), ev_idle(h0, Seq::<Event>::empty()),
{
    assert(mevs(Seq::<Event>::empty()) =~= Seq::<Ev<MP>>::empty());
    lemma_tick_empty::<MP>(h0, ());
}

/// THE CLOSE of an operation: after a stretch `e` with no `Close`, from a log `ev0` with no operation open, the
/// operation closes with a reading that is legal between the compared parts where it began and ended. The log
/// with the close reads as a legal ticket history again, with no operation open.
pub proof fn lemma_close_seg(h0: HView, ev0: Seq<Event>, e: Seq<Event>, s: Seg)
    requires
        ev_tick_ok(h0, ev0), ev_idle(h0, ev0), no_close(e),
        !(s.label is Unknown),
        seg_legal(ereplay(h0, ev0), ereplay(h0, ev0 + e), s),
    ensures
        ev_tick_ok(h0, (ev0 + e).push(Event::Close(s))),
        ev_idle(h0, (ev0 + e).push(Event::Close(s))),
        ereplay(h0, (ev0 + e).push(Event::Close(s))) == ereplay(h0, ev0 + e),
{
    let label = mlabel(s.label);
    lemma_mevs_ok(e);
    lemma_mevs_replay(h0, ev0);
    lemma_mevs_replay(h0, ev0 + e);
    assert(mevs(ev0 + e) =~= mevs(ev0) + mevs(e));
    lemma_eopen_no_sends(e);
    lemma_tick_close::<MP>(h0, mevs(ev0), mevs(e), label, ());
    assert(mevs((ev0 + e).push(Event::Close(s))) =~= (mevs(ev0) + mevs(e)).push(Ev::Close(label)));
    assert((ev0 + e).push(Event::Close(s)).drop_last() =~= ev0 + e);
}

/// LOGLEGAL, as the library states it: with no operation open, the certified states of the log's reading form a
/// behavior of the model-level protocol (every committed operation a step of the model or a stutter, every
/// recovery a stutter), and the last of them is the log's replay.
pub proof fn theorem_events_refine(h0: HView, ev: Seq<Event>)
    requires ev_tick_ok(h0, ev), ev_idle(h0, ev),
    ensures
        is_behavior::<MP>(cert_trace::<MP>(h0, cert_groups::<MP>(tick::<MP>(h0, mevs(ev)).h)), ()),
        cert_trace::<MP>(h0, cert_groups::<MP>(tick::<MP>(h0, mevs(ev)).h)).last() == ereplay(h0, ev),
{
    theorem_tick_refines::<MP>(h0, mevs(ev), ());
    lemma_mevs_replay(h0, ev);
}

} // verus!
