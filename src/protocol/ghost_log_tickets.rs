//! [T] Tickets: one action per `Close` over a history whose actions' records interleave.
//!
//! The core (`ghost_log_core`) reads a segment as "everything since the last
//! `Close`": one segment is open at a time, and its records are contiguous.
//! An action whose records are spread over several calls, with other actions'
//! records in between, does not fit that shape. This module lifts the
//! `single-action-close` experiment (`experiments/ghost-log/single-action-close`)
//! onto the core's `LogProtocol`:
//!
//! - a history is a sequence of records `Rec`: an effect (`Eff(entry)`, any core
//!   entry but a `Close`) or a certification `Close(label, ids)` that names the
//!   positions of the effects it certifies;
//! - `pending(h)` are the effect positions no `Close` has consumed; marks are
//!   never pending (they belong to no action, as in the core);
//! - `certified_from(s0, h)` is the state reached by the certified actions, in
//!   closing order: each `Close` applies its group's writes to the previous
//!   certified state;
//! - `close_ok` is what a `Close` owes: its group is pending, moving the group
//!   ahead of the other pending effects keeps every pending effect enabled and
//!   the replayed state the same (the exchange), the group's shape is a
//!   segment's (an opener only at its front, sends routed by the label), and
//!   the labelled action holds from the certified state with the group's sends;
//! - `log_refines_from` holds when every `Close` satisfied `close_ok` when it was
//!   appended; the accounting lemma then says the raw replay of all effects is
//!   the certified state followed by the pending effects, and the entry theorem
//!   says the certified states form a behavior of the specification.
//!
//! A `Book` is the protocol-independent ledger that routes an operation to its
//! ticket: each effect position belongs to exactly one ticket, open tickets own
//! exactly the pending positions, a retired ticket's positions are consumed.
//! What a ticket *means* (which business key opened it, what its records must
//! look like) is the implementation's invariant, as in the experiment's
//! `routing.rs`.
//!
//! The sequential discipline is the special case where at most one ticket is
//! open, its positions are contiguous, and the exchange is the identity.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay_from, valid_from, is_opener, is_close, is_mark, is_behavior};
use crate::protocol::ghost_log_local::LocalInv;
use crate::protocol::ghost_log_bind::sends_of;

verus! {

broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

// ---------------------------------------------------------------
// Records, effects, selection
// ---------------------------------------------------------------

/// One record of a ticketed history.
pub enum Rec<P: LogProtocol> {
    /// An effect: a core entry other than `Close` (`Recv`, `Tick`, `Set`, `Send`, `Mark`).
    Eff(Entry<P>),
    /// A certification: these effect positions are one action with this label.
    Close(P::Label, Seq<int>),
}

pub type Ticket = nat;

/// An effect that an action must account for: writes, sends and openers. Marks
/// belong to no action; a `Close` entry is not an effect.
pub open spec fn pendable<P: LogProtocol>(e: Entry<P>) -> bool {
    !is_mark::<P>(e) && !is_close::<P>(e)
}

/// The effects of the history, in order, as a core entry stream.
pub open spec fn effs<P: LogProtocol>(h: Seq<Rec<P>>) -> Seq<Entry<P>>
    decreases h.len(),
{
    if h.len() == 0 { Seq::empty() } else {
        let rest = effs::<P>(h.drop_last());
        match h.last() { Rec::Eff(e) => rest.push(e), _ => rest }
    }
}

/// The raw replay: every effect, from `s0`.
pub open spec fn raw_replay_from<P: LogProtocol>(s0: P::State, h: Seq<Rec<P>>) -> P::State {
    replay_from::<P>(s0, effs::<P>(h))
}

/// The raw sends, in order and with multiplicity.
pub open spec fn raw_sends<P: LogProtocol>(h: Seq<Rec<P>>) -> Seq<P::Msg> {
    sends_of::<P>(effs::<P>(h))
}

/// The entry at an effect position (`Tick` where there is none; never used there).
pub open spec fn at<P: LogProtocol>(h: Seq<Rec<P>>, i: int) -> Entry<P> {
    if 0 <= i < h.len() { match h[i] { Rec::Eff(e) => e, _ => Entry::Tick } } else { Entry::Tick }
}

/// The entries at the given positions, in the order given.
pub open spec fn select<P: LogProtocol>(h: Seq<Rec<P>>, ids: Seq<int>) -> Seq<Entry<P>>
    decreases ids.len(),
{
    if ids.len() == 0 { Seq::empty() } else { select::<P>(h, ids.drop_last()).push(at::<P>(h, ids.last())) }
}

/// `xs` without the members of `selected`, order kept.
pub open spec fn remove(xs: Seq<int>, selected: Seq<int>) -> Seq<int>
    decreases xs.len(),
{
    if xs.len() == 0 { Seq::empty() } else {
        let rest = remove(xs.drop_last(), selected);
        if selected.contains(xs.last()) { rest } else { rest.push(xs.last()) }
    }
}

/// The effect positions no `Close` has consumed, in history order.
pub open spec fn pending<P: LogProtocol>(h: Seq<Rec<P>>) -> Seq<int>
    decreases h.len(),
{
    if h.len() == 0 { Seq::empty() } else {
        let rest = pending::<P>(h.drop_last());
        match h.last() {
            Rec::Eff(e) => if pendable::<P>(e) { rest.push(h.len() - 1) } else { rest },
            Rec::Close(_, ids) => remove(rest, ids),
        }
    }
}

/// The state reached by the certified actions, in closing order.
pub open spec fn certified_from<P: LogProtocol>(s0: P::State, h: Seq<Rec<P>>) -> P::State
    decreases h.len(),
{
    if h.len() == 0 { s0 } else {
        let p = h.drop_last();
        match h.last() {
            Rec::Close(_, ids) => replay_from::<P>(certified_from::<P>(s0, p), select::<P>(p, ids)),
            _ => certified_from::<P>(s0, p),
        }
    }
}

/// The certified states, one per `Close`, starting at `s0`.
pub open spec fn cert_trace_from<P: LogProtocol>(s0: P::State, h: Seq<Rec<P>>) -> Seq<P::State>
    decreases h.len(),
{
    if h.len() == 0 { seq![s0] } else {
        let tr = cert_trace_from::<P>(s0, h.drop_last());
        match h.last() { Rec::Close(_, _) => tr.push(certified_from::<P>(s0, h)), _ => tr }
    }
}

// ---------------------------------------------------------------
// What a Close owes
// ---------------------------------------------------------------

/// A group's trigger: its first entry when that is an opener.
pub open spec fn trigger_of<P: LogProtocol>(group: Seq<Entry<P>>) -> Option<Entry<P>> {
    if group.len() > 0 && is_opener::<P>(group[0]) { Some(group[0]) } else { None }
}

/// The group has a segment's shape: an opener only at its front, every entry an
/// effect, the label compatible with the trigger and every send routed by it.
pub open spec fn group_shape_ok<P: LocalInv>(label: P::Label, group: Seq<Entry<P>>) -> bool {
    &&& forall|k: int| 1 <= k < group.len() ==> !is_opener::<P>(#[trigger] group[k])
    &&& forall|k: int| 0 <= k < group.len() ==> pendable::<P>(#[trigger] group[k])
    &&& P::label_compatible(label, trigger_of::<P>(group))
    &&& forall|k: int| 0 <= k < group.len() && (#[trigger] group[k]) is Send ==>
            P::dst_ok(label, trigger_of::<P>(group), group[k]->Send_0)
}

pub open spec fn valid_selection<P: LogProtocol>(h: Seq<Rec<P>>, ids: Seq<int>) -> bool {
    &&& ids.len() > 0
    &&& ids.no_duplicates()
    &&& forall|i: int| 0 <= i < ids.len() ==> pending::<P>(h).contains(#[trigger] ids[i])
}

/// The exchange: moving the group ahead of the other pending effects keeps every
/// pending effect enabled and the replayed state the same.
pub open spec fn exchange_ok<P: LogProtocol>(s: P::State, before: Seq<Entry<P>>, group: Seq<Entry<P>>, rest: Seq<Entry<P>>) -> bool {
    &&& valid_from::<P>(s, before)
    &&& valid_from::<P>(s, group + rest)
    &&& replay_from::<P>(s, before) == replay_from::<P>(s, group + rest)
}

/// One action: its group is pending, can be moved to the front, has a segment's
/// shape, and is the labelled action from the certified state.
pub open spec fn close_ok<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, label: P::Label, ids: Seq<int>, c: P::Consts) -> bool {
    let s = certified_from::<P>(s0, h);
    let group = select::<P>(h, ids);
    let before = select::<P>(h, pending::<P>(h));
    let rest = select::<P>(h, remove(pending::<P>(h), ids));
    &&& valid_selection::<P>(h, ids)
    &&& exchange_ok::<P>(s, before, group, rest)
    &&& group_shape_ok::<P>(label, group)
    &&& P::action_holds(label, s, replay_from::<P>(s, group), c, sends_of::<P>(group))
}

/// Every `Close` satisfied `close_ok` when it was appended.
pub open spec fn log_refines_from<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, c: P::Consts) -> bool
    decreases h.len(),
{
    h.len() == 0 || (log_refines_from::<P>(s0, h.drop_last(), c) && match h.last() {
        Rec::Close(label, ids) => close_ok::<P>(s0, h.drop_last(), label, ids, c),
        _ => true,
    })
}

pub open spec fn log_refines<P: LocalInv>(h: Seq<Rec<P>>, c: P::Consts) -> bool {
    log_refines_from::<P>(P::init(), h, c)
}

// ---------------------------------------------------------------
// Structural lemmas
// ---------------------------------------------------------------

pub proof fn lemma_effs_push<P: LogProtocol>(h: Seq<Rec<P>>, r: Rec<P>)
    ensures effs::<P>(h.push(r)) == match r { Rec::Eff(e) => effs::<P>(h).push(e), _ => effs::<P>(h) },
{
    assert(h.push(r).drop_last() =~= h);
}

pub proof fn lemma_replay_from_concat<P: LogProtocol>(s: P::State, xs: Seq<Entry<P>>, ys: Seq<Entry<P>>)
    ensures replay_from::<P>(s, xs + ys) == replay_from::<P>(replay_from::<P>(s, xs), ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
    } else {
        lemma_replay_from_concat::<P>(s, xs, ys.drop_last());
        assert((xs + ys).drop_last() =~= xs + ys.drop_last());
        assert((xs + ys).last() == ys.last());
    }
}

pub proof fn lemma_replay_from_push<P: LogProtocol>(s: P::State, es: Seq<Entry<P>>, e: Entry<P>)
    ensures replay_from::<P>(s, es.push(e)) == match e {
        Entry::Set(f, v) => P::apply(replay_from::<P>(s, es), f, v),
        _ => replay_from::<P>(s, es),
    },
{
    assert(es.push(e).drop_last() =~= es);
}

pub proof fn lemma_remove_members(xs: Seq<int>, selected: Seq<int>)
    ensures forall|i: int| #![auto] remove(xs, selected).contains(i) <==> xs.contains(i) && !selected.contains(i),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let p = xs.drop_last();
        lemma_remove_members(p, selected);
        assert(xs =~= p.push(xs.last()));
    }
}

/// Pending positions are effect positions of pendable entries.
pub proof fn lemma_pending_range<P: LogProtocol>(h: Seq<Rec<P>>)
    ensures forall|i: int| #[trigger] pending::<P>(h).contains(i) ==> 0 <= i < h.len() && h[i] is Eff && pendable::<P>(at::<P>(h, i)),
    decreases h.len(),
{
    reveal_with_fuel(pending, 2);
    if h.len() > 0 {
        let p = h.drop_last();
        lemma_pending_range::<P>(p);
        assert(h =~= p.push(h.last()));
        match h.last() {
            Rec::Eff(e) => {},
            Rec::Close(_, ids) => { lemma_remove_members(pending::<P>(p), ids); },
        }
        assert forall|i: int| #[trigger] pending::<P>(h).contains(i) implies 0 <= i < h.len() && h[i] is Eff && pendable::<P>(at::<P>(h, i)) by {
            match h.last() {
                Rec::Eff(e) => {
                    if pendable::<P>(e) {
                        assert(pending::<P>(h) == pending::<P>(p).push(p.len() as int));
                        if pending::<P>(p).contains(i) {
                            assert(0 <= i < p.len());
                            assert(h[i] == p[i]);
                        } else {
                            assert(i == p.len());
                            assert(h[i] == h.last());
                        }
                    } else {
                        assert(pending::<P>(h) == pending::<P>(p));
                        assert(pending::<P>(p).contains(i));
                        assert(h[i] == p[i]);
                    }
                },
                Rec::Close(_, ids) => {
                    assert(remove(pending::<P>(p), ids).contains(i));
                    assert(pending::<P>(p).contains(i));
                    assert(h[i] == p[i]);
                },
            }
        }
    }
}

pub proof fn lemma_push_unique(xs: Seq<int>, x: int)
    requires xs.no_duplicates(), !xs.contains(x),
    ensures xs.push(x).no_duplicates(),
{
    assert forall|i: int, j: int| 0 <= i < xs.push(x).len() && 0 <= j < xs.push(x).len() && i != j
        implies xs.push(x)[i] != xs.push(x)[j] by {
        if i < xs.len() { assert(xs.contains(xs[i])); }
        if j < xs.len() { assert(xs.contains(xs[j])); }
    }
}

pub proof fn lemma_remove_unique(xs: Seq<int>, selected: Seq<int>)
    requires xs.no_duplicates(),
    ensures remove(xs, selected).no_duplicates(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let p = xs.drop_last();
        assert(p.no_duplicates());
        lemma_remove_unique(p, selected);
        lemma_remove_members(p, selected);
        if p.contains(xs.last()) {
            let i = choose|i: int| 0 <= i < p.len() && p[i] == xs.last();
            assert(xs[i] == xs[xs.len() - 1]);
            assert(false);
        }
        if !selected.contains(xs.last()) {
            lemma_push_unique(remove(p, selected), xs.last());
        }
    }
}

pub proof fn lemma_pending_unique<P: LogProtocol>(h: Seq<Rec<P>>)
    ensures pending::<P>(h).no_duplicates(),
    decreases h.len(),
{
    if h.len() > 0 {
        let p = h.drop_last();
        lemma_pending_unique::<P>(p);
        lemma_pending_range::<P>(p);
        match h.last() {
            Rec::Eff(e) => {
                if pendable::<P>(e) {
                    assert(!pending::<P>(p).contains(p.len() as int));
                    lemma_push_unique(pending::<P>(p), p.len() as int);
                }
            },
            Rec::Close(_, ids) => lemma_remove_unique(pending::<P>(p), ids),
        }
    }
}

/// A consumed position never becomes pending again.
pub proof fn lemma_no_resurrection<P: LogProtocol>(before: Seq<Rec<P>>, after: Seq<Rec<P>>, i: int)
    requires before.len() <= after.len(), after.take(before.len() as int) == before,
        0 <= i < before.len(), !pending::<P>(before).contains(i),
    ensures !pending::<P>(after).contains(i),
    decreases after.len(),
{
    if after.len() == before.len() {
        assert(after.take(before.len() as int) =~= after);
    } else {
        let p = after.drop_last();
        assert(p.take(before.len() as int) =~= before);
        lemma_no_resurrection::<P>(before, p, i);
        match after.last() {
            Rec::Eff(_) => { assert(i < p.len()); },
            Rec::Close(_, ids) => lemma_remove_members(pending::<P>(p), ids),
        }
    }
}

/// A selection within the history reads the same entries after a push.
pub proof fn lemma_select_extension<P: LogProtocol>(h: Seq<Rec<P>>, r: Rec<P>, ids: Seq<int>)
    requires forall|i: int| ids.contains(i) ==> 0 <= i < h.len(),
    ensures select::<P>(h.push(r), ids) == select::<P>(h, ids),
    decreases ids.len(),
{
    reveal_with_fuel(select, 2);
    if ids.len() > 0 {
        assert(ids =~= ids.drop_last().push(ids.last()));
        assert forall|i: int| ids.drop_last().contains(i) implies 0 <= i < h.len() by { assert(ids.contains(i)); }
        assert(ids.contains(ids.last()));
        lemma_select_extension::<P>(h, r, ids.drop_last());
        assert(h.push(r)[ids.last()] == h[ids.last()]);
    }
}

pub proof fn lemma_select_push<P: LogProtocol>(h: Seq<Rec<P>>, ids: Seq<int>, i: int)
    ensures select::<P>(h, ids.push(i)) == select::<P>(h, ids).push(at::<P>(h, i)),
{
    reveal_with_fuel(select, 2);
    assert(ids.push(i).drop_last() =~= ids);
}

/// A push of an effect or a `Close` leaves the earlier certified state as it was.
pub proof fn lemma_certified_push_eff<P: LogProtocol>(s0: P::State, h: Seq<Rec<P>>, e: Entry<P>)
    ensures certified_from::<P>(s0, h.push(Rec::Eff(e))) == certified_from::<P>(s0, h),
        cert_trace_from::<P>(s0, h.push(Rec::Eff(e))) == cert_trace_from::<P>(s0, h),
        pending::<P>(h.push(Rec::Eff(e))) == if pendable::<P>(e) { pending::<P>(h).push(h.len() as int) } else { pending::<P>(h) },
{
    assert(h.push(Rec::Eff(e)).drop_last() =~= h);
}

pub proof fn lemma_certified_push_close<P: LogProtocol>(s0: P::State, h: Seq<Rec<P>>, label: P::Label, ids: Seq<int>)
    ensures certified_from::<P>(s0, h.push(Rec::Close(label, ids))) == replay_from::<P>(certified_from::<P>(s0, h), select::<P>(h, ids)),
        cert_trace_from::<P>(s0, h.push(Rec::Close(label, ids))) == cert_trace_from::<P>(s0, h).push(certified_from::<P>(s0, h.push(Rec::Close(label, ids)))),
        pending::<P>(h.push(Rec::Close(label, ids))) == remove(pending::<P>(h), ids),
        effs::<P>(h.push(Rec::Close(label, ids))) == effs::<P>(h),
{
    assert(h.push(Rec::Close(label, ids)).drop_last() =~= h);
}

// ---------------------------------------------------------------
// Pushing records under log_refines
// ---------------------------------------------------------------

/// An effect changes nothing certified; the raw replay and sends grow by it.
pub proof fn lemma_log_refines_push_eff<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, e: Entry<P>, c: P::Consts)
    ensures log_refines_from::<P>(s0, h.push(Rec::Eff(e)), c) == log_refines_from::<P>(s0, h, c),
        raw_replay_from::<P>(s0, h.push(Rec::Eff(e))) == match e {
            Entry::Set(f, v) => P::apply(raw_replay_from::<P>(s0, h), f, v),
            _ => raw_replay_from::<P>(s0, h),
        },
        raw_sends::<P>(h.push(Rec::Eff(e))) == match e {
            Entry::Send(_, m) => raw_sends::<P>(h).push(m),
            _ => raw_sends::<P>(h),
        },
        certified_from::<P>(s0, h.push(Rec::Eff(e))) == certified_from::<P>(s0, h),
        pending::<P>(h.push(Rec::Eff(e))) == if pendable::<P>(e) { pending::<P>(h).push(h.len() as int) } else { pending::<P>(h) },
{
    assert(h.push(Rec::Eff(e)).drop_last() =~= h);
    lemma_effs_push::<P>(h, Rec::Eff(e));
    lemma_replay_from_push::<P>(s0, effs::<P>(h), e);
    crate::protocol::ghost_log_bind::lemma_sends_of_push::<P>(effs::<P>(h), e);
}

/// A `Close` that owes `close_ok` keeps `log_refines`; raw replay and sends do not move.
pub proof fn lemma_log_refines_push_close<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, label: P::Label, ids: Seq<int>, c: P::Consts)
    requires log_refines_from::<P>(s0, h, c), close_ok::<P>(s0, h, label, ids, c),
    ensures log_refines_from::<P>(s0, h.push(Rec::Close(label, ids)), c),
        raw_replay_from::<P>(s0, h.push(Rec::Close(label, ids))) == raw_replay_from::<P>(s0, h),
        raw_sends::<P>(h.push(Rec::Close(label, ids))) == raw_sends::<P>(h),
        certified_from::<P>(s0, h.push(Rec::Close(label, ids))) == replay_from::<P>(certified_from::<P>(s0, h), select::<P>(h, ids)),
        pending::<P>(h.push(Rec::Close(label, ids))) == remove(pending::<P>(h), ids),
{
    assert(h.push(Rec::Close(label, ids)).drop_last() =~= h);
    lemma_effs_push::<P>(h, Rec::Close(label, ids));
}

// ---------------------------------------------------------------
// Accounting: the raw replay is the certified state plus the pending effects
// ---------------------------------------------------------------

pub proof fn lemma_accounting<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, c: P::Consts)
    requires log_refines_from::<P>(s0, h, c),
    ensures raw_replay_from::<P>(s0, h) == replay_from::<P>(certified_from::<P>(s0, h), select::<P>(h, pending::<P>(h))),
    decreases h.len(),
{
    reveal_with_fuel(log_refines_from, 2);
    reveal_with_fuel(pending, 2);
    reveal_with_fuel(certified_from, 2);
    reveal_with_fuel(select, 2);
    reveal_with_fuel(effs, 2);
    if h.len() > 0 {
        let p = h.drop_last();
        let r = h.last();
        assert(h =~= p.push(r));
        lemma_accounting::<P>(s0, p, c);
        lemma_pending_range::<P>(p);
        match r {
            Rec::Eff(e) => {
                lemma_effs_push::<P>(p, r);
                lemma_replay_from_push::<P>(s0, effs::<P>(p), e);
                lemma_select_extension::<P>(p, r, pending::<P>(p));
                assert(certified_from::<P>(s0, h) == certified_from::<P>(s0, p));
                if pendable::<P>(e) {
                    assert(pending::<P>(h) == pending::<P>(p).push(p.len() as int));
                    assert(at::<P>(h, p.len() as int) == e);
                    lemma_select_push::<P>(h, pending::<P>(p), p.len() as int);
                    assert(select::<P>(h, pending::<P>(h)) =~= select::<P>(p, pending::<P>(p)).push(e));
                    lemma_replay_from_push::<P>(certified_from::<P>(s0, p), select::<P>(p, pending::<P>(p)), e);
                } else {
                    assert(pending::<P>(h) == pending::<P>(p));
                    assert(select::<P>(h, pending::<P>(h)) == select::<P>(p, pending::<P>(p)));
                    assert(!(e is Set));
                }
            },
            Rec::Close(label, ids) => {
                let rest_ids = remove(pending::<P>(p), ids);
                lemma_remove_members(pending::<P>(p), ids);
                assert forall|i: int| rest_ids.contains(i) implies 0 <= i < p.len() by { assert(pending::<P>(p).contains(i)); }
                lemma_select_extension::<P>(p, r, rest_ids);
                lemma_effs_push::<P>(p, r);
                let s = certified_from::<P>(s0, p);
                let group = select::<P>(p, ids);
                let rest = select::<P>(p, rest_ids);
                assert(close_ok::<P>(s0, p, label, ids, c));
                lemma_replay_from_concat::<P>(s, group, rest);
                assert(raw_replay_from::<P>(s0, h) == raw_replay_from::<P>(s0, p));
                assert(certified_from::<P>(s0, h) == replay_from::<P>(s, group));
                assert(replay_from::<P>(s, group + rest) == raw_replay_from::<P>(s0, p));
                assert(pending::<P>(h) == rest_ids);
                assert(select::<P>(h, pending::<P>(h)) == rest);
            },
        }
    }
}

/// With nothing pending, the raw replay is the certified state.
pub proof fn lemma_complete_accounting<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, c: P::Consts)
    requires log_refines_from::<P>(s0, h, c), pending::<P>(h).len() == 0,
    ensures raw_replay_from::<P>(s0, h) == certified_from::<P>(s0, h),
{
    lemma_accounting::<P>(s0, h, c);
    assert(select::<P>(h, pending::<P>(h)) =~= Seq::<Entry<P>>::empty());
}

// ---------------------------------------------------------------
// The entry theorem: the certified states form a behavior
// ---------------------------------------------------------------

pub proof fn lemma_cert_trace_basic<P: LogProtocol>(s0: P::State, h: Seq<Rec<P>>)
    ensures cert_trace_from::<P>(s0, h).len() > 0, cert_trace_from::<P>(s0, h)[0] == s0,
        cert_trace_from::<P>(s0, h).last() == certified_from::<P>(s0, h),
    decreases h.len(),
{
    if h.len() > 0 { lemma_cert_trace_basic::<P>(s0, h.drop_last()); }
}

/// Every certified state follows its predecessor by one step of the specification.
pub proof fn theorem_tickets_refines_from<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, c: P::Consts)
    requires log_refines_from::<P>(s0, h, c), P::init_ok(s0, c),
    ensures is_behavior::<P>(cert_trace_from::<P>(s0, h), c),
    decreases h.len(),
{
    reveal_with_fuel(log_refines_from, 2);
    reveal_with_fuel(cert_trace_from, 2);
    lemma_cert_trace_basic::<P>(s0, h);
    if h.len() == 0 {
        assert(cert_trace_from::<P>(s0, h) =~= seq![s0]);
    } else {
        let p = h.drop_last();
        theorem_tickets_refines_from::<P>(s0, p, c);
        lemma_cert_trace_basic::<P>(s0, p);
        let tr = cert_trace_from::<P>(s0, p);
        match h.last() {
            Rec::Close(label, ids) => {
                let s = certified_from::<P>(s0, p);
                let group = select::<P>(p, ids);
                assert(close_ok::<P>(s0, p, label, ids, c));
                P::lemma_action_next(label, s, replay_from::<P>(s, group), c, sends_of::<P>(group));
                let tr2 = cert_trace_from::<P>(s0, h);
                assert(tr2 == tr.push(certified_from::<P>(s0, h)));
                assert(certified_from::<P>(s0, h) == replay_from::<P>(s, group));
                assert(tr.last() == s);
                assert forall|i: int| 0 <= i < tr2.len() - 1 implies P::next(#[trigger] tr2[i], tr2[i + 1], c) by {
                    if i < tr.len() - 1 { assert(tr2[i] == tr[i]); assert(tr2[i + 1] == tr[i + 1]); }
                    else { assert(tr2[i] == tr.last()); }
                }
            },
            _ => { assert(cert_trace_from::<P>(s0, h) == tr); },
        }
    }
}

pub proof fn theorem_tickets_refines<P: LocalInv>(h: Seq<Rec<P>>, c: P::Consts)
    requires log_refines::<P>(h, c),
    ensures is_behavior::<P>(cert_trace_from::<P>(P::init(), h), c),
{
    P::lemma_init_ok(c);
    theorem_tickets_refines_from::<P>(P::init(), h, c);
}

// ---------------------------------------------------------------
// The ledger
// ---------------------------------------------------------------

/// Which effect positions each ticket owns, and which tickets are retired.
pub struct Book {
    pub next: nat,
    pub groups: Map<Ticket, Seq<int>>,
    pub closed: Set<Ticket>,
}

pub open spec fn empty_book() -> Book {
    Book { next: 0, groups: Map::empty(), closed: Set::empty() }
}

impl Book {
    pub open spec fn open(self, t: Ticket) -> bool { t < self.next && !self.closed.contains(t) }
    pub open spec fn ids(self, t: Ticket) -> Seq<int> { self.groups[t] }
    /// The new ticket is the old `next`.
    pub open spec fn begin(self) -> Book {
        Book { next: self.next + 1, groups: self.groups.insert(self.next, Seq::empty()), closed: self.closed }
    }
    pub open spec fn record(self, t: Ticket, index: int) -> Book {
        Book { groups: self.groups.insert(t, self.ids(t).push(index)), ..self }
    }
    pub open spec fn retire(self, t: Ticket) -> Book {
        Book { closed: self.closed.insert(t), ..self }
    }
    /// Every pendable effect has exactly one owner; open tickets own exactly the
    /// pending positions; a retired ticket's positions are consumed.
    pub open spec fn wf<P: LogProtocol>(self, h: Seq<Rec<P>>) -> bool {
        &&& forall|t: Ticket| #[trigger] self.groups.dom().contains(t) <==> t < self.next
        &&& self.closed.subset_of(self.groups.dom())
        &&& forall|t: Ticket| t < self.next ==> #[trigger] self.ids(t).no_duplicates()
        &&& forall|t: Ticket, i: int| t < self.next && #[trigger] self.ids(t).contains(i) ==> {
            &&& 0 <= i < h.len()
            &&& h[i] is Eff
            &&& pendable::<P>(at::<P>(h, i))
            &&& (pending::<P>(h).contains(i) <==> self.open(t))
        }
        &&& forall|t: Ticket, u: Ticket, i: int| t < self.next && u < self.next
            && #[trigger] self.ids(t).contains(i) && #[trigger] self.ids(u).contains(i) ==> t == u
        &&& forall|i: int| 0 <= i < h.len() && (#[trigger] h[i]) is Eff && pendable::<P>(at::<P>(h, i))
            ==> exists|t: Ticket| #![auto] t < self.next && self.ids(t).contains(i)
    }
}

pub proof fn lemma_book_empty<P: LogProtocol>()
    ensures empty_book().wf::<P>(Seq::<Rec<P>>::empty()),
{
}

pub proof fn lemma_book_begin<P: LogProtocol>(h: Seq<Rec<P>>, b: Book)
    requires b.wf::<P>(h),
    ensures b.begin().wf::<P>(h), b.begin().open(b.next),
        b.begin().ids(b.next) == Seq::<int>::empty(),
        b.begin().next == b.next + 1, b.begin().closed == b.closed,
        forall|t: Ticket| #![auto] t < b.next ==> b.begin().ids(t) == b.ids(t) && b.begin().open(t) == b.open(t),
{
    let next = b.begin();
    assert(!b.groups.dom().contains(b.next));
    assert(!b.closed.contains(b.next));
    assert(forall|t: Ticket| #[trigger] next.groups.dom().contains(t) <==> t < next.next);
    assert(next.closed.subset_of(next.groups.dom()));
    assert forall|t: Ticket| t < next.next implies #[trigger] next.ids(t).no_duplicates() by {
        if t == b.next { assert(next.ids(t) == Seq::<int>::empty()); } else { assert(next.ids(t) == b.ids(t)); }
    }
    assert forall|t: Ticket, i: int| t < next.next && #[trigger] next.ids(t).contains(i)
        implies 0 <= i < h.len() && h[i] is Eff && pendable::<P>(at::<P>(h, i)) && (pending::<P>(h).contains(i) <==> next.open(t)) by {
        assert(t < b.next);
        assert(next.ids(t) == b.ids(t));
        assert(b.ids(t).contains(i));
    }
    assert forall|t: Ticket, u: Ticket, i: int| t < next.next && u < next.next
        && #[trigger] next.ids(t).contains(i) && #[trigger] next.ids(u).contains(i) implies t == u by {
        assert(t < b.next && u < b.next);
        assert(b.ids(t).contains(i));
        assert(b.ids(u).contains(i));
    }
    assert forall|i: int| 0 <= i < h.len() && (#[trigger] h[i]) is Eff && pendable::<P>(at::<P>(h, i))
        implies exists|t: Ticket| #![auto] t < next.next && next.ids(t).contains(i) by {
        let t = choose|t: Ticket| #![auto] t < b.next && b.ids(t).contains(i);
        assert(next.ids(t) == b.ids(t));
    }
}

pub proof fn lemma_book_record<P: LogProtocol>(h: Seq<Rec<P>>, b: Book, t: Ticket, e: Entry<P>)
    requires b.wf::<P>(h), b.open(t), pendable::<P>(e),
    ensures b.record(t, h.len() as int).wf::<P>(h.push(Rec::Eff(e))),
        b.record(t, h.len() as int).open(t),
        b.record(t, h.len() as int).ids(t) == b.ids(t).push(h.len() as int),
        b.record(t, h.len() as int).next == b.next,
        b.record(t, h.len() as int).closed == b.closed,
        forall|u: Ticket| #![auto] u < b.next && u != t ==> b.record(t, h.len() as int).ids(u) == b.ids(u),
{
    let next = b.record(t, h.len() as int);
    let h1 = h.push(Rec::Eff(e));
    reveal_with_fuel(pending, 2);
    assert(h1.drop_last() =~= h);
    assert(pending::<P>(h1) == pending::<P>(h).push(h.len() as int));
    lemma_pending_range::<P>(h);
    assert(!b.ids(t).contains(h.len() as int));
    lemma_push_unique(b.ids(t), h.len() as int);
    assert(next.groups.dom() =~= b.groups.dom());
    assert(forall|u: Ticket| #[trigger] next.groups.dom().contains(u) <==> u < next.next);
    assert(next.closed.subset_of(next.groups.dom()));
    assert forall|u: Ticket| u < next.next implies #[trigger] next.ids(u).no_duplicates() by {
        if u == t { assert(next.ids(u) == b.ids(t).push(h.len() as int)); } else { assert(next.ids(u) == b.ids(u)); }
    }
    assert(at::<P>(h1, h.len() as int) == e);
    assert forall|u: Ticket, i: int| u < next.next && #[trigger] next.ids(u).contains(i)
        implies 0 <= i < h1.len() && h1[i] is Eff && pendable::<P>(at::<P>(h1, i)) && (pending::<P>(h1).contains(i) <==> next.open(u)) by {
        if i == h.len() {
            if u != t { assert(b.ids(u).contains(i)); assert(false); }
            assert(h1[i] is Eff);
        } else {
            assert(b.ids(u).contains(i));
            assert(0 <= i < h.len());
            assert(h1[i] == h[i]);
            assert(at::<P>(h1, i) == at::<P>(h, i));
        }
    }
    assert forall|u: Ticket, v: Ticket, i: int| u < next.next && v < next.next
        && #[trigger] next.ids(u).contains(i) && #[trigger] next.ids(v).contains(i) implies u == v by {
        if i == h.len() {
            if u != t { assert(b.ids(u).contains(i)); assert(false); }
            if v != t { assert(b.ids(v).contains(i)); assert(false); }
        } else {
            assert(b.ids(u).contains(i));
            assert(b.ids(v).contains(i));
        }
    }
    assert forall|i: int| 0 <= i < h1.len() && (#[trigger] h1[i]) is Eff && pendable::<P>(at::<P>(h1, i))
        implies exists|u: Ticket| #![auto] u < next.next && next.ids(u).contains(i) by {
        if i == h.len() {
            assert(next.ids(t).contains(i));
        } else {
            assert(h1[i] == h[i]);
            assert(at::<P>(h1, i) == at::<P>(h, i));
            let u = choose|u: Ticket| #![auto] u < b.next && b.ids(u).contains(i);
            assert(next.ids(u).contains(i));
        }
    }
}

/// A mark (or any non-pendable entry) is recorded under no ticket.
pub proof fn lemma_book_mark<P: LogProtocol>(h: Seq<Rec<P>>, b: Book, e: Entry<P>)
    requires b.wf::<P>(h), !pendable::<P>(e),
    ensures b.wf::<P>(h.push(Rec::Eff(e))),
{
    let h1 = h.push(Rec::Eff(e));
    reveal_with_fuel(pending, 2);
    assert(h1.drop_last() =~= h);
    assert(pending::<P>(h1) == pending::<P>(h));
    assert forall|t: Ticket, i: int| t < b.next && #[trigger] b.ids(t).contains(i)
        implies 0 <= i < h1.len() && h1[i] is Eff && pendable::<P>(at::<P>(h1, i)) && (pending::<P>(h1).contains(i) <==> b.open(t)) by {
        assert(h1[i] == h[i]);
        assert(at::<P>(h1, i) == at::<P>(h, i));
    }
    assert forall|i: int| 0 <= i < h1.len() && (#[trigger] h1[i]) is Eff && pendable::<P>(at::<P>(h1, i))
        implies exists|u: Ticket| #![auto] u < b.next && b.ids(u).contains(i) by {
        if i == h.len() { assert(at::<P>(h1, i) == e); assert(false); }
        assert(h1[i] == h[i]);
        assert(at::<P>(h1, i) == at::<P>(h, i));
    }
}

pub proof fn lemma_book_retire<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, t: Ticket, label: P::Label, c: P::Consts)
    requires b.wf::<P>(h), b.open(t), close_ok::<P>(s0, h, label, b.ids(t), c),
    ensures b.retire(t).wf::<P>(h.push(Rec::Close(label, b.ids(t)))),
        !b.retire(t).open(t), b.retire(t).closed.contains(t),
        b.retire(t).groups == b.groups, b.retire(t).next == b.next,
        forall|u: Ticket| #![auto] u != t ==> b.retire(t).open(u) == b.open(u),
{
    let next = b.retire(t);
    let ids = b.ids(t);
    let h1 = h.push(Rec::Close(label, ids));
    reveal_with_fuel(pending, 2);
    assert(h1.drop_last() =~= h);
    assert(pending::<P>(h1) == remove(pending::<P>(h), ids));
    lemma_remove_members(pending::<P>(h), ids);
    assert(next.groups == b.groups);
    assert(forall|u: Ticket| #[trigger] next.groups.dom().contains(u) <==> u < next.next);
    assert(next.closed.subset_of(next.groups.dom()));
    assert forall|u: Ticket| u < next.next implies #[trigger] next.ids(u).no_duplicates() by {
        assert(next.ids(u) == b.ids(u));
        assert(b.ids(u).no_duplicates());
    }
    assert forall|u: Ticket, v: Ticket, i: int| u < next.next && v < next.next
        && #[trigger] next.ids(u).contains(i) && #[trigger] next.ids(v).contains(i) implies u == v by {
        assert(b.ids(u).contains(i));
        assert(b.ids(v).contains(i));
    }
    assert forall|u: Ticket, i: int| u < next.next && #[trigger] next.ids(u).contains(i)
        implies 0 <= i < h1.len() && h1[i] is Eff && pendable::<P>(at::<P>(h1, i)) && (pending::<P>(h1).contains(i) <==> next.open(u)) by {
        assert(next.ids(u) == b.ids(u));
        assert(b.ids(u).contains(i));
        assert(0 <= i < h.len());
        assert(h1[i] == h[i]);
        assert(at::<P>(h1, i) == at::<P>(h, i));
        if u == t {
            assert(ids.contains(i));
            assert(!pending::<P>(h1).contains(i));
        } else {
            if ids.contains(i) { assert(b.ids(t).contains(i)); assert(u == t); }
            assert(pending::<P>(h1).contains(i) == pending::<P>(h).contains(i));
        }
    }
    assert forall|i: int| 0 <= i < h1.len() && (#[trigger] h1[i]) is Eff && pendable::<P>(at::<P>(h1, i))
        implies exists|u: Ticket| #![auto] u < next.next && next.ids(u).contains(i) by {
        assert(i < h.len());
        assert(h1[i] == h[i]);
        assert(at::<P>(h1, i) == at::<P>(h, i));
        let u = choose|u: Ticket| #![auto] u < b.next && b.ids(u).contains(i);
        assert(next.ids(u).contains(i));
    }
}

/// An open ticket's non-empty positions are a valid selection.
pub proof fn lemma_book_selection<P: LogProtocol>(h: Seq<Rec<P>>, b: Book, t: Ticket)
    requires b.wf::<P>(h), b.open(t), b.ids(t).len() > 0,
    ensures valid_selection::<P>(h, b.ids(t)),
{
    assert forall|i: int| 0 <= i < b.ids(t).len() implies pending::<P>(h).contains(#[trigger] b.ids(t)[i]) by {
        assert(b.ids(t).contains(b.ids(t)[i]));
    }
}

/// Every pendable effect has one owner, and ownership tells whether it is still pending.
pub proof fn lemma_book_owner<P: LogProtocol>(h: Seq<Rec<P>>, b: Book, i: int) -> (owner: Ticket)
    requires b.wf::<P>(h), 0 <= i < h.len(), h[i] is Eff, pendable::<P>(at::<P>(h, i)),
    ensures owner < b.next, b.ids(owner).contains(i),
        pending::<P>(h).contains(i) <==> b.open(owner),
        forall|t: Ticket| t < b.next && #[trigger] b.ids(t).contains(i) ==> t == owner,
{
    let owner = choose|t: Ticket| #![auto] t < b.next && b.ids(t).contains(i);
    owner
}

/// When every ticket is retired, nothing is pending.
pub proof fn lemma_book_fully_retired<P: LogProtocol>(h: Seq<Rec<P>>, b: Book)
    requires b.wf::<P>(h), forall|t: Ticket| t < b.next ==> #[trigger] b.closed.contains(t),
    ensures pending::<P>(h).len() == 0,
{
    lemma_pending_range::<P>(h);
    if pending::<P>(h).len() > 0 {
        let i = pending::<P>(h)[0];
        assert(pending::<P>(h).contains(i));
        let owner = lemma_book_owner::<P>(h, b, i);
        assert(b.open(owner));
        assert(b.closed.contains(owner));
        assert(false);
    }
}

// ---------------------------------------------------------------
// The two operations an implementation calls
// ---------------------------------------------------------------

/// Record one effect under an open ticket: the history grows by it, the ledger
/// notes its position, nothing certified changes.
pub proof fn ticket_record<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, t: Ticket, e: Entry<P>, c: P::Consts)
    -> (out: (Seq<Rec<P>>, Book))
    requires b.wf::<P>(h), b.open(t), pendable::<P>(e), log_refines_from::<P>(s0, h, c),
    ensures
        out.0 == h.push(Rec::Eff(e)),
        out.1 == b.record(t, h.len() as int),
        out.1.wf::<P>(out.0), log_refines_from::<P>(s0, out.0, c),
        raw_replay_from::<P>(s0, out.0) == match e { Entry::Set(f, v) => P::apply(raw_replay_from::<P>(s0, h), f, v), _ => raw_replay_from::<P>(s0, h) },
        raw_sends::<P>(out.0) == match e { Entry::Send(_, m) => raw_sends::<P>(h).push(m), _ => raw_sends::<P>(h) },
        certified_from::<P>(s0, out.0) == certified_from::<P>(s0, h),
        pending::<P>(out.0) == pending::<P>(h).push(h.len() as int),
        out.1.ids(t) == b.ids(t).push(h.len() as int),
{
    lemma_book_record::<P>(h, b, t, e);
    lemma_log_refines_push_eff::<P>(s0, h, e, c);
    (h.push(Rec::Eff(e)), b.record(t, h.len() as int))
}

/// Record a mark: owned by no ticket, never pending.
pub proof fn ticket_mark<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, e: Entry<P>, c: P::Consts)
    -> (out: Seq<Rec<P>>)
    requires b.wf::<P>(h), !pendable::<P>(e), log_refines_from::<P>(s0, h, c),
    ensures
        out == h.push(Rec::Eff(e)),
        b.wf::<P>(out), log_refines_from::<P>(s0, out, c),
        raw_replay_from::<P>(s0, out) == raw_replay_from::<P>(s0, h),
        raw_sends::<P>(out) == raw_sends::<P>(h),
        certified_from::<P>(s0, out) == certified_from::<P>(s0, h),
        pending::<P>(out) == pending::<P>(h),
{
    lemma_book_mark::<P>(h, b, e);
    lemma_log_refines_push_eff::<P>(s0, h, e, c);
    h.push(Rec::Eff(e))
}

/// Certify exactly the ticket's positions as one action and retire the ticket.
/// The implementation establishes `close_ok` for the positions the ledger holds.
pub proof fn ticket_close<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, t: Ticket, label: P::Label, c: P::Consts)
    -> (out: (Seq<Rec<P>>, Book))
    requires b.wf::<P>(h), b.open(t), log_refines_from::<P>(s0, h, c), close_ok::<P>(s0, h, label, b.ids(t), c),
    ensures
        out.0 == h.push(Rec::Close(label, b.ids(t))),
        out.1 == b.retire(t),
        out.1.wf::<P>(out.0), log_refines_from::<P>(s0, out.0, c),
        !out.1.open(t),
        raw_replay_from::<P>(s0, out.0) == raw_replay_from::<P>(s0, h),
        raw_sends::<P>(out.0) == raw_sends::<P>(h),
        certified_from::<P>(s0, out.0) == replay_from::<P>(certified_from::<P>(s0, h), select::<P>(h, b.ids(t))),
        pending::<P>(out.0) == remove(pending::<P>(h), b.ids(t)),
{
    lemma_book_retire::<P>(s0, h, b, t, label, c);
    lemma_log_refines_push_close::<P>(s0, h, label, b.ids(t), c);
    (h.push(Rec::Close(label, b.ids(t))), b.retire(t))
}

} // verus!
