//! [T] Tickets: one action per `Close`, certified at the position the ticket opened at,
//! over a history whose actions' records interleave.
//!
//! The core (`ghost_log_core`) reads a segment as "everything since the last
//! `Close`": one segment is open at a time, its records are contiguous, and the
//! specification's order is the closing order. An action whose records are
//! spread over several calls, with other actions' records in between, does not
//! fit that shape; and closing it last would put it after actions that really
//! came after it (openraft's follower append: a step-down between the accept and
//! the flush, `docs/ghost-log/openraft/roadmap.md` §0.2). This module lifts the
//! `single-action-close` experiment onto the core's `LogProtocol` with one change
//! of rule: **the specification's order is the opening order.**
//!
//! - A history is a sequence of records `Rec`: an effect (`Eff(entry)`, any core
//!   entry but a `Close`) or a certification `Close(label, ids, t)` naming the
//!   positions of the effects it certifies and the ticket `t` they belong to.
//!   Tickets are issued in opening order (`Book::begin`), so `t` is the action's
//!   place in the specification's execution.
//! - `pending(h)`: the effect positions no `Close` has consumed; marks are never
//!   pending (they belong to no action, as in the core).
//! - `cert_groups(h)`: the certified groups, kept sorted by ticket: a `Close`
//!   inserts its group at its ticket's place. `certified_from(s0, h)` folds them.
//! - `path_ok(s, gs, c)`: every group of `gs`, from the state the groups before it
//!   leave, has a segment's shape and is its labelled action.
//!   Its two halves are named apart: `shapes_ok` (the shape) and `legal_path` (the action).
//! - `log_legal(s0, h, c)`: the paper's LogLegal, `legal_path` over the certified groups.
//! - `group_valid_hist(s0, h)`: the paper's GroupValid as far as the history decides it: ticket
//!   order, the groups' shapes, and the accounting (the raw replay of every effect is the
//!   certified state followed by the pending effects, kept as an invariant). With the ledger it
//!   is `ghost_log_tickets_bridge::group_valid`.
//! - `log_refines_from(s0, h, c)`: `group_valid_hist && log_legal`.
//! - `close_ok`: what a `Close` owes: a valid selection, a fresh ticket, the whole
//!   path legal after the insertion (`lemma_path_ok_insert` reduces this to the new
//!   group at its place and the groups after it re-validated from their shifted
//!   pre-states), and the accounting after the insertion.
//!
//! `theorem_tickets_refines` says the certified states form a behavior of the
//! specification. A `Book` is the ledger that routes an operation to its ticket:
//! each effect position belongs to exactly one ticket, open tickets own exactly
//! the pending positions, a retired ticket's positions are consumed. What a ticket
//! *means* is the implementation's invariant (the experiment's `routing.rs`).
//!
//! The sequential discipline is the special case where at most one ticket is
//! open, so the opening order is the closing order, insertion is an append, and
//! nothing is re-validated (the bridge, O10-6).
//!
//! **What the library guarantees, and what a case owes** (`theory/contract-framework.md` §8.7).
//! - Guaranteed, for the certified groups: GroupValid and LogLegal (`ticket_ok`), so the certified log
//!   is a legal closed log and the entry and composition theorems apply to it
//!   (`theorem_tickets_refines`). A `Close` may come any time after its ticket opened: it inserts its
//!   group at the ticket's place and re-validates the groups after it.
//! - Guaranteed, for the pending effects: the accounting (`accounted`): the raw replay is the certified
//!   state followed by the pending effects, each enabled where it stands. A pending action can always
//!   be placed after the certified ones, or dropped.
//! - Not guaranteed: anything about a pending action as an action. Until its `Close` the library
//!   checks its effects one by one (`P::enabled`), not that they form its labelled step.
//! - Owed by a case that exposes a pending action before its `Close`: a message it sends (the case
//!   proves the send legal, e.g. from the certified state: openraft's `ahead.rs`), and a write that
//!   becomes durable (the case's restart certificate is computed from what is durable, not from what
//!   closed: openraft's `keep.rs`). A case that sends only certified actions' messages and keeps across
//!   a restart only what its restart certificate keeps owes nothing more: an action that was never
//!   certified had no effect outside the node.
//! - A case's choice, not a safety obligation: closing a ticket in the step it becomes certifiable
//!   (openraft's `quiet`), which keeps the certified log complete.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay_from, valid_from, is_opener, is_close, is_mark, is_behavior};
use crate::protocol::ghost_log_local::LocalInv;
use crate::protocol::ghost_log_bind::sends_of;

verus! {

broadcast use vstd::seq_lib::lemma_seq_contains_after_push;

// ---------------------------------------------------------------
// Records, effects, selection
// ---------------------------------------------------------------

pub type Ticket = nat;

/// One record of a ticketed history.
pub enum Rec<P: LogProtocol> {
    /// An effect: a core entry other than `Close` (`Recv`, `Tick`, `Set`, `Send`, `Mark`).
    Eff(Entry<P>),
    /// A certification: these effect positions are one action with this label, of this ticket.
    Close(P::Label, Seq<int>, Ticket),
}

/// A certified group: the ticket, the label and the entries, in record order.
pub struct CG<P: LogProtocol> {
    pub t: Ticket,
    pub label: P::Label,
    pub group: Seq<Entry<P>>,
}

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
            Rec::Close(_, ids, _) => remove(rest, ids),
        }
    }
}

// ---------------------------------------------------------------
// The certified groups, in ticket order
// ---------------------------------------------------------------

/// Insert a group at its ticket's place: after every group with a smaller ticket.
pub open spec fn insert_sorted<P: LogProtocol>(gs: Seq<CG<P>>, g: CG<P>) -> Seq<CG<P>>
    decreases gs.len(),
{
    if gs.len() == 0 { seq![g] }
    else if gs.last().t < g.t { gs.push(g) }
    else { insert_sorted::<P>(gs.drop_last(), g).push(gs.last()) }
}

/// Strictly increasing tickets.
pub open spec fn sorted<P: LogProtocol>(gs: Seq<CG<P>>) -> bool {
    forall|i: int, j: int| 0 <= i < j < gs.len() ==> (#[trigger] gs[i]).t < (#[trigger] gs[j]).t
}

pub open spec fn has_ticket<P: LogProtocol>(gs: Seq<CG<P>>, t: Ticket) -> bool {
    exists|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).t == t
}

/// The certified groups of the history, sorted by ticket.
pub open spec fn cert_groups<P: LogProtocol>(h: Seq<Rec<P>>) -> Seq<CG<P>>
    decreases h.len(),
{
    if h.len() == 0 { Seq::empty() } else {
        let p = h.drop_last();
        match h.last() {
            Rec::Close(label, ids, t) => insert_sorted::<P>(cert_groups::<P>(p), CG { t, label, group: select::<P>(p, ids) }),
            _ => cert_groups::<P>(p),
        }
    }
}

/// The state the groups leave, in order, from `s`.
pub open spec fn fold_groups<P: LogProtocol>(s: P::State, gs: Seq<CG<P>>) -> P::State
    decreases gs.len(),
{
    if gs.len() == 0 { s } else { replay_from::<P>(fold_groups::<P>(s, gs.drop_last()), gs.last().group) }
}

/// The certified state: the groups folded in ticket order.
pub open spec fn certified_from<P: LogProtocol>(s0: P::State, h: Seq<Rec<P>>) -> P::State {
    fold_groups::<P>(s0, cert_groups::<P>(h))
}

/// The certified states, one per group, starting at `s`.
pub open spec fn cert_trace<P: LogProtocol>(s: P::State, gs: Seq<CG<P>>) -> Seq<P::State>
    decreases gs.len(),
{
    if gs.len() == 0 { seq![s] } else { cert_trace::<P>(s, gs.drop_last()).push(fold_groups::<P>(s, gs)) }
}

// ---------------------------------------------------------------
// What a group and a path owe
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

/// The group is its labelled action from `s`.
pub open spec fn group_holds<P: LocalInv>(s: P::State, g: CG<P>, c: P::Consts) -> bool {
    &&& group_shape_ok::<P>(g.label, g.group)
    &&& P::action_holds(g.label, s, replay_from::<P>(s, g.group), c, sends_of::<P>(g.group))
}

/// Every group holds from the state the groups before it leave.
pub open spec fn path_ok<P: LocalInv>(s: P::State, gs: Seq<CG<P>>, c: P::Consts) -> bool
    decreases gs.len(),
{
    gs.len() == 0 || (path_ok::<P>(s, gs.drop_last(), c) && group_holds::<P>(fold_groups::<P>(s, gs.drop_last()), gs.last(), c))
}

pub open spec fn valid_selection<P: LogProtocol>(h: Seq<Rec<P>>, ids: Seq<int>) -> bool {
    &&& ids.len() > 0
    &&& ids.no_duplicates()
    &&& forall|i: int| 0 <= i < ids.len() ==> pending::<P>(h).contains(#[trigger] ids[i])
}

/// The accounting: the raw replay is the certified state followed by the pending
/// effects, each enabled where it stands.
pub open spec fn accounted<P: LogProtocol>(s0: P::State, h: Seq<Rec<P>>) -> bool {
    let rest = select::<P>(h, pending::<P>(h));
    &&& raw_replay_from::<P>(s0, h) == replay_from::<P>(certified_from::<P>(s0, h), rest)
    &&& valid_from::<P>(certified_from::<P>(s0, h), rest)
}

// ---------------------------------------------------------------
// The paper's two predicates over the log: GroupValid and LogLegal
// ---------------------------------------------------------------
//
// `path_ok` says two things of every certified group: it has a segment's shape (`group_shape_ok`) and it is
// its labelled action of the specification (`action_holds`). The first is about how the records were grouped,
// the second about the specification. They are named apart here, and `lemma_path_ok_split` says `path_ok` is
// exactly the two together, so the lemmas over `path_ok` keep their form.

/// The group is its labelled action from `s`: the action half of `group_holds`.
pub open spec fn group_legal<P: LocalInv>(s: P::State, g: CG<P>, c: P::Consts) -> bool {
    P::action_holds(g.label, s, replay_from::<P>(s, g.group), c, sends_of::<P>(g.group))
}

/// Every group is its labelled action from the state the groups before it leave: the action half of `path_ok`.
pub open spec fn legal_path<P: LocalInv>(s: P::State, gs: Seq<CG<P>>, c: P::Consts) -> bool
    decreases gs.len(),
{
    gs.len() == 0 || (legal_path::<P>(s, gs.drop_last(), c) && group_legal::<P>(fold_groups::<P>(s, gs.drop_last()), gs.last(), c))
}

/// Every group has a segment's shape: the shape half of `path_ok`.
pub open spec fn shapes_ok<P: LocalInv>(gs: Seq<CG<P>>) -> bool {
    forall|k: int| 0 <= k < gs.len() ==> group_shape_ok::<P>((#[trigger] gs[k]).label, gs[k].group)
}

/// LogLegal: in ticket order, every certified group of the history is an action of the specification.
/// It says nothing of how the groups were formed; that is `group_valid_hist` (and, with the ledger,
/// `ghost_log_tickets_bridge::group_valid`). The state each action is judged from is the fold of the groups
/// before it, so LogLegal means what the paper says only of a history that is also GroupValid.
pub open spec fn log_legal<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, c: P::Consts) -> bool {
    legal_path::<P>(s0, cert_groups::<P>(h), c)
}

/// GroupValid, the part the history alone decides: the certified groups are in ticket order, each has a
/// segment's shape (one opener, at the front; pendable records; a label compatible with its trigger; every
/// send routed, `dst_ok`), and the regrouping accounts for every record (`accounted`: the raw replay is the
/// certified state followed by the pending records, which are enabled from it).
pub open spec fn group_valid_hist<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>) -> bool {
    &&& sorted::<P>(cert_groups::<P>(h))
    &&& shapes_ok::<P>(cert_groups::<P>(h))
    &&& accounted::<P>(s0, h)
}

/// The log-side invariant, without the ledger: GroupValid's history part and LogLegal. (Before 2026-11-20 it
/// was stated as `sorted && path_ok && accounted`; `lemma_path_ok_split` makes the two the same.)
pub open spec fn log_refines_from<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, c: P::Consts) -> bool {
    &&& group_valid_hist::<P>(s0, h)
    &&& log_legal::<P>(s0, h, c)
}

pub open spec fn log_refines<P: LocalInv>(h: Seq<Rec<P>>, c: P::Consts) -> bool {
    log_refines_from::<P>(P::init(), h, c)
}

/// What a `Close` owes: a valid selection, a fresh ticket, the path legal after the
/// insertion, and the accounting after it.
pub open spec fn close_ok<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, label: P::Label, ids: Seq<int>, t: Ticket, c: P::Consts) -> bool {
    let gs = cert_groups::<P>(h);
    let g = CG { t, label, group: select::<P>(h, ids) };
    let gs2 = insert_sorted::<P>(gs, g);
    let rest = select::<P>(h, remove(pending::<P>(h), ids));
    &&& valid_selection::<P>(h, ids)
    &&& !has_ticket::<P>(gs, t)
    &&& path_ok::<P>(s0, gs2, c)
    &&& replay_from::<P>(fold_groups::<P>(s0, gs2), rest) == raw_replay_from::<P>(s0, h)
    &&& valid_from::<P>(fold_groups::<P>(s0, gs2), rest)
}

// ---------------------------------------------------------------
// Structural lemmas: effects, selection, pending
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

pub proof fn lemma_valid_from_push<P: LogProtocol>(s: P::State, es: Seq<Entry<P>>, e: Entry<P>)
    ensures valid_from::<P>(s, es.push(e)) == (valid_from::<P>(s, es) && P::enabled(replay_from::<P>(s, es), e)),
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
            Rec::Close(_, ids, _) => { lemma_remove_members(pending::<P>(p), ids); },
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
                Rec::Close(_, ids, _) => {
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
            Rec::Close(_, ids, _) => lemma_remove_unique(pending::<P>(p), ids),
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
            Rec::Close(_, ids, _) => lemma_remove_members(pending::<P>(p), ids),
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

// ---------------------------------------------------------------
// Structural lemmas: the sorted groups and the path
// ---------------------------------------------------------------

pub proof fn lemma_cert_groups_push<P: LogProtocol>(h: Seq<Rec<P>>, r: Rec<P>)
    ensures cert_groups::<P>(h.push(r)) == match r {
        Rec::Close(label, ids, t) => insert_sorted::<P>(cert_groups::<P>(h), CG { t, label, group: select::<P>(h, ids) }),
        _ => cert_groups::<P>(h),
    },
{
    assert(h.push(r).drop_last() =~= h);
}

pub proof fn lemma_fold_groups_push<P: LogProtocol>(s: P::State, gs: Seq<CG<P>>, g: CG<P>)
    ensures fold_groups::<P>(s, gs.push(g)) == replay_from::<P>(fold_groups::<P>(s, gs), g.group),
{
    assert(gs.push(g).drop_last() =~= gs);
}

pub proof fn lemma_fold_groups_concat<P: LogProtocol>(s: P::State, xs: Seq<CG<P>>, ys: Seq<CG<P>>)
    ensures fold_groups::<P>(s, xs + ys) == fold_groups::<P>(fold_groups::<P>(s, xs), ys),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
    } else {
        lemma_fold_groups_concat::<P>(s, xs, ys.drop_last());
        assert((xs + ys).drop_last() =~= xs + ys.drop_last());
        assert((xs + ys).last() == ys.last());
    }
}

pub proof fn lemma_path_ok_push<P: LocalInv>(s: P::State, gs: Seq<CG<P>>, g: CG<P>, c: P::Consts)
    ensures path_ok::<P>(s, gs.push(g), c) == (path_ok::<P>(s, gs, c) && group_holds::<P>(fold_groups::<P>(s, gs), g, c)),
{
    assert(gs.push(g).drop_last() =~= gs);
}

/// A path splits: the first part is a path, and the rest is a path from where it ends.
pub proof fn lemma_path_ok_concat<P: LocalInv>(s: P::State, xs: Seq<CG<P>>, ys: Seq<CG<P>>, c: P::Consts)
    ensures path_ok::<P>(s, xs + ys, c) == (path_ok::<P>(s, xs, c) && path_ok::<P>(fold_groups::<P>(s, xs), ys, c)),
    decreases ys.len(),
{
    if ys.len() == 0 {
        assert(xs + ys =~= xs);
    } else {
        let yd = ys.drop_last();
        lemma_path_ok_concat::<P>(s, xs, yd, c);
        assert((xs + ys).drop_last() =~= xs + yd);
        assert((xs + ys).last() == ys.last());
        lemma_fold_groups_concat::<P>(s, xs, yd);
    }
}

/// Where a fresh ticket is inserted: the number of groups below it (its index in the
/// sorted list), following `insert_sorted`'s own recursion.
pub open spec fn pos<P: LogProtocol>(gs: Seq<CG<P>>, t: Ticket) -> int
    decreases gs.len(),
{
    if gs.len() == 0 { 0 } else if gs.last().t < t { gs.len() as int } else { pos::<P>(gs.drop_last(), t) }
}

pub open spec fn below<P: LogProtocol>(gs: Seq<CG<P>>, t: Ticket) -> Seq<CG<P>> { gs.take(pos::<P>(gs, t)) }

pub open spec fn above<P: LogProtocol>(gs: Seq<CG<P>>, t: Ticket) -> Seq<CG<P>> { gs.skip(pos::<P>(gs, t)) }

pub proof fn lemma_pos_range<P: LogProtocol>(gs: Seq<CG<P>>, t: Ticket)
    ensures 0 <= pos::<P>(gs, t) <= gs.len(), gs == below::<P>(gs, t) + above::<P>(gs, t),
    decreases gs.len(),
{
    if gs.len() > 0 { lemma_pos_range::<P>(gs.drop_last(), t); }
    assert(gs =~= gs.take(pos::<P>(gs, t)) + gs.skip(pos::<P>(gs, t)));
}

/// Insertion is "below, the group, above", for any list.
pub proof fn lemma_insert_sorted_is_split<P: LogProtocol>(gs: Seq<CG<P>>, g: CG<P>)
    ensures
        insert_sorted::<P>(gs, g) == below::<P>(gs, g.t) + seq![g] + above::<P>(gs, g.t),
        insert_sorted::<P>(gs, g).len() == gs.len() + 1,
    decreases gs.len(),
{
    let t = g.t;
    lemma_pos_range::<P>(gs, t);
    if gs.len() == 0 {
        assert(below::<P>(gs, t) =~= Seq::<CG<P>>::empty());
        assert(above::<P>(gs, t) =~= Seq::<CG<P>>::empty());
        assert(insert_sorted::<P>(gs, g) =~= below::<P>(gs, t) + seq![g] + above::<P>(gs, t));
    } else if gs.last().t < t {
        assert(below::<P>(gs, t) =~= gs);
        assert(above::<P>(gs, t) =~= Seq::<CG<P>>::empty());
        assert(insert_sorted::<P>(gs, g) =~= below::<P>(gs, t) + seq![g] + above::<P>(gs, t));
    } else {
        let d = gs.drop_last();
        lemma_insert_sorted_is_split::<P>(d, g);
        lemma_pos_range::<P>(d, t);
        let p = pos::<P>(d, t);
        assert(pos::<P>(gs, t) == p);
        assert(below::<P>(gs, t) =~= below::<P>(d, t));
        assert(above::<P>(gs, t) =~= above::<P>(d, t).push(gs.last()));
        assert(insert_sorted::<P>(gs, g) =~= below::<P>(gs, t) + seq![g] + above::<P>(gs, t));
    }
}

/// In a sorted list without `t`, the groups below `t` have smaller tickets and the
/// groups above have larger ones.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn lemma_split_tickets<P: LogProtocol>(gs: Seq<CG<P>>, t: Ticket)
    requires sorted::<P>(gs), !has_ticket::<P>(gs, t),
    ensures
        forall|k: int| 0 <= k < pos::<P>(gs, t) ==> (#[trigger] gs[k]).t < t,
        forall|k: int| pos::<P>(gs, t) <= k < gs.len() ==> (#[trigger] gs[k]).t > t,
    decreases gs.len(),
{
    lemma_pos_range::<P>(gs, t);
    if gs.len() > 0 {
        let d = gs.drop_last();
        let n = gs.len() - 1;
        assert(gs[n] == gs.last());
        assert(gs.last().t != t);
        if gs.last().t < t {
            assert forall|k: int| 0 <= k < pos::<P>(gs, t) implies (#[trigger] gs[k]).t < t by {
                if k < n { assert(gs[k].t < gs[n].t); }
            }
        } else {
            assert forall|i: int, j: int| 0 <= i < j < d.len() implies (#[trigger] d[i]).t < (#[trigger] d[j]).t by {
                assert(d[i] == gs[i]); assert(d[j] == gs[j]);
            }
            assert(!has_ticket::<P>(d, t)) by {
                if has_ticket::<P>(d, t) {
                    let k = choose|k: int| 0 <= k < d.len() && (#[trigger] d[k]).t == t;
                    assert(gs[k] == d[k]);
                }
            }
            lemma_split_tickets::<P>(d, t);
            assert(pos::<P>(gs, t) == pos::<P>(d, t));
            assert forall|k: int| 0 <= k < pos::<P>(gs, t) implies (#[trigger] gs[k]).t < t by { assert(gs[k] == d[k]); }
            assert forall|k: int| pos::<P>(gs, t) <= k < gs.len() implies (#[trigger] gs[k]).t > t by {
                if k < n { assert(gs[k] == d[k]); }
            }
        }
    }
}

/// Inserting a fresh ticket into a sorted list keeps it sorted.
#[verifier::rlimit(60)]
#[verifier::spinoff_prover]
pub proof fn lemma_insert_sorted_sorted<P: LogProtocol>(gs: Seq<CG<P>>, g: CG<P>)
    requires sorted::<P>(gs), !has_ticket::<P>(gs, g.t),
    ensures sorted::<P>(insert_sorted::<P>(gs, g)),
{
    let t = g.t;
    let p = pos::<P>(gs, t);
    lemma_pos_range::<P>(gs, t);
    lemma_insert_sorted_is_split::<P>(gs, g);
    lemma_split_tickets::<P>(gs, t);
    let r = insert_sorted::<P>(gs, g);
    assert forall|i: int, j: int| 0 <= i < j < r.len() implies (#[trigger] r[i]).t < (#[trigger] r[j]).t by {
        if i < p { assert(r[i] == gs[i]); } else if i == p { assert(r[i] == g); } else { assert(r[i] == gs[i - 1]); }
        if j < p { assert(r[j] == gs[j]); } else if j == p { assert(r[j] == g); } else { assert(r[j] == gs[j - 1]); }
    }
}

/// What a closer proves instead of the whole path: the groups below the ticket are
/// a path already; the new group holds where it lands; the groups above hold from
/// their shifted pre-states.
pub proof fn lemma_path_ok_insert<P: LocalInv>(s: P::State, gs: Seq<CG<P>>, g: CG<P>, c: P::Consts)
    requires
        path_ok::<P>(s, gs, c),
        group_holds::<P>(fold_groups::<P>(s, below::<P>(gs, g.t)), g, c),
        path_ok::<P>(fold_groups::<P>(s, below::<P>(gs, g.t) + seq![g]), above::<P>(gs, g.t), c),
    ensures path_ok::<P>(s, insert_sorted::<P>(gs, g), c),
{
    lemma_insert_sorted_is_split::<P>(gs, g);
    lemma_pos_range::<P>(gs, g.t);
    let lo = below::<P>(gs, g.t);
    let hi = above::<P>(gs, g.t);
    lemma_path_ok_concat::<P>(s, lo, hi, c);
    assert(path_ok::<P>(s, lo, c));
    lemma_path_ok_push::<P>(s, lo, g, c);
    assert(lo + seq![g] =~= lo.push(g));
    assert(path_ok::<P>(s, lo + seq![g], c));
    lemma_path_ok_concat::<P>(s, lo + seq![g], hi, c);
}

/// Nothing above: the insertion is an append and nothing is re-validated.
pub proof fn lemma_path_ok_append<P: LocalInv>(s: P::State, gs: Seq<CG<P>>, g: CG<P>, c: P::Consts)
    requires
        sorted::<P>(gs), forall|k: int| 0 <= k < gs.len() ==> (#[trigger] gs[k]).t < g.t,
        path_ok::<P>(s, gs, c),
        group_holds::<P>(fold_groups::<P>(s, gs), g, c),
    ensures
        insert_sorted::<P>(gs, g) == gs.push(g),
        path_ok::<P>(s, insert_sorted::<P>(gs, g), c),
        fold_groups::<P>(s, insert_sorted::<P>(gs, g)) == replay_from::<P>(fold_groups::<P>(s, gs), g.group),
{
    if gs.len() > 0 { assert(gs[gs.len() - 1].t < g.t); }
    assert(insert_sorted::<P>(gs, g) == gs.push(g));
    lemma_path_ok_push::<P>(s, gs, g, c);
    lemma_fold_groups_push::<P>(s, gs, g);
}

// ---------------------------------------------------------------
// Pushing records under log_refines
// ---------------------------------------------------------------

/// An effect changes nothing certified; the raw replay and sends grow by it; the
/// accounting follows it.
pub proof fn lemma_log_refines_push_eff<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, e: Entry<P>, c: P::Consts)
    requires log_refines_from::<P>(s0, h, c), pendable::<P>(e) ==> P::enabled(raw_replay_from::<P>(s0, h), e),
    ensures log_refines_from::<P>(s0, h.push(Rec::Eff(e)), c),
        raw_replay_from::<P>(s0, h.push(Rec::Eff(e))) == match e {
            Entry::Set(f, v) => P::apply(raw_replay_from::<P>(s0, h), f, v),
            _ => raw_replay_from::<P>(s0, h),
        },
        raw_sends::<P>(h.push(Rec::Eff(e))) == match e {
            Entry::Send(_, m) => raw_sends::<P>(h).push(m),
            _ => raw_sends::<P>(h),
        },
        cert_groups::<P>(h.push(Rec::Eff(e))) == cert_groups::<P>(h),
        certified_from::<P>(s0, h.push(Rec::Eff(e))) == certified_from::<P>(s0, h),
        pending::<P>(h.push(Rec::Eff(e))) == if pendable::<P>(e) { pending::<P>(h).push(h.len() as int) } else { pending::<P>(h) },
{
    let h1 = h.push(Rec::Eff(e));
    assert(h1.drop_last() =~= h);
    lemma_effs_push::<P>(h, Rec::Eff(e));
    lemma_replay_from_push::<P>(s0, effs::<P>(h), e);
    crate::protocol::ghost_log_bind::lemma_sends_of_push::<P>(effs::<P>(h), e);
    lemma_cert_groups_push::<P>(h, Rec::Eff(e));
    lemma_pending_range::<P>(h);
    lemma_select_extension::<P>(h, Rec::Eff(e), pending::<P>(h));
    let s = certified_from::<P>(s0, h);
    let rest = select::<P>(h, pending::<P>(h));
    if pendable::<P>(e) {
        assert(at::<P>(h1, h.len() as int) == e);
        lemma_select_push::<P>(h1, pending::<P>(h), h.len() as int);
        assert(select::<P>(h1, pending::<P>(h1)) == rest.push(e));
        lemma_replay_from_push::<P>(s, rest, e);
        lemma_valid_from_push::<P>(s, rest, e);
    } else {
        assert(select::<P>(h1, pending::<P>(h1)) == rest);
        assert(!(e is Set));
    }
}

/// A `Close` that owes `close_ok` keeps `log_refines`; the raw replay and sends do not move.
pub proof fn lemma_log_refines_push_close<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, label: P::Label, ids: Seq<int>, t: Ticket, c: P::Consts)
    requires log_refines_from::<P>(s0, h, c), close_ok::<P>(s0, h, label, ids, t, c),
    ensures log_refines_from::<P>(s0, h.push(Rec::Close(label, ids, t)), c),
        raw_replay_from::<P>(s0, h.push(Rec::Close(label, ids, t))) == raw_replay_from::<P>(s0, h),
        raw_sends::<P>(h.push(Rec::Close(label, ids, t))) == raw_sends::<P>(h),
        cert_groups::<P>(h.push(Rec::Close(label, ids, t))) == insert_sorted::<P>(cert_groups::<P>(h), CG { t, label, group: select::<P>(h, ids) }),
        pending::<P>(h.push(Rec::Close(label, ids, t))) == remove(pending::<P>(h), ids),
{
    broadcast use crate::protocol::ghost_log_tickets_split::lemma_path_ok_is; // path_ok = shapes_ok && legal_path
    let r = Rec::Close(label, ids, t);
    let h1 = h.push(r);
    assert(h1.drop_last() =~= h);
    lemma_effs_push::<P>(h, r);
    lemma_cert_groups_push::<P>(h, r);
    let g = CG { t, label, group: select::<P>(h, ids) };
    lemma_insert_sorted_sorted::<P>(cert_groups::<P>(h), g);
    let rest_ids = remove(pending::<P>(h), ids);
    lemma_pending_range::<P>(h);
    lemma_remove_members(pending::<P>(h), ids);
    assert forall|i: int| rest_ids.contains(i) implies 0 <= i < h.len() by { assert(pending::<P>(h).contains(i)); }
    lemma_select_extension::<P>(h, r, rest_ids);
}

// ---------------------------------------------------------------
// The entry theorem: the certified states form a behavior
// ---------------------------------------------------------------

pub proof fn lemma_cert_trace_basic<P: LogProtocol>(s: P::State, gs: Seq<CG<P>>)
    ensures cert_trace::<P>(s, gs).len() == gs.len() + 1, cert_trace::<P>(s, gs)[0] == s,
        cert_trace::<P>(s, gs).last() == fold_groups::<P>(s, gs),
        forall|k: int| 0 <= k <= gs.len() ==> #[trigger] cert_trace::<P>(s, gs)[k] == fold_groups::<P>(s, gs.take(k)),
    decreases gs.len(),
{
    if gs.len() == 0 {
        assert(gs.take(0) =~= gs);
    } else {
        let d = gs.drop_last();
        lemma_cert_trace_basic::<P>(s, d);
        assert forall|k: int| 0 <= k <= gs.len() implies #[trigger] cert_trace::<P>(s, gs)[k] == fold_groups::<P>(s, gs.take(k)) by {
            if k < gs.len() { assert(gs.take(k) =~= d.take(k)); } else { assert(gs.take(k) =~= gs); }
        }
    }
}

/// Every certified state follows its predecessor by one step of the specification.
pub proof fn theorem_path_behavior<P: LocalInv>(s0: P::State, gs: Seq<CG<P>>, c: P::Consts)
    requires path_ok::<P>(s0, gs, c), P::init_ok(s0, c),
    ensures is_behavior::<P>(cert_trace::<P>(s0, gs), c),
    decreases gs.len(),
{
    lemma_cert_trace_basic::<P>(s0, gs);
    if gs.len() > 0 {
        let d = gs.drop_last();
        theorem_path_behavior::<P>(s0, d, c);
        lemma_cert_trace_basic::<P>(s0, d);
        let tr = cert_trace::<P>(s0, d);
        let tr2 = cert_trace::<P>(s0, gs);
        let g = gs.last();
        let s = fold_groups::<P>(s0, d);
        P::lemma_action_next(g.label, s, replay_from::<P>(s, g.group), c, sends_of::<P>(g.group));
        assert(tr2 == tr.push(fold_groups::<P>(s0, gs)));
        assert forall|i: int| 0 <= i < tr2.len() - 1 implies P::next(#[trigger] tr2[i], tr2[i + 1], c) by {
            if i < tr.len() - 1 { assert(tr2[i] == tr[i]); assert(tr2[i + 1] == tr[i + 1]); }
            else { assert(tr2[i] == tr.last()); }
        }
    }
}

pub proof fn theorem_tickets_refines_from<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, c: P::Consts)
    requires log_refines_from::<P>(s0, h, c), P::init_ok(s0, c),
    ensures is_behavior::<P>(cert_trace::<P>(s0, cert_groups::<P>(h)), c),
{
    broadcast use crate::protocol::ghost_log_tickets_split::lemma_path_ok_is; // path_ok = shapes_ok && legal_path
    theorem_path_behavior::<P>(s0, cert_groups::<P>(h), c);
}

pub proof fn theorem_tickets_refines<P: LocalInv>(h: Seq<Rec<P>>, c: P::Consts)
    requires log_refines::<P>(h, c),
    ensures is_behavior::<P>(cert_trace::<P>(P::init(), cert_groups::<P>(h)), c),
{
    P::lemma_init_ok(c);
    theorem_tickets_refines_from::<P>(P::init(), h, c);
}

/// With nothing pending, the raw replay is the certified state.
pub proof fn lemma_complete_accounting<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, c: P::Consts)
    requires log_refines_from::<P>(s0, h, c), pending::<P>(h).len() == 0,
    ensures raw_replay_from::<P>(s0, h) == certified_from::<P>(s0, h),
{
    assert(select::<P>(h, pending::<P>(h)) =~= Seq::<Entry<P>>::empty());
}

pub proof fn lemma_log_refines_empty<P: LocalInv>(s0: P::State, c: P::Consts)
    ensures log_refines_from::<P>(s0, Seq::<Rec<P>>::empty(), c),
{
    assert(select::<P>(Seq::<Rec<P>>::empty(), pending::<P>(Seq::<Rec<P>>::empty())) =~= Seq::<Entry<P>>::empty());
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
    /// The new ticket is the old `next`: tickets are issued in opening order.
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
    /// pending positions; a retired ticket's positions are consumed; the certified
    /// groups are exactly the retired tickets.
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
        &&& forall|t: Ticket| has_ticket::<P>(cert_groups::<P>(h), t) <==> #[trigger] self.closed.contains(t)
    }
}

pub proof fn lemma_book_empty<P: LogProtocol>()
    ensures empty_book().wf::<P>(Seq::<Rec<P>>::empty()),
{
    assert forall|t: Ticket| has_ticket::<P>(cert_groups::<P>(Seq::<Rec<P>>::empty()), t) <==> #[trigger] empty_book().closed.contains(t) by {
        if has_ticket::<P>(cert_groups::<P>(Seq::<Rec<P>>::empty()), t) {
            let k = choose|k: int| 0 <= k < cert_groups::<P>(Seq::<Rec<P>>::empty()).len() && (#[trigger] cert_groups::<P>(Seq::<Rec<P>>::empty())[k]).t == t;
            assert(false);
        }
    }
}

pub proof fn lemma_book_begin<P: LogProtocol>(h: Seq<Rec<P>>, b: Book)
    requires b.wf::<P>(h),
    ensures b.begin().wf::<P>(h), b.begin().open(b.next),
        b.begin().ids(b.next) == Seq::<int>::empty(),
        b.begin().next == b.next + 1, b.begin().closed == b.closed,
        forall|t: Ticket| #![auto] t < b.next ==> b.begin().ids(t) == b.ids(t) && b.begin().open(t) == b.open(t),
        !has_ticket::<P>(cert_groups::<P>(h), b.next),
        forall|k: int| 0 <= k < cert_groups::<P>(h).len() ==> (#[trigger] cert_groups::<P>(h)[k]).t < b.next,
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
    assert forall|k: int| 0 <= k < cert_groups::<P>(h).len() implies (#[trigger] cert_groups::<P>(h)[k]).t < b.next by {
        let t = cert_groups::<P>(h)[k].t;
        assert(has_ticket::<P>(cert_groups::<P>(h), t));
        assert(b.closed.contains(t));
    }
    if has_ticket::<P>(cert_groups::<P>(h), b.next) { assert(b.closed.contains(b.next)); assert(false); }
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
    lemma_cert_groups_push::<P>(h, Rec::Eff(e));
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
    lemma_cert_groups_push::<P>(h, Rec::Eff(e));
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
    requires b.wf::<P>(h), b.open(t), close_ok::<P>(s0, h, label, b.ids(t), t, c),
    ensures b.retire(t).wf::<P>(h.push(Rec::Close(label, b.ids(t), t))),
        !b.retire(t).open(t), b.retire(t).closed.contains(t),
        b.retire(t).groups == b.groups, b.retire(t).next == b.next,
        forall|u: Ticket| #![auto] u != t ==> b.retire(t).open(u) == b.open(u),
{
    let next = b.retire(t);
    let ids = b.ids(t);
    let r = Rec::Close(label, ids, t);
    let h1 = h.push(r);
    reveal_with_fuel(pending, 2);
    assert(h1.drop_last() =~= h);
    assert(pending::<P>(h1) == remove(pending::<P>(h), ids));
    lemma_remove_members(pending::<P>(h), ids);
    lemma_cert_groups_push::<P>(h, r);
    let g = CG { t, label, group: select::<P>(h, ids) };
    // sortedness of the current groups: from the ledger they are the retired tickets; sortedness itself is log_refines's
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
    // the certified groups after the close are the retired tickets after it
    assert forall|u: Ticket| has_ticket::<P>(cert_groups::<P>(h1), u) <==> #[trigger] next.closed.contains(u) by {
        lemma_insert_sorted_has::<P>(cert_groups::<P>(h), g, u);
    }
}

/// Membership in the inserted list, without sortedness.
pub proof fn lemma_insert_sorted_has<P: LogProtocol>(gs: Seq<CG<P>>, g: CG<P>, u: Ticket)
    ensures has_ticket::<P>(insert_sorted::<P>(gs, g), u) <==> has_ticket::<P>(gs, u) || u == g.t,
    decreases gs.len(),
{
    let r = insert_sorted::<P>(gs, g);
    if gs.len() == 0 {
        if u == g.t { assert(r[0].t == u); }
        if has_ticket::<P>(r, u) {
            let k = choose|k: int| 0 <= k < r.len() && (#[trigger] r[k]).t == u;
            assert(k == 0);
        }
    } else if gs.last().t < g.t {
        assert(r == gs.push(g));
        if u == g.t { assert(r[gs.len() as int].t == u); }
        if has_ticket::<P>(gs, u) {
            let k = choose|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).t == u;
            assert(r[k] == gs[k]);
        }
        if has_ticket::<P>(r, u) {
            let k = choose|k: int| 0 <= k < r.len() && (#[trigger] r[k]).t == u;
            if k < gs.len() { assert(gs[k] == r[k]); }
        }
    } else {
        let d = gs.drop_last();
        let rd = insert_sorted::<P>(d, g);
        lemma_insert_sorted_has::<P>(d, g, u);
        assert(r == rd.push(gs.last()));
        assert(gs =~= d.push(gs.last()));
        if has_ticket::<P>(r, u) {
            let k = choose|k: int| 0 <= k < r.len() && (#[trigger] r[k]).t == u;
            if k < rd.len() {
                assert(rd[k] == r[k]);
                if u != g.t {
                    let k2 = choose|k2: int| 0 <= k2 < d.len() && (#[trigger] d[k2]).t == u;
                    assert(gs[k2] == d[k2]);
                }
            } else { assert(gs[gs.len() - 1] == gs.last()); }
        }
        if has_ticket::<P>(gs, u) {
            let k = choose|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).t == u;
            if k < d.len() {
                assert(d[k] == gs[k]);
                let k2 = choose|k2: int| 0 <= k2 < rd.len() && (#[trigger] rd[k2]).t == u;
                assert(r[k2] == rd[k2]);
            } else { assert(r[rd.len() as int] == gs.last()); }
        }
        if u == g.t {
            let k2 = choose|k2: int| 0 <= k2 < rd.len() && (#[trigger] rd[k2]).t == u;
            assert(r[k2] == rd[k2]);
        }
    }
}

/// An open ticket's non-empty positions are a valid selection, and its ticket is fresh.
pub proof fn lemma_book_selection<P: LogProtocol>(h: Seq<Rec<P>>, b: Book, t: Ticket)
    requires b.wf::<P>(h), b.open(t), b.ids(t).len() > 0,
    ensures valid_selection::<P>(h, b.ids(t)), !has_ticket::<P>(cert_groups::<P>(h), t),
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
// The operations an implementation calls
// ---------------------------------------------------------------

/// Open a ticket: the next number; nothing recorded yet.
pub proof fn ticket_open<P: LocalInv>(h: Seq<Rec<P>>, b: Book) -> (b2: Book)
    requires b.wf::<P>(h),
    ensures b2 == b.begin(), b2.wf::<P>(h), b2.open(b.next), b2.ids(b.next) == Seq::<int>::empty(),
        !has_ticket::<P>(cert_groups::<P>(h), b.next),
        forall|k: int| 0 <= k < cert_groups::<P>(h).len() ==> (#[trigger] cert_groups::<P>(h)[k]).t < b.next,
{
    lemma_book_begin::<P>(h, b);
    b.begin()
}

/// Record one effect under an open ticket: the history grows by it, the ledger
/// notes its position, nothing certified changes.
pub proof fn ticket_record<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, t: Ticket, e: Entry<P>, c: P::Consts)
    -> (out: (Seq<Rec<P>>, Book))
    requires b.wf::<P>(h), b.open(t), pendable::<P>(e), log_refines_from::<P>(s0, h, c),
        P::enabled(raw_replay_from::<P>(s0, h), e),
    ensures
        out.0 == h.push(Rec::Eff(e)),
        out.1 == b.record(t, h.len() as int),
        out.1.wf::<P>(out.0), log_refines_from::<P>(s0, out.0, c),
        raw_replay_from::<P>(s0, out.0) == match e { Entry::Set(f, v) => P::apply(raw_replay_from::<P>(s0, h), f, v), _ => raw_replay_from::<P>(s0, h) },
        raw_sends::<P>(out.0) == match e { Entry::Send(_, m) => raw_sends::<P>(h).push(m), _ => raw_sends::<P>(h) },
        cert_groups::<P>(out.0) == cert_groups::<P>(h),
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
        cert_groups::<P>(out) == cert_groups::<P>(h),
        certified_from::<P>(s0, out) == certified_from::<P>(s0, h),
        pending::<P>(out) == pending::<P>(h),
{
    lemma_book_mark::<P>(h, b, e);
    lemma_log_refines_push_eff::<P>(s0, h, e, c);
    h.push(Rec::Eff(e))
}

/// Certify exactly the ticket's positions as one action, at the ticket's place in
/// the specification's order, and retire the ticket. The implementation establishes
/// `close_ok` for the positions the ledger holds (`lemma_path_ok_insert` and
/// `lemma_path_ok_append` reduce its path clause).
pub proof fn ticket_close<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, t: Ticket, label: P::Label, c: P::Consts)
    -> (out: (Seq<Rec<P>>, Book))
    requires b.wf::<P>(h), b.open(t), log_refines_from::<P>(s0, h, c), close_ok::<P>(s0, h, label, b.ids(t), t, c),
    ensures
        out.0 == h.push(Rec::Close(label, b.ids(t), t)),
        out.1 == b.retire(t),
        out.1.wf::<P>(out.0), log_refines_from::<P>(s0, out.0, c),
        !out.1.open(t),
        raw_replay_from::<P>(s0, out.0) == raw_replay_from::<P>(s0, h),
        raw_sends::<P>(out.0) == raw_sends::<P>(h),
        cert_groups::<P>(out.0) == insert_sorted::<P>(cert_groups::<P>(h), CG { t, label, group: select::<P>(h, b.ids(t)) }),
        pending::<P>(out.0) == remove(pending::<P>(h), b.ids(t)),
{
    lemma_book_retire::<P>(s0, h, b, t, label, c);
    lemma_log_refines_push_close::<P>(s0, h, label, b.ids(t), t, c);
    (h.push(Rec::Close(label, b.ids(t), t)), b.retire(t))
}

// ---------------------------------------------------------------
// A whole group at once: open, record every entry, close (the sequential case)
// ---------------------------------------------------------------

/// The positions `h.len() .. h.len() + n`.
pub open spec fn range_ids(lo: int, n: int) -> Seq<int>
    decreases n,
{
    if n <= 0 { Seq::empty() } else { range_ids(lo, n - 1).push(lo + n - 1) }
}

/// The effects `es` as records.
pub open spec fn effs_of<P: LogProtocol>(es: Seq<Entry<P>>) -> Seq<Rec<P>>
    decreases es.len(),
{
    if es.len() == 0 { Seq::empty() } else { effs_of::<P>(es.drop_last()).push(Rec::Eff(es.last())) }
}

/// Record the entries `es` under the open ticket `t`, one after another.
pub proof fn lemma_record_all<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, t: Ticket, es: Seq<Entry<P>>, c: P::Consts)
    requires
        b.wf::<P>(h), b.open(t), log_refines_from::<P>(s0, h, c),
        forall|k: int| 0 <= k < es.len() ==> pendable::<P>(#[trigger] es[k]),
        forall|s: P::State, e: Entry<P>| #[trigger] P::enabled(s, e),
    ensures ({
        let h2 = h + effs_of::<P>(es);
        let b2 = Book { groups: b.groups.insert(t, b.ids(t) + range_ids(h.len() as int, es.len() as int)), ..b };
        &&& h2.len() == h.len() + es.len()
        &&& b2.wf::<P>(h2) && b2.open(t) && log_refines_from::<P>(s0, h2, c)
        &&& b2.next == b.next && b2.closed == b.closed
        &&& forall|u: Ticket| #![auto] u < b.next && u != t ==> b2.ids(u) == b.ids(u)
        &&& raw_replay_from::<P>(s0, h2) == replay_from::<P>(raw_replay_from::<P>(s0, h), es)
        &&& raw_sends::<P>(h2) == raw_sends::<P>(h) + sends_of::<P>(es)
        &&& cert_groups::<P>(h2) == cert_groups::<P>(h)
        &&& pending::<P>(h2) == pending::<P>(h) + range_ids(h.len() as int, es.len() as int)
        &&& select::<P>(h2, range_ids(h.len() as int, es.len() as int)) == es
        &&& forall|k: int| 0 <= k < h.len() ==> #[trigger] h2[k] == h[k]
    }),
    decreases es.len(),
{
    if es.len() == 0 {
        assert(h + effs_of::<P>(es) =~= h);
        assert(b.ids(t) + range_ids(h.len() as int, 0) =~= b.ids(t));
        assert(b.groups.insert(t, b.ids(t)) =~= b.groups);
        assert(raw_sends::<P>(h) + sends_of::<P>(es) =~= raw_sends::<P>(h));
        assert(pending::<P>(h) + range_ids(h.len() as int, 0) =~= pending::<P>(h));
        assert(select::<P>(h, range_ids(h.len() as int, 0)) =~= es);
    } else {
        let d = es.drop_last();
        let e = es.last();
        assert forall|k: int| 0 <= k < d.len() implies pendable::<P>(#[trigger] d[k]) by { assert(d[k] == es[k]); }
        lemma_record_all::<P>(s0, h, b, t, d, c);
        let hd = h + effs_of::<P>(d);
        let bd = Book { groups: b.groups.insert(t, b.ids(t) + range_ids(h.len() as int, d.len() as int)), ..b };
        assert(pendable::<P>(e));
        let (h2, b2) = ticket_record::<P>(s0, hd, bd, t, e, c);
        assert(effs_of::<P>(es) =~= effs_of::<P>(d).push(Rec::Eff(e)));
        assert(h + effs_of::<P>(es) =~= hd.push(Rec::Eff(e)));
        assert(h2 == h + effs_of::<P>(es));
        let n = es.len() as int;
        assert(range_ids(h.len() as int, n) =~= range_ids(h.len() as int, n - 1).push(hd.len() as int));
        assert(b.ids(t) + range_ids(h.len() as int, n) =~= (b.ids(t) + range_ids(h.len() as int, n - 1)).push(hd.len() as int));
        assert(b2.groups =~= b.groups.insert(t, b.ids(t) + range_ids(h.len() as int, n)));
        lemma_replay_from_push::<P>(raw_replay_from::<P>(s0, h), d, e);
        assert(es =~= d.push(e));
        crate::protocol::ghost_log_bind::lemma_sends_of_push::<P>(d, e);
        if e is Send {
            let m = e->Send_1;
            assert(sends_of::<P>(es) == sends_of::<P>(d).push(m));
            assert(raw_sends::<P>(h2) == raw_sends::<P>(hd).push(m));
            assert(raw_sends::<P>(h) + sends_of::<P>(es) =~= (raw_sends::<P>(h) + sends_of::<P>(d)).push(m));
        } else {
            assert(sends_of::<P>(es) == sends_of::<P>(d));
            assert(raw_sends::<P>(h2) == raw_sends::<P>(hd));
        }
        assert(pending::<P>(h2) =~= pending::<P>(h) + range_ids(h.len() as int, n));
        // the selection of the new positions reads es
        lemma_pending_range::<P>(hd);
        assert forall|i: int| #[trigger] range_ids(h.len() as int, n - 1).contains(i) implies 0 <= i < hd.len() by { lemma_range_ids_members(h.len() as int, n - 1, i); }
        lemma_select_extension::<P>(hd, Rec::Eff(e), range_ids(h.len() as int, n - 1));
        lemma_select_push::<P>(h2, range_ids(h.len() as int, n - 1), hd.len() as int);
        assert(at::<P>(h2, hd.len() as int) == e);
        assert(select::<P>(h2, range_ids(h.len() as int, n)) =~= es);
        assert forall|k: int| 0 <= k < h.len() implies #[trigger] h2[k] == h[k] by { assert(h2[k] == hd[k]); }
    }
}

pub proof fn lemma_range_ids_members(lo: int, n: int, i: int)
    ensures range_ids(lo, n).contains(i) <==> lo <= i < lo + n,
        range_ids(lo, n).len() == (if n <= 0 { 0 } else { n }),
    decreases n,
{
    if n > 0 {
        lemma_range_ids_members(lo, n - 1, i);
        let r = range_ids(lo, n);
        assert(r == range_ids(lo, n - 1).push(lo + n - 1));
        if r.contains(i) {
            let k = choose|k: int| #![trigger r[k]] 0 <= k < r.len() && r[k] == i;
            if k < r.len() - 1 { assert(range_ids(lo, n - 1).contains(i)); }
        }
        if lo <= i < lo + n - 1 {
            let k = choose|k: int| #![trigger range_ids(lo, n - 1)[k]] 0 <= k < range_ids(lo, n - 1).len() && range_ids(lo, n - 1)[k] == i;
            assert(r[k] == i);
        }
        if i == lo + n - 1 { assert(r[r.len() - 1] == i); }
    } else {
        if range_ids(lo, n).contains(i) { assert(range_ids(lo, n).len() == 0); }
    }
}

pub proof fn lemma_range_ids_unique(lo: int, n: int)
    ensures range_ids(lo, n).no_duplicates(),
    decreases n,
{
    if n > 0 {
        lemma_range_ids_unique(lo, n - 1);
        lemma_range_ids_members(lo, n - 1, lo + n - 1);
        lemma_push_unique(range_ids(lo, n - 1), lo + n - 1);
    }
}

/// A whole group as one fresh ticket, opened, recorded and closed at once, on a history with
/// nothing pending: the sequential case. The caller owes the group's shape and its action from the
/// certified state, which is the raw state here.
pub proof fn ticket_group<P: LocalInv>(s0: P::State, h: Seq<Rec<P>>, b: Book, es: Seq<Entry<P>>, label: P::Label, c: P::Consts)
    -> (out: (Seq<Rec<P>>, Book))
    requires
        b.wf::<P>(h), log_refines_from::<P>(s0, h, c), pending::<P>(h).len() == 0,
        es.len() > 0, group_shape_ok::<P>(label, es),
        P::action_holds(label, raw_replay_from::<P>(s0, h), replay_from::<P>(raw_replay_from::<P>(s0, h), es), c, sends_of::<P>(es)),
        forall|s: P::State, e: Entry<P>| #[trigger] P::enabled(s, e),
    ensures ({
        let t = b.next;
        let ids = range_ids(h.len() as int, es.len() as int);
        let g = CG { t, label, group: es };
        &&& out.0 == h + effs_of::<P>(es) + seq![Rec::<P>::Close(label, ids, t)]
        &&& out.1 == (Book { next: b.next + 1, groups: b.groups.insert(t, ids), closed: b.closed.insert(t) })
        &&& out.1.wf::<P>(out.0) && log_refines_from::<P>(s0, out.0, c)
        &&& out.1.next == b.next + 1 && out.1.closed == b.closed.insert(t)
        &&& pending::<P>(out.0).len() == 0
        &&& cert_groups::<P>(out.0) == cert_groups::<P>(h).push(g)
        &&& certified_from::<P>(s0, out.0) == replay_from::<P>(raw_replay_from::<P>(s0, h), es)
        &&& raw_replay_from::<P>(s0, out.0) == replay_from::<P>(raw_replay_from::<P>(s0, h), es)
        &&& raw_sends::<P>(out.0) == raw_sends::<P>(h) + sends_of::<P>(es)
        &&& forall|k: int| 0 <= k < h.len() ==> #[trigger] out.0[k] == h[k]
    }),
{
    broadcast use crate::protocol::ghost_log_tickets_split::lemma_path_ok_is; // path_ok = shapes_ok && legal_path
    let t = b.next;
    let n = es.len() as int;
    let ids = range_ids(h.len() as int, n);
    let b1 = ticket_open::<P>(h, b);
    assert(b1.ids(t) =~= Seq::<int>::empty());
    assert forall|k: int| 0 <= k < es.len() implies pendable::<P>(#[trigger] es[k]) by {}
    lemma_record_all::<P>(s0, h, b1, t, es, c);
    let h2 = h + effs_of::<P>(es);
    let b2 = Book { groups: b1.groups.insert(t, b1.ids(t) + ids), ..b1 };
    assert(b2.ids(t) =~= ids);
    assert(pending::<P>(h2) =~= ids);
    let gs = cert_groups::<P>(h);
    let g = CG { t, label, group: es };
    // the raw state is the certified state: nothing was pending
    assert(select::<P>(h, pending::<P>(h)) =~= Seq::<Entry<P>>::empty());
    assert(raw_replay_from::<P>(s0, h) == fold_groups::<P>(s0, gs));
    // close_ok
    lemma_range_ids_unique(h.len() as int, n);
    assert(valid_selection::<P>(h2, ids)) by {
        assert forall|k: int| 0 <= k < ids.len() implies pending::<P>(h2).contains(#[trigger] ids[k]) by { assert(ids.contains(ids[k])); }
    }
    assert(group_holds::<P>(fold_groups::<P>(s0, gs), g, c));
    lemma_path_ok_append::<P>(s0, gs, g, c);
    let rest_ids = remove(pending::<P>(h2), ids);
    lemma_remove_members(pending::<P>(h2), ids);
    assert(rest_ids =~= Seq::<int>::empty()) by {
        if rest_ids.len() > 0 { assert(rest_ids.contains(rest_ids[0])); assert(ids.contains(rest_ids[0])); }
    }
    assert(select::<P>(h2, rest_ids) =~= Seq::<Entry<P>>::empty());
    assert(close_ok::<P>(s0, h2, label, ids, t, c));
    let (h3, b3) = ticket_close::<P>(s0, h2, b2, t, label, c);
    assert(h3 =~= h + effs_of::<P>(es) + seq![Rec::<P>::Close(label, ids, t)]);
    assert(pending::<P>(h3) =~= Seq::<int>::empty());
    assert(b3.closed =~= b.closed.insert(t));
    assert(b3.groups =~= b.groups.insert(t, ids));
    assert(b3 == Book { next: b.next + 1, groups: b.groups.insert(t, ids), closed: b.closed.insert(t) });
    assert forall|k: int| 0 <= k < h.len() implies #[trigger] h3[k] == h[k] by { assert(h3[k] == h2[k]); }
    (h3, b3)
}

} // verus!
