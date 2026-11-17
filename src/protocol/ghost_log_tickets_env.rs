//! [T-env] One open action, with the environment's stutters between its effects: a discipline over the ticket
//! library (`ghost_log_tickets`) for a node whose own action is spread over several critical sections while
//! another thread's writes, which the specification does not see, fall between them (Qdrant's consensus thread and
//! a partial snapshot recovery; docs/ghost-log/qdrant/roadmap.md §11).
//!
//! The node's action is a ticket (`th_begin`, `th_eff`, `th_close`). An environment write is a ticket of its own
//! (`th_env`): opened, recorded as a `Tick`, and closed at once as the protocol's environment action, a stutter.
//! When the node's action closes, the tickets opened after it are the environment's, already closed: the library
//! inserts the action's group at its ticket's place, ahead of them, and asks that they hold again from the states
//! after it. They are stutters, so they hold from any state. This is the interleaving the ticket library was built
//! for, in its simplest shape: the groups re-validated are all stutters.
//!
//! `TH` is the ticket history with its ledger and what the discipline tracks of the open action; `th_ok` is the
//! invariant every operation keeps. With no action open, the raw replay is the certified state
//! (`lemma_th_idle`), and the certified states form a behavior of the specification
//! (`ghost_log_tickets::theorem_tickets_refines_from`).
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay_from, valid_from, is_opener, is_close, is_mark};
use crate::protocol::ghost_log_local::LocalInv;
use crate::protocol::ghost_log_bind::{sends_of, lemma_sends_of_push};
use crate::protocol::ghost_log_tickets::*;

verus! {

/// A protocol with an environment action: a stutter, opened by a tick. Its local conditions are total.
pub trait EnvStutter: LocalInv {
    /// The label of the environment's action.
    spec fn env_label() -> Self::Label;

    /// The environment's action holds from every state and leaves it, with no message; a tick opens it; every
    /// entry is enabled everywhere.
    proof fn lemma_env(s: Self::State, c: Self::Consts)
        ensures
            Self::action_holds(Self::env_label(), s, s, c, Seq::<Self::Msg>::empty()),
            Self::label_compatible(Self::env_label(), Some(Entry::<Self>::Tick)),
            forall|s2: Self::State, e: Entry<Self>| #[trigger] Self::enabled(s2, e);
}

/// The ticket history, its ledger, and the open action: its ticket, the certified state it starts from, and its
/// records so far.
pub struct TH<P: LogProtocol> {
    pub h: Seq<Rec<P>>,
    pub book: Book,
    pub cur: Option<Ticket>,
    pub base: P::State,
    pub open: Seq<Entry<P>>,
}

/// A certified group of the environment: one tick, the environment's label.
pub open spec fn is_env<P: EnvStutter>(g: CG<P>) -> bool {
    g.label == P::env_label() && g.group == seq![Entry::<P>::Tick]
}

/// The open action's records have a segment's shape so far: a tick first, then effects that open nothing.
pub open spec fn open_shape<P: LogProtocol>(open: Seq<Entry<P>>) -> bool {
    &&& open.len() > 0
    &&& open[0] == Entry::<P>::Tick
    &&& forall|k: int| 1 <= k < open.len() ==> !is_opener::<P>(#[trigger] open[k])
    &&& forall|k: int| 0 <= k < open.len() ==> pendable::<P>(#[trigger] open[k])
}

/// THE INVARIANT of the discipline.
pub open spec fn th_ok<P: EnvStutter>(s0: P::State, th: TH<P>, c: P::Consts) -> bool {
    let gs = cert_groups::<P>(th.h);
    &&& log_refines_from::<P>(s0, th.h, c)
    &&& th.book.wf::<P>(th.h)
    &&& match th.cur {
        None => {
            &&& pending::<P>(th.h).len() == 0
            &&& forall|t: Ticket| t < th.book.next ==> #[trigger] th.book.closed.contains(t)
        },
        Some(t) => {
            &&& th.book.open(t)
            &&& forall|u: Ticket| u < th.book.next && u != t ==> #[trigger] th.book.closed.contains(u)
            // the pending records are the open action's
            &&& pending::<P>(th.h) == th.book.ids(t)
            &&& select::<P>(th.h, th.book.ids(t)) == th.open
            &&& open_shape::<P>(th.open)
            // the groups certified since it opened are the environment's
            &&& forall|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).t > t ==> is_env::<P>(gs[k])
            // it starts from the state the groups below it leave, and the raw replay is its records from there
            &&& fold_groups::<P>(s0, below::<P>(gs, t)) == th.base
            &&& raw_replay_from::<P>(s0, th.h) == replay_from::<P>(th.base, th.open)
        },
    }
}

// ---------------------------------------------------------------
// Small facts
// ---------------------------------------------------------------

/// Replaying one tick changes nothing and sends nothing.
proof fn lemma_tick<P: LogProtocol>(s: P::State)
    ensures replay_from::<P>(s, seq![Entry::<P>::Tick]) == s, sends_of::<P>(seq![Entry::<P>::Tick]) == Seq::<P::Msg>::empty(),
{
    let e = Seq::<Entry<P>>::empty();
    assert(seq![Entry::<P>::Tick] =~= e.push(Entry::<P>::Tick));
    lemma_replay_from_push::<P>(s, e, Entry::<P>::Tick);
    lemma_sends_of_push::<P>(e, Entry::<P>::Tick);
    assert(replay_from::<P>(s, e) == s);
    assert(sends_of::<P>(e) =~= Seq::<P::Msg>::empty());
}

/// Every entry sequence is valid where local conditions are total.
proof fn lemma_valid_total<P: EnvStutter>(s: P::State, es: Seq<Entry<P>>, c: P::Consts)
    ensures valid_from::<P>(s, es),
    decreases es.len(),
{
    P::lemma_env(s, c);
    if es.len() > 0 {
        lemma_valid_total::<P>(s, es.drop_last(), c);
    }
}

/// A run of the environment's groups is a legal path from any state, and leaves it.
proof fn lemma_env_path<P: EnvStutter>(s: P::State, gs: Seq<CG<P>>, c: P::Consts)
    requires forall|k: int| 0 <= k < gs.len() ==> is_env::<P>(#[trigger] gs[k]),
    ensures path_ok::<P>(s, gs, c), fold_groups::<P>(s, gs) == s,
    decreases gs.len(),
{
    if gs.len() > 0 {
        let d = gs.drop_last();
        assert forall|k: int| 0 <= k < d.len() implies is_env::<P>(#[trigger] d[k]) by { assert(d[k] == gs[k]); }
        lemma_env_path::<P>(s, d, c);
        let g = gs.last();
        assert(is_env::<P>(gs[gs.len() - 1]));
        lemma_tick::<P>(s);
        P::lemma_env(s, c);
        assert(group_shape_ok::<P>(g.label, g.group));
        assert(group_holds::<P>(s, g, c));
    }
}

/// Removing from a sequence a selection that holds all its members leaves nothing.
proof fn lemma_remove_all(xs: Seq<int>, sel: Seq<int>)
    requires forall|k: int| 0 <= k < xs.len() ==> sel.contains(#[trigger] xs[k]),
    ensures remove(xs, sel) == Seq::<int>::empty(),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let d = xs.drop_last();
        assert forall|k: int| 0 <= k < d.len() implies sel.contains(#[trigger] d[k]) by { assert(d[k] == xs[k]); }
        lemma_remove_all(d, sel);
        assert(sel.contains(xs[xs.len() - 1]));
    }
}

/// Removing a sequence from itself leaves nothing.
proof fn lemma_remove_self(xs: Seq<int>)
    ensures remove(xs, xs) == Seq::<int>::empty(),
{
    assert forall|k: int| 0 <= k < xs.len() implies xs.contains(#[trigger] xs[k]) by {}
    lemma_remove_all(xs, xs);
}

/// Removing the one element just pushed, which was not there before, leaves the sequence.
proof fn lemma_remove_last(xs: Seq<int>, p: int)
    requires !xs.contains(p),
    ensures remove(xs.push(p), seq![p]) == xs,
    decreases xs.len(),
{
    lemma_remove_keep(xs, p);
    assert(xs.push(p).drop_last() =~= xs);
    assert(seq![p].contains(p)) by { assert(seq![p][0] == p); }
}

/// Removing an element that is not there leaves the sequence.
proof fn lemma_remove_keep(xs: Seq<int>, p: int)
    requires !xs.contains(p),
    ensures remove(xs, seq![p]) == xs,
    decreases xs.len(),
{
    if xs.len() > 0 {
        let d = xs.drop_last();
        assert(!d.contains(p)) by { if d.contains(p) { let k = choose|k: int| 0 <= k < d.len() && d[k] == p; assert(xs[k] == p); } }
        lemma_remove_keep(d, p);
        assert(xs.last() != p) by { assert(xs[xs.len() - 1] == xs.last()); }
        assert(!seq![p].contains(xs.last())) by {
            if seq![p].contains(xs.last()) { let k = choose|k: int| 0 <= k < seq![p].len() && seq![p][k] == xs.last(); }
        }
        assert(xs =~= d.push(xs.last()));
    }
}

/// A group with a larger ticket appended does not move the place of a smaller ticket.
proof fn lemma_below_push<P: LogProtocol>(gs: Seq<CG<P>>, g: CG<P>, t: Ticket)
    requires g.t > t,
    ensures below::<P>(gs.push(g), t) == below::<P>(gs, t),
{
    assert(gs.push(g).drop_last() =~= gs);
    lemma_pos_range::<P>(gs, t);
    assert(pos::<P>(gs.push(g), t) == pos::<P>(gs, t));
    assert(below::<P>(gs.push(g), t) =~= below::<P>(gs, t));
}

/// With every certified ticket below `t`, everything is below `t`.
proof fn lemma_below_all<P: LogProtocol>(gs: Seq<CG<P>>, t: Ticket)
    requires forall|k: int| 0 <= k < gs.len() ==> (#[trigger] gs[k]).t < t,
    ensures below::<P>(gs, t) == gs,
{
    if gs.len() > 0 { assert(gs[gs.len() - 1].t < t); }
    assert(below::<P>(gs, t) =~= gs);
}

/// The positions a ledger holds for a ticket lie in the history.
proof fn lemma_ids_range<P: LogProtocol>(h: Seq<Rec<P>>, b: Book, t: Ticket)
    requires b.wf::<P>(h), t < b.next,
    ensures forall|i: int| b.ids(t).contains(i) ==> 0 <= i < h.len(),
{
}

// ---------------------------------------------------------------
// The operations
// ---------------------------------------------------------------

pub open spec fn th_new<P: LogProtocol>(s0: P::State) -> TH<P> {
    TH { h: Seq::empty(), book: empty_book(), cur: None, base: s0, open: Seq::empty() }
}

/// The empty history.
pub proof fn lemma_th_new<P: EnvStutter>(s0: P::State, c: P::Consts)
    ensures th_ok::<P>(s0, th_new::<P>(s0), c), raw_replay_from::<P>(s0, th_new::<P>(s0).h) == s0,
{
    lemma_log_refines_empty::<P>(s0, c);
    lemma_book_empty::<P>();
    assert(effs::<P>(Seq::<Rec<P>>::empty()) =~= Seq::<Entry<P>>::empty());
}

/// With no action open, the raw replay is the certified state.
pub proof fn lemma_th_idle<P: EnvStutter>(s0: P::State, th: TH<P>, c: P::Consts)
    requires th_ok::<P>(s0, th, c), th.cur is None,
    ensures raw_replay_from::<P>(s0, th.h) == certified_from::<P>(s0, th.h),
{
    lemma_complete_accounting::<P>(s0, th.h, c);
}

/// THE NODE'S ACTION BEGINS: a fresh ticket, opened by a tick. It starts from the raw state.
pub proof fn th_begin<P: EnvStutter>(s0: P::State, th: TH<P>, c: P::Consts) -> (r: TH<P>)
    requires th_ok::<P>(s0, th, c), th.cur is None,
    ensures
        th_ok::<P>(s0, r, c), r.cur is Some,
        r.base == raw_replay_from::<P>(s0, th.h),
        r.open == seq![Entry::<P>::Tick],
        raw_replay_from::<P>(s0, r.h) == raw_replay_from::<P>(s0, th.h),
        th.h.is_prefix_of(r.h),
{
    let h = th.h;
    let t = th.book.next;
    let gs = cert_groups::<P>(h);
    lemma_th_idle::<P>(s0, th, c);
    P::lemma_env(s0, c);
    let b1 = ticket_open::<P>(h, th.book);
    let (h1, b2) = ticket_record::<P>(s0, h, b1, t, Entry::<P>::Tick, c);
    let r = TH { h: h1, book: b2, cur: Some(t), base: raw_replay_from::<P>(s0, h), open: seq![Entry::<P>::Tick] };
    assert(pending::<P>(h) =~= Seq::<int>::empty());
    assert(b2.ids(t) =~= seq![h.len() as int]);
    assert(pending::<P>(h1) =~= b2.ids(t));
    // its one record
    assert(select::<P>(h1, b2.ids(t)) =~= seq![Entry::<P>::Tick]) by {
        let e = Seq::<int>::empty();
        assert(b2.ids(t) =~= e.push(h.len() as int));
        lemma_select_push::<P>(h1, e, h.len() as int);
        assert(select::<P>(h1, e) =~= Seq::<Entry<P>>::empty());
        assert(at::<P>(h1, h.len() as int) == Entry::<P>::Tick);
    }
    lemma_below_all::<P>(gs, t);
    lemma_tick::<P>(r.base);
    assert forall|u: Ticket| u < b2.next && u != t implies #[trigger] b2.closed.contains(u) by {
        assert(th.book.closed.contains(u));
    }
    assert(h.is_prefix_of(h1));
    r
}

/// ONE EFFECT OF THE NODE'S ACTION (a write or a send), under its ticket.
pub proof fn th_eff<P: EnvStutter>(s0: P::State, th: TH<P>, e: Entry<P>, c: P::Consts) -> (r: TH<P>)
    requires th_ok::<P>(s0, th, c), th.cur is Some, pendable::<P>(e), !is_opener::<P>(e),
    ensures
        th_ok::<P>(s0, r, c), r.cur == th.cur, r.base == th.base,
        r.open == th.open.push(e),
        raw_replay_from::<P>(s0, r.h) == (match e {
            Entry::Set(f, v) => P::apply(raw_replay_from::<P>(s0, th.h), f, v),
            _ => raw_replay_from::<P>(s0, th.h),
        }),
        th.h.is_prefix_of(r.h),
{
    let h = th.h;
    let t = th.cur.unwrap();
    P::lemma_env(s0, c);
    let (h1, b1) = ticket_record::<P>(s0, h, th.book, t, e, c);
    let r = TH { h: h1, book: b1, cur: th.cur, base: th.base, open: th.open.push(e) };
    lemma_ids_range::<P>(h, th.book, t);
    lemma_select_extension::<P>(h, Rec::Eff(e), th.book.ids(t));
    lemma_select_push::<P>(h1, th.book.ids(t), h.len() as int);
    assert(at::<P>(h1, h.len() as int) == e);
    lemma_replay_from_push::<P>(th.base, th.open, e);
    assert forall|u: Ticket| u < b1.next && u != t implies #[trigger] b1.closed.contains(u) by {
        assert(th.book.closed.contains(u));
    }
    assert(open_shape::<P>(r.open)) by {
        assert forall|k: int| 1 <= k < r.open.len() implies !is_opener::<P>(#[trigger] r.open[k]) by {
            if k < th.open.len() { assert(r.open[k] == th.open[k]); }
        }
        assert forall|k: int| 0 <= k < r.open.len() implies pendable::<P>(#[trigger] r.open[k]) by {
            if k < th.open.len() { assert(r.open[k] == th.open[k]); }
        }
        assert(r.open[0] == th.open[0]);
    }
    assert(h.is_prefix_of(h1));
    r
}

/// AN ENVIRONMENT WRITE between the action's effects: a ticket of its own, opened, recorded as a tick and closed at
/// once as the environment's stutter. The open action and the raw state are as they were.
pub proof fn th_env<P: EnvStutter>(s0: P::State, th: TH<P>, c: P::Consts) -> (r: TH<P>)
    requires th_ok::<P>(s0, th, c), th.cur is Some,
    ensures
        th_ok::<P>(s0, r, c), r.cur == th.cur, r.base == th.base, r.open == th.open,
        raw_replay_from::<P>(s0, r.h) == raw_replay_from::<P>(s0, th.h),
        th.h.is_prefix_of(r.h),
{
    let h = th.h;
    let t = th.cur.unwrap();
    let u = th.book.next;
    let gs = cert_groups::<P>(h);
    let cert = certified_from::<P>(s0, h);
    P::lemma_env(cert, c);
    let b1 = ticket_open::<P>(h, th.book);
    let (h1, b2) = ticket_record::<P>(s0, h, b1, u, Entry::<P>::Tick, c);
    let p = h.len() as int;
    assert(b2.ids(u) =~= seq![p]);
    let label = P::env_label();
    let g = CG::<P> { t: u, label, group: select::<P>(h1, b2.ids(u)) };
    // the environment's group: one tick
    assert(g.group =~= seq![Entry::<P>::Tick]) by {
        let e = Seq::<int>::empty();
        assert(b2.ids(u) =~= e.push(p));
        lemma_select_push::<P>(h1, e, p);
        assert(select::<P>(h1, e) =~= Seq::<Entry<P>>::empty());
        assert(at::<P>(h1, p) == Entry::<P>::Tick);
    }
    lemma_tick::<P>(cert);
    // close_ok: the newest ticket, appended; the pending records of the open action still account for the raw state
    lemma_book_selection::<P>(h1, b2, u);
    assert(group_shape_ok::<P>(label, g.group));
    assert(group_holds::<P>(fold_groups::<P>(s0, gs), g, c));
    lemma_path_ok_append::<P>(s0, gs, g, c);
    lemma_pending_range::<P>(h);
    assert(!pending::<P>(h).contains(p));
    lemma_remove_last(pending::<P>(h), p);
    let rest_ids = remove(pending::<P>(h1), b2.ids(u));
    assert(rest_ids == pending::<P>(h));
    assert forall|i: int| pending::<P>(h).contains(i) implies 0 <= i < h.len() by {}
    lemma_select_extension::<P>(h, Rec::Eff(Entry::<P>::Tick), pending::<P>(h));
    let rest = select::<P>(h1, rest_ids);
    assert(rest == select::<P>(h, pending::<P>(h)));
    lemma_valid_total::<P>(cert, rest, c);
    assert(close_ok::<P>(s0, h1, label, b2.ids(u), u, c));
    let (h2, b3) = ticket_close::<P>(s0, h1, b2, u, label, c);
    let r = TH { h: h2, book: b3, cur: th.cur, base: th.base, open: th.open };
    let gs2 = cert_groups::<P>(h2);
    assert(gs2 == gs.push(g));
    // the invariant
    assert(b3.ids(t) == th.book.ids(t));
    assert(pending::<P>(h2) == b3.ids(t));
    assert(select::<P>(h2, b3.ids(t)) == th.open) by {
        lemma_ids_range::<P>(h, th.book, t);
        lemma_select_extension::<P>(h, Rec::Eff(Entry::<P>::Tick), th.book.ids(t));
        assert forall|i: int| th.book.ids(t).contains(i) implies 0 <= i < h1.len() by {}
        lemma_select_extension::<P>(h1, Rec::Close(label, b2.ids(u), u), th.book.ids(t));
    }
    assert forall|k: int| 0 <= k < gs2.len() && (#[trigger] gs2[k]).t > t implies is_env::<P>(gs2[k]) by {
        if k < gs.len() { assert(gs2[k] == gs[k]); }
    }
    lemma_below_push::<P>(gs, g, t);
    assert forall|w: Ticket| w < b3.next && w != t implies #[trigger] b3.closed.contains(w) by {
        if w != u { assert(th.book.closed.contains(w)); }
    }
    assert(b3.open(t));
    assert(h.is_prefix_of(h2)) by {
        assert forall|k: int| 0 <= k < h.len() implies h[k] == #[trigger] h2[k] by { assert(h1[k] == h[k]); }
    }
    r
}

/// What the close of the open action needs of its label.
pub open spec fn close_pre<P: EnvStutter>(th: TH<P>, label: P::Label, c: P::Consts) -> bool {
    &&& P::label_compatible(label, Some(Entry::<P>::Tick))
    &&& forall|k: int| 0 <= k < th.open.len() && (#[trigger] th.open[k]) is Send ==>
            P::dst_ok(label, Some(Entry::<P>::Tick), th.open[k]->Send_0)
    &&& P::action_holds(label, th.base, replay_from::<P>(th.base, th.open), c, sends_of::<P>(th.open))
}

/// The open action's group, as its close certifies it.
pub open spec fn main_group<P: EnvStutter>(th: TH<P>, label: P::Label) -> CG<P> {
    CG { t: th.cur.unwrap(), label, group: th.open }
}

/// The path after the insertion: the action's group holds at its ticket's place, and the environment's groups
/// above it hold again; together they fold to the action's post state.
proof fn lemma_close_path<P: EnvStutter>(s0: P::State, th: TH<P>, label: P::Label, c: P::Consts)
    requires th_ok::<P>(s0, th, c), th.cur is Some, close_pre::<P>(th, label, c),
    ensures
        path_ok::<P>(s0, insert_sorted::<P>(cert_groups::<P>(th.h), main_group::<P>(th, label)), c),
        fold_groups::<P>(s0, insert_sorted::<P>(cert_groups::<P>(th.h), main_group::<P>(th, label))) == replay_from::<P>(th.base, th.open),
{
    let t = th.cur.unwrap();
    let gs = cert_groups::<P>(th.h);
    let g = main_group::<P>(th, label);
    lemma_book_selection_fresh::<P>(th.h, th.book, t);
    lemma_pos_range::<P>(gs, t);
    lemma_split_tickets::<P>(gs, t);
    let lo = below::<P>(gs, t);
    let hi = above::<P>(gs, t);
    assert(trigger_of::<P>(g.group) == Some(Entry::<P>::Tick));
    assert(group_shape_ok::<P>(label, g.group));
    assert(group_holds::<P>(fold_groups::<P>(s0, lo), g, c));
    assert forall|k: int| 0 <= k < hi.len() implies is_env::<P>(#[trigger] hi[k]) by {
        assert(hi[k] == gs[pos::<P>(gs, t) + k]);
    }
    let mid = fold_groups::<P>(s0, lo + seq![g]);
    lemma_env_path::<P>(mid, hi, c);
    lemma_path_ok_insert::<P>(s0, gs, g, c);
    lemma_insert_sorted_is_split::<P>(gs, g);
    assert(lo + seq![g] =~= lo.push(g));
    lemma_fold_groups_push::<P>(s0, lo, g);
    lemma_fold_groups_concat::<P>(s0, lo + seq![g], hi);
}

/// An open ticket is not among the certified groups.
proof fn lemma_book_selection_fresh<P: LogProtocol>(h: Seq<Rec<P>>, b: Book, t: Ticket)
    requires b.wf::<P>(h), b.open(t),
    ensures !has_ticket::<P>(cert_groups::<P>(h), t),
{
    if has_ticket::<P>(cert_groups::<P>(h), t) { assert(b.closed.contains(t)); }
}

/// What the close owes the library.
proof fn lemma_close_ok<P: EnvStutter>(s0: P::State, th: TH<P>, label: P::Label, c: P::Consts)
    requires th_ok::<P>(s0, th, c), th.cur is Some, close_pre::<P>(th, label, c),
    ensures close_ok::<P>(s0, th.h, label, th.book.ids(th.cur.unwrap()), th.cur.unwrap(), c),
{
    let h = th.h;
    let t = th.cur.unwrap();
    let ids = th.book.ids(t);
    assert(ids.len() > 0) by {
        if ids.len() == 0 { assert(select::<P>(h, ids) =~= Seq::<Entry<P>>::empty()); }
    }
    lemma_book_selection::<P>(h, th.book, t);
    lemma_close_path::<P>(s0, th, label, c);
    lemma_remove_self(ids);
    let rest = select::<P>(h, remove(pending::<P>(h), ids));
    assert(rest =~= Seq::<Entry<P>>::empty());
    let g = CG::<P> { t, label, group: select::<P>(h, ids) };
    assert(g == main_group::<P>(th, label));
}

/// THE NODE'S ACTION CLOSES as `label`: its records, from the state it started at, are that action. Its group goes
/// to its ticket's place, ahead of the environment's groups certified since; they are stutters and hold again.
/// Nothing is pending afterwards, and the certified state is the raw state.
pub proof fn th_close<P: EnvStutter>(s0: P::State, th: TH<P>, label: P::Label, c: P::Consts) -> (r: TH<P>)
    requires th_ok::<P>(s0, th, c), th.cur is Some, close_pre::<P>(th, label, c),
    ensures
        th_ok::<P>(s0, r, c), r.cur is None,
        raw_replay_from::<P>(s0, r.h) == raw_replay_from::<P>(s0, th.h),
        certified_from::<P>(s0, r.h) == raw_replay_from::<P>(s0, th.h),
        r.h == th.h.push(Rec::Close(label, th.book.ids(th.cur.unwrap()), th.cur.unwrap())),
        th.h.is_prefix_of(r.h),
{
    let h = th.h;
    let t = th.cur.unwrap();
    let b = th.book;
    lemma_close_ok::<P>(s0, th, label, c);
    let (h1, b1) = ticket_close::<P>(s0, h, b, t, label, c);
    let r = TH { h: h1, book: b1, cur: None, base: th.base, open: th.open };
    lemma_remove_self(b.ids(t));
    assert(pending::<P>(h1) =~= Seq::<int>::empty());
    assert forall|w: Ticket| w < b1.next implies #[trigger] b1.closed.contains(w) by {
        if w != t { assert(b.closed.contains(w)); }
    }
    assert(h.is_prefix_of(h1));
    lemma_th_idle::<P>(s0, r, c);
    r
}

} // verus!
