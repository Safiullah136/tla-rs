//! [A21] Ghost resources behind an interface (docs/ghost-log/raftrs/roadmap.md §3 A21).
//!
//! A ghost log kept as a plain `Ghost<..>` field is legal only because every step's contract says so: inside a
//! step the code may assign any value to it. This module makes it a property of the type. Three handles:
//!
//! - `GLog<P>`, the sequential log (one open segment at a time). Its records are a private field, the value is
//!   `tracked` (linear: no copy can be kept and put back), and its type invariant is the log-side invariant plus
//!   the send rule: **the closed prefix refines, and the open segment has recorded a `Send` only under a
//!   certification that permits it**. The operations are the only ways to change it, and each one states what it
//!   needs to keep the invariant: `open`, `set`, `mark` record freely; `certify` gives the open segment its
//!   permission; `send` needs the permission to name the message next; `close` needs the segment to be what the
//!   permission says, and proves nothing about the action. [experiment] With the permission given before the
//!   records (`open_with`, `certify_with`: it lists the writes to come, in order), `set_next` records only the
//!   permission's next write and `close_done` has nothing left to show. There is no operation that takes whole
//!   segments: a step that computes its segments as a value records them through `record_closed` / `record_to`
//!   (`ghost_log_stepwise`), which use the operations above, so every write and message recorded that way is
//!   one a permission named.
//! - `GHist<A>`, a history: a sequence that only grows. For a log whose legality the type cannot carry
//!   (Timely's: it holds under hypotheses about the run).
//! - `guarded_resource!`, for any other ghost resource with its own rule (what a value must be, which changes
//!   are allowed, which points a rollback may return to): it defines a handle for it. OpenRaft's ticket history
//!   is one (`ports/openraft/coupling/tlh.rs`).
//!
//! Records are taken back only by `rollback`, to a `Checkpoint` of the same handle taken earlier (a checkpoint
//! is consumed by its use), and by `retract_opener`, which drops an opener that nothing followed. When a
//! rollback is justified (nothing of what it takes back left the node, no other call relied on it) is not in
//! the type: it stays the step's proof, and `checkpoint` / `rollback` are the names to look for. Nor can the type stop code from replacing a handle by a fresh one (`new`): the callers of `new`
//! are listed and checked by `scripts/glog_negative_controls.sh`.
//!
//! `spec_of` builds the handle a sequence would have, in specifications only (a tracked value cannot be made
//! from it), so that contracts can still say what the whole structure is after a step.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, LogProtocol, replay_from, log_inv, log_inv_from, fully_closed, is_opener, last_boundary, lemma_empty_log_refines_from};
use crate::protocol::ghost_log_local::{LocalInv, wf, seg_sends, lemma_seg_open_from, lemma_seg_set_from, lemma_seg_send_from,
    lemma_seg_close_from, lemma_push_mark_from, lemma_fully_closed_props};
use crate::protocol::ghost_log_node::{Perm, certified_from, next_send};

verus! {

// ---------------------------------------------------------------
// The sequential log
// ---------------------------------------------------------------

/// What every `GLog` satisfies, from its start state `s0`: the closed prefix refines and is well-formed, and the sends of the open segment
/// are the first sends of a permission the segment is certified with (none recorded when there is none).
pub open spec fn handle_ok<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, c: P::Consts, perm: Option<Perm<P>>) -> bool {
    &&& log_inv_from::<P>(s0, log, c)
    &&& wf::<P>(log)
    &&& match perm {
        Some(p) => {
            &&& certified_from::<P>(s0, log, c, p)
            &&& seg_sends::<P>(log).len() <= p.sends.len()
            &&& p.sends.take(seg_sends::<P>(log).len() as int) == seg_sends::<P>(log)
        },
        None => seg_sends::<P>(log) == Seq::<P::Msg>::empty(),
    }
}

/// [experiment] The state after the writes `w`, in order, from `s`.
pub open spec fn apply_all<P: LogProtocol>(s: P::State, w: Seq<(P::Field, P::Value)>) -> P::State
    decreases w.len(),
{
    if w.len() == 0 { s } else { apply_all::<P>(P::apply(s, w[0].0, w[0].1), w.drop_first()) }
}

/// [experiment] A segment opened with its writes: the writes still expected lead from the state recorded so far
/// to the permission's end state. So every write recorded was the permission's next one, and the segment is at
/// every point a prefix of the permitted action.
pub open spec fn owed_ok<P: LocalInv>(s0: P::State, log: Seq<Entry<P>>, perm: Option<Perm<P>>, owed: Option<Seq<(P::Field, P::Value)>>) -> bool {
    owed matches Some(w) ==> perm is Some && apply_all::<P>(replay_from::<P>(s0, log), w) == perm.unwrap().post
}

/// [experiment] What is still expected after a write is recorded (when `cond`): the rest, if the write was the
/// next one expected; nothing (`None`: the segment falls back to the check at the close) if it was not.
#[verifier::opaque]
pub open spec fn after_set<P: LogProtocol>(o: Option<Seq<(P::Field, P::Value)>>, cond: bool, f: P::Field, v: P::Value) -> Option<Seq<(P::Field, P::Value)>> {
    if !cond { o } else if o is Some && o.unwrap().len() > 0 && o.unwrap()[0] == (f, v) { Some(o.unwrap().drop_first()) } else { None }
}

/// [experiment] The writes `rest` with the write `(f, v)` before them when `cond`.
pub open spec fn pre_if<P: LogProtocol>(cond: bool, f: P::Field, v: P::Value, rest: Seq<(P::Field, P::Value)>) -> Seq<(P::Field, P::Value)> {
    if cond { seq![(f, v)] + rest } else { rest }
}

pub proof fn lemma_after_pre<P: LogProtocol>(s: P::State, cond: bool, f: P::Field, v: P::Value, rest: Seq<(P::Field, P::Value)>)
    ensures
        after_set::<P>(Some(pre_if::<P>(cond, f, v, rest)), cond, f, v) == Some(rest),
        apply_all::<P>(s, pre_if::<P>(cond, f, v, rest)) == apply_all::<P>(if cond { P::apply(s, f, v) } else { s }, rest),
{
    reveal(after_set);
    if cond {
        assert((seq![(f, v)] + rest).drop_first() =~= rest);
    }
}

/// [experiment] `after_set` for a permission held together with the writes it still expects: the permission stays.
#[verifier::opaque]
pub open spec fn after_held<P: LocalInv>(o: Option<(Perm<P>, Seq<(P::Field, P::Value)>)>, cond: bool, f: P::Field, v: P::Value) -> Option<(Perm<P>, Seq<(P::Field, P::Value)>)> {
    if !cond { o } else if o is Some && o.unwrap().1.len() > 0 && o.unwrap().1[0] == (f, v) { Some((o.unwrap().0, o.unwrap().1.drop_first())) } else { None }
}

/// [experiment] `lemma_after_pre` for `after_held`.
pub proof fn lemma_after_held_pre<P: LocalInv>(p: Perm<P>, cond: bool, f: P::Field, v: P::Value, rest: Seq<(P::Field, P::Value)>)
    ensures after_held::<P>(Some((p, pre_if::<P>(cond, f, v, rest))), cond, f, v) == Some((p, rest)),
{
    reveal(after_held);
    if cond {
        assert((seq![(f, v)] + rest).drop_first() =~= rest);
    }
}

/// A ghost log that changes only through the operations below.
#[verifier::reject_recursive_types(P)]
pub tracked struct GLog<P: LocalInv> {
    ghost s0: P::State,
    ghost log: Seq<Entry<P>>,
    ghost c: P::Consts,
    ghost cert: Option<(Perm<P>, Option<Seq<(P::Field, P::Value)>>)>,
}

/// A point of a log to which it may be rolled back.
#[verifier::reject_recursive_types(P)]
pub tracked struct Checkpoint<P: LocalInv> {
    ghost at: GLog<P>,
}

impl<P: LocalInv> Checkpoint<P> {
    /// The handle as it was at the checkpoint.
    pub closed spec fn handle(&self) -> GLog<P> { self.at }

    pub open spec fn view(&self) -> Seq<Entry<P>> { self.handle()@ }

    #[verifier::type_invariant]
    spec fn inv(self) -> bool { handle_ok::<P>(self.at.s0, self.at.log, self.at.c, self.at.perm()) && owed_ok::<P>(self.at.s0, self.at.log, self.at.perm(), self.at.owed()) }
}

/// [experiment] A push leaves the messages of the positions before it as they were.
proof fn lemma_sends_push<P: LogProtocol>(l: Seq<Entry<P>>, e: Entry<P>, lo: int, hi: int)
    requires 0 <= lo <= hi <= l.len(),
    ensures crate::protocol::ghost_log_core::sends_between::<P>(l.push(e), lo, hi) == crate::protocol::ghost_log_core::sends_between::<P>(l, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        assert(l.push(e)[hi - 1] == l[hi - 1]);
        lemma_sends_push::<P>(l, e, lo, hi - 1);
    }
}

impl<P: LocalInv> GLog<P> {
    /// The log's records.
    pub closed spec fn view(&self) -> Seq<Entry<P>> { self.log }

    /// The state the log starts from (the protocol's initial state, or a node's own: `new_from`); no operation
    /// changes it.
    pub closed spec fn start(&self) -> P::State { self.s0 }

    /// The constants the log is bound to; no operation changes them.
    pub closed spec fn consts(&self) -> P::Consts { self.c }

    /// The permission the open segment is certified with, if it is.
    pub closed spec fn perm(&self) -> Option<Perm<P>> { match self.cert { Some(pc) => Some(pc.0), None => None } }

    /// [experiment] The writes the open segment's permission still expects, in order, when the segment was opened
    /// with them (`open_with`); `None` for a segment whose writes are checked at the close.
    pub closed spec fn owed(&self) -> Option<Seq<(P::Field, P::Value)>> { match self.cert { Some(pc) => pc.1, None => None } }

    /// [experiment] The permission the open segment holds together with the writes it still expects (`None` when
    /// it holds none, or its writes are checked at the close).
    pub open spec fn held(&self) -> Option<(Perm<P>, Seq<(P::Field, P::Value)>)> {
        if self.perm() is Some && self.owed() is Some { Some((self.perm().unwrap(), self.owed().unwrap())) } else { None }
    }

    #[verifier::type_invariant]
    spec fn inv(self) -> bool { handle_ok::<P>(self.s0, self.log, self.c, self.perm()) && owed_ok::<P>(self.s0, self.log, self.perm(), self.owed()) }

    /// The handle from the start state `s0` with records `l`, constants `c` and no certification (specifications
    /// only).
    pub closed spec fn spec_of_from(s0: P::State, l: Seq<Entry<P>>, c: P::Consts) -> Self { GLog { s0: s0, log: l, c: c, cert: None } }

    /// The same from the protocol's initial state.
    pub open spec fn spec_of(l: Seq<Entry<P>>, c: P::Consts) -> Self { Self::spec_of_from(P::init(), l, c) }

    pub broadcast proof fn lemma_spec_of_from(s0: P::State, l: Seq<Entry<P>>, c: P::Consts)
        ensures (#[trigger] Self::spec_of_from(s0, l, c))@ == l, Self::spec_of_from(s0, l, c).consts() == c,
            Self::spec_of_from(s0, l, c).perm() is None, Self::spec_of_from(s0, l, c).start() == s0,
    {
    }

    pub broadcast proof fn lemma_spec_of(l: Seq<Entry<P>>, c: P::Consts)
        ensures (#[trigger] Self::spec_of(l, c))@ == l, Self::spec_of(l, c).consts() == c, Self::spec_of(l, c).perm() is None,
            Self::spec_of(l, c).start() == P::init(),
    {
    }

    /// A handle with no certification is its start state, records and constants.
    pub broadcast proof fn lemma_of_view_from(a: Self)
        requires a.perm() is None,
        ensures #[trigger] Self::spec_of_from(a.start(), a@, a.consts()) == a,
    {
    }

    pub broadcast proof fn lemma_of_view(a: Self)
        requires a.perm() is None, a.start() == P::init(),
        ensures #[trigger] Self::spec_of(a@, a.consts()) == a,
    {
    }

    /// Two handles with the same start state, records, constants and permission are the same.
    pub proof fn lemma_ext(a: Self, b: Self)
        requires a.start() == b.start(), a@ == b@, a.consts() == b.consts(), a.perm() == b.perm(), a.owed() == b.owed(),
        ensures a == b,
    {
    }

    /// What the type guarantees, for a caller to use.
    pub proof fn lemma_ok(tracked &self)
        ensures handle_ok::<P>(self.start(), self@, self.consts(), self.perm()),
    {
        use_type_invariant(self);
    }

    /// The empty log of a fresh node, from the protocol's initial state. (Its callers are listed in
    /// `scripts/glog_negative_controls.sh`.)
    pub proof fn new(c: P::Consts) -> (tracked r: Self)
        ensures r == Self::spec_of(Seq::<Entry<P>>::empty(), c),
    {
        Self::new_from(P::init(), c)
    }

    /// The empty log of a fresh node whose start state is its own (a protocol whose nodes start from different
    /// states, such as one that starts from its identifier).
    pub proof fn new_from(s0: P::State, c: P::Consts) -> (tracked r: Self)
        ensures r == Self::spec_of_from(s0, Seq::<Entry<P>>::empty(), c),
    {
        lemma_empty_log_refines_from::<P>(s0, c);
        let l = Seq::<Entry<P>>::empty();
        assert(last_boundary::<P>(l) == 0);
        lemma_fully_closed_props::<P>(l);
        GLog { s0: s0, log: l, c: c, cert: None }
    }

    /// A restarted node's log: the records kept across the crash, a legal log with no send in an open segment.
    /// (Its callers are listed in `scripts/glog_negative_controls.sh`.)
    pub proof fn from_log(l: Seq<Entry<P>>, c: P::Consts) -> (tracked r: Self)
        requires log_inv::<P>(l, c), wf::<P>(l), seg_sends::<P>(l) == Seq::<P::Msg>::empty(),
        ensures r == Self::spec_of(l, c),
    {
        GLog { s0: P::init(), log: l, c: c, cert: None }
    }

    /// Opens a segment with the opener `e` (a receipt or a tick).
    pub proof fn open(tracked &mut self, e: Entry<P>)
        requires fully_closed::<P>(old(self)@), is_opener::<P>(e),
        ensures self@ == old(self)@.push(e), self.consts() == old(self).consts(), self.start() == old(self).start(), self.perm() is None,
    {
        use_type_invariant(&*self);
        lemma_seg_open_from::<P>(self.s0, self.log, e, self.c);
        *self = GLog { s0: self.s0, log: self.log.push(e), c: self.c, cert: None };
    }

    /// Records one write to protocol state. A write needs no certification: what it must be is settled at the close.
    pub proof fn set(tracked &mut self, f: P::Field, v: P::Value)
        ensures self@ == old(self)@.push(Entry::<P>::Set(f, v)), self.consts() == old(self).consts(), self.start() == old(self).start(), self.perm() == old(self).perm(), self.owed() is None,
    {
        use_type_invariant(&*self);
        lemma_seg_set_from::<P>(self.s0, self.log, f, v, self.c);
        *self = GLog { s0: self.s0, log: self.log.push(Entry::<P>::Set(f, v)), c: self.c, cert: match self.cert { Some(pc) => Some((pc.0, None)), None => None } };
    }

    /// Records a host-boundary mark on a closed log.
    pub proof fn mark(tracked &mut self, m: P::Mark)
        requires fully_closed::<P>(old(self)@),
        ensures self@ == old(self)@.push(crate::protocol::ghost_log_core::mark_entry::<P>(m)), self.consts() == old(self).consts(), self.start() == old(self).start(), self.perm() is None,
    {
        use_type_invariant(&*self);
        lemma_push_mark_from::<P>(self.s0, self.log, m, self.c);
        lemma_fully_closed_props::<P>(self.log.push(crate::protocol::ghost_log_core::mark_entry::<P>(m)));
        *self = GLog { s0: self.s0, log: self.log.push(crate::protocol::ghost_log_core::mark_entry::<P>(m)), c: self.c, cert: None };
    }

    /// Certifies the open segment: from its start state, `perm` is its label's action and the label fits its
    /// trigger. Done before the segment's first send. A segment may be certified again (a step that names its
    /// action at each send): the new permission must begin with the sends already recorded, so no recorded send
    /// is ever left without a certification that names it.
    pub proof fn certify(tracked &mut self, perm: Perm<P>)
        requires
            certified_from::<P>(old(self).start(), old(self)@, old(self).consts(), perm),
            seg_sends::<P>(old(self)@).len() <= perm.sends.len(),
            perm.sends.take(seg_sends::<P>(old(self)@).len() as int) == seg_sends::<P>(old(self)@),
        ensures self@ == old(self)@, self.consts() == old(self).consts(), self.start() == old(self).start(), self.perm() == Some(perm),
    {
        use_type_invariant(&*self);
        *self = GLog { s0: self.s0, log: self.log, c: self.c, cert: Some((perm, None)) };
    }

    /// Records a send: the segment is certified, and `m` is the next message its permission names.
    pub proof fn send(tracked &mut self, dst: int, m: P::Msg)
        requires
            old(self).perm() is Some,
            next_send::<P>(old(self)@, old(self).perm().unwrap(), m),
        ensures self@ == old(self)@.push(Entry::<P>::Send(dst, m)), self.consts() == old(self).consts(), self.start() == old(self).start(), self.perm() == old(self).perm(), self.owed() == old(self).owed(),
    {
        use_type_invariant(&*self);
        let p = self.cert.unwrap().0;
        let n = seg_sends::<P>(self.log).len() as int;
        lemma_seg_send_from::<P>(self.s0, self.log, dst, m, self.c);
        assert(p.sends.take(n + 1) =~= p.sends.take(n).push(p.sends[n]));
        *self = GLog { s0: self.s0, log: self.log.push(Entry::<P>::Send(dst, m)), c: self.c, cert: self.cert };
    }

    /// Closes the certified segment: the state reached and the messages sent are the permission's. The close
    /// shows nothing about the action: that was the certification's.
    pub proof fn close(tracked &mut self)
        requires
            old(self).perm() is Some,
            replay_from::<P>(old(self).start(), old(self)@) == old(self).perm().unwrap().post,
            seg_sends::<P>(old(self)@) == old(self).perm().unwrap().sends,
        ensures
            self@ == old(self)@.push(Entry::<P>::Close(old(self).perm().unwrap().label)), self.consts() == old(self).consts(), self.start() == old(self).start(),
            self.perm() is None, fully_closed::<P>(self@),
    {
        use_type_invariant(&*self);
        let p = self.cert.unwrap().0;
        lemma_seg_close_from::<P>(self.s0, self.log, p.label, self.c);
        lemma_fully_closed_props::<P>(self.log.push(Entry::<P>::Close(p.label)));
        *self = GLog { s0: self.s0, log: self.log.push(Entry::<P>::Close(p.label)), c: self.c, cert: None };
    }

    /// [experiment] Opens a segment with its permission: the action it is to be, shown legal from the current
    /// state, and the writes it will record, in order. From here on `set_next` records only the permission's
    /// next write, `send` only its next message, and `close_done` needs nothing but that all of them are recorded.
    pub proof fn open_with(tracked &mut self, e: Entry<P>, perm: Perm<P>, sets: Seq<(P::Field, P::Value)>)
        requires
            fully_closed::<P>(old(self)@), is_opener::<P>(e),
            P::action_holds(perm.label, replay_from::<P>(old(self).start(), old(self)@), perm.post, old(self).consts(), perm.sends),
            P::label_compatible(perm.label, Some(e)),
            apply_all::<P>(replay_from::<P>(old(self).start(), old(self)@), sets) == perm.post,
        ensures self@ == old(self)@.push(e), self.consts() == old(self).consts(), self.start() == old(self).start(),
            self.perm() == Some(perm), self.owed() == Some(sets),
    {
        use_type_invariant(&*self);
        lemma_seg_open_from::<P>(self.s0, self.log, e, self.c);
        assert(perm.sends.take(0) =~= Seq::<P::Msg>::empty());
        *self = GLog { s0: self.s0, log: self.log.push(e), c: self.c, cert: Some((perm, Some(sets))) };
    }

    /// [experiment] Gives the open segment its permission together with the writes it has still to record, in
    /// order (a segment with no opener of its own, or one that names its action after its first records).
    pub proof fn certify_with(tracked &mut self, perm: Perm<P>, sets: Seq<(P::Field, P::Value)>)
        requires
            certified_from::<P>(old(self).start(), old(self)@, old(self).consts(), perm),
            seg_sends::<P>(old(self)@).len() <= perm.sends.len(),
            perm.sends.take(seg_sends::<P>(old(self)@).len() as int) == seg_sends::<P>(old(self)@),
            apply_all::<P>(replay_from::<P>(old(self).start(), old(self)@), sets) == perm.post,
        ensures self@ == old(self)@, self.consts() == old(self).consts(), self.start() == old(self).start(),
            self.perm() == Some(perm), self.owed() == Some(sets),
    {
        use_type_invariant(&*self);
        *self = GLog { s0: self.s0, log: self.log, c: self.c, cert: Some((perm, Some(sets))) };
    }

    /// [experiment] Records a host-boundary mark as the entry `e`, at any point of the log. A mark is no event of
    /// an action (it changes no state and sends nothing), so an open segment's permission and the writes it still
    /// expects stand.
    pub proof fn mark_at(tracked &mut self, e: Entry<P>)
        requires crate::protocol::ghost_log_core::is_mark::<P>(e),
        ensures self@ == old(self)@.push(e), self.consts() == old(self).consts(), self.start() == old(self).start(),
            self.perm() == old(self).perm(), self.owed() == old(self).owed(),
            seg_sends::<P>(self@) == seg_sends::<P>(old(self)@),
    {
        use_type_invariant(&*self);
        let l = self.log;
        let l1 = l.push(e);
        let n = l.len() as int;
        crate::protocol::ghost_log_core::lemma_log_inv_push_non_close_from::<P>(self.s0, l, e, self.c);
        crate::protocol::ghost_log_core::lemma_replay_from_push_passive::<P>(self.s0, l, e);
        crate::protocol::ghost_log_core::lemma_group_trigger_push::<P>(l, e, n);
        crate::protocol::ghost_log_core::lemma_last_boundary_is_boundary::<P>(l);
        assert(l1[n] == e);
        assert forall|k: int| 0 <= k < l1.len() && is_opener::<P>(#[trigger] l1[k]) implies crate::protocol::ghost_log_core::is_boundary::<P>(l1, k) by {
            assert(k < n);
            assert(l1[k] == l[k]);
            crate::protocol::ghost_log_core::lemma_is_boundary_push::<P>(l, e, k);
        }
        assert forall|k: int| 0 <= k < l1.len() && crate::protocol::ghost_log_core::is_close::<P>(#[trigger] l1[k]) implies
            P::label_compatible(crate::protocol::ghost_log_core::close_label::<P>(l1[k]), crate::protocol::ghost_log_core::group_trigger::<P>(l1, k)) by {
            assert(k < n);
            assert(l1[k] == l[k]);
            crate::protocol::ghost_log_core::lemma_group_trigger_push::<P>(l, e, k);
        }
        let b = last_boundary::<P>(l);
        if fully_closed::<P>(l) {
            assert(l1.take(n + 1) =~= l1);
            assert(l.take(n) =~= l);
            assert(seg_sends::<P>(l1) =~= Seq::<P::Msg>::empty());
            assert(seg_sends::<P>(l) =~= Seq::<P::Msg>::empty());
        } else {
            assert(l1.take(b) =~= l.take(b));
            lemma_sends_push::<P>(l, e, b, n);
            assert(seg_sends::<P>(l1) == seg_sends::<P>(l));
        }
        *self = GLog { s0: self.s0, log: l1, c: self.c, cert: self.cert };
    }

    /// [experiment] Gives up the certification of an open segment that has recorded no send under it (its writes
    /// are then checked at the close, as before).
    pub proof fn drop_cert(tracked &mut self)
        requires seg_sends::<P>(old(self)@) == Seq::<P::Msg>::empty(),
        ensures self@ == old(self)@, self.consts() == old(self).consts(), self.start() == old(self).start(), self.perm() is None,
    {
        use_type_invariant(&*self);
        *self = GLog { s0: self.s0, log: self.log, c: self.c, cert: None };
    }

    /// [experiment] What the type guarantees of the writes still expected, for a caller to use.
    pub proof fn lemma_owed(tracked &self)
        ensures owed_ok::<P>(self.start(), self@, self.perm(), self.owed()),
    {
        use_type_invariant(self);
    }

    /// [experiment] Records one write to protocol state: the next write the segment's permission expects.
    pub proof fn set_next(tracked &mut self, f: P::Field, v: P::Value)
        requires
            old(self).owed() is Some, old(self).owed().unwrap().len() > 0, old(self).owed().unwrap()[0] == (f, v),
        ensures self@ == old(self)@.push(Entry::<P>::Set(f, v)), self.consts() == old(self).consts(), self.start() == old(self).start(),
            self.perm() == old(self).perm(), self.owed() == Some(old(self).owed().unwrap().drop_first()),
    {
        use_type_invariant(&*self);
        let pc = self.cert.unwrap();
        let w = pc.1.unwrap();
        lemma_seg_set_from::<P>(self.s0, self.log, f, v, self.c);
        *self = GLog { s0: self.s0, log: self.log.push(Entry::<P>::Set(f, v)), c: self.c, cert: Some((pc.0, Some(w.drop_first()))) };
    }

    /// [experiment] Closes a segment opened with its permission: every write and every message of the
    /// permission is recorded. Nothing about the state is left to show.
    pub proof fn close_done(tracked &mut self)
        requires
            old(self).owed() == Some(Seq::<(P::Field, P::Value)>::empty()),
            seg_sends::<P>(old(self)@) == old(self).perm().unwrap().sends,
        ensures
            self@ == old(self)@.push(Entry::<P>::Close(old(self).perm().unwrap().label)), self.consts() == old(self).consts(), self.start() == old(self).start(),
            self.perm() is None, fully_closed::<P>(self@),
    {
        use_type_invariant(&*self);
        self.close();
    }

    /// Takes back an opener that nothing followed: the group it opened turned out to be no action. `l0`, the
    /// log before it, is closed and legal.
    pub proof fn retract_opener(tracked &mut self, l0: Seq<Entry<P>>)
        requires
            old(self)@.len() > 0, old(self)@ == l0.push(old(self)@.last()), is_opener::<P>(old(self)@.last()),
            log_inv_from::<P>(old(self).start(), l0, old(self).consts()), wf::<P>(l0), fully_closed::<P>(l0),
        ensures *self == Self::spec_of_from(old(self).start(), l0, old(self).consts()),
    {
        lemma_fully_closed_props::<P>(l0);
        *self = GLog { s0: self.s0, log: l0, c: self.c, cert: None };
    }

    /// Marks the current point.
    pub proof fn checkpoint(tracked &self) -> (tracked c: Checkpoint<P>)
        ensures c.handle() == *self,
    {
        use_type_invariant(self);
        Checkpoint { at: *self }
    }

    /// Takes back the records made since `c`, a checkpoint of this log. The checkpoint is consumed.
    pub proof fn rollback(tracked &mut self, tracked c: Checkpoint<P>)
        requires c@.is_prefix_of(old(self)@), c.handle().consts() == old(self).consts(), c.handle().start() == old(self).start(),
        ensures *self == c.handle(),
    {
        use_type_invariant(&c);
        *self = GLog { s0: c.at.s0, log: c.at.log, c: c.at.c, cert: c.at.cert };
    }
}

// ---------------------------------------------------------------
// A history
// ---------------------------------------------------------------

/// A ghost history: a sequence that only grows. For a log whose legality the type cannot carry (it holds under
/// hypotheses about the run, or from a start state fixed only later: Timely's): what the type keeps is that
/// records are appended, never rewritten, and taken back only by `rollback` to a checkpoint. Legality stays in
/// the step contracts.
#[verifier::reject_recursive_types(A)]
pub tracked struct GHist<A> {
    ghost h: Seq<A>,
}

/// A point of a history to which it may be rolled back.
#[verifier::reject_recursive_types(A)]
pub tracked struct HistPoint<A> {
    ghost at: Seq<A>,
}

impl<A> HistPoint<A> {
    pub closed spec fn view(&self) -> Seq<A> { self.at }
}

impl<A> GHist<A> {
    /// The history's records.
    pub closed spec fn view(&self) -> Seq<A> { self.h }

    /// The handle with records `l` (specifications only).
    pub closed spec fn spec_of(l: Seq<A>) -> Self { GHist { h: l } }

    pub broadcast proof fn lemma_spec_of(l: Seq<A>)
        ensures (#[trigger] Self::spec_of(l))@ == l,
    {
    }

    /// A handle is its records.
    pub broadcast proof fn lemma_of_view(a: Self)
        ensures #[trigger] Self::spec_of(a@) == a,
    {
    }

    /// A fresh history. (Its callers are listed in `scripts/glog_negative_controls.sh`.)
    pub proof fn new(l: Seq<A>) -> (tracked r: Self)
        ensures r@ == l, r == Self::spec_of(l),
    {
        GHist { h: l }
    }

    /// Appends one record.
    pub proof fn push(tracked &mut self, a: A)
        ensures self@ == old(self)@.push(a), *self == Self::spec_of(old(self)@.push(a)),
    {
        self.h = self.h.push(a);
    }

    /// Extends the history to `l2`.
    pub proof fn extend_to(tracked &mut self, l2: Seq<A>)
        requires old(self)@.is_prefix_of(l2),
        ensures self@ == l2, *self == Self::spec_of(l2),
    {
        self.h = l2;
    }

    /// Marks the current point.
    pub proof fn checkpoint(tracked &self) -> (tracked c: HistPoint<A>)
        ensures c@ == self@,
    {
        HistPoint { at: self.h }
    }

    /// Takes back the records made since `c`. The checkpoint is consumed.
    pub proof fn rollback(tracked &mut self, tracked c: HistPoint<A>)
        requires c@.is_prefix_of(old(self)@),
        ensures self@ == c@, *self == Self::spec_of(c@),
    {
        self.h = c.at;
    }
}

} // verus!

// ---------------------------------------------------------------
// Any other guarded resource
// ---------------------------------------------------------------

/// A handle for a ghost resource with its own rule: `guarded_resource!(Name, PointName, V, Env, ok, step, before)`
/// defines, in the invoking module, the tracked structure `Name` holding a private `V` and the checkpoint
/// `PointName`. The value is read through `view` and changes only by
/// - `update(post, env)`, which needs `step(old, post, env)`: a change the rule allows, in an environment the
///   caller supplies (constants, what is durable; never stored);
/// - `rollback(c)`, to a checkpoint with `before(c@, old)`; the checkpoint is consumed;
/// - `reset(v)`, a restart, and `new(v)`, a fresh resource: any value with `ok(v)`.
/// `ok`, `step` and `before` are paths to spec functions: the rule. Invoke it in a module of its own, so that
/// the private field is private to the handle.
///
/// It is a macro and not a structure generic over a rule trait, and it has no type invariant, for one reason:
/// either makes the datatype depend on the rule's functions, and a datatype of a node's state then closes a
/// dependency cycle through whatever the rule reads (OpenRaft: the rule reads the order of `IOId`, whose own
/// `PartialOrd` proof Verus then no longer unfolds). The rule is therefore relative: `step` should itself say
/// that the invariant held before and holds after.
macro_rules! guarded_resource {
    ($name:ident, $point:ident, $V:ty, $Env:ty, $ok:path, $step:path, $before:path) => {
        ::vstd::prelude::verus! {

        /// A guarded resource (`guarded_resource!`, protocol/ghost_log_handle.rs).
        pub tracked struct $name {
            ghost v: $V,
        }

        /// A point of the resource to which it may be rolled back.
        pub tracked struct $point {
            ghost at: $V,
        }

        impl $point {
            pub closed spec fn view(&self) -> $V { self.at }
        }

        impl $name {
            /// The resource's value.
            pub closed spec fn view(&self) -> $V { self.v }

            /// The handle with value `v` (specifications only).
            pub closed spec fn spec_of(v: $V) -> Self { $name { v: v } }

            pub broadcast proof fn lemma_spec_of(v: $V)
                ensures (#[trigger] Self::spec_of(v))@ == v,
            {
            }

            /// A handle is its value.
            pub broadcast proof fn lemma_of_view(a: Self)
                ensures #[trigger] Self::spec_of(a@) == a,
            {
            }

            /// A fresh resource: any value the rule accepts on its own.
            pub proof fn new(v: $V) -> (tracked r: Self)
                requires $ok(v),
                ensures r@ == v, r == Self::spec_of(v),
            {
                $name { v: v }
            }

            /// An allowed change.
            pub proof fn update(tracked &mut self, post: $V, env: $Env)
                requires $step(old(self)@, post, env),
                ensures self@ == post, *self == Self::spec_of(post),
            {
                self.v = post;
            }

            /// A restart: the resource starts again from a value the rule accepts on its own.
            pub proof fn reset(tracked &mut self, v: $V)
                requires $ok(v),
                ensures self@ == v, *self == Self::spec_of(v),
            {
                self.v = v;
            }

            /// Marks the current point.
            pub proof fn checkpoint(tracked &self) -> (tracked c: $point)
                ensures c@ == self@,
            {
                $point { at: self.v }
            }

            /// Returns to `c`, a checkpoint the rule allows returning to. The checkpoint is consumed.
            pub proof fn rollback(tracked &mut self, tracked c: $point)
                requires $before(c@, old(self)@),
                ensures self@ == c@, *self == Self::spec_of(c@),
            {
                self.v = c.at;
            }
        }

        } // verus!
    };
}
pub(crate) use guarded_resource;
