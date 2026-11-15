//! [A21] Ghost resources behind an interface (docs/ghost-log/raftrs/roadmap.md §3 A21).
//!
//! A ghost log kept as a plain `Ghost<..>` field is legal only because every step's contract says so: inside a
//! step the code may assign any value to it. This module makes it a property of the type. Two handles:
//!
//! - `GLog<P>`, the sequential log (one open segment at a time). Its records are a private field, the value is
//!   `tracked` (linear: no copy can be kept and put back), and its type invariant is the log-side invariant plus
//!   the send rule: **the closed prefix refines, and the open segment has recorded a `Send` only under a
//!   certification that permits it**. The operations are the only ways to change it, and each one states what it
//!   needs to keep the invariant: `open`, `set`, `mark` record freely; `certify` fixes the open segment's
//!   permission; `send` needs the permission to name the message next; `close` needs the segment to be what the
//!   permission says, and proves nothing about the action; `extend_closed` appends whole closed segments shown
//!   legal together.
//! - `Guard<R>`, for any other ghost resource with its own rule (`R: Guarded`: the resource's invariant and the
//!   changes allowed on it). OpenRaft's ticket history is one (`ports/openraft/coupling/tickets.rs`).
//!
//! Records are taken back only by `rollback`, to a `Checkpoint` of the same handle taken earlier; a checkpoint
//! is consumed by its use. When a rollback is justified (nothing of what it takes back left the node, no other
//! call relied on it) is not in the type: it stays the step's proof, and `checkpoint` / `rollback` are the names
//! to look for. Nor can the type stop code from replacing a handle by a fresh one (`new`): the callers of `new`
//! are listed and checked by `scripts/glog_negative_controls.sh`.
//!
//! `spec_of` builds the handle a sequence would have, in specifications only (a tracked value cannot be made
//! from it), so that contracts can still say what the whole structure is after a step.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, replay, log_inv, fully_closed, is_opener, last_boundary, lemma_empty_log_refines,
    lemma_last_boundary_push_non_close};
use crate::protocol::ghost_log_local::{LocalInv, wf, seg_state, seg_sends, seg_trigger, lemma_seg_open, lemma_seg_set, lemma_seg_send,
    lemma_seg_close, lemma_push_mark, lemma_fully_closed_props};
use crate::protocol::ghost_log_node::{Perm, certified, next_send};

verus! {

// ---------------------------------------------------------------
// The sequential log
// ---------------------------------------------------------------

/// What every `GLog` satisfies: the closed prefix refines and is well-formed, only an open segment holds a
/// permission, and the sends of the open segment are the first sends of a permission the segment is certified
/// with (none recorded when there is none).
pub open spec fn handle_ok<P: LocalInv>(log: Seq<Entry<P>>, c: P::Consts, perm: Option<Perm<P>>) -> bool {
    &&& log_inv::<P>(log, c)
    &&& wf::<P>(log)
    &&& fully_closed::<P>(log) ==> perm is None
    &&& match perm {
        Some(p) => {
            &&& certified::<P>(log, c, p)
            &&& seg_sends::<P>(log).len() <= p.sends.len()
            &&& p.sends.take(seg_sends::<P>(log).len() as int) == seg_sends::<P>(log)
        },
        None => seg_sends::<P>(log) == Seq::<P::Msg>::empty(),
    }
}

/// A ghost log that changes only through the operations below.
#[verifier::reject_recursive_types(P)]
pub tracked struct GLog<P: LocalInv> {
    ghost log: Seq<Entry<P>>,
    ghost c: P::Consts,
    ghost perm: Option<Perm<P>>,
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
    spec fn inv(self) -> bool { handle_ok::<P>(self.at.log, self.at.c, self.at.perm) }
}

impl<P: LocalInv> GLog<P> {
    /// The log's records.
    pub closed spec fn view(&self) -> Seq<Entry<P>> { self.log }

    /// The constants the log is bound to; no operation changes them.
    pub closed spec fn consts(&self) -> P::Consts { self.c }

    /// The permission the open segment is certified with, if it is.
    pub closed spec fn perm(&self) -> Option<Perm<P>> { self.perm }

    #[verifier::type_invariant]
    spec fn inv(self) -> bool { handle_ok::<P>(self.log, self.c, self.perm) }

    /// The handle with records `l`, constants `c` and no certification (specifications only).
    pub closed spec fn spec_of(l: Seq<Entry<P>>, c: P::Consts) -> Self { GLog { log: l, c: c, perm: None } }

    pub broadcast proof fn lemma_spec_of(l: Seq<Entry<P>>, c: P::Consts)
        ensures (#[trigger] Self::spec_of(l, c))@ == l, Self::spec_of(l, c).consts() == c, Self::spec_of(l, c).perm() is None,
    {
    }

    /// A handle with no certification is its records and constants.
    pub broadcast proof fn lemma_of_view(a: Self)
        requires a.perm() is None,
        ensures #[trigger] Self::spec_of(a@, a.consts()) == a,
    {
    }

    /// Two handles with the same records, constants and permission are the same.
    pub proof fn lemma_ext(a: Self, b: Self)
        requires a@ == b@, a.consts() == b.consts(), a.perm() == b.perm(),
        ensures a == b,
    {
    }

    /// What the type guarantees, for a caller to use.
    pub proof fn lemma_ok(tracked &self)
        ensures handle_ok::<P>(self@, self.consts(), self.perm()),
    {
        use_type_invariant(self);
    }

    /// The empty log of a fresh node. (Its callers are listed in `scripts/glog_negative_controls.sh`.)
    pub proof fn new(c: P::Consts) -> (tracked r: Self)
        ensures r == Self::spec_of(Seq::<Entry<P>>::empty(), c),
    {
        lemma_empty_log_refines::<P>(c);
        let l = Seq::<Entry<P>>::empty();
        assert(last_boundary::<P>(l) == 0);
        lemma_fully_closed_props::<P>(l);
        GLog { log: l, c: c, perm: None }
    }

    /// Opens a segment with the opener `e` (a receipt or a tick).
    pub proof fn open(tracked &mut self, e: Entry<P>)
        requires fully_closed::<P>(old(self)@), is_opener::<P>(e),
        ensures self@ == old(self)@.push(e), self.consts() == old(self).consts(), self.perm() is None,
    {
        use_type_invariant(&*self);
        lemma_seg_open::<P>(self.log, e, self.c);
        *self = GLog { log: self.log.push(e), c: self.c, perm: None };
    }

    /// Records one write to protocol state. A write needs no certification: what it must be is settled at the close.
    pub proof fn set(tracked &mut self, f: P::Field, v: P::Value)
        ensures self@ == old(self)@.push(Entry::<P>::Set(f, v)), self.consts() == old(self).consts(), self.perm() == old(self).perm(),
    {
        use_type_invariant(&*self);
        lemma_seg_set::<P>(self.log, f, v, self.c);
        lemma_last_boundary_push_non_close::<P>(self.log, Entry::<P>::Set(f, v));
        let l2 = self.log.push(Entry::<P>::Set(f, v));
        assert(last_boundary::<P>(l2) <= self.log.len()) by { crate::protocol::ghost_log_core::lemma_last_boundary_is_boundary::<P>(self.log); }
        assert(!fully_closed::<P>(l2));
        if self.perm is Some {
            assert(certified::<P>(l2, self.c, self.perm.unwrap()));
        }
        *self = GLog { log: self.log.push(Entry::<P>::Set(f, v)), c: self.c, perm: self.perm };
    }

    /// Records a host-boundary mark on a closed log.
    pub proof fn mark(tracked &mut self, m: P::Mark)
        requires fully_closed::<P>(old(self)@),
        ensures self@ == old(self)@.push(Entry::<P>::Mark(m)), self.consts() == old(self).consts(), self.perm() is None,
    {
        use_type_invariant(&*self);
        lemma_push_mark::<P>(self.log, m, self.c);
        lemma_fully_closed_props::<P>(self.log.push(Entry::<P>::Mark(m)));
        *self = GLog { log: self.log.push(Entry::<P>::Mark(m)), c: self.c, perm: None };
    }

    /// Certifies the open segment: from its start state, `perm` is its label's action and the label fits its
    /// trigger. Done once per segment, before its first send; the permission is fixed from here to the close.
    pub proof fn certify(tracked &mut self, perm: Perm<P>)
        requires
            old(self).perm() is None,
            !fully_closed::<P>(old(self)@),
            certified::<P>(old(self)@, old(self).consts(), perm),
        ensures self@ == old(self)@, self.consts() == old(self).consts(), self.perm() == Some(perm),
    {
        use_type_invariant(&*self);
        assert(perm.sends.take(0) =~= Seq::<P::Msg>::empty());
        *self = GLog { log: self.log, c: self.c, perm: Some(perm) };
    }

    /// Records a send: the segment is certified, and `m` is the next message its permission names.
    pub proof fn send(tracked &mut self, dst: int, m: P::Msg)
        requires
            old(self).perm() is Some,
            next_send::<P>(old(self)@, old(self).perm().unwrap(), m),
        ensures self@ == old(self)@.push(Entry::<P>::Send(dst, m)), self.consts() == old(self).consts(), self.perm() == old(self).perm(),
    {
        use_type_invariant(&*self);
        let p = self.perm.unwrap();
        let n = seg_sends::<P>(self.log).len() as int;
        lemma_seg_send::<P>(self.log, dst, m, self.c);
        lemma_last_boundary_push_non_close::<P>(self.log, Entry::<P>::Send(dst, m));
        assert(p.sends.take(n + 1) =~= p.sends.take(n).push(p.sends[n]));
        *self = GLog { log: self.log.push(Entry::<P>::Send(dst, m)), c: self.c, perm: self.perm };
    }

    /// Closes the certified segment: the state reached and the messages sent are the permission's. The close
    /// shows nothing about the action: that was the certification's.
    pub proof fn close(tracked &mut self)
        requires
            old(self).perm() is Some,
            replay::<P>(old(self)@) == old(self).perm().unwrap().post,
            seg_sends::<P>(old(self)@) == old(self).perm().unwrap().sends,
        ensures
            self@ == old(self)@.push(Entry::<P>::Close(old(self).perm().unwrap().label)), self.consts() == old(self).consts(),
            self.perm() is None, fully_closed::<P>(self@),
    {
        use_type_invariant(&*self);
        let p = self.perm.unwrap();
        lemma_seg_close::<P>(self.log, p.label, self.c);
        lemma_fully_closed_props::<P>(self.log.push(Entry::<P>::Close(p.label)));
        *self = GLog { log: self.log.push(Entry::<P>::Close(p.label)), c: self.c, perm: None };
    }

    /// Appends whole closed segments shown legal together (a step that computes its segments as a value): the
    /// log stays closed, so every send of `es` lies in a closed segment that is an action.
    pub proof fn extend_closed(tracked &mut self, es: Seq<Entry<P>>)
        requires
            fully_closed::<P>(old(self)@),
            log_inv::<P>(old(self)@ + es, old(self).consts()), wf::<P>(old(self)@ + es), fully_closed::<P>(old(self)@ + es),
        ensures *self == Self::spec_of(old(self)@ + es, old(self).consts()),
    {
        lemma_fully_closed_props::<P>(self.log + es);
        *self = GLog { log: self.log + es, c: self.c, perm: None };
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
        requires c@.is_prefix_of(old(self)@), c.handle().consts() == old(self).consts(),
        ensures *self == c.handle(),
    {
        use_type_invariant(&c);
        *self = GLog { log: c.at.log, c: c.at.c, perm: c.at.perm };
    }
}

// ---------------------------------------------------------------
// Any other guarded resource
// ---------------------------------------------------------------

/// A ghost resource with a rule: what every value of it satisfies, and which changes are allowed.
pub trait Guarded: Sized {
    /// The resource's value.
    type V;
    /// What the environment the rule reads is (constants, what is durable, ...): supplied by the caller at each
    /// change, never stored.
    type Env;

    /// The resource's invariant.
    spec fn ok(v: Self::V) -> bool;
    /// A change the rule allows, in environment `env`.
    spec fn step(pre: Self::V, post: Self::V, env: Self::Env) -> bool;
    /// A value a rollback may return to from `cur`.
    spec fn before(at: Self::V, cur: Self::V) -> bool;

    /// An allowed change keeps the invariant.
    proof fn lemma_step_ok(pre: Self::V, post: Self::V, env: Self::Env)
        requires Self::ok(pre), Self::step(pre, post, env),
        ensures Self::ok(post);
}

/// A guarded resource: its value changes only by `update` (an allowed change), `rollback` (to a checkpoint) and
/// `reset` (a restart: to a value the rule accepts on its own).
#[verifier::reject_recursive_types(R)]
pub tracked struct Guard<R: Guarded> {
    ghost v: R::V,
}

/// A point of a guarded resource to which it may be rolled back.
#[verifier::reject_recursive_types(R)]
pub tracked struct GuardPoint<R: Guarded> {
    ghost at: R::V,
}

impl<R: Guarded> GuardPoint<R> {
    pub closed spec fn view(&self) -> R::V { self.at }

    #[verifier::type_invariant]
    spec fn inv(self) -> bool { R::ok(self.at) }
}

impl<R: Guarded> Guard<R> {
    /// The resource's value.
    pub closed spec fn view(&self) -> R::V { self.v }

    #[verifier::type_invariant]
    spec fn inv(self) -> bool { R::ok(self.v) }

    /// The handle with value `v` (specifications only).
    pub closed spec fn spec_of(v: R::V) -> Self { Guard { v: v } }

    pub broadcast proof fn lemma_spec_of(v: R::V)
        ensures (#[trigger] Self::spec_of(v))@ == v,
    {
    }

    /// A handle is its value.
    pub broadcast proof fn lemma_of_view(a: Self)
        ensures #[trigger] Self::spec_of(a@) == a,
    {
    }

    /// What the type guarantees, for a caller to use.
    pub proof fn lemma_ok(tracked &self)
        ensures R::ok(self@),
    {
        use_type_invariant(self);
    }

    /// A fresh resource, or a restarted one: any value the rule accepts on its own. (Its callers are listed in
    /// `scripts/glog_negative_controls.sh`.)
    pub proof fn new(v: R::V) -> (tracked r: Self)
        requires R::ok(v),
        ensures r@ == v, r == Self::spec_of(v),
    {
        Guard { v: v }
    }

    /// An allowed change.
    pub proof fn update(tracked &mut self, post: R::V, env: R::Env)
        requires R::step(old(self)@, post, env),
        ensures self@ == post, *self == Self::spec_of(post),
    {
        use_type_invariant(&*self);
        R::lemma_step_ok(self.v, post, env);
        *self = Guard { v: post };
    }

    /// Marks the current point.
    pub proof fn checkpoint(tracked &self) -> (tracked c: GuardPoint<R>)
        ensures c@ == self@,
    {
        use_type_invariant(self);
        GuardPoint { at: self.v }
    }

    /// Returns to `c`, a checkpoint the rule allows returning to. The checkpoint is consumed.
    pub proof fn rollback(tracked &mut self, tracked c: GuardPoint<R>)
        requires R::before(c@, old(self)@),
        ensures self@ == c@, *self == Self::spec_of(c@),
    {
        use_type_invariant(&c);
        *self = Guard { v: c.at };
    }
}

} // verus!
