//! [QD5d] The node's event log, as the paper's §4 builds it (host.md §4). The consensus thread records each storage
//! write of the operation it applies (`Act`) and closes the operation's segment when it completes (`Close`). A partial
//! snapshot recovery, which runs on an API thread outside consensus, records one event (`Env`), a closed segment of its
//! own. Because an operation's writes are separate critical sections, an `Env` event can fall inside the operation's
//! open segment. `group` brings each closed segment together: the `Env` events move ahead of the open consensus
//! segment. The three obligations: grouping only reorders (`lemma_group_perm`), it leaves the replayed state unchanged
//! (`lemma_group_valid`, GroupValid), and the grouped closed segments are legal spec actions (`log_legal`, LogLegal).
//! Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::csm::Action;
use crate::ports::qdrant::deps::*;
use crate::protocol::Qdrant::model as qm;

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

/// Grouping, event by event: the closed part (closed segments in the order they closed) and the open part (the
/// consensus thread's events since its last `Close`).
pub open spec fn grp(ev: Seq<Event>) -> (Seq<Event>, Seq<Event>)
    decreases ev.len(),
{
    if ev.len() == 0 {
        (Seq::empty(), Seq::empty())
    } else {
        let (out, pend) = grp(ev.drop_last());
        match ev.last() {
            Event::Act(a) => (out, pend.push(Event::Act(a))),
            Event::Env(e) => (out.push(Event::Env(e)), pend),
            Event::Close(s) => (out + pend.push(Event::Close(s)), Seq::empty()),
        }
    }
}

/// The grouped log: the closed segments, then the open effects.
pub open spec fn group(ev: Seq<Event>) -> Seq<Event> {
    grp(ev).0 + grp(ev).1
}

/// A closed consensus segment is legal for its reading: a step is the model's step from where the segment starts; a
/// stutter leaves the model's state; unknown claims nothing.
pub open spec fn seg_legal(start: HView, pend: Seq<Event>, s: Seg) -> bool {
    let end = ereplay(start, pend);
    match s.label {
        Label::Step(op) => qm::step(start.0, op) is Some && end.0 == qm::step(start.0, op).unwrap(),
        Label::Stutter => end.0 == start.0,
        Label::Unknown => true,
    }
}

/// LogLegal: every closed segment of the grouped log, from the state the closed segments before it leave, is legal.
/// An `Env` segment is the environment's stutter (its replay leaves the state by definition).
pub open spec fn log_legal(h: HView, ev: Seq<Event>) -> bool
    decreases ev.len(),
{
    if ev.len() == 0 {
        true
    } else {
        let prev = ev.drop_last();
        log_legal(h, prev) && match ev.last() {
            Event::Close(s) => seg_legal(ereplay(h, grp(prev).0), grp(prev).1, s),
            _ => true,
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

/// The open part holds only the consensus thread's writes.
pub open spec fn all_acts(pend: Seq<Event>) -> bool {
    forall|i: int| 0 <= i < pend.len() ==> #[trigger] pend[i] is Act
}

/// The writes of an open part, as actions.
pub open spec fn acts_in(pend: Seq<Event>) -> Seq<Action> {
    pend.map_values(|e: Event| e->Act_0)
}

pub proof fn lemma_grp_open_acts(ev: Seq<Event>)
    ensures all_acts(grp(ev).1),
    decreases ev.len(),
{
    if ev.len() > 0 {
        lemma_grp_open_acts(ev.drop_last());
        let (out, pend) = grp(ev.drop_last());
        if ev.last() is Act {
            assert forall|i: int| 0 <= i < pend.push(ev.last()).len() implies #[trigger] pend.push(ev.last())[i] is Act by {
                if i < pend.len() { assert(pend.push(ev.last())[i] == pend[i]); }
            }
        }
    }
}

/// Replaying an open part is stepping through its actions.
pub proof fn lemma_ereplay_acts(h: HView, pend: Seq<Event>)
    requires all_acts(pend),
    ensures ereplay(h, pend) == hsteps(h, acts_in(pend)),
    decreases pend.len(),
{
    if pend.len() > 0 {
        let d = pend.drop_last();
        assert forall|i: int| 0 <= i < d.len() implies #[trigger] d[i] is Act by { assert(d[i] == pend[i]); }
        lemma_ereplay_acts(h, d);
        assert(acts_in(pend).drop_last() =~= acts_in(d));
        assert(pend[pend.len() - 1] is Act);
    }
}

/// Obligation 1: grouping only reorders, it neither adds nor drops an event.
pub proof fn lemma_group_perm(ev: Seq<Event>)
    ensures group(ev).to_multiset() == ev.to_multiset(),
    decreases ev.len(),
{
    if ev.len() > 0 {
        let prev = ev.drop_last();
        lemma_group_perm(prev);
        let (out, pend) = grp(prev);
        let e = ev.last();
        assert(ev =~= prev.push(e));
        assert(group(prev) == out + pend);
        match e {
            Event::Act(a) => {
                assert(group(ev) =~= (out + pend).push(e));
            },
            Event::Env(x) => {
                assert(grp(ev) == (out.push(e), pend));
                vstd::seq_lib::lemma_multiset_commutative(out, pend);
                vstd::seq_lib::lemma_multiset_commutative(out.push(e), pend);
                assert(group(ev).to_multiset() =~= (out + pend).push(e).to_multiset());
            },
            Event::Close(s) => {
                assert(group(ev) =~= (out + pend).push(e));
            },
        }
    }
}

/// Obligation 2, GroupValid: replaying the grouped log reaches the state replaying the log reaches.
pub proof fn lemma_group_valid(h: HView, ev: Seq<Event>)
    ensures ereplay(h, group(ev)) == ereplay(h, ev),
    decreases ev.len(),
{
    if ev.len() > 0 {
        let prev = ev.drop_last();
        lemma_group_valid(h, prev);
        let (out, pend) = grp(prev);
        let e = ev.last();
        match e {
            Event::Act(a) => {
                assert(grp(ev) == (out, pend.push(e)));
                assert(group(ev) =~= (out + pend).push(e));
                assert((out + pend).push(e).drop_last() =~= out + pend);
                assert(ereplay(h, group(ev)) == hstep(ereplay(h, out + pend), a));
            },
            Event::Env(x) => {
                // the moved event: an environment write the model does not see
                assert(grp(ev) == (out.push(e), pend));
                lemma_ereplay_append(h, out.push(e), pend);
                lemma_ereplay_append(h, out, pend);
                assert(out.push(e).drop_last() =~= out);
                assert(ereplay(h, out.push(e)) == ereplay(h, out));
                assert(ereplay(h, ev) == ereplay(h, prev));
            },
            Event::Close(s) => {
                assert(grp(ev) == (out + pend.push(e), Seq::<Event>::empty()));
                assert(group(ev) =~= (out + pend).push(e));
                assert((out + pend).push(e).drop_last() =~= out + pend);
                assert(ereplay(h, group(ev)) == ereplay(h, out + pend));
                assert(ereplay(h, ev) == ereplay(h, prev));
            },
        }
    }
}

} // verus!
