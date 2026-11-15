//! [A14 T1] The ghost operations, for any node that keeps a log: open a group,
//! record a write, a send, a mark, close the group, roll a dangling opener back.
//! A `LogNode` gives the library its log, its constants, one primitive (`push`:
//! append a record, change nothing else) and the frame that primitive keeps;
//! the operations here are written once over that and carry the core's facts:
//! `log_inv`, `wf`, `routed`, the replay, the segment views and the frame. An
//! implementation's own bundle (its coupling, its send rule, its certificates,
//! its outputs) it re-establishes after each, with the push lemmas of those
//! modules, most of them broadcast.
//!
//! The bodies come from raft-rs's `coupling.rs` (the `open_recv` … `settle`
//! family), generalized.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay, log_inv, fully_closed, is_opener, last_boundary, dangling_opener,
    lemma_replay_push_passive, lemma_last_boundary_push_non_close};
use crate::protocol::ghost_log_local::{LocalInv, wf, routed, seg_dsts_ok, seg_state, seg_sends, seg_trigger,
    lemma_seg_open, lemma_seg_set, lemma_seg_send, lemma_seg_close, lemma_push_mark, lemma_routed_push_non_close, lemma_routed_push_close,
    lemma_fully_closed_props};

verus! {

/// A node that keeps a ghost log.
pub trait LogNode<P: LocalInv>: Sized {
    /// The log.
    spec fn log(&self) -> Seq<Entry<P>>;
    /// The constants the node is bound to.
    spec fn consts(&self) -> P::Consts;
    /// Everything but the log is as before.
    spec fn frame(pre: &Self, post: &Self) -> bool;

    /// The one primitive: append a record and change nothing else.
    fn push(&mut self, Ghost(e): Ghost<Entry<P>>)
        ensures self.log() == old(self).log().push(e), self.consts() == old(self).consts(), Self::frame(old(self), self);

    /// Replace the log (the rollback of a dangling opener) and change nothing else.
    fn set_log(&mut self, Ghost(l): Ghost<Seq<Entry<P>>>)
        ensures self.log() == l, self.consts() == old(self).consts(), Self::frame(old(self), self);
}

/// The node's log refines and is well-formed. (Routing is carried conditionally:
/// each operation keeps `routed` when it held.)
pub open spec fn log_ok<P: LocalInv, N: LogNode<P>>(n: &N) -> bool {
    &&& log_inv::<P>(n.log(), n.consts())
    &&& wf::<P>(n.log())
}

/// Opens a group with the opener `e` (a receipt or a tick): a fresh segment whose
/// start state is the current replay.
pub fn open_group<P: LocalInv, N: LogNode<P>>(n: &mut N, Ghost(e): Ghost<Entry<P>>)
    requires log_ok::<P, N>(old(n)), fully_closed::<P>(old(n).log()), is_opener::<P>(e),
    ensures
        n.log() == old(n).log().push(e), n.consts() == old(n).consts(), N::frame(old(n), n),
        log_ok::<P, N>(n), routed::<P>(old(n).log()) ==> routed::<P>(n.log()),
        replay::<P>(n.log()) == replay::<P>(old(n).log()),
        seg_state::<P>(n.log()) == replay::<P>(old(n).log()),
        seg_sends::<P>(n.log()) == Seq::<P::Msg>::empty(),
        seg_trigger::<P>(n.log()) == Option::Some(e),
{
    let ghost l = n.log();
    let ghost c = n.consts();
    n.push(Ghost(e));
    proof {
        lemma_seg_open::<P>(l, e, c);
        if routed::<P>(l) { lemma_routed_push_non_close::<P>(l, e); }
    }
}

/// Records one write to protocol state.
pub fn record_set<P: LocalInv, N: LogNode<P>>(n: &mut N, Ghost(f): Ghost<P::Field>, Ghost(v): Ghost<P::Value>)
    requires log_ok::<P, N>(old(n)),
    ensures
        n.log() == old(n).log().push(Entry::<P>::Set(f, v)), n.consts() == old(n).consts(), N::frame(old(n), n),
        log_ok::<P, N>(n), routed::<P>(old(n).log()) ==> routed::<P>(n.log()),
        replay::<P>(n.log()) == P::apply(replay::<P>(old(n).log()), f, v),
        seg_state::<P>(n.log()) == seg_state::<P>(old(n).log()),
        seg_sends::<P>(n.log()) == seg_sends::<P>(old(n).log()),
        seg_trigger::<P>(n.log()) == seg_trigger::<P>(old(n).log()),
        last_boundary::<P>(n.log()) == last_boundary::<P>(old(n).log()),
{
    let ghost l = n.log();
    let ghost c = n.consts();
    let ghost e: Entry<P> = Entry::Set(f, v);
    n.push(Ghost(e));
    proof {
        lemma_seg_set::<P>(l, f, v, c);
        if routed::<P>(l) { lemma_routed_push_non_close::<P>(l, e); }
        lemma_last_boundary_push_non_close::<P>(l, e);
    }
}

/// Records a semantic send to `dst`.
pub fn record_send<P: LocalInv, N: LogNode<P>>(n: &mut N, Ghost(dst): Ghost<int>, Ghost(m): Ghost<P::Msg>)
    requires log_ok::<P, N>(old(n)),
    ensures
        n.log() == old(n).log().push(Entry::<P>::Send(dst, m)), n.consts() == old(n).consts(), N::frame(old(n), n),
        log_ok::<P, N>(n), routed::<P>(old(n).log()) ==> routed::<P>(n.log()),
        replay::<P>(n.log()) == replay::<P>(old(n).log()),
        seg_state::<P>(n.log()) == seg_state::<P>(old(n).log()),
        seg_sends::<P>(n.log()) == seg_sends::<P>(old(n).log()).push(m),
        seg_trigger::<P>(n.log()) == seg_trigger::<P>(old(n).log()),
        last_boundary::<P>(n.log()) == last_boundary::<P>(old(n).log()),
{
    let ghost l = n.log();
    let ghost c = n.consts();
    let ghost e: Entry<P> = Entry::Send(dst, m);
    n.push(Ghost(e));
    proof {
        lemma_seg_send::<P>(l, dst, m, c);
        if routed::<P>(l) { lemma_routed_push_non_close::<P>(l, e); }
        lemma_last_boundary_push_non_close::<P>(l, e);
    }
}

/// Records a host-boundary mark on a closed log: the closed prefix grows over it.
pub fn record_mark<P: LocalInv, N: LogNode<P>>(n: &mut N, Ghost(m): Ghost<P::Mark>)
    requires log_ok::<P, N>(old(n)), fully_closed::<P>(old(n).log()),
    ensures
        n.log() == old(n).log().push(Entry::<P>::Mark(m)), n.consts() == old(n).consts(), N::frame(old(n), n),
        log_ok::<P, N>(n), routed::<P>(old(n).log()) ==> routed::<P>(n.log()), fully_closed::<P>(n.log()),
        replay::<P>(n.log()) == replay::<P>(old(n).log()),
        seg_trigger::<P>(n.log()) == seg_trigger::<P>(old(n).log()),
{
    let ghost l = n.log();
    let ghost c = n.consts();
    let ghost e: Entry<P> = Entry::Mark(m);
    n.push(Ghost(e));
    proof {
        lemma_push_mark::<P>(l, m, c);
        if routed::<P>(l) { lemma_routed_push_non_close::<P>(l, e); }
    }
}

/// Closes the open segment as one action. The caller owes: the segment is the
/// action, the label fits the trigger, the sends went where the label says.
pub fn close_group<P: LocalInv, N: LogNode<P>>(n: &mut N, Ghost(label): Ghost<P::Label>)
    requires
        log_ok::<P, N>(old(n)),
        P::action_holds(label, seg_state::<P>(old(n).log()), replay::<P>(old(n).log()), old(n).consts(), seg_sends::<P>(old(n).log())),
        P::label_compatible(label, seg_trigger::<P>(old(n).log())),
        seg_dsts_ok::<P>(old(n).log(), label),
    ensures
        n.log() == old(n).log().push(Entry::<P>::Close(label)), n.consts() == old(n).consts(), N::frame(old(n), n),
        log_ok::<P, N>(n), routed::<P>(old(n).log()) ==> routed::<P>(n.log()), fully_closed::<P>(n.log()),
        replay::<P>(n.log()) == replay::<P>(old(n).log()),
        seg_state::<P>(n.log()) == replay::<P>(n.log()),
        seg_sends::<P>(n.log()) == Seq::<P::Msg>::empty(),
        seg_trigger::<P>(n.log()) == seg_trigger::<P>(old(n).log()),
{
    let ghost l = n.log();
    let ghost c = n.consts();
    proof { lemma_seg_close::<P>(l, label, c); }
    n.push(Ghost(Entry::Close(label)));
    proof {
        if routed::<P>(l) { lemma_routed_push_close::<P>(l, label); }
        lemma_fully_closed_props::<P>(n.log());
    }
}

// ---------------------------------------------------------------
// [SR] Certified before sent (docs/ghost-log/openraft/roadmap.md §0.7, the rule; raftrs/roadmap.md)
// ---------------------------------------------------------------

/// A permission: the action an open segment is to be, the state it ends in, and the messages it sends, in order.
#[verifier::reject_recursive_types(P)]
pub struct Perm<P: LocalInv> {
    pub label: P::Label,
    pub post: P::State,
    pub sends: Seq<P::Msg>,
}

/// The open segment of `log` is certified with `perm`: from the segment's start state, `perm` is its label's
/// action, and the label fits the segment's trigger. It reads the log through the segment's start state and
/// trigger only, which no record inside the segment changes: once certified, certified until the close.
pub open spec fn certified<P: LocalInv>(log: Seq<Entry<P>>, c: P::Consts, perm: Perm<P>) -> bool {
    &&& P::action_holds(perm.label, seg_state::<P>(log), perm.post, c, perm.sends)
    &&& P::label_compatible(perm.label, seg_trigger::<P>(log))
}

/// `m` is the next message `perm` permits after the sends recorded so far.
pub open spec fn next_send<P: LocalInv>(log: Seq<Entry<P>>, perm: Perm<P>, m: P::Msg) -> bool {
    &&& seg_sends::<P>(log).len() < perm.sends.len()
    &&& perm.sends.take(seg_sends::<P>(log).len() as int) == seg_sends::<P>(log)
    &&& perm.sends[seg_sends::<P>(log).len() as int] == m
}

/// [SR] Records a send of a certified segment: the segment is certified with `perm`, and `m` is the next message
/// `perm` permits. A send cannot be recorded before its action is shown legal.
pub fn record_send_cert<P: LocalInv, N: LogNode<P>>(n: &mut N, Ghost(dst): Ghost<int>, Ghost(m): Ghost<P::Msg>, Ghost(perm): Ghost<Perm<P>>)
    requires
        log_ok::<P, N>(old(n)),
        certified::<P>(old(n).log(), old(n).consts(), perm),
        next_send::<P>(old(n).log(), perm, m),
    ensures
        n.log() == old(n).log().push(Entry::<P>::Send(dst, m)), n.consts() == old(n).consts(), N::frame(old(n), n),
        log_ok::<P, N>(n), routed::<P>(old(n).log()) ==> routed::<P>(n.log()),
        replay::<P>(n.log()) == replay::<P>(old(n).log()),
        seg_state::<P>(n.log()) == seg_state::<P>(old(n).log()),
        seg_sends::<P>(n.log()) == seg_sends::<P>(old(n).log()).push(m),
        seg_trigger::<P>(n.log()) == seg_trigger::<P>(old(n).log()),
        last_boundary::<P>(n.log()) == last_boundary::<P>(old(n).log()),
        certified::<P>(n.log(), n.consts(), perm),
{
    record_send::<P, N>(n, Ghost(dst), Ghost(m));
}

/// [SR] Closes a certified segment: the state reached and the messages sent are the permission's. The close shows
/// nothing about the action: that was the certification's. (Routing, `seg_dsts_ok`, is not part of legality.)
pub fn close_group_cert<P: LocalInv, N: LogNode<P>>(n: &mut N, Ghost(perm): Ghost<Perm<P>>)
    requires
        log_ok::<P, N>(old(n)),
        certified::<P>(old(n).log(), old(n).consts(), perm),
        replay::<P>(old(n).log()) == perm.post,
        seg_sends::<P>(old(n).log()) == perm.sends,
        seg_dsts_ok::<P>(old(n).log(), perm.label),
    ensures
        n.log() == old(n).log().push(Entry::<P>::Close(perm.label)), n.consts() == old(n).consts(), N::frame(old(n), n),
        log_ok::<P, N>(n), routed::<P>(old(n).log()) ==> routed::<P>(n.log()), fully_closed::<P>(n.log()),
        replay::<P>(n.log()) == replay::<P>(old(n).log()),
        seg_state::<P>(n.log()) == replay::<P>(n.log()),
        seg_sends::<P>(n.log()) == Seq::<P::Msg>::empty(),
        seg_trigger::<P>(n.log()) == seg_trigger::<P>(old(n).log()),
{
    close_group::<P, N>(n, Ghost(perm.label));
}

/// Rolls a dangling opener back: the group opened on `l0` turned out to be a
/// no-op. A closed log is left as it is.
pub fn settle<P: LocalInv, N: LogNode<P>>(n: &mut N, Ghost(l0): Ghost<Seq<Entry<P>>>)
    requires
        log_inv::<P>(l0, old(n).consts()), wf::<P>(l0), routed::<P>(l0), fully_closed::<P>(l0),
        dangling_opener::<P>(old(n).log(), l0) || fully_closed::<P>(old(n).log()),
        log_ok::<P, N>(old(n)),
    ensures
        n.consts() == old(n).consts(), N::frame(old(n), n),
        log_ok::<P, N>(n), routed::<P>(old(n).log()) ==> routed::<P>(n.log()), fully_closed::<P>(n.log()),
        replay::<P>(n.log()) == replay::<P>(old(n).log()),
        n.log() == (if dangling_opener::<P>(old(n).log(), l0) { l0 } else { old(n).log() }),
{
    let ghost l = n.log();
    n.set_log(Ghost(if dangling_opener::<P>(l, l0) { l0 } else { l }));
    proof {
        if dangling_opener::<P>(l, l0) { lemma_replay_push_passive::<P>(l0, l.last()); }
    }
}

} // verus!
