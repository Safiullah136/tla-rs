//! [QD9-2] A peer's ghost log, through the log's handle (`ghost_log_handle::GLog`; docs/ghost-log/qdrant/
//! roadmap.md §10).
//!
//! One operation, `al_apply`: the peer applied the operation at its next index and is about to answer its
//! clients. It records one closed segment in the order the send rule asks: the receipt of the entry (the opener),
//! the write of the peer's state, the certification of the segment as the spec's `Apply` (the handle's `certify`:
//! `node_step` from the segment's start state, with the machine's scope as its guard), then the answer (the send),
//! then the close, which only checks that what was permitted was recorded.
//!
//! `sent_last` is what the port's send interface requires of the log: the answer stands there as the last
//! segment's send.
use vstd::prelude::*;
use super::dist::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay_from, fully_closed, is_opener};
use crate::protocol::ghost_log_local::{LocalInv, seg_sends, lemma_seg_open_from, lemma_seg_set_from, lemma_seg_send_from, lemma_seg_close_from};
use crate::protocol::ghost_log_node::Perm;
use crate::protocol::ghost_log_handle::{GLog, GHist};
use crate::protocol::ghost_log_exec::picks;

verus! {

/// The node a peer's log replays to.
pub open spec fn pnode<M: Machine>(g: GLog<Apply<M>>) -> ANode<M> {
    replay_from::<Apply<M>>(g.start(), g@)
}

/// A peer's log between its segments: bound to its constants, a peer's, closed.
pub open spec fn plog_ok<M: Machine>(g: GLog<Apply<M>>, c: AConsts<M>) -> bool {
    &&& g.consts() == c
    &&& !c.log
    &&& fully_closed::<Apply<M>>(g@)
}

/// `m` stands in the log as the last segment's send.
pub open spec fn sent_last<M: Machine>(log: Seq<Entry<Apply<M>>>, m: AMsg<M>) -> bool {
    &&& log.len() >= 2
    &&& log[log.len() - 2] == Entry::<Apply<M>>::Send(0, m)
    &&& log.last() is Close
}

// ---------------------------------------------------------------
// The two I/O records, read off the log
// ---------------------------------------------------------------

/// The message a `Send` records.
pub open spec fn sent_of<M: Machine>() -> spec_fn(Entry<Apply<M>>) -> Option<AMsg<M>> {
    |e: Entry<Apply<M>>| match e { Entry::Send(_, m) => Some(m), _ => None }
}

/// The message a receipt names.
pub open spec fn recv_of<M: Machine>() -> spec_fn(Entry<Apply<M>>) -> Option<AMsg<M>> {
    |e: Entry<Apply<M>>| match e { Entry::Recv(_, m) => Some(m), _ => None }
}

/// The messages the log records as sent, in order.
pub open spec fn sent_rec<M: Machine>(log: Seq<Entry<Apply<M>>>) -> Seq<AMsg<M>> { picks(log, sent_of::<M>()) }

/// The messages the log records as received, in order.
pub open spec fn recv_rec<M: Machine>(log: Seq<Entry<Apply<M>>>) -> Seq<AMsg<M>> { picks(log, recv_of::<M>()) }

pub proof fn lemma_picks_push<M: Machine>(l: Seq<Entry<Apply<M>>>, e: Entry<Apply<M>>, f: spec_fn(Entry<Apply<M>>) -> Option<AMsg<M>>)
    ensures picks(l.push(e), f) == (match f(e) { Some(w) => picks(l, f).push(w), None => picks(l, f) }),
{
    assert(l.push(e).drop_last() =~= l);
}

/// THE PEER APPLIES the operation `o` at its next index, with the result `r` for its clients. Certified (the
/// machine's scope admits `o` at the peer's state), then recorded: the entry's receipt, the peer's new state, the
/// answer. The port hands the answer out through the send interface next.
pub proof fn al_apply<M: Machine>(tracked g: &mut GLog<Apply<M>>, o: M::O, r: M::R)
    requires
        plog_ok(*old(g), old(g).consts()),
        M::scope(old(g).consts().c, pnode(*old(g)).st, o),
    ensures
        plog_ok(*g, old(g).consts()), g.start() == old(g).start(),
        pnode(*g) == (ANode::<M> { ops: pnode(*old(g)).ops.push(o), st: M::next(old(g).consts().c, pnode(*old(g)).st, o) }),
        old(g)@.is_prefix_of(g@),
        g@.len() > 0 && g@.last() is Close,
        sent_last(g@, AMsg::<M>::Reply { from: old(g).consts().me, idx: pnode(*old(g)).ops.len() as int, o, r }),
        sent_rec(g@) == sent_rec(old(g)@).push(AMsg::<M>::Reply { from: old(g).consts().me, idx: pnode(*old(g)).ops.len() as int, o, r }),
        recv_rec(g@) == recv_rec(old(g)@).push(AMsg::<M>::Entry { to: old(g).consts().me, idx: pnode(*old(g)).ops.len() as int, o }),
{
    let s0 = g.start();
    let c = g.consts();
    let l0 = g@;
    let n0 = pnode(*g);
    let idx = n0.ops.len() as int;
    let post = ANode::<M> { ops: n0.ops.push(o), st: M::next(c.c, n0.st, o) };
    let opener = Entry::<Apply<M>>::Recv(0, AMsg::<M>::Entry { to: c.me, idx, o });
    let m = AMsg::<M>::Reply { from: c.me, idx, o, r };
    let label = ALabel::<M>::Apply { me: c.me, idx, o, r };
    g.lemma_ok();
    lemma_seg_open_from::<Apply<M>>(s0, l0, opener, c);
    g.open(opener);
    let l1 = g@;
    lemma_picks_push(l0, opener, sent_of::<M>());
    lemma_picks_push(l0, opener, recv_of::<M>());
    g.lemma_ok();
    lemma_seg_set_from::<Apply<M>>(s0, l1, AField::Node(post), (), c);
    g.set(AField::Node(post), ());
    let l2 = g@;
    lemma_picks_push(l1, Entry::<Apply<M>>::Set(AField::Node(post), ()), sent_of::<M>());
    lemma_picks_push(l1, Entry::<Apply<M>>::Set(AField::Node(post), ()), recv_of::<M>());
    let perm = Perm::<Apply<M>> { label, post, sends: seq![m] };
    assert(perm.sends.take(0) =~= Seq::<AMsg<M>>::empty());
    // certified: from the segment's start state, the permission is the spec's `Apply`
    g.certify(perm);
    g.lemma_ok();
    lemma_seg_send_from::<Apply<M>>(s0, l2, 0, m, c);
    g.send(0, m);
    assert(seg_sends::<Apply<M>>(g@) =~= seq![m]);
    let l3 = g@;
    lemma_picks_push(l2, Entry::<Apply<M>>::Send(0, m), sent_of::<M>());
    lemma_picks_push(l2, Entry::<Apply<M>>::Send(0, m), recv_of::<M>());
    g.close();
    lemma_picks_push(l3, Entry::<Apply<M>>::Close(label), sent_of::<M>());
    lemma_picks_push(l3, Entry::<Apply<M>>::Close(label), recv_of::<M>());
    g.lemma_ok();
    lemma_seg_close_from::<Apply<M>>(s0, l3, label, c);
    assert(l0.is_prefix_of(g@)) by {
        assert forall|k: int| 0 <= k < l0.len() implies #[trigger] l0[k] == g@[k] by {}
    }
}

} // verus!
