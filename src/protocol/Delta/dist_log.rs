//! [DL7-2] A writer's ghost log, through the log's handle (`ghost_log_handle::GLog`; docs/ghost-log/delta-rs/roadmap.md §9).
//!
//! Three operations, one per action of a writer in the distributed spec (`dist.rs`): it learns a history, it
//! attempts (certifies, then records the PUT request it is about to hand to the store), it tells its application.
//! Each records one closed segment in the order the send rule asks: the opener, the write of the node's state,
//! the certification of the segment as the spec's action (the handle's `certify`: `node_step` from the segment's
//! start state), then the send, then the close, which only checks that what was permitted was recorded.
//!
//! `sent_last` is what the port's send interface requires of the log: the request stands there as the last
//! segment's send.
use vstd::prelude::*;
use super::model::*;
use super::dist::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry, replay_from, fully_closed, is_opener};
use crate::protocol::ghost_log_local::{LocalInv, seg_state_from, seg_sends, seg_trigger, lemma_seg_open_from, lemma_seg_set_from, lemma_seg_send_from};
use crate::protocol::ghost_log_node::Perm;
use crate::protocol::ghost_log_handle::{GLog, GHist};
use crate::protocol::ghost_log_exec::picks;

verus! {

/// The node a writer's log replays to.
pub open spec fn wnode(g: GLog<DeltaD>) -> DNode {
    replay_from::<DeltaD>(g.start(), g@)
}

/// A writer's log between its segments: bound to its constants, from the empty node, closed.
pub open spec fn wlog_ok(g: GLog<DeltaD>, c: DConsts) -> bool {
    &&& g.consts() == c
    &&& g.start() == init_node()
    &&& !c.store
    &&& fully_closed::<DeltaD>(g@)
}

/// `m` stands in the log as the last segment's send.
pub open spec fn sent_last(log: Seq<Entry<DeltaD>>, m: DMsg) -> bool {
    &&& log.len() >= 2
    &&& log[log.len() - 2] == Entry::<DeltaD>::Send(0, m)
    &&& log.last() is Close
}

// ---------------------------------------------------------------
// The two I/O records, read off the log
// ---------------------------------------------------------------

/// The message a `Send` records.
pub open spec fn sent_of() -> spec_fn(Entry<DeltaD>) -> Option<DMsg> {
    |e: Entry<DeltaD>| match e { Entry::Send(_, m) => Some(m), _ => None }
}

/// The message a receipt names.
pub open spec fn recv_of() -> spec_fn(Entry<DeltaD>) -> Option<DMsg> {
    |e: Entry<DeltaD>| match e { Entry::Recv(_, m) => Some(m), _ => None }
}

/// The messages the log records as sent, in order.
pub open spec fn sent_rec(log: Seq<Entry<DeltaD>>) -> Seq<DMsg> { picks(log, sent_of()) }

/// The messages the log records as received, in order.
pub open spec fn recv_rec(log: Seq<Entry<DeltaD>>) -> Seq<DMsg> { picks(log, recv_of()) }

pub proof fn lemma_picks_push(l: Seq<Entry<DeltaD>>, e: Entry<DeltaD>, f: spec_fn(Entry<DeltaD>) -> Option<DMsg>)
    ensures picks(l.push(e), f) == (match f(e) { Some(w) => picks(l, f).push(w), None => picks(l, f) }),
{
    assert(l.push(e).drop_last() =~= l);
}

/// One closed segment: the opener, the node's new state, at most one message, the close. The segment is certified
/// as `label`'s action before the message is recorded.
proof fn wl_segment(tracked g: &mut GLog<DeltaD>, opener: Entry<DeltaD>, post: DNode, label: DLabel, sends: Seq<DMsg>)
    requires
        fully_closed::<DeltaD>(old(g)@), is_opener::<DeltaD>(opener), sends.len() <= 1,
        node_step(old(g).consts(), wnode(*old(g)), post, label, sends),
        DeltaD::label_compatible(label, Some(opener)),
    ensures
        g.consts() == old(g).consts(), g.start() == old(g).start(),
        fully_closed::<DeltaD>(g@),
        wnode(*g) == post,
        old(g)@.is_prefix_of(g@),
        sends.len() == 1 ==> sent_last(g@, sends[0]),
        sent_rec(g@) == sent_rec(old(g)@) + sends,
        g@.len() > 0 && g@.last() is Close,
        recv_rec(g@) == (match recv_of()(opener) { Some(m) => recv_rec(old(g)@).push(m), None => recv_rec(old(g)@) }),
{
    let s0 = g.start();
    let c = g.consts();
    let l0 = g@;
    let pre = wnode(*g);
    g.lemma_ok();
    lemma_seg_open_from::<DeltaD>(s0, l0, opener, c);
    // the permission at the open: the label's action, its one write and its messages
    let perm = Perm::<DeltaD> { label, post, sends };
    let nowr = Seq::<(<DeltaD as LogProtocol>::Field, <DeltaD as LogProtocol>::Value)>::empty();
    crate::protocol::ghost_log_handle::lemma_after_pre::<DeltaD>(pre, true, DField::Node(post), (), nowr);
    assert(crate::protocol::ghost_log_handle::apply_all::<DeltaD>(post, nowr) == post) by {
        reveal_with_fuel(crate::protocol::ghost_log_handle::apply_all, 1);
    }
    let wrs = crate::protocol::ghost_log_handle::pre_if::<DeltaD>(true, DField::Node(post), (), nowr);
    assert(wrs.drop_first() =~= nowr);
    g.open_with(opener, perm, wrs);
    let l1 = g@;
    lemma_picks_push(l0, opener, sent_of());
    lemma_picks_push(l0, opener, recv_of());
    g.lemma_ok();
    lemma_seg_set_from::<DeltaD>(s0, l1, DField::Node(post), (), c);
    g.set_next(DField::Node(post), ());
    let l2 = g@;
    lemma_picks_push(l1, Entry::<DeltaD>::Set(DField::Node(post), ()), sent_of());
    lemma_picks_push(l1, Entry::<DeltaD>::Set(DField::Node(post), ()), recv_of());
    g.lemma_ok();
    if sends.len() == 1 {
        lemma_seg_send_from::<DeltaD>(s0, l2, 0, sends[0], c);
        g.send(0, sends[0]);
        lemma_picks_push(l2, Entry::<DeltaD>::Send(0, sends[0]), sent_of());
        lemma_picks_push(l2, Entry::<DeltaD>::Send(0, sends[0]), recv_of());
        assert(sent_rec(l2) + sends =~= sent_rec(l2).push(sends[0]));
        assert(seg_sends::<DeltaD>(g@) =~= sends);
    } else {
        assert(seg_sends::<DeltaD>(g@) =~= sends);
        assert(sent_rec(l2) + sends =~= sent_rec(l2));
    }
    let l3 = g@;
    g.close_done();
    lemma_picks_push(l3, Entry::<DeltaD>::Close(label), sent_of());
    lemma_picks_push(l3, Entry::<DeltaD>::Close(label), recv_of());
    g.lemma_ok();
    crate::protocol::ghost_log_local::lemma_seg_close_from::<DeltaD>(s0, l3, label, c);
    assert(l0.is_prefix_of(g@)) by {
        assert forall|k: int| 0 <= k < l0.len() implies #[trigger] l0[k] == g@[k] by {}
    }
}

/// THE WRITER LEARNS: the store handed it the history `h`, which extends its view. [DL8] The receipt is the reading of
/// a store's answer the port's receive record holds (`coupling/writer.rs::recvs_answered`); the learning writes the log
/// only.
pub proof fn wl_learn(tracked g: &mut GLog<DeltaD>, h: Seq<DCommit>)
    requires
        wlog_ok(*old(g), old(g).consts()),
        wnode(*old(g)).hist.is_prefix_of(h),
    ensures
        wlog_ok(*g, old(g).consts()),
        wnode(*g) == (DNode { hist: h, ..wnode(*old(g)) }),
        old(g)@.is_prefix_of(g@),
        recv_rec(g@) == recv_rec(old(g)@).push(DMsg::Hist { to: old(g).consts().me, h }),
        sent_rec(g@) == sent_rec(old(g)@),
        g@.len() > 0 && g@.last() is Close,
{
    let c = g.consts();
    let n0 = wnode(*g);
    let m = DMsg::Hist { to: c.me, h };
    let ghost l0 = g@;
    wl_segment(g, Entry::<DeltaD>::Recv(0, m), DNode { hist: h, ..n0 }, DLabel::Learn { to: c.me, h }, Seq::<DMsg>::empty());
    assert(sent_rec(l0) + Seq::<DMsg>::empty() =~= sent_rec(l0));
}

/// THE WRITER ATTEMPTS: certified (its view shows it nowhere, every earlier request lost, and `guar`: under the
/// rely of the history below `v` its commit lands there), the request is recorded. The port hands it to the store
/// through the send interface next.
pub proof fn wl_attempt(tracked g: &mut GLog<DeltaD>, v: int, t: Txn, wf: bool)
    requires
        wlog_ok(*old(g), old(g).consts()),
        0 <= v <= wnode(*old(g)).hist.len(),
        wnode(*old(g)).told is None,
        absent_s(wnode(*old(g)).hist, old(g).consts().id),
        forall|j: int| 0 <= j < wnode(*old(g)).puts.len() ==> (#[trigger] wnode(*old(g)).puts[j]).hv.len() < wnode(*old(g)).hist.len(),
        guar(old(g).consts(), wnode(*old(g)).hist.take(v), t, wf),
    ensures
        wlog_ok(*g, old(g).consts()),
        wnode(*g) == (DNode { puts: wnode(*old(g)).puts.push(PutRec { hv: wnode(*old(g)).hist.take(v), known: wnode(*old(g)).hist, t, wf }), ..wnode(*old(g)) }),
        old(g)@.is_prefix_of(g@),
        sent_last(g@, DMsg::Put { from: old(g).consts().me, v, d: put_commit(old(g).consts().id, t, wf) }),
        sent_rec(g@) == sent_rec(old(g)@).push(DMsg::Put { from: old(g).consts().me, v, d: put_commit(old(g).consts().id, t, wf) }),
        recv_rec(g@) == recv_rec(old(g)@),
        g@.len() > 0 && g@.last() is Close,
{
    let c = g.consts();
    let n0 = wnode(*g);
    let post = DNode { puts: n0.puts.push(PutRec { hv: n0.hist.take(v), known: n0.hist, t, wf }), ..n0 };
    let m = DMsg::Put { from: c.me, v, d: put_commit(c.id, t, wf) };
    let ghost l0 = g@;
    wl_segment(g, Entry::<DeltaD>::Tick, post, DLabel::Attempt { v, t, wf }, seq![m]);
    assert(sent_rec(l0) + seq![m] =~= sent_rec(l0).push(m));
}

/// THE WRITER TELLS its application.
pub proof fn wl_tell(tracked g: &mut GLog<DeltaD>, o: Outcome)
    requires
        wlog_ok(*old(g), old(g).consts()),
        wnode(*old(g)).told is None,
        tell_ok(old(g).consts(), wnode(*old(g)), o),
    ensures
        wlog_ok(*g, old(g).consts()),
        wnode(*g) == (DNode { told: Some(o), ..wnode(*old(g)) }),
        old(g)@.is_prefix_of(g@),
        sent_rec(g@) == sent_rec(old(g)@), recv_rec(g@) == recv_rec(old(g)@),
        g@.len() > 0 && g@.last() is Close,
{
    let n0 = wnode(*g);
    let ghost l0 = g@;
    wl_segment(g, Entry::<DeltaD>::Tick, DNode { told: Some(o), ..n0 }, DLabel::Tell { o }, Seq::<DMsg>::empty());
    assert(sent_rec(l0) + Seq::<DMsg>::empty() =~= sent_rec(l0));
}

} // verus!
