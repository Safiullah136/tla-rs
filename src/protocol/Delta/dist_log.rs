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
{
    let s0 = g.start();
    let c = g.consts();
    let l0 = g@;
    let pre = wnode(*g);
    g.lemma_ok();
    lemma_seg_open_from::<DeltaD>(s0, l0, opener, c);
    g.open(opener);
    let l1 = g@;
    g.lemma_ok();
    lemma_seg_set_from::<DeltaD>(s0, l1, DField::Node(post), (), c);
    g.set(DField::Node(post), ());
    let l2 = g@;
    let perm = Perm::<DeltaD> { label, post, sends };
    assert(perm.sends.take(0) =~= Seq::<DMsg>::empty());
    // certified: from the segment's start state, the permission is the label's action
    g.certify(perm);
    g.lemma_ok();
    if sends.len() == 1 {
        lemma_seg_send_from::<DeltaD>(s0, l2, 0, sends[0], c);
        g.send(0, sends[0]);
        assert(seg_sends::<DeltaD>(g@) =~= sends);
    } else {
        assert(seg_sends::<DeltaD>(g@) =~= sends);
    }
    let l3 = g@;
    g.close();
    g.lemma_ok();
    crate::protocol::ghost_log_local::lemma_seg_close_from::<DeltaD>(s0, l3, label, c);
    assert(l0.is_prefix_of(g@)) by {
        assert forall|k: int| 0 <= k < l0.len() implies #[trigger] l0[k] == g@[k] by {}
    }
}

/// THE WRITER LEARNS: the store handed it the history `h`, which extends its view. The receipt joins the receive
/// record.
pub proof fn wl_learn(tracked g: &mut GLog<DeltaD>, tracked recvd: &mut GHist<DMsg>, h: Seq<DCommit>)
    requires
        wlog_ok(*old(g), old(g).consts()),
        wnode(*old(g)).hist.is_prefix_of(h),
    ensures
        wlog_ok(*g, old(g).consts()),
        wnode(*g) == (DNode { hist: h, ..wnode(*old(g)) }),
        old(g)@.is_prefix_of(g@),
        recvd@ == old(recvd)@.push(DMsg::Hist { to: old(g).consts().me, h }),
{
    let c = g.consts();
    let n0 = wnode(*g);
    let m = DMsg::Hist { to: c.me, h };
    wl_segment(g, Entry::<DeltaD>::Recv(0, m), DNode { hist: h, ..n0 }, DLabel::Learn { to: c.me, h }, Seq::<DMsg>::empty());
    recvd.push(m);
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
{
    let c = g.consts();
    let n0 = wnode(*g);
    let post = DNode { puts: n0.puts.push(PutRec { hv: n0.hist.take(v), known: n0.hist, t, wf }), ..n0 };
    let m = DMsg::Put { from: c.me, v, d: put_commit(c.id, t, wf) };
    wl_segment(g, Entry::<DeltaD>::Tick, post, DLabel::Attempt { v, t, wf }, seq![m]);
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
{
    let n0 = wnode(*g);
    wl_segment(g, Entry::<DeltaD>::Tick, DNode { told: Some(o), ..n0 }, DLabel::Tell { o }, Seq::<DMsg>::empty());
}

} // verus!
