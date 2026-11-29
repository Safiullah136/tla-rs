//! [QD9, QD11] The node's agreement log (docs/ghost-log/qdrant/roadmap.md §10, §12): this peer as a node of the
//! apply layer's distributed spec (`protocol/Qdrant/dist.rs`), with the machine that P3 compares (`QM`: the
//! compared part `hview`, the committed operations, `agree::p3_next` in `agree::p3_scope`).
//!
//! Since QD11 the agreement log is not kept: it is a reading of the node's one log (`ConsensusManager::events`).
//! `ard` reads the log's closes as the peer's record of applications and builds the agreement log from them
//! (`protocol/Qdrant/dist_log.rs`, `aread`): one `Apply` segment per application that completed and was in P3's
//! scope, until the first that was not (a service error, or an operation outside the scope); from there on the
//! reading is not alive, and nothing is claimed. That the reading is a certified log is a theorem about the
//! reading (`lemma_aread`, built through the handle), not an invariant the driver keeps.
//!
//! `agree_inv` is what the driver keeps: while the reading is alive, storage's compared part is the reading's
//! state (StateMatch). IOMatch's output half is the node's (`io_inv`: the answers the notifier was handed are the
//! answers the log's closes name). Port-owned.
#![allow(unused_imports)]
use vstd::prelude::*;

use super::*;
use super::p3::some_state;
use crate::ports::qdrant::agree;
use crate::ports::qdrant::couple::*;
use crate::ports::qdrant::csm::{ClusterState, NodeContext, ctx_shared};
use crate::ports::qdrant::ops::ConsensusOperations;
use crate::protocol::Qdrant::dist::*;
use crate::protocol::Qdrant::dist_log::*;
use crate::protocol::ghost_log_core::Entry;
use super::events::{Event, hist};

verus! {

/// The machine P3 compares: the compared part of the cluster state, the committed operations, the result a waiting
/// client is told, and the context every peer shares (L5: contexts differ in `peer_id` only).
/// [QD14] One committed entry handed to the operation applier, as the receive record keeps it (`recvd`, host.md
/// §8): the entry as it crossed, and the apply layer's message the peer read it as, `Some(Entry { to: me, idx: j,
/// o })` when its agreement log took it as its `j`-th operation, `None` when it did not (no operation, a peer
/// change, a service error, outside P3's scope, or the reading already stopped). The reading is fixed only once the
/// entry is applied, so it is kept with it: the run model's messages are the spec's.
pub struct QIo {
    pub entry: RaftEntry,
    pub msg: Option<AMsg<QM>>,
}

/// [QD14] The message an application read: the agreement log's new operation, if it took one.
pub open(crate) spec fn rx_reading<C: CollectionContainer>(m0: ConsensusManager<C>, m1: ConsensusManager<C>) -> Option<AMsg<QM>> {
    let (o0, o1) = (m0.aread().node.ops, m1.aread().node.ops);
    if o1.len() > o0.len() { Some(AMsg::Entry { to: m1.events@@.me, idx: o0.len() as int, o: o1[o0.len() as int] }) } else { None }
}

/// [QD14] The receive record's readings, in order, without the `None`s.
pub open spec fn rx_msgs(ios: Seq<QIo>) -> Seq<AMsg<QM>>
    decreases ios.len(),
{
    if ios.len() == 0 { Seq::empty() } else {
        rx_msgs(ios.drop_last()) + (match ios.last().msg { Some(w) => seq![w], None => Seq::<AMsg<QM>>::empty() })
    }
}

/// [QD14] The apply layer's entries for a peer's operations, in order.
pub open spec fn op_entries(me: int, ops: Seq<ConsensusOperations>) -> Seq<AMsg<QM>> {
    Seq::new(ops.len(), |j: int| AMsg::Entry { to: me, idx: j, o: ops[j] })
}

/// [§8.6] How the agreement log's entries read the receive record: every entry of the apply layer is a receipt, and it
/// reads a record entry whose reading it is.
pub open spec fn rx_reads() -> spec_fn(AMsg<QM>, Option<QIo>) -> bool {
    |e: AMsg<QM>, m: Option<QIo>| m is Some ==> m->Some_0.msg == Some(e)
}

/// [§8.6] crate::protocol::ghost_log_io::Match at a step, the receive half against the agreement log: every entry the log gained reads an entry the
/// record gained (the library's `recvd_among`); and, more, the readings gained are exactly those entries, in order.
pub open spec fn rx_step(r0: Seq<QIo>, r1: Seq<QIo>, me: int, o0: Seq<ConsensusOperations>, o1: Seq<ConsensusOperations>) -> bool {
    &&& crate::protocol::ghost_log_io::recvd_among(r0, r1, o0.len() as int, op_entries(me, o1), rx_reads())
    &&& rx_msgs(crate::protocol::ghost_log_io::gain(r0, r1)) == op_entries(me, o1).skip(o0.len() as int)
}

/// [§8.6] The readings of two runs of record entries.
pub proof fn lemma_rx_msgs_concat(a: Seq<QIo>, b: Seq<QIo>)
    ensures rx_msgs(a + b) == rx_msgs(a) + rx_msgs(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(rx_msgs(a) + rx_msgs(b) =~= rx_msgs(a));
    } else {
        lemma_rx_msgs_concat(a, b.drop_last());
        assert((a + b).drop_last() =~= a + b.drop_last());
        assert((a + b).last() == b.last());
        let t = match b.last().msg { Some(w) => seq![w], None => Seq::<AMsg<QM>>::empty() };
        assert((rx_msgs(a) + rx_msgs(b.drop_last())) + t =~= rx_msgs(a) + (rx_msgs(b.drop_last()) + t));
    }
}

/// [§8.6] Every reading comes from a record entry.
pub proof fn lemma_rx_msgs_from(g: Seq<QIo>, j: int)
    requires 0 <= j < rx_msgs(g).len(),
    ensures exists|t: int| 0 <= t < g.len() && (#[trigger] g[t]).msg == Some(rx_msgs(g)[j]),
    decreases g.len(),
{
    let d = g.drop_last();
    if j < rx_msgs(d).len() {
        lemma_rx_msgs_from(d, j);
        let t = choose|t: int| 0 <= t < d.len() && (#[trigger] d[t]).msg == Some(rx_msgs(d)[j]);
        assert(g[t] == d[t]);
    } else {
        assert(g[g.len() - 1].msg == Some(rx_msgs(g)[j]));
    }
}

/// [§8.6] The receive half at a step, from the lifetime form before and after it (`rx_inv`) and the record's gain.
pub proof fn lemma_rx_step(r0: Seq<QIo>, r1: Seq<QIo>, ms: Seq<QIo>, me: int, o0: Seq<ConsensusOperations>, o1: Seq<ConsensusOperations>)
    requires
        crate::protocol::ghost_log_io::recvd_gains(r0, r1, ms),
        rx_msgs(r0) == op_entries(me, o0), rx_msgs(r1) == op_entries(me, o1),
    ensures rx_step(r0, r1, me, o0, o1),
{
    crate::protocol::ghost_log_io::lemma_gain_of(r0, r1, ms);
    let g = crate::protocol::ghost_log_io::gain(r0, r1);
    lemma_rx_msgs_concat(r0, g);
    let e1 = op_entries(me, o1);
    assert(rx_msgs(g) =~= e1.skip(o0.len() as int)) by {
        assert(rx_msgs(r0).len() == o0.len());
        assert forall|j: int| 0 <= j < rx_msgs(g).len() implies rx_msgs(g)[j] == e1[o0.len() + j] by {
            assert((rx_msgs(r0) + rx_msgs(g))[o0.len() + j] == rx_msgs(g)[j]);
        }
    }
    assert forall|q: int| o0.len() as int <= q < e1.len() && rx_reads()(#[trigger] e1[q], None) implies
        exists|t: int| 0 <= t < g.len() && rx_reads()(e1[q], Some(#[trigger] g[t])) by {
        let j = q - o0.len();
        assert(rx_msgs(g)[j] == e1.skip(o0.len() as int)[j]);
        lemma_rx_msgs_from(g, j);
        let t = choose|t: int| 0 <= t < g.len() && (#[trigger] g[t]).msg == Some(rx_msgs(g)[j]);
        assert(rx_reads()(e1[q], Some(g[t])));
    }
}

/// [QD14] A crossing whose reading is the agreement log's new operation (or none, when it took none) keeps `rx_inv`.
pub proof fn lemma_rx_push(r0: Seq<QIo>, x: QIo, me: int, o0: Seq<ConsensusOperations>, o1: Seq<ConsensusOperations>)
    requires rx_msgs(r0) == op_entries(me, o0),
        o1 == o0 || exists|o: ConsensusOperations| o1 == #[trigger] o0.push(o),
        x.msg == (if o1.len() > o0.len() { Some(AMsg::Entry { to: me, idx: o0.len() as int, o: o1[o0.len() as int] }) } else { None }),
    ensures rx_msgs(r0.push(x)) == op_entries(me, o1),
{
    assert(r0.push(x).drop_last() =~= r0);
    if o1 == o0 {
        assert(rx_msgs(r0.push(x)) =~= rx_msgs(r0));
    } else {
        let o = choose|o: ConsensusOperations| o1 == #[trigger] o0.push(o);
        assert(op_entries(me, o1) =~= op_entries(me, o0).push(AMsg::Entry { to: me, idx: o0.len() as int, o: o }));
    }
}

/// [QD14] The entries of a run of crossings.
pub open spec fn io_entries(ios: Seq<QIo>) -> Seq<RaftEntry> {
    Seq::new(ios.len(), |k: int| ios[k].entry)
}

pub struct QM;

impl Machine for QM {
    type S = HView;
    type O = ConsensusOperations;
    type R = StorageResult<bool>;
    type C = NodeContext;

    open spec fn next(c: NodeContext, s: HView, o: ConsensusOperations) -> HView {
        agree::p3_next(some_state(s), c, o)
    }
    open spec fn scope(c: NodeContext, s: HView, o: ConsensusOperations) -> bool {
        agree::p3_scope(some_state(s), c, o)
    }
}

pub type QP = Apply<QM>;

/// The machine's step at a compared part is P3's at any state with that compared part, with the node's own context.
pub proof fn lemma_machine(s: ClusterState, ctx: NodeContext, o: ConsensusOperations)
    ensures
        QM::scope(ctx_shared(ctx), hview(s), o) == agree::p3_scope(s, ctx, o),
        QM::next(ctx_shared(ctx), hview(s), o) == agree::p3_next(s, ctx, o),
{
    let w = some_state(hview(s));
    assert(hview(w) == hview(s));
    agree::lemma_p3_same_hview(w, s, ctx_shared(ctx), o);
    agree::lemma_p3_ctx(s, ctx_shared(ctx), ctx, o);
}

/// The node's constants in the distributed spec: peer `i`, with the shared context.
pub open spec fn aconsts(i: int, ctx: NodeContext) -> AConsts<QM> {
    AConsts { log: false, me: i, c: ctx_shared(ctx) }
}

/// An application completed: a success, or the plan's rejection (not a service error).
pub open spec fn completed(r: StorageResult<bool>) -> bool {
    r is Ok || !(r->Err_0 is ServiceError)
}

/// A close of the log as the peer's record of an application.
pub open spec fn adone(s: Seg) -> ADone<QM> {
    ADone { o: s.op, r: s.r, completed: completed(s.r) }
}

/// The peer's record of applications: the log's closes.
pub open spec fn adones(ev: Seq<Event>) -> Seq<ADone<QM>> {
    hist(ev).map_values(|s: Seg| adone(s))
}

/// THE READING: peer `i`'s agreement log, from the node's log.
pub open spec fn ard(i: int, ctx: NodeContext, h0: HView, ev: Seq<Event>) -> ARead<QM> {
    aread::<QM>(aconsts(i, ctx), h0, adones(ev))
}

/// The answer the peer gives for the operation at index `idx`.
pub open spec fn reply_msg(i: int, idx: int, p: (ConsensusOperations, StorageResult<bool>)) -> AMsg<QM> {
    AMsg::Reply { from: i, idx, o: p.0, r: p.1 }
}

impl<C: CollectionContainer> ConsensusManager<C> {
    /// This node's agreement log, read off its log.
    pub open(crate) spec fn aread(self) -> ARead<QM> {
        ard(self.events@@.me, self.toc.spec_node_context(), self.events@@.h0, self.events@@.ev)
    }

    /// [QD14] IOMatch's input half over the lifetime, on P3's side: the receive record's readings, without the
    /// `None`s, are the agreement log's entries, in order (host.md §8).
    pub open(crate) spec fn rx_inv(self) -> bool {
        rx_msgs(self.recvd@@) == op_entries(self.events@@.me, self.aread().node.ops)
    }

    /// THE COUPLING of the agreement log with the driver. StateMatch, while the reading is alive: the driver's
    /// invariant, and storage's compared part is the reading's state.
    pub open spec fn agree_inv(self) -> bool {
        self.aread().alive ==> self.host_inv() && hview(self.storage()) == self.aread().node.st
    }
}

/// A close added to the log: the record of applications gains it.
pub proof fn lemma_adones_close(ev: Seq<Event>, s: Seg)
    ensures adones(ev.push(Event::Close(s))) == adones(ev).push(adone(s)),
{
    super::events::lemma_hist_close(ev, s);
    assert(adones(ev.push(Event::Close(s))) =~= adones(ev).push(adone(s)));
}

/// A longer log: the reading extends, and is alive only if it was.
pub proof fn lemma_ard_grows(i: int, ctx: NodeContext, h0: HView, a: Seq<Event>, b: Seq<Event>)
    requires a.is_prefix_of(b),
    ensures
        ard(i, ctx, h0, a).log.is_prefix_of(ard(i, ctx, h0, b).log),
        ard(i, ctx, h0, a).node.ops.is_prefix_of(ard(i, ctx, h0, b).node.ops),
        ard(i, ctx, h0, b).alive ==> ard(i, ctx, h0, a).alive,
{
    super::events::lemma_hist_grows(a, b);
    assert(adones(a).is_prefix_of(adones(b))) by {
        assert forall|k: int| 0 <= k < adones(a).len() implies adones(a)[k] == #[trigger] adones(b)[k] by {
            assert(hist(a)[k] == hist(b)[k]);
        }
    }
    lemma_aread_grows::<QM>(aconsts(i, ctx), h0, adones(a), adones(b));
}

/// The answers the reading's log records are the answers of the log's first closes: the operations it applied are
/// the first applications, all of them while it is alive.
pub proof fn lemma_ard_first(i: int, ctx: NodeContext, h0: HView, ev: Seq<Event>)
    ensures ({
        let a = ard(i, ctx, h0, ev);
        &&& a.node.ops.len() <= hist(ev).len()
        &&& a.rs.len() == a.node.ops.len()
        &&& a.alive ==> a.node.ops.len() == hist(ev).len()
        &&& forall|j: int| 0 <= j < a.node.ops.len() ==> a.node.ops[j] == (#[trigger] hist(ev)[j]).op && a.rs[j] == hist(ev)[j].r
    }),
{
    lemma_aread_first::<QM>(aconsts(i, ctx), h0, adones(ev));
    let a = ard(i, ctx, h0, ev);
    assert forall|j: int| 0 <= j < a.node.ops.len() implies a.node.ops[j] == (#[trigger] hist(ev)[j]).op && a.rs[j] == hist(ev)[j].r by {
        assert(adones(ev)[j] == adone(hist(ev)[j]));
    }
}

} // verus!
