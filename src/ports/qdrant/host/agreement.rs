//! [QD9-2, QD9-4] The node's agreement log (docs/ghost-log/qdrant/roadmap.md §10): this peer as a node of the
//! apply layer's distributed spec (`protocol/Qdrant/dist.rs`), with the machine that P3 compares (`QM`: the
//! compared part `hview`, the committed operations, `agree::p3_next` in `agree::p3_scope`).
//!
//! `AgreeLog` holds the peer's ghost log behind its handle (`GLog`), its receive record (the entries it applied;
//! the send record is the manager's `responses`), and the flag `live`: the log follows storage. The flag only
//! falls. It falls when an application does not complete (a service error: the entry is applied again after a
//! restart) or is of an operation outside P3's scope; from there on nothing is recorded and nothing is claimed.
//!
//! `agree_inv` is the coupling the driver keeps: while live, storage's compared part is the log's replay; and
//! IOMatch, both halves: the answers the log records are the first answers the notifier was handed (all of them
//! while live), and the receive record is the receipts the log names. Port-owned.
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
use crate::protocol::ghost_log_core::{Entry, log_inv_from};
use crate::protocol::ghost_log_local::wf;
use crate::protocol::ghost_log_handle::{GLog, GHist};

verus! {

/// The machine P3 compares: the compared part of the cluster state, the committed operations, the result a waiting
/// client is told, and the context every peer shares (L5: contexts differ in `peer_id` only).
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

pub struct AgreeLog {
    /// The peer's ghost log: one `Apply` segment per committed operation applied while live.
    pub log: Tracked<GLog<QP>>,
    /// IOMatch's input record: the entries the peer applied.
    pub recvd: Tracked<GHist<AMsg<QM>>>,
    /// The log follows storage. It only falls.
    pub live: Tracked<self::liveh::LiveH>,
}

/// The node's constants in the distributed spec: peer `i`, with the shared context.
pub open spec fn aconsts(i: int, ctx: NodeContext) -> AConsts<QM> {
    AConsts { log: false, me: i, c: ctx_shared(ctx) }
}

/// The peer's index among the spec's nodes.
pub open spec fn aidx(a: AgreeLog) -> int {
    a.log@.consts().me
}

/// What the handle guarantees of the log (`GLog::lemma_ok`), stated where the composition reads it.
pub open spec fn acert(a: AgreeLog) -> bool {
    &&& log_inv_from::<QP>(a.log@.start(), a.log@@, a.log@.consts())
    &&& wf::<QP>(a.log@@)
    &&& (a.log@@.len() == 0 || a.log@@.last() is Close)
}

/// The answer the peer gives for the operation at index `idx`.
pub open spec fn reply_msg(i: int, idx: int, p: (ConsensusOperations, StorageResult<bool>)) -> AMsg<QM> {
    AMsg::Reply { from: i, idx, o: p.0, r: p.1 }
}

/// THE SEND INTERFACE'S CONDITION (`notify_operation`): while the log is live, the answer stands in it as the last
/// segment's send, for the operation at the index the notifier's record has reached.
pub open spec fn reply_recorded(a: AgreeLog, n: int, o: ConsensusOperations, r: StorageResult<bool>) -> bool {
    a.live@@ ==> sent_last(a.log@@, AMsg::<QM>::Reply { from: aidx(a), idx: n, o, r })
}

impl<C: CollectionContainer> ConsensusManager<C> {
    /// THE COUPLING of the agreement log with the driver.
    pub open spec fn agree_inv(self) -> bool {
        let a = self.agree;
        let n = pnode(a.log@);
        &&& plog_ok(a.log@, aconsts(aidx(a), self.toc.spec_node_context()))
        &&& acert(a)
        // StateMatch, while live: the driver's invariant, and storage's compared part is the log's replay
        &&& a.live@@ ==> self.host_inv() && hview(self.storage()) == n.st
        // IOMatch, the output half: the answers the log records are the first the notifier was handed, in order;
        // all of them while live
        &&& sent_rec(a.log@@).len() == n.ops.len()
        &&& n.ops.len() <= self.responses@@.len()
        &&& a.live@@ ==> n.ops.len() == self.responses@@.len()
        &&& forall|j: int| #![trigger self.responses@@[j]] 0 <= j < n.ops.len() ==>
                sent_rec(a.log@@)[j] == reply_msg(aidx(a), j, self.responses@@[j]) && n.ops[j] == self.responses@@[j].0
        // IOMatch, the input half
        &&& a.recvd@@ == recv_rec(a.log@@)
    }
}

/// What a call may do to the agreement log: the same node, a longer log, and the flag only falls.
pub open spec fn agree_step(a: AgreeLog, b: AgreeLog) -> bool {
    &&& b.log@.consts() == a.log@.consts()
    &&& b.log@.start() == a.log@.start()
    &&& a.log@@.is_prefix_of(b.log@@)
    &&& b.live@@ ==> a.live@@
}

pub proof fn lemma_agree_step_trans(a: AgreeLog, b: AgreeLog, c: AgreeLog)
    requires agree_step(a, b), agree_step(b, c),
    ensures agree_step(a, c),
{
    assert forall|k: int| 0 <= k < a.log@@.len() implies a.log@@[k] == #[trigger] c.log@@[k] by {
        assert(a.log@@[k] == b.log@@[k]);
    }
}

impl AgreeLog {
    /// A fresh agreement log for peer `i` with context `ctx`, from the compared part `h`.
    pub fn new(Ghost(i): Ghost<int>, Ghost(ctx): Ghost<NodeContext>, Ghost(h): Ghost<HView>) -> (r: Self)
        ensures
            r.live@@, acert(r), plog_ok(r.log@, aconsts(i, ctx)),
            r.log@@ == Seq::<Entry<QP>>::empty(), r.recvd@@ == Seq::<AMsg<QM>>::empty(),
            r.log@.start() == (ANode::<QM> { ops: Seq::empty(), st: h }),
    {
        let tracked g: GLog<QP> = GLog::new_from(ANode::<QM> { ops: Seq::empty(), st: h }, aconsts(i, ctx));
        let tracked rc: GHist<AMsg<QM>> = GHist::new(Seq::empty());
        let tracked lv = self::liveh::LiveH::new(true);
        proof {
            GLog::<QP>::lemma_spec_of_from(ANode::<QM> { ops: Seq::empty(), st: h }, Seq::<Entry<QP>>::empty(), aconsts(i, ctx));
            g.lemma_ok();
        }
        AgreeLog { log: Tracked(g), recvd: Tracked(rc), live: Tracked(lv) }
    }
}

} // verus!

/// The flag behind an interface: it may only fall (a guarded resource of the common library).
pub mod liveh {
    use vstd::prelude::*;
    verus! {
    pub open spec fn live_ok(v: bool) -> bool { true }
    /// An allowed change: the flag stays, or falls.
    pub open spec fn live_step(pre: bool, post: bool, env: ()) -> bool { post ==> pre }
    /// No rollback: only the current value.
    pub open spec fn live_before(at: bool, cur: bool) -> bool { at == cur }
    } // verus!
    crate::protocol::ghost_log_handle::guarded_resource!(LiveH, LivePoint, bool, (), live_ok, live_step, live_before);
}
