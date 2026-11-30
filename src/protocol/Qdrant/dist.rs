//! [QD9-1] The distributed spec of the apply layer (docs/ghost-log/qdrant/roadmap.md §10): peers that apply one
//! committed sequence of operations, each to its own copy of a deterministic state machine.
//!
//! Nodes. Node 0 is the committed log: what consensus (Raft, below this layer) gives the peers. It commits
//! operations in one order and serves the operation at an index to a peer. Nodes 1.. are the peers: a peer applies
//! the operation at its next index, when the machine's scope admits it there, and answers the operation's waiting
//! clients.
//!
//! The spec is generic in the machine (`Machine`): its state, its operations, the result a client is told, a
//! constant the peers share, the step `next`, and the scope `scope` (the operations the step is defined for at a
//! state). A peer whose next operation is outside the scope takes no step: it stops, and the spec says nothing of
//! it from there on.
//!
//! Safety (`dist_compose.rs`): every peer's state is the machine run over a prefix of the committed log, so two
//! peers that applied the same number of operations hold the same state (agreement); and an answer for the
//! operation at an index was sent only by a peer that had applied it (responses).
//!
//! Messages are never removed from the network (a set that grows): a retransmission is a re-read.
use vstd::prelude::*;
use crate::protocol::ghost_log_core::{LogProtocol, Entry};
use crate::protocol::ghost_log_local::LocalInv;

verus! {

/// The replicated state machine: deterministic, with a scope.
pub trait Machine: Sized {
    /// The machine's state (what the peers agree on).
    type S;
    /// A committed operation.
    type O;
    /// What a waiting client is told.
    type R;
    /// What the peers share besides the log (a configuration).
    type C;

    /// The state after the operation, where the scope admits it.
    spec fn next(c: Self::C, s: Self::S, o: Self::O) -> Self::S;
    /// The step is defined for `o` at `s`.
    spec fn scope(c: Self::C, s: Self::S, o: Self::O) -> bool;
}

// ---------------------------------------------------------------
// Messages, node state, labels
// ---------------------------------------------------------------

pub enum AMsg<M: Machine> {
    /// The committed log to peer `to`: the operation at index `idx`.
    Entry { to: int, idx: int, o: M::O },
    /// Peer `from` to the clients waiting on the operation at `idx`: its result.
    Reply { from: int, idx: int, o: M::O, r: M::R },
}

/// A node. The committed log keeps `ops` (the committed sequence; its `st` is unused). A peer keeps the operations
/// it has applied, in order, and its machine's state.
pub struct ANode<M: Machine> {
    pub ops: Seq<M::O>,
    pub st: M::S,
}

pub enum ALabel<M: Machine> {
    /// The log commits one more operation.
    Commit { o: M::O },
    /// The log serves the operation at `idx` to peer `to`.
    Serve { to: int, idx: int },
    /// Peer `me` applies the operation at its next index and answers its clients with `r`.
    Apply { me: int, idx: int, o: M::O, r: M::R },
}

pub enum AField<M: Machine> {
    Node(ANode<M>),
}

pub struct AConsts<M: Machine> {
    /// The node is the committed log.
    pub log: bool,
    /// The node's index.
    pub me: int,
    /// What the peers share.
    pub c: M::C,
}

/// The machine run over a sequence of operations.
pub open spec fn run<M: Machine>(c: M::C, s: M::S, ops: Seq<M::O>) -> M::S
    decreases ops.len(),
{
    if ops.len() == 0 { s } else { M::next(c, run::<M>(c, s, ops.drop_last()), ops.last()) }
}

// ---------------------------------------------------------------
// The node's actions
// ---------------------------------------------------------------

pub open spec fn node_step<M: Machine>(c: AConsts<M>, s: ANode<M>, s_: ANode<M>, label: ALabel<M>, sent: Seq<AMsg<M>>) -> bool {
    match label {
        ALabel::Commit { o } => {
            &&& c.log
            &&& s_ == (ANode::<M> { ops: s.ops.push(o), ..s })
            &&& sent == Seq::<AMsg<M>>::empty()
        },
        ALabel::Serve { to, idx } => {
            &&& c.log
            &&& 0 <= idx < s.ops.len()
            &&& s_ == s
            &&& sent == seq![AMsg::<M>::Entry { to, idx, o: s.ops[idx] }]
        },
        ALabel::Apply { me, idx, o, r } => {
            &&& !c.log
            &&& me == c.me
            &&& idx == s.ops.len()
            &&& M::scope(c.c, s.st, o)
            &&& s_ == (ANode::<M> { ops: s.ops.push(o), st: M::next(c.c, s.st, o) })
            &&& sent == seq![AMsg::<M>::Reply { from: c.me, idx, o, r }]
        },
    }
}

/// The node log's protocol.
pub struct Apply<M: Machine> {
    pub m: M,
}

impl<M: Machine> LogProtocol for Apply<M> {
    type State = ANode<M>;
    type Field = AField<M>;
    type Value = ();
    type Label = ALabel<M>;
    type Msg = AMsg<M>;
    type Consts = AConsts<M>;
    type Mark = ();
    open spec fn mark_expose(m: ()) -> bool { true }

    /// A node's start state is its own (the handle's `new_from`, `ComposeProtocol::init_of`): every peer starts from the
    /// configuration's state.
    open spec fn init() -> ANode<M> { arbitrary() }
    open spec fn apply(s: ANode<M>, f: AField<M>, v: ()) -> ANode<M> { match f { AField::Node(n) => n } }
    open spec fn enabled(s: ANode<M>, e: Entry<Self>) -> bool { true }
    open spec fn action_holds(label: ALabel<M>, s: ANode<M>, s_: ANode<M>, c: AConsts<M>, sent: Seq<AMsg<M>>) -> bool {
        node_step::<M>(c, s, s_, label, sent)
    }
    open spec fn init_ok(s: ANode<M>, c: AConsts<M>) -> bool { true }
    open spec fn next(s: ANode<M>, s_: ANode<M>, c: AConsts<M>) -> bool {
        exists|label: ALabel<M>, sent: Seq<AMsg<M>>| #[trigger] node_step::<M>(c, s, s_, label, sent)
    }

    proof fn lemma_init_ok(c: AConsts<M>) {
    }

    proof fn lemma_action_next(label: ALabel<M>, s: ANode<M>, s_: ANode<M>, c: AConsts<M>, sent: Seq<AMsg<M>>) {
        assert(node_step::<M>(c, s, s_, label, sent));
    }
}

impl<M: Machine> LocalInv for Apply<M> {
    /// A peer's `Apply` is triggered by the entry it names; the log's actions are spontaneous.
    open spec fn label_compatible(label: ALabel<M>, trigger: Option<Entry<Self>>) -> bool {
        match label {
            ALabel::Apply { me, idx, o, r } => trigger == Some(Entry::<Self>::Recv(0, AMsg::<M>::Entry { to: me, idx, o })),
            _ => trigger == Some(Entry::<Self>::Tick),
        }
    }
    open spec fn dst_ok(label: ALabel<M>, trigger: Option<Entry<Self>>, dst: int) -> bool { true }
}

// ---------------------------------------------------------------
// The distributed model
// ---------------------------------------------------------------

/// The run's configuration: the number of peers, the state every peer starts from, what they share.
pub struct ACfg<M: Machine> {
    pub peers: nat,
    pub s0: M::S,
    pub c: M::C,
}

pub struct AState<M: Machine> {
    pub nodes: Seq<ANode<M>>,
    pub net: Set<AMsg<M>>,
}

pub open spec fn nn<M: Machine>(cfg: ACfg<M>) -> int { cfg.peers as int + 1 }

pub open spec fn consts_of<M: Machine>(cfg: ACfg<M>, i: int) -> AConsts<M> {
    AConsts { log: i == 0, me: i, c: cfg.c }
}

pub open spec fn init_node<M: Machine>(cfg: ACfg<M>) -> ANode<M> {
    ANode { ops: Seq::empty(), st: cfg.s0 }
}

/// The committed sequence.
pub open spec fn committed<M: Machine>(ds: AState<M>) -> Seq<M::O> { ds.nodes[0].ops }

/// A message in the network: an entry is the committed operation at its index; an answer comes from a peer that
/// applied that operation at that index.
pub open spec fn msg_ok<M: Machine>(cfg: ACfg<M>, ds: AState<M>, m: AMsg<M>) -> bool {
    match m {
        AMsg::Entry { to, idx, o } => 0 <= idx < committed(ds).len() && committed(ds)[idx] == o,
        AMsg::Reply { from, idx, o, r } => 1 <= from < nn(cfg) && 0 <= idx < ds.nodes[from].ops.len() && ds.nodes[from].ops[idx] == o,
    }
}

/// A peer: it applied a prefix of the committed sequence, and its state is the machine's run over it.
pub open spec fn peer_ok<M: Machine>(cfg: ACfg<M>, ds: AState<M>, i: int) -> bool {
    &&& ds.nodes[i].ops.is_prefix_of(committed(ds))
    &&& ds.nodes[i].st == run::<M>(cfg.c, cfg.s0, ds.nodes[i].ops)
}

/// The distributed invariant.
pub open spec fn dinv_s<M: Machine>(cfg: ACfg<M>, ds: AState<M>) -> bool {
    &&& ds.nodes.len() == nn(cfg)
    &&& forall|i: int| 1 <= i < nn(cfg) ==> #[trigger] peer_ok(cfg, ds, i)
    &&& forall|m: AMsg<M>| #[trigger] ds.net.contains(m) ==> msg_ok(cfg, ds, m)
}

/// One step of node `i`: its state becomes `post` and its messages join the network.
pub open spec fn dstep_s<M: Machine>(cfg: ACfg<M>, ds: AState<M>, i: int, post: ANode<M>, sent: Seq<AMsg<M>>) -> AState<M> {
    AState { nodes: ds.nodes.update(i, post), net: ds.net.union(sent.to_set()) }
}

/// The distributed next-state relation: some node takes one of its actions; a peer's `Apply` consumes an entry
/// addressed in the network.
pub open spec fn dnext_s<M: Machine>(cfg: ACfg<M>, ds: AState<M>, ds_: AState<M>) -> bool {
    exists|i: int, label: ALabel<M>, sent: Seq<AMsg<M>>| #![trigger node_step::<M>(consts_of(cfg, i), ds.nodes[i], ds_.nodes[i], label, sent)]
        0 <= i < nn(cfg)
        && node_step::<M>(consts_of(cfg, i), ds.nodes[i], ds_.nodes[i], label, sent)
        && ds_ == dstep_s(cfg, ds, i, ds_.nodes[i], sent)
        && (label matches ALabel::Apply { me, idx, o, r } ==> ds.net.contains(AMsg::<M>::Entry { to: me, idx, o }))
}

} // verus!
