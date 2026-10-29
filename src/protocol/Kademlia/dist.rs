//! [K0] The distributed model: N nodes, a global clock and a grow-only set of packets, as in the
//! Raft model. A step is a clock tick or one node's step; a consumed packet must be in the network,
//! and when `Config::delta` is present it must be consumed within `delta` of being sent (KG9).
use vstd::prelude::*;
use super::types::*;
use super::node::*;

verus! {

pub struct DState {
    pub now: nat,
    pub nodes: Seq<Node>,
    pub net: Set<Packet>,
}

pub enum DStep {
    Tick { t: nat },
    Node { p: nat, step: Step, recv: Option<Packet>, sent: Set<Packet> },
}

pub open spec fn init(c: Config, s: DState) -> bool {
    &&& s.now == 0
    &&& s.nodes.len() == c.n
    &&& forall|i: int| 0 <= i < c.n ==> #[trigger] s.nodes[i] == init_node(i as nat)
    &&& s.net == Set::<Packet>::empty()
}

pub open spec fn timely(c: Config, now: nat, pkt: Packet) -> bool {
    match c.delta { None => true, Some(d) => now <= pkt.sent_at + d }
}

pub open spec fn next(c: Config, s: DState, s2: DState, ds: DStep) -> bool {
    match ds {
        DStep::Tick { t } => t >= s.now && s2 == DState { now: t, ..s },
        DStep::Node { p, step, recv, sent } => {
            &&& p < s.nodes.len()
            &&& match recv { Some(pkt) => s.net.contains(pkt) && timely(c, s.now, pkt), None => true }
            &&& s2.now == s.now
            &&& s2.nodes.len() == s.nodes.len()
            &&& s2.nodes == s.nodes.update(p as int, s2.nodes[p as int])
            &&& node_step(c, s.now, s.nodes[p as int], s2.nodes[p as int], recv, sent, step)
            &&& s2.net == s.net + sent
        },
    }
}

pub open spec fn is_behavior(c: Config, b: Seq<DState>, steps: Seq<DStep>) -> bool {
    &&& b.len() == steps.len() + 1
    &&& init(c, b[0])
    &&& forall|i: int| 0 <= i < steps.len() ==> #[trigger] next(c, b[i], b[i + 1], steps[i])
}

} // verus!
