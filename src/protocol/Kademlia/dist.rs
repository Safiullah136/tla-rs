//! [K0] The distributed model: N nodes and a grow-only set of packets, as in the Raft model. A step is
//! one node's step; a consumed packet must be in the network, and when `Config::delta` is present it
//! must be consumed within `delta` of being sent (KG9).
//!
//! [A18-4] No global clock: a node's step carries the node's own clock reading (`now`), and a packet
//! carries its sender's reading (`sent_at`). The only comparison across nodes is `timely`: the
//! receiver's reading at the receipt is at most the sender's reading at the sending plus `delta`, which
//! on two real clocks bounds the delivery delay plus the receiver's clock lead over the sender.
use vstd::prelude::*;
use super::types::*;
use super::node::*;

verus! {

pub struct DState {
    pub nodes: Seq<Node>,
    pub net: Set<Packet>,
}

pub enum DStep {
    Node { p: nat, now: nat, step: Step, recv: Option<Packet>, sent: Set<Packet> },
}

pub open spec fn init(c: Config, s: DState) -> bool {
    &&& s.nodes.len() == c.n
    &&& forall|i: int| 0 <= i < c.n ==> #[trigger] s.nodes[i] == init_node(i as nat)
    &&& s.net == Set::<Packet>::empty()
}

pub open spec fn timely(c: Config, now: nat, pkt: Packet) -> bool {
    match c.delta { None => true, Some(d) => now <= pkt.sent_at + d }
}

pub open spec fn next(c: Config, s: DState, s2: DState, ds: DStep) -> bool {
    match ds {
        DStep::Node { p, now, step, recv, sent } => {
            &&& p < s.nodes.len()
            &&& match recv { Some(pkt) => s.net.contains(pkt) && timely(c, now, pkt), None => true }
            &&& s2.nodes.len() == s.nodes.len()
            &&& s2.nodes == s.nodes.update(p as int, s2.nodes[p as int])
            &&& node_step(c, now, s.nodes[p as int], s2.nodes[p as int], recv, sent, step)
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
