//! [N0b] The two-endpoint model (docs/ghost-log/smoltcp/roadmap.md §3.1, §3.4): two endpoints and a
//! grow-only set of packets, as in the Raft model. The network loses (a packet is never consumed),
//! duplicates (a packet is consumed any number of times) and reorders (any packet in the set may be
//! consumed next); it delivers only what an endpoint emitted.
//!
//! [A18-2] No global clock: an endpoint's step carries the endpoint's own clock reading (`now`), which
//! its actions compare only with its own earlier readings (TIME-WAIT). S1–S3 need no relation between
//! the two endpoints' clocks; S4 (N0c) will relate them to real time.
//!
//! This model covers one connection: each endpoint opens once (`Listen` or `Connect` from its
//! initial state). Several incarnations of a 4-tuple, and the quiet-time argument that keeps their
//! segments apart, are S4's model (roadmap §3.4, N0c).
use vstd::prelude::*;
use super::types::*;
use super::endpoint::*;

verus! {

/// A segment in flight: from endpoint `src` (0 or 1) to the other one; `sent_at` is the sender's own
/// clock reading.
pub struct Packet {
    pub src: nat,
    pub seg: Segment,
    pub sent_at: nat,
}

pub struct DState {
    pub eps: Seq<Endpoint>,
    pub net: Set<Packet>,
}

pub enum DStep {
    Ep { p: nat, now: nat, step: Step, recv: Option<Packet>, sent: Option<Packet> },
}

pub open spec fn other(p: nat) -> nat {
    if p == 0 { 1 } else { 0 }
}

pub open spec fn seg_of(o: Option<Packet>) -> Option<Segment> {
    match o { Some(pk) => Some(pk.seg), None => None }
}

pub open spec fn opens(step: Step) -> bool {
    step == Step::Listen || step == Step::Connect
}

pub open spec fn init(s: DState) -> bool {
    &&& s.eps.len() == 2
    &&& s.eps[0] == init_endpoint()
    &&& s.eps[1] == init_endpoint()
    &&& s.net == Set::<Packet>::empty()
}

pub open spec fn next(c: Config, s: DState, s2: DState, ds: DStep) -> bool {
    match ds {
        DStep::Ep { p, now, step, recv, sent } => {
            &&& p < 2
            &&& s.eps.len() == 2
            &&& match recv { Some(pk) => s.net.contains(pk) && pk.src == other(p), None => true }
            &&& match sent { Some(pk) => pk.src == p && pk.sent_at == now, None => true }
            &&& opens(step) ==> s.eps[p as int].incarnation == 0
            &&& endpoint_step(c, now, s.eps[p as int], s2.eps[p as int], seg_of(recv), seg_of(sent), step)
            &&& s2.eps == s.eps.update(p as int, s2.eps[p as int])
            &&& s2.net == match sent { Some(pk) => s.net.insert(pk), None => s.net }
        },
    }
}

pub open spec fn is_behavior(c: Config, b: Seq<DState>, steps: Seq<DStep>) -> bool {
    &&& b.len() == steps.len() + 1
    &&& init(b[0])
    &&& forall|i: int| 0 <= i < steps.len() ==> #[trigger] next(c, b[i], b[i + 1], steps[i])
}

} // verus!
