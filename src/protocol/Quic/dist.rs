//! [Q4] Two endpoints and the network between them, for P6 (docs/ghost-log/quinn/spec.md §4). As TCP's model
//! (`protocol::Tcp::dist`): a grow-only set of frames. The network loses (a frame is never consumed), duplicates (a
//! frame is consumed any number of times) and reorders (any frame in the set may be consumed next); it delivers only
//! frames an endpoint emitted. Packets, acknowledgements and retransmission are the endpoints' business: a frame
//! emitted again is the same element of the set.
//!
//! Each endpoint has its own transport parameters (`Config`, and its initial limits in its own state). P6 needs no
//! agreement between the two sides' parameters, so the model assumes none.
use vstd::prelude::*;
use super::types::*;
use super::endpoint::*;

verus! {

/// A frame in flight, from endpoint `src` to the other one.
pub struct Packet {
    pub src: Side,
    pub frame: Frame,
}

pub struct DState {
    pub client: Endpoint,
    pub server: Endpoint,
    pub net: Set<Packet>,
}

pub open spec fn ep(ds: DState, p: Side) -> Endpoint {
    match p {
        Side::Client => ds.client,
        Side::Server => ds.server,
    }
}

pub open spec fn cfg(cc: Config, cs: Config, p: Side) -> Config {
    match p {
        Side::Client => cc,
        Side::Server => cs,
    }
}

/// An endpoint before any stream, with its own initial limits.
pub open spec fn fresh(e: Endpoint, me: Side) -> bool {
    e == init_endpoint(me, e.local_limit, e.remote_limit, e.window, e.peer_max_data)
}

pub open spec fn init(ds: DState) -> bool {
    &&& fresh(ds.client, Side::Client)
    &&& fresh(ds.server, Side::Server)
    &&& ds.net == Set::<Packet>::empty()
}

/// One endpoint takes one step: it consumes a frame the other one emitted, or emits one, or neither.
pub struct DStep {
    pub p: Side,
    pub step: Step,
    pub recv: Option<Frame>,
    pub sent: Option<Frame>,
}

pub open spec fn next(cc: Config, cs: Config, ds: DState, ds2: DState, d: DStep) -> bool {
    &&& match d.recv {
        Some(f) => ds.net.contains(Packet { src: other(d.p), frame: f }),
        None => true,
    }
    &&& endpoint_step(cfg(cc, cs, d.p), ep(ds, d.p), ep(ds2, d.p), d.recv, d.sent, d.step)
    &&& ep(ds2, other(d.p)) == ep(ds, other(d.p))
    &&& ds2.net == match d.sent {
        Some(f) => ds.net.insert(Packet { src: d.p, frame: f }),
        None => ds.net,
    }
}

pub open spec fn is_behavior(cc: Config, cs: Config, b: Seq<DState>, steps: Seq<DStep>) -> bool {
    &&& b.len() == steps.len() + 1
    &&& init(b[0])
    &&& forall|i: int| 0 <= i < steps.len() ==> #[trigger] next(cc, cs, b[i], b[i + 1], steps[i])
}

} // verus!
