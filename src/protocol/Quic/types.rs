//! [Q0] Stream identifiers, frames and errors of the abstract QUIC stream layer (docs/ghost-log/quinn/roadmap.md §3).
//!
//! Written from RFC 9000 §2–4 and §19, not from any implementation. Offsets are byte positions in one stream;
//! the frame encoding (variable-length integers, the 2^62 bound on the wire) belongs to an implementation's
//! codec and coupling, never to this spec.
use vstd::prelude::*;

verus! {

pub enum Side {
    Client,
    Server,
}

pub open spec fn other(s: Side) -> Side {
    match s {
        Side::Client => Side::Server,
        Side::Server => Side::Client,
    }
}

pub enum Dir {
    Bi,
    Uni,
}

/// A stream (RFC 9000 §2.1): who opened it, its directionality, and its index among the streams of that kind.
/// The 62-bit identifier is `index * 4 + type`; the spec keeps the three parts.
pub struct Sid {
    pub initiator: Side,
    pub dir: Dir,
    pub index: nat,
}

/// A pair of counters, one per directionality (RFC 9000 §4.6 counts bidirectional and unidirectional streams apart).
pub struct DirPair {
    pub bi: nat,
    pub uni: nat,
}

impl DirPair {
    pub open spec fn get(self, d: Dir) -> nat {
        match d {
            Dir::Bi => self.bi,
            Dir::Uni => self.uni,
        }
    }

    pub open spec fn set(self, d: Dir, v: nat) -> DirPair {
        match d {
            Dir::Bi => DirPair { bi: v, ..self },
            Dir::Uni => DirPair { uni: v, ..self },
        }
    }
}

/// The frames of the stream layer (RFC 9000 §19.4–19.11). Other frames do not touch its state.
pub enum Frame {
    /// STREAM (§19.8): `data` at offsets `off..off + data.len()`; with `fin`, the stream ends there.
    Stream { id: Sid, off: nat, data: Seq<u8>, fin: bool },
    /// RESET_STREAM (§19.4): the sender abandons the stream; its final size.
    ResetStream { id: Sid, final_size: nat },
    /// STOP_SENDING (§19.5): the receiver asks the sender to stop.
    StopSending { id: Sid },
    /// MAX_DATA (§19.9): the connection-level limit on data.
    MaxData { max: nat },
    /// MAX_STREAM_DATA (§19.10): a stream-level limit.
    MaxStreamData { id: Sid, max: nat },
    /// MAX_STREAMS (§19.11): the cumulative number of streams of one directionality the peer may open.
    MaxStreams { dir: Dir, max: nat },
}

/// The connection errors of the stream layer (RFC 9000 §20.1).
pub enum Error {
    /// STREAM_LIMIT_ERROR: a stream above the advertised limit (§4.6).
    StreamLimit,
    /// STREAM_STATE_ERROR: a frame for a stream in a state that does not allow it (§3, §19).
    StreamState,
    /// FLOW_CONTROL_ERROR: more data than advertised (§4.1).
    FlowControl,
    /// FINAL_SIZE_ERROR: a final size that changed or lies below data received (§4.5).
    FinalSize,
    /// FRAME_ENCODING_ERROR: a MAX_STREAMS above 2^60 (§4.6, §19.11).
    FrameEncoding,
    /// INTERNAL_ERROR: the endpoint cannot continue, e.g. a resource limit (§20.1); it closes on its own (`Step::Close`).
    Internal,
}

/// The largest cumulative stream count a MAX_STREAMS frame may carry (RFC 9000 §4.6: 2^60).
pub open spec fn max_stream_count() -> nat {
    0x1000_0000_0000_0000nat
}

/// One past the last offset of a STREAM frame's data.
pub open spec fn frame_end(off: nat, data: Seq<u8>) -> nat {
    off + data.len()
}

} // verus!
