//! [N0a] Segments and sequence-space arithmetic of the abstract TCP endpoint
//! (docs/ghost-log/smoltcp/roadmap.md §3.1).
//!
//! Sequence numbers are absolute offsets in the sender's sequence space, counted from its initial
//! sequence number: the SYN occupies offset 0, data byte `k` of the sender's stream occupies offset
//! `k + 1`, and the FIN occupies the offset after the last data byte (RFC 9293 §3.4: "the SYN is
//! considered to occur before the first actual data octet", "the FIN is considered to occur after the
//! last actual data octet"). The 32-bit wire value is `(iss + offset) mod 2^32`; that mapping lives in
//! the coupling of an implementation, never in this spec.
use vstd::prelude::*;

verus! {

/// A segment as one endpoint sees it. `seq` is in the sender's space, `ack` in the receiver's space
/// (the space of the endpoint the segment acknowledges). `wnd` is the advertised window in bytes: a
/// window scale (RFC 7323 §2) is part of how an implementation encodes it, not of the spec. Options
/// other than these and urgent data are not part of the safety spec (roadmap §3.2).
pub struct Segment {
    pub syn: bool,
    pub fin: bool,
    pub rst: bool,
    pub seq: int,
    pub ack: Option<int>,
    pub wnd: nat,
    pub payload: Seq<u8>,
}

pub struct Config {
    /// Maximum segment lifetime (RFC 9293 §3.4.2); TIME-WAIT lasts 2·MSL (§3.10.7.4, TIME-WAIT).
    pub msl: nat,
}

/// The sequence space a segment occupies (RFC 9293 §3.4: SEG.LEN counts SYN and FIN).
pub open spec fn seg_len(seg: Segment) -> nat {
    (if seg.syn { 1nat } else { 0nat }) + seg.payload.len() + (if seg.fin { 1nat } else { 0nat })
}

/// One past the last offset the segment occupies.
pub open spec fn seg_end(seg: Segment) -> int {
    seg.seq + seg_len(seg)
}

/// The stream index of the first payload byte: offset `seq` (plus one past a SYN), minus one.
pub open spec fn data_start(seg: Segment) -> int {
    seg.seq + (if seg.syn { 1int } else { 0int }) - 1
}

/// The stream index just past the payload; for a segment with FIN, where the FIN sits.
pub open spec fn data_end(seg: Segment) -> int {
    data_start(seg) + seg.payload.len()
}

/// `n` bytes of `m` from index `lo`, as a sequence.
pub open spec fn range(m: Map<nat, u8>, lo: nat, n: nat) -> Seq<u8> {
    Seq::new(n, |i: int| m[(lo + i) as nat])
}

} // verus!
