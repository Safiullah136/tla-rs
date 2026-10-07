//! RFC 9293 TCP socket: the independent atomic model.
//!
//! Sequence numbers are decoded `u64` in `[0, 2^32)` (§3.2.3 serial space).
//! Receive-side stream content is keyed by *absolute offsets* from the
//! connection's first data octet, so `nat` offsets never wrap; send-side
//! octets are tracked as a history `tx_all` plus a dequeued prefix count
//! `tx_buf_start`, mirroring smoltcp's tx buffer (dequeue on ACK,
//! `tcp.rs:2181-2188`) over the enqueue-only `send` history.
//!
//! smoltcp's `remote_seq_no` is the **application read pointer**
//! (`tcp.rs:514-515`: "userspace reading n bytes adds n to remote_seq_no"),
//! its `rx_buffer` holds `[rcv_read, rcv_read + rx_len)` allocated octets
//! plus the assembler's unallocated tail, and RCV.NXT is
//! `remote_seq_no + rx_buffer.len()` (line 520), i.e. the offset
//! `rcv_read + rx_len`.
//!
//! Every rule cites its source: RFC 9293 sections, or the pinned smoltcp
//! lines where the two are known to differ (each such difference is a ledger
//! entry, not a silent assumption). The spec dispatch is **total** over
//! `(state, control)`: the port's catch-all arm can refine only actions whose
//! effect is "drop silently", which is why #815 (`(Established, Syn)`) becomes
//! a proof failure there.
use vstd::prelude::*;

use super::types::{Control, Endpoint, Segment, TcpState, Tuple, SEQ_HALF, SEQ_SPACE};

verus! {

/// Decoded listening endpoint (`tcp.rs:accepts` reads
/// `listen_endpoint.addr: Option<IpAddress>` and `port: u16`; port 0 means the
/// socket is not armed as a listener).
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct ListenEndpoint {
    pub addr: Option<u64>,
    pub port: u16,
}

/// A reply segment the socket may emit. Ghost; the port builds the wire form.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub struct Reply {
    pub seq: u64,
    pub ack: Option<u64>,
    pub control: Control,
    pub window: u32,
}

/// The reason a step emits its reply, for the ghost log.
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum ReplyKind {
    Ack,
    ChallengeAck,
    Rst,
}

/// Decoded socket state. Field names follow the RFC's SND/RCV vocabulary;
/// comments map each to smoltcp's fields. Ghost value: no derives.
pub struct Socket {
    pub state: TcpState,
    pub tuple: Option<Tuple>,
    pub listen: Option<ListenEndpoint>,

    // ---- Receive side (offsets index the peer's octet stream from 0) ----
    /// The sequence number of the peer's first data octet (peer IRS + 1;
    /// smoltcp `remote_seq_no` at connection setup, `tcp.rs:1993/2041`).
    pub rcv_irs: Option<u64>,
    /// Application byte count; the FIN sequence slot is tracked separately.
    /// Consumed application offsets are exactly `[0, rcv_read)`.
    pub rcv_read: nat,
    /// Every octet received so far, keyed by stream offset. The ring
    /// buffer's allocated region is `[rcv_read, rcv_read + rx_len)`; the
    /// assembler may hold further octets beyond that (unallocated).
    pub rcv_data: Map<nat, u8>,
    /// smoltcp `rx_buffer.len()`: octets written into the ring and not yet
    /// consumed by the application. RCV.NXT (offset) is `rcv_read + rx_len`.
    pub rx_len: nat,
    /// Highest offset accounting has reached: allocated ∪ assembler extent.
    /// A received FIN's octet sits at `rcv_end - 1` once consumed. There is
    /// no source field with exactly this role (assembler extent + FIN bit);
    /// the model needs it for the window/invariant arithmetic. Ledger note.
    pub rcv_end: nat,
    /// FIN received: `rcv_data` carries no octets at or after the FIN.
    pub rcv_fin: bool,
    /// Current hole count in the assembler within `[rcv_nxt, rcv_end)`
    /// (smoltcp `assembler` contigs; `TooManyHolesError` rule).
    pub rcv_holes: nat,
    /// The sequence number our last ACK advertised (smoltcp
    /// `remote_last_ack`, verbatim `Option<TcpSeqNumber>`). Anchors the
    /// acceptability window together with `rcv_adv_win`.
    pub rcv_adv_anchor: Option<u64>,
    /// Advertised window in octets at the last ACK (smoltcp `remote_last_win`
    /// unscaled: `remote_last_win << remote_win_shift`, `tcp.rs:1779-1784`).
    pub rcv_adv_win: nat,
    /// RFC 5961 §7 challenge-ACK throttle: a challenge ACK is allowed only
    /// once per second (smoltcp `challenge_ack_timer`; decoded to a latch).
    pub challenge_ready: bool,
    /// Receive buffer capacity in octets (smoltcp `rx_buffer.capacity()`).
    pub rcv_capacity: nat,

    // ---- Send side ----
    /// SND.UNA: oldest unacknowledged sequence number, SYN included
    /// (smoltcp `local_seq_no`).
    pub snd_una: u64,
    /// SND.NXT: highest sequence number transmitted so far
    /// (smoltcp `remote_last_seq`).
    pub snd_nxt: u64,
    /// Every octet handed to `send`, in order (the send stream history).
    pub tx_all: Seq<u8>,
    /// Octets acknowledged and dequeued from the tx buffer
    /// (smoltcp `tx_buffer.dequeue_allocated(ack_len)`); buffer content is
    /// `tx_all[tx_buf_start..]`.
    pub tx_buf_start: nat,
    /// Our ISS: the sequence number our SYN consumes (smoltcp
    /// `local_seq_no` at SYN-SENT entry).
    pub snd_iss: u64,
    /// Peer's advertised window in octets, current (smoltcp
    /// `remote_win_len`; the source re-scales on receipt,
    /// `tcp.rs:2133-2137`).
    pub snd_wnd: nat,
    /// Our FIN has been queued (transmitted and awaiting its ACK; smoltcp
    /// derives it from `State::FinWait1 | Closing | LastAck` + buffer state).
    pub snd_fin_queued: bool,
}

/// One atomic system step's effect. Ghost value: no derives.
pub struct Effect {
    pub socket: Socket,
    /// Replies emitted during the step (throttled challenge ACKs yield none).
    pub replies: Seq<Reply>,
}

// ---------------------------------------------------------------------------
// Sequence-space helpers (RFC 9293 §3.2.3)
// ---------------------------------------------------------------------------

/// The signed reading of `(a - b) mod 2^32` as an `i32` offset: `0` equal,
/// positive `a` precedes `b`, negative `a` trails `b`.
pub open spec fn seq_signed(a: u64, b: u64) -> int {
    let d = ((a as int) - (b as int)) % (SEQ_SPACE as int);
    if d <= SEQ_HALF as int { d } else { d - SEQ_SPACE as int }
}

/// Lift a serial number near RCV.NXT into the current absolute stream epoch.
/// The half-space restriction is relative to this frontier, not the initial
/// sequence number: connections may carry more than 2^32 application bytes.
pub open spec fn rcv_off(s: Socket, seq: u64) -> int {
    rcv_nxt(s) as int + seq_signed(seq, rcv_nxt_seq(s))
}

/// Serial numbers wrap; absolute receive-stream coordinates do not.
pub proof fn current_receive_epoch(s: Socket)
    requires s.rcv_irs.is_some(),
    ensures rcv_off(s, rcv_nxt_seq(s)) == rcv_nxt(s),
{}

/// Stream offset of `seq` relative to the socket's send stream base (the
/// octet after our SYN).
pub open spec fn snd_off(s: Socket, seq: u64) -> int {
    seq_signed(seq, snd_base_seq(s))
}

/// Sequence number of the first data octet of our send stream.
pub open spec fn snd_base_seq(s: Socket) -> u64 {
    ((s.snd_iss as int + 1) % (SEQ_SPACE as int)) as u64
}

/// `(rcv_irs + off) mod 2^32`: sequence number of receive-stream offset.
pub open spec fn seq_at(s: Socket, off: int) -> u64 {
    mod_space(s.rcv_irs.unwrap() as int + off)
}

/// `x mod 2^32` in `[0, 2^32)`.
pub open spec fn mod_space(x: int) -> u64 {
    (x % (SEQ_SPACE as int)) as u64
}

// ---------------------------------------------------------------------------
// Ownership (RFC 9293 §3.4; §3.10.7.2; RFC 5961 §3.2) — survey target 2
// ---------------------------------------------------------------------------

/// A connected socket owns exactly its 4-tuple's segments; a listening socket
/// owns any segment addressed to its listen endpoint except ACK and RST,
/// which can never select a listener. The port's `accepts` must equal this.
pub open spec fn accepts_spec(s: Socket, seg: Segment) -> bool {
    &&& s.state != TcpState::Closed
    &&& !(s.state == TcpState::Listen && (seg.ack.is_some() || seg.control == Control::Rst))
    &&& match s.tuple {
        | Some(t) => seg.dst == t.local && seg.src == t.remote,
        | None => listen_selected(s, seg),
    }
}

/// A listening socket owns any segment addressed to its endpoint. smoltcp
/// additionally requires `dst_port != 0` (`tcp.rs:1644-1647`).
pub open spec fn listen_selected(s: Socket, seg: Segment) -> bool {
    let l = s.listen.unwrap();
    &&& l.port != 0
    &&& seg.dst.port as u64 == l.port as u64
    &&& l.addr.is_none() || l.addr == Some(seg.dst.addr)
}

// ---------------------------------------------------------------------------
// Receive window (RFC 9293 §3.9.4; smoltcp `tcp.rs:1779-1889`)
// ---------------------------------------------------------------------------

/// RCV.NXT includes the FIN sequence slot, unlike the application byte count.
pub open spec fn rcv_nxt(s: Socket) -> nat {
    s.rcv_read + s.rx_len + (if s.rcv_fin { 1nat } else { 0nat })
}

/// RCV.NXT as a sequence number.
pub open spec fn rcv_nxt_seq(s: Socket) -> u64 {
    seq_at(s, rcv_nxt(s) as int)
}

/// Right edge of the acceptability window, as a sequence number: the anchor
/// of the last advertised ACK plus the advertised octets (smoltcp anchors
/// `window_end = remote_last_ack + (remote_last_win << remote_win_shift)`;
/// `remote_last_win` already stores the scaled octets and the shift is
/// re-applied, `tcp.rs:1779-1784`; the model stores unscaled octets, so the
/// edge reproduces the source's arithmetic exactly when `remote_win_shift=0`
/// and otherwise differs by the documented SDK behavior).
pub open spec fn rcv_window_end(s: Socket) -> int {
    match s.rcv_adv_anchor {
        Some(anchor) => rcv_off(s, anchor) + s.rcv_adv_win as int,
        None => rcv_off(s, rcv_nxt_seq(s)),
    }
}

/// (RFC 9293 §3.9.4 "Segment Acceptability Tests"; smoltcp encodes the same
/// predicate with explicit keep-alive/zero-window cases and a closer that
/// admits segment placement relative to `window_start`, not `RCV.NXT`.)
///
/// `window_start` is `RCV.NXT` (`remote_seq_no + rx_buffer.len()`); segments
/// starting at exactly `RCV.NXT` are acceptable; segments ahead of the right
/// edge are not (their data is ACK-only). The predicate below is the decoded
/// `segment_in_window` of `tcp.rs:1788-1866`, expressed in stream offsets
/// under the half-space premise.
pub open spec fn acceptable_spec(s: Socket, seg: Segment) -> bool {
    let lo = rcv_off(s, seg.seq);
    let seg_len = super::types::segment_len(seg) as int;
    let hi = lo + seg_len;
    if s.state == TcpState::Listen || s.state == TcpState::SynSent {
        // `tcp.rs:1795`: LISTEN and SYN-SENT have not synchronized the
        // receive path; payload is discarded before the window test.
        true
    } else {
        let start = rcv_nxt(s) as int;
        let end = rcv_window_end(s);
        if seg_len == 0 {
            // Zero-length segment: RFC 9293 §3.9.4 case 1 (SYN at
            // `RCV.NXT - 1`, keep-alive); smoltcp split this into a `(true,
            // true)` branch (`window_start == segment_start`) and the
            // generic `(true, false)`/`(true, _)` cases.
            if end == start {
                start == lo
            } else {
                start <= lo && lo < end
            }
        } else {
            (start <= lo && lo < end) || (start < hi && hi <= end)
        }
    }
}

} // verus!
