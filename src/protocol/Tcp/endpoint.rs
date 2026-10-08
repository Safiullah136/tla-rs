//! [N0a] One TCP endpoint as an abstract state machine (docs/ghost-log/smoltcp/roadmap.md §3.1–§3.2).
//!
//! Written from RFC 9293, not from any implementation (roadmap §6). Each action is one guarded
//! transition. A step that consumes a segment names it in `recv`; a step that emits one names it in
//! `sent`. The spec says what TCP allows an endpoint to do, not how an implementation schedules it:
//! there are no timers, no congestion window, no Nagle rule, no RTT estimator and no buffer layout.
//! One received segment is usually several actions (its SYN, its ACK, its text, its FIN), taken in the
//! order of RFC 9293 §3.10.7.4.
//!
//! The RFC's eleven state names are not state here: they are a function of `open`, `peer_syn`, `una`,
//! the FIN flags and `reset` (roadmap §3.5).
use vstd::prelude::*;
use super::types::*;

verus! {

pub enum Open {
    /// CLOSED: no connection (initially, after a reset or after the connection finished).
    Closed,
    /// LISTEN: waiting for a SYN (RFC 9293 §3.10.1, passive OPEN).
    Listen,
    /// An active OPEN, or a LISTEN that received a SYN: the endpoint takes part in a connection.
    Active,
}

pub struct Endpoint {
    pub open: Open,
    /// Ghost: how many times `Listen` or `Connect` started a connection on this endpoint.
    pub incarnation: nat,
    /// The peer's SYN has been received: its sequence space is known (RFC 9293 §3.10.7.3–4, IRS).
    pub peer_syn: bool,

    // ---- the send side, offsets in this endpoint's own sequence space
    /// The bytes the application has written (RFC 9293 §3.10.2, SEND).
    pub out: Seq<u8>,
    /// The application has closed its side (§3.10.4); a FIN follows the last byte of `out`.
    pub fin_queued: bool,
    /// SND.UNA: every offset below `una` is acknowledged.
    pub una: nat,
    /// One past the highest offset ever emitted. Unlike SND.NXT this never goes back.
    pub max_sent: nat,
    /// The right edge of the peer's receive window, SND.UNA + SND.WND, as far as the peer ever
    /// advertised it (RFC 9293 §3.8.6). The largest edge rather than the latest: a window update that
    /// arrives out of order never makes the spec stricter.
    pub snd_edge: nat,

    // ---- the receive side, indices into the peer's byte stream
    /// Bytes received and stored, by stream index.
    pub rcvd: Map<nat, u8>,
    /// Every index below `rcv_nxt` is in `rcvd` (RCV.NXT is offset `rcv_nxt + 1`, plus one after a FIN).
    pub rcv_nxt: nat,
    /// How many bytes the application has read.
    pub consumed: nat,
    /// The peer's FIN has been received, at this stream index.
    pub peer_fin: Option<nat>,
    /// Ghost: everything the application has read in this incarnation, in order.
    pub app_in: Seq<u8>,

    // ---- closing
    /// The peer's FIN arrived before the application closed (CLOSE-WAIT, then LAST-ACK): no
    /// TIME-WAIT. An endpoint that closed first is in FIN-WAIT-1 even while its FIN is still queued
    /// behind data (RFC 9293 §3.10.4), and waits (§3.6.1, MUST-13).
    pub passive: bool,
    /// The start of the quiet time: when both FINs were done (the peer's received and this
    /// endpoint's acknowledged), moved to the time of every later emission. TIME-WAIT acknowledges a
    /// retransmitted FIN and restarts the 2·MSL timeout (§3.10.7.4, TIME-WAIT); tying the restart to
    /// the acknowledgment it sends keeps the rule observable.
    pub both_done_at: Option<nat>,
    /// The connection was reset.
    pub reset: bool,
}

pub open spec fn fresh(incarnation: nat, open: Open) -> Endpoint {
    Endpoint {
        open,
        incarnation,
        peer_syn: false,
        out: Seq::empty(),
        fin_queued: false,
        una: 0,
        max_sent: 0,
        snd_edge: 0,
        rcvd: Map::empty(),
        rcv_nxt: 0,
        consumed: 0,
        peer_fin: None,
        app_in: Seq::empty(),
        passive: false,
        both_done_at: None,
        reset: false,
    }
}

pub open spec fn init_endpoint() -> Endpoint {
    fresh(0, Open::Closed)
}

/// The offset of this endpoint's FIN (RFC 9293 §3.4).
pub open spec fn fin_slot(s: Endpoint) -> nat {
    s.out.len() + 1
}

/// This endpoint's FIN has been emitted.
pub open spec fn fin_emitted(s: Endpoint) -> bool {
    s.fin_queued && s.max_sent > fin_slot(s)
}

/// This endpoint's FIN has been acknowledged.
pub open spec fn fin_acked(s: Endpoint) -> bool {
    s.fin_queued && s.una > fin_slot(s)
}

/// RCV.NXT as an offset in the peer's sequence space: past the peer's SYN, the contiguous bytes and
/// the peer's FIN once received.
pub open spec fn rcv_point(s: Endpoint) -> nat {
    1 + s.rcv_nxt + (if s.peer_fin.is_some() { 1nat } else { 0nat })
}

/// The offset just past a segment's text (its data occupies offsets `data_start + 1 ..`).
pub open spec fn text_end(seg: Segment) -> int {
    data_end(seg) + 1
}

/// The window rule for new data (RFC 9293 §3.8.6): text that was never sent before ends within the
/// peer's advertised window, plus one octet for a zero-window probe (§3.8.6.1). Old data may be
/// retransmitted beyond the window (§3.8.6, MAY-7); a FIN is not counted.
pub open spec fn window_ok(s: Endpoint, seg: Segment) -> bool {
    seg.payload.len() == 0 || text_end(seg) <= s.max_sent
        || text_end(seg) <= (if s.snd_edge >= s.una { s.snd_edge } else { s.una }) + 1
}

/// What an endpoint may emit (RFC 9293 §3.8 and §3.10). Any segment the endpoint's state allows:
/// retransmissions, any amount within the window (there is no congestion constraint, roadmap §3.2),
/// probes and keep-alives, any advertised window of its own. The guard keeps only what the theorems
/// need: the text is the application's bytes at their offsets, new text respects the peer's window,
/// a FIN follows the last byte written after a close, a SYN is at offset 0, and an acknowledgment
/// covers only what has been received.
pub open spec fn emit_ok(s: Endpoint, seg: Segment) -> bool {
    if seg.rst {
        // An RST may be sent at any time (RFC 9293 §3.10.7.1, §3.10.5); it occupies no sequence space.
        !seg.syn && !seg.fin
    } else {
        &&& s.open == Open::Active
        &&& seg.syn ==> seg.seq == 0
        &&& match seg.ack {
                Some(a) => s.peer_syn && a <= rcv_point(s),
                None => true,
            }
        &&& if seg_len(seg) == 0 {
                // A segment without text, SYN or FIN (an acknowledgment, a window update) may carry
                // any sequence number.
                true
            } else if !seg.syn && !seg.fin && seg_end(seg) <= s.una {
                // A keep-alive: SND.NXT − 1, possibly with one garbage octet (RFC 9293 §3.8.4), or any
                // other retransmission of acknowledged sequence space.
                true
            } else {
                &&& !seg.syn ==> seg.seq >= 1
                &&& 0 <= data_start(seg)
                &&& data_end(seg) <= s.out.len()
                &&& seg.payload == s.out.subrange(data_start(seg), data_end(seg))
                &&& seg.fin ==> s.fin_queued && data_end(seg) == s.out.len()
                &&& window_ok(s, seg)
            }
    }
}

/// `payload`'s bytes at stream indices `lo..hi` written into `m` (the payload starts at `d0`).
/// [first cut: trans.rs::put_seq] the same one-insert-per-index recursion.
pub open spec fn store(m: Map<nat, u8>, payload: Seq<u8>, d0: int, lo: nat, hi: nat) -> Map<nat, u8>
    decreases hi - lo,
{
    if hi <= lo { m } else { store(m, payload, d0, lo, (hi - 1) as nat).insert((hi - 1) as nat, payload[hi - 1 - d0]) }
}

/// When both FINs are done, the time; unchanged once set.
pub open spec fn mark_done(s: Endpoint, now: nat) -> Option<nat> {
    if s.both_done_at.is_none() && s.peer_fin.is_some() && fin_acked(s) { Some(now) } else { s.both_done_at }
}

#[allow(inconsistent_fields)]
pub enum Step {
    // ---- the application (RFC 9293 §3.10.1–§3.10.5)
    Listen,
    Connect,
    Write { bytes: Seq<u8> },
    Read { n: nat, bytes: Seq<u8> },
    Close,
    Abort,
    // ---- emission
    Emit,
    // ---- reception, in the order of RFC 9293 §3.10.7.4
    ResetIn,
    SynIn,
    AckIn,
    WndIn,
    DataIn { lo: nat, hi: nat, nxt: nat },
    FinIn,
    Ignore,
    // ---- the end of a connection
    Finish,
}

pub open spec fn consumes(step: Step) -> bool {
    matches!(step, Step::ResetIn | Step::SynIn | Step::AckIn | Step::WndIn | Step::DataIn { .. } | Step::FinIn
        | Step::Ignore)
}

pub open spec fn endpoint_step(c: Config, now: nat, s: Endpoint, s2: Endpoint, recv: Option<Segment>,
    sent: Option<Segment>, step: Step) -> bool
{
    &&& consumes(step) == recv.is_some()
    &&& (step == Step::Emit) == sent.is_some()
    &&& match step {
        Step::Listen => s.open == Open::Closed && s2 == fresh(s.incarnation + 1, Open::Listen),
        Step::Connect => s.open == Open::Closed && s2 == fresh(s.incarnation + 1, Open::Active),
        Step::Write { bytes } => {
            // Any amount, including none: a full buffer is the application's problem (§3.10.2).
            &&& !s.fin_queued
            &&& s2 == Endpoint { out: s.out + bytes, ..s }
        },
        Step::Read { n, bytes } => {
            // In order, only what is contiguous; never past the peer's FIN (§3.10.3, §3.8).
            &&& s.consumed + n <= s.rcv_nxt
            &&& bytes == range(s.rcvd, s.consumed, n)
            &&& s2 == Endpoint { consumed: s.consumed + n, app_in: s.app_in + bytes, ..s }
        },
        Step::Close => s2 == Endpoint { fin_queued: true, ..s },
        Step::Abort => s2 == Endpoint { open: Open::Closed, reset: true, ..s },
        Step::Emit => {
            let seg = sent.unwrap();
            let s1 = if seg.rst || seg_len(seg) == 0 || seg_end(seg) <= s.max_sent { s } else {
                Endpoint { max_sent: seg_end(seg) as nat, ..s }
            };
            &&& emit_ok(s, seg)
            &&& s2 == Endpoint { both_done_at: if s.both_done_at.is_some() { Some(now) } else { None }, ..s1 }
        },
        Step::ResetIn => {
            // An RST resets (RFC 9293 §3.10.7.4, second check: the RFC 5961 exact-match refinement is
            // optional); so may a SYN in a synchronized state (fourth check). The sequence check is
            // widened away: a reset is always safe.
            let seg = recv.unwrap();
            &&& s.open != Open::Closed
            &&& seg.rst || (seg.syn && s.peer_syn)
            &&& s2 == Endpoint { open: Open::Closed, reset: true, ..s }
        },
        Step::SynIn => {
            // The peer's SYN fixes its sequence space: offset 0 is the SYN (§3.10.7.2–3).
            let seg = recv.unwrap();
            &&& s.open != Open::Closed
            &&& seg.syn && !seg.rst && !s.peer_syn && seg.seq == 0
            &&& s2 == Endpoint { peer_syn: true, open: Open::Active, ..s }
        },
        Step::AckIn => {
            // An acceptable ACK: SND.UNA < SEG.ACK =< SND.NXT (§3.10.7.4, fifth check); with SND.NXT
            // read as the highest offset ever sent. An ACK of something not yet sent changes nothing.
            let seg = recv.unwrap();
            &&& s.open != Open::Closed
            &&& !seg.rst
            &&& seg.ack matches Some(a)
            &&& s.una < a && a <= s.max_sent
            &&& {
                let s1 = Endpoint { una: a as nat, ..s };
                s2 == Endpoint { both_done_at: mark_done(s1, now), ..s1 }
            }
        },
        Step::WndIn => {
            // A window update from a segment whose ACK is acceptable or a duplicate:
            // SND.UNA =< SEG.ACK =< SND.NXT (§3.10.7.4, fifth check). The SND.WL1/WL2 ordering rule is
            // widened away by keeping the largest edge.
            let seg = recv.unwrap();
            &&& s.open != Open::Closed
            &&& !seg.rst
            &&& seg.ack matches Some(a)
            &&& s.una <= a && a <= s.max_sent
            &&& s2 == Endpoint { snd_edge: if a + seg.wnd > s.snd_edge { (a + seg.wnd) as nat } else { s.snd_edge }, ..s }
        },
        Step::DataIn { lo, hi, nxt } => {
            // Text is stored at its stream indices; any part of it may be dropped (window, buffer
            // space). Only indices at or past RCV.NXT are written, and nothing after the peer's FIN
            // (§3.10.7.4, seventh check: "ignore the segment text" in CLOSE-WAIT and later).
            // RCV.NXT then advances over what is contiguous.
            let seg = recv.unwrap();
            let rcvd2 = store(s.rcvd, seg.payload, data_start(seg), lo, hi);
            &&& s.open != Open::Closed
            &&& !seg.rst && s.peer_syn && s.peer_fin.is_none()
            &&& s.rcv_nxt <= lo && lo <= hi
            &&& data_start(seg) <= lo && hi <= data_end(seg)
            &&& s.rcv_nxt <= nxt
            &&& forall|k: nat| s.rcv_nxt <= k < nxt ==> #[trigger] rcvd2.contains_key(k)
            &&& s2 == Endpoint { rcvd: rcvd2, rcv_nxt: nxt, ..s }
        },
        Step::FinIn => {
            // The peer's FIN, once everything before it has arrived (§3.10.7.4, eighth check).
            let seg = recv.unwrap();
            &&& s.open != Open::Closed
            &&& seg.fin && !seg.rst && s.peer_syn && s.peer_fin.is_none()
            &&& data_end(seg) == s.rcv_nxt
            &&& {
                let s1 = Endpoint { peer_fin: Some(s.rcv_nxt), passive: !s.fin_queued, ..s };
                s2 == Endpoint { both_done_at: mark_done(s1, now), ..s1 }
            }
        },
        Step::Ignore => s2 == s,
        Step::Finish => {
            // Both directions are closed. The endpoint that closed first waits 2·MSL in TIME-WAIT
            // after its last emission (§3.6.1 MUST-13, §3.10.7.4 TIME-WAIT, §3.4.2 quiet time); the
            // passive one does not (LAST-ACK).
            &&& s.open != Open::Closed
            &&& s.both_done_at matches Some(t)
            &&& s.passive || now >= t + 2 * c.msl
            &&& s2 == Endpoint { open: Open::Closed, ..s }
        },
    }
}

} // verus!
