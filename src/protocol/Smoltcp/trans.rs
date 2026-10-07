//! RFC 9293 transition model: the ACK gate, the `(state, control)` table and
//! the receive data path, as one total spec action.
//!
//! Every arm cites RFC 9293 §3.9 "SEGMENT ARRIVES" / §3.10 per-state handling,
//! with the pinned smoltcp line where the port implements it. The
//! `SegmentArrives` step takes three *decision parameters* whose values the
//! port must justify at refinement time (the "source-derived decision"
//! pattern of the tikv line):
//!
//! - `drop: bool` — the assembler discarded the segment's octets
//!   (`TooManyHolesError`, `assembler.rs:299-312`);
//! - `contig_len: nat` — octets the assembler allocated contiguously;
//! - `new_iss: u64` — the local ISS a LISTEN socket picks on SYN
//!   (`random_seq_no`; a mechanism under a freshness contract).
use vstd::prelude::*;

use super::socket::{Effect, ListenEndpoint, Reply, ReplyKind, Socket, accepts_spec, acceptable_spec, mod_space, rcv_nxt, rcv_nxt_seq, rcv_off, rcv_window_end, seq_signed};
use super::types::segment_len;
use super::types::{Control, Segment, TcpState, Tuple, SEQ_HALF, SEQ_SPACE};

verus! {

/// (tcp.rs:1662-1670) `(sent_syn, sent_fin)` from the socket state.
pub open spec fn sent_syn(s: Socket) -> bool {
    s.state == TcpState::SynSent || s.state == TcpState::SynReceived
}

pub open spec fn want_fin(s: Socket) -> bool {
    s.state == TcpState::FinWait1 || s.state == TcpState::Closing
        || s.state == TcpState::LastAck
}

pub open spec fn control_len(s: Socket) -> int {
    (if sent_syn(s) { 1int } else { 0int }) + (if want_fin(s) { 1int } else { 0int })
}

/// Unread-but-delivered octets in the ring buffer's allocated region
/// (smoltcp `rx_buffer.len()`).
pub open spec fn rx_unread(s: Socket) -> int {
    s.rx_len as int
}

/// Octets in the tx buffer (smoltcp `tx_buffer.len()`).
pub open spec fn tx_buf_len(s: Socket) -> int {
    s.tx_all.len() as int - s.tx_buf_start as int
}

/// (tcp.rs:1776-1778) Window left edge as a sequence number: RCV.NXT =
/// IRS + rcv_read + rx_len.
pub open spec fn window_start_seg(s: Socket) -> u64 {
    mod_space(s.rcv_irs.unwrap() as int + s.rx_len as int + s.rcv_read as int)
}

/// (tcp.rs:1662-1757) `tx_buffer_start_seq = local_seq_no + sent_syn`.
pub open spec fn tx_data_base(s: Socket) -> u64 {
    mod_space(s.snd_una as int + (if sent_syn(s) { 1int } else { 0int }))
}

/// (tcp.rs:1758-1764) `unacknowledged = tx_buffer.len() + control_len`;
/// `ack_max = local_seq_no + unacknowledged`.
pub open spec fn snd_ack_max(s: Socket) -> u64 {
    mod_space(s.snd_una as int + tx_buf_len(s) + control_len(s))
}

/// (tcp.rs:1743-1746) `ack_min = local_seq_no + (sent_syn ? 1 : 0)`.
pub open spec fn snd_ack_min(s: Socket) -> u64 {
    mod_space(s.snd_una as int + (if sent_syn(s) { 1int } else { 0int }))
}

/// Raw offset of `ack` past the first unacked data octet (possibly negative:
/// the source's `ack_number >= tx_buffer_start_seq` test is the modular
/// PartialOrd, so a negative signed difference falsifies the test and yields
/// `ack_len == 0`).
pub open spec fn ack_raw_len(s: Socket, ack: u64) -> int {
    seq_signed(ack, tx_data_base(s))
}

/// (tcp.rs:1876-1897) `ack_len` after the FIN adjustment:
/// if `sent_fin && tx_buffer.len() + 1 == raw` then `raw - 1` and the step
/// acknowledges our FIN; a raw value below the tx buffer start yields `0`.
pub open spec fn ack_of_fin(s: Socket, ack: u64) -> bool {
    want_fin(s) && (tx_buf_len(s) + 1 == ack_raw_len(s, ack))
}

pub open spec fn ack_len(s: Socket, ack: u64) -> int {
    let raw = ack_raw_len(s, ack);
    if raw < 0 {
        0
    } else if ack_of_fin(s, ack) {
        raw - 1
    } else {
        raw
    }
}

/// (tcp.rs:1881-1890) `ack_all = remote_last_seq <= ack_number`, again
/// modular.
pub open spec fn ack_all(s: Socket, ack: u64) -> bool {
    let d = seq_signed(s.snd_nxt, ack);
    d <= 0
}

// ---------------------------------------------------------------------------
// The ACK gate (tcp.rs:1682-1775) and control quash (tcp.rs:1928-1941)
// ---------------------------------------------------------------------------

/// Accepted control (tcp.rs:1926-1941): PSH is quashed; a FIN whose offset is
/// ahead of RCV.NXT (`window_start < segment_start`) retains no FIN effect.
pub open spec fn quashed_control(s: Socket, seg: Segment) -> Control {
    let c = match seg.control {
        Control::Psh => Control::None,
        other => other,
    };
    if c == Control::Fin && seq_signed(seg.seq, window_start_seg(s)) > 0 {
        // `window_start < segment_start` (modular PartialOrd,
        // tcp.rs:1932-1938): the FIN octet is not consumed.
        Control::None
    } else {
        c
    }
}


// Modular helper pair mirroring the PartialOrder comparison on ack numbers.
pub open spec fn ack_all_lt(s: Socket, ack: u64) -> bool {
    seq_signed(snd_ack_min(s), ack) > 0
}

pub open spec fn ack_all_gt(s: Socket, ack: u64) -> bool {
    seq_signed(ack, s.snd_nxt) > 0
}

// ---------------------------------------------------------------------------
// Reply constructors (tcp.rs:1532-1625)
// ---------------------------------------------------------------------------

/// (tcp.rs:799-801) The advertised window, in octets, clipped to u16 — the
/// unscaled link is a model decision (window scaling is a rate mechanism;
/// roadmap §4); `u16::try_from(..).unwrap_or(u16::MAX)` becomes the clip.
pub open spec fn clip_window(v: int) -> u32 {
    if v <= 0 { 0u32 } else if v >= 65536 { 65535u32 } else { v as u32 }
}

/// `ack_reply`: RCV.NXT as ACK, our SND.NXT as SEG.SEQ, our window as it
/// stands. The source also mutates the socket here (`remote_last_ack`,
/// `remote_last_win`), so the model returns the mutated socket. The
/// `as nat` on the window is justified where the safety proof instantiates
/// this: the invariant `rx_unread ≤ capacity` (rx-buffer capacity) holds
/// for every reachable socket.
pub open spec fn ack_reply_spec(s: Socket) -> (r: (Socket, Reply)) {
    let nxt = rcv_nxt_seq(s);
    let w = clip_window(s.rcv_capacity as int - s.rx_len as int);
    let s2 = Socket {
        rcv_adv_anchor: Some(nxt),
        rcv_adv_win: (s.rcv_capacity as int - s.rx_len as int) as nat,
        ..s
    };
    (s2, Reply { seq: s.snd_nxt, ack: Some(nxt), control: Control::None, window: w })
}

/// `challenge_ack_reply` with the RFC 5961 §7 throttle latch.
pub open spec fn challenge_reply_spec(s: Socket) -> (r: (Socket, Seq<Reply>)) {
    let (s0, reply) = ack_reply_spec(s);
    if s.challenge_ready {
        let s1 = Socket { challenge_ready: false, ..s0 };
        (s1, seq![reply])
    } else {
        (s, Seq::empty())
    }
}

/// `rst_reply` (tcp.rs:1532-1546): RST with SEG.SEQ := the incoming ACK
/// number; a SYN with no ACK gets an ACK of SEG.SEQ + SEG.LEN attached.
pub open spec fn rst_reply_spec(seg: Segment) -> Reply {
    Reply {
        seq: seg.ack.unwrap_or(0u64),
        ack: if seg.control == Control::Syn && seg.ack.is_none() {
            Some(mod_space(seg.seq as int + segment_len(seg) as int))
        } else {
            None
        },
        control: Control::Rst,
        window: 0u32,
    }
}

// ---------------------------------------------------------------------------
// Mechanism note (no-protocol-effect contract, roadmap T0): congestion
// shaping, SACK option content, RTTE, duplicate-ACK counting, timestamps,
// keep-alive timers and the zero-window probe are preserved operationally by
// the decoded port but carry no state the model tracks.
// ---------------------------------------------------------------------------

/// The gate's kind of outcome.
pub enum Gate {
    Drop,
    Rst,
    Ack,
    Proceed,
}

/// (tcp.rs:1682-1775) Numbered gate in source order.
pub open spec fn gate_spec(s: Socket, seg: Segment) -> Gate {
    let iss_data = mod_space(s.snd_iss as int + 1);
    let ack = seg.ack;
    if s.state == TcpState::SynSent && seg.control == Control::Rst && ack.is_none() {
        Gate::Drop // tcp.rs:1684-1687
    } else if s.state == TcpState::SynSent && seg.control == Control::Rst
        && ack.is_some() && ack.unwrap() != iss_data
    {
        Gate::Drop // tcp.rs:1688-1694
    } else if seg.control == Control::Rst {
        Gate::Proceed // tcp.rs:1696-1697 (validity is the window, :1868-1873)
    } else if s.state == TcpState::Listen && ack.is_none() {
        Gate::Proceed // tcp.rs:1700-1701
    } else if s.state == TcpState::Listen && ack.is_some() {
        Gate::Drop // source `unreachable!()`; dead under accepts_spec
    } else if s.state == TcpState::SynSent && seg.control == Control::Syn
        && ack.is_some() && ack.unwrap() != iss_data
    {
        Gate::Rst // tcp.rs:1702-1712
    } else if s.state == TcpState::SynSent && seg.control == Control::Syn && ack.is_none() {
        Gate::Proceed // tcp.rs:1713-1715 simultaneous open
    } else if s.state == TcpState::SynSent && seg.control == Control::None
        && ack.is_some() && ack.unwrap() == iss_data
    {
        Gate::Drop // tcp.rs:1716-1730
    } else if s.state == TcpState::SynSent && seg.control == Control::None && ack.is_some() {
        Gate::Rst // tcp.rs:1731-1741
    } else if ack.is_none() {
        Gate::Drop // tcp.rs:1742-1745
    } else if s.state == TcpState::SynReceived && ack.unwrap() != iss_data {
        Gate::Rst // tcp.rs:1746-1757
    } else if ack_all_lt(s, ack.unwrap()) {
        Gate::Proceed // RFC 9293: ignore the stale ACK, continue with segment text.
    } else if ack_all_gt(s, ack.unwrap()) {
        Gate::Ack // RFC 9293 §3.10.7.4: ACK > SND.NXT; reply, discard.
    } else {
        Gate::Proceed
    }
}

/// (tcp.rs:1779-1889) The decoded `segment_in_window` plus the trimming
/// values, in stream offsets under the half-space premise. Returns
/// `(overlap_start_off, overlap_end_off, in_window)`.
pub open spec fn segment_placement(s: Socket, seg: Segment) -> (int, int, bool) {
    let soff = rcv_off(s, seg.seq);
    let seg_len = seg.payload.len() as int;
    let seg_end = soff + seg_len;
    let wstart = rcv_nxt(s) as int;
    let wend = rcv_window_end(s);
    let in_window = if seg_len == 0 {
        if wend == wstart {
            soff == wstart
        } else if soff == wstart - 1 {
            false
        } else {
            wstart <= soff && soff < wend
        }
    } else {
        (wstart <= soff && soff < wend) || (wstart < seg_end && seg_end <= wend)
    };
    let overlap_start = if wstart > soff { wstart } else { soff };
    let overlap_end = if wend < seg_end { wend } else { seg_end };
    (overlap_start, overlap_end, in_window)
}

pub open spec fn s_with(s: Socket, st: TcpState) -> Socket {
    Socket { state: st, ..s }
}

/// FIN consumes a wire sequence slot, not an application byte.
pub open spec fn s_fin_byte(st: Socket) -> Socket {
    Socket { rcv_fin: true, rcv_end: st.rcv_read + st.rx_len + 1, ..st }
}

/// (tcp.rs:1793-1797) LISTEN and SYN-SENT: payload discarded before any
/// window test; the assemble step sees a zero-length payload.
pub open spec fn payload_skipped(s: Socket) -> bool {
    s.state == TcpState::Listen || s.state == TcpState::SynSent
}

/// (tcp.rs:1851-1873; RFC 5961 §3.2) Out-of-window RSTs are dropped
/// silently, without refreshing any timer.
pub open spec fn out_of_window_rst_dropped(s: Socket, seg: Segment) -> bool {
    seg.control == Control::Rst && !acceptable_spec(s, seg)
}


// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// process_spec: one atomic `TcpSocket::process` step (tcp.rs:1655-2336),
// total over `(state, control)` up through the gate's Proceed. Decision
// parameters carry the assembler's answers; the port proves it feeds values
// satisfying the constraints in safety.rs:
//
// - `drop: bool` — the assembler discarded the segment (TooManyHolesError);
//   admissible only when the assembler is full, and it keeps every receive
//   field untouched;
// - `contig_len: nat` — allocated octets the step enqueues;
// - `holes_after: nat` — assembler hole count after the step;
// - `new_iss: u64` — our fresh ISS for a LISTEN socket's SYN.
// ---------------------------------------------------------------------------

pub open spec fn process_spec(
    s: Socket,
    seg: Segment,
    drop: bool,
    contig_len: nat,
    holes_after: nat,
    new_iss: u64,
) -> Effect {
    if !accepts_spec(s, seg) {
        Effect { socket: s, replies: Seq::empty() }
    } else if !payload_skipped(s) && seg.control == Control::Syn {
        // RFC 9293 §3.10.7.4 / RFC 5961 §4.2: check SYN before ACK.
        let (s1, replies) = challenge_reply_spec(s);
        Effect { socket: s1, replies }
    } else if !payload_skipped(s) && !acceptable_spec(s, seg) {
        if seg.control == Control::Rst {
            Effect { socket: s, replies: Seq::empty() }
        } else {
            let (s1, reply) = ack_reply_spec(s);
            Effect { socket: s1, replies: seq![reply] }
        }
    } else if !payload_skipped(s) && seg.control == Control::Rst
        && seg.seq != rcv_nxt_seq(s) {
        // RFC 5961 §3.2: an in-window, non-exact RST is challenged.
        let (s1, replies) = challenge_reply_spec(s);
        Effect { socket: s1, replies }
    } else {
    match gate_spec(s, seg) {
        Gate::Drop => Effect { socket: s, replies: Seq::empty() },
        Gate::Rst => Effect { socket: s, replies: seq![rst_reply_spec(seg)] },
        Gate::Ack => {
            let (s1, reply) = ack_reply_spec(s);
            Effect { socket: s1, replies: seq![reply] }
        },
        Gate::Proceed => {
            let (overlap_start, overlap_end, in_window) = if payload_skipped(s) {
                let n = rcv_nxt(s);
                (n as int, n as int, false)
            } else {
                segment_placement(s, seg)
            };
            let trimmed_len = if payload_skipped(s) { 0nat } else {
                (overlap_end - overlap_start) as nat
            };
            let payload_offset = if payload_skipped(s) { 0nat } else {
                (overlap_start - rcv_nxt(s) as int) as nat
            };
            main_table(s, seg, drop, contig_len, holes_after, new_iss,
                payload_offset, trimmed_len)
        },
    }
    }
}

/// (tcp.rs:1952-2127) The `(state, control)` table.
pub open spec fn main_table(
    s0: Socket,
    seg: Segment,
    drop: bool,
    contig_len: nat,
    holes_after: nat,
    new_iss: u64,
    payload_offset: nat,
    trimmed_len: nat,
) -> Effect {
    let c = quashed_control(s0, seg);
    if c == Control::Rst {
        // (tcp.rs:1954-1980) Both RST arms return immediately: no snd-side
        // processing, no data path.
        let s1 = Socket { tuple: None, ..s0 };
        if s0.state == TcpState::SynReceived && s0.listen.is_some()
            && s0.listen.unwrap().port != 0 {
            Effect { socket: Socket { state: TcpState::Listen, ..s1 }, replies: Seq::empty() }
        } else {
            Effect { socket: Socket { state: TcpState::Closed, ..s1 }, replies: Seq::empty() }
        }
    } else if s0.state == TcpState::Listen && c == Control::Syn {
        // (tcp.rs:1983-2016) SYN opens a connection from LISTEN. The ISS is
        // the `random_seq_no` mechanism (fresh-value contract). Receive-side
        // state of an earlier incarnation is deliberately NOT reset: the
        // source does not reset it (ledger: the aliasing note).
        let s1 = Socket {
            tuple: Some(Tuple { local: seg.dst, remote: seg.src }),
            state: TcpState::SynReceived,
            snd_iss: new_iss,
            snd_una: new_iss,
            snd_nxt: new_iss,
            rcv_irs: Some(mod_space(seg.seq as int + 1)),
            ..s0
        };
        finish(s1, seg, drop, contig_len, holes_after, payload_offset, trimmed_len)
    } else {
        table_common(s0, seg, drop, contig_len, holes_after, payload_offset, trimmed_len, c)
    }
}

/// RFC 9293 §3.10.7.4: process data before consuming its FIN. The source
/// port deliberately retains smoltcp's earlier FIN mutation for comparison.
pub open spec fn table_common(
    s: Socket, seg: Segment, drop: bool, contig_len: nat, holes_after: nat,
    payload_offset: nat, trimmed_len: nat, c: Control,
) -> Effect {
    let ack = seg.ack;
    if s.state == TcpState::SynSent && c == Control::Syn {
        let s1 = Socket {
            rcv_irs: Some(mod_space(seg.seq as int + 1)),
            snd_nxt: mod_space(s.snd_iss as int + 1),
            state: TcpState::SynSent,
            rcv_read: 0, rx_len: 0, rcv_data: Map::empty(), rcv_end: 0,
            rcv_fin: false, rcv_holes: 0, ..s
        };
        // Account for the SYN using the pre-transition state; switching to
        // ESTABLISHED first would dequeue an application byte for the SYN ACK.
        let opened = finish(s1, seg, true, 0, 0, 0, 0);
        Effect { socket: Socket {
            state: if ack.is_some() { TcpState::Established } else { TcpState::SynReceived },
            ..opened.socket
        }, replies: opened.replies }
    } else if c != Control::None && c != Control::Fin {
        Effect { socket: s, replies: Seq::empty() }
    } else if s.state == TcpState::TimeWait || (s.rcv_fin && c == Control::Fin) {
        let (s1, reply) = ack_reply_spec(s);
        Effect { socket: s1, replies: seq![reply] }
    } else {
        let receiving = !s.rcv_fin && (
            s.state == TcpState::SynReceived || s.state == TcpState::Established
            || s.state == TcpState::FinWait1 || s.state == TcpState::FinWait2);
        let effect = finish(s, seg, drop, contig_len, holes_after, payload_offset,
            if receiving { trimmed_len } else { 0nat });
        let s1 = effect.socket;
        let own_fin_acked = ack.is_some() && ack_of_fin(s, ack.unwrap());
        let fin_arrived = c == Control::Fin && !s.rcv_fin
            && rcv_off(s, seg.seq) + seg.payload.len() == s1.rcv_read + s1.rx_len;
        let state =
            if fin_arrived && (s.state == TcpState::SynReceived || s.state == TcpState::Established) {
                TcpState::CloseWait
            } else if fin_arrived && s.state == TcpState::FinWait1 {
                if own_fin_acked { TcpState::TimeWait } else { TcpState::Closing }
            } else if fin_arrived && s.state == TcpState::FinWait2 {
                TcpState::TimeWait
            } else if s.state == TcpState::SynReceived {
                TcpState::Established
            } else if own_fin_acked && s.state == TcpState::FinWait1 {
                TcpState::FinWait2
            } else if own_fin_acked && s.state == TcpState::Closing {
                TcpState::TimeWait
            } else if own_fin_acked && s.state == TcpState::LastAck {
                TcpState::Closed
            } else {
                s.state
            };
        let s2 = Socket { state,
            tuple: if state == TcpState::Closed { None } else { s1.tuple },
            ..s1 };
        if fin_arrived && receiving {
            let (s3, reply) = ack_reply_spec(s_fin_byte(s2));
            Effect { socket: s3, replies: seq![reply] }
        } else {
            Effect { socket: s2, replies: effect.replies }
        }
    }
}

/// Override `m` with `payload[i]` at `base + i` for `i < payload.len()`.
pub open spec fn put_seq(m: Map<nat, u8>, payload: Seq<u8>, base: int, n: nat) -> Map<nat, u8>
    decreases n,
{
    if n == 0 {
        m
    } else {
        put_seq(m, payload, base, (n - 1) as nat).insert((base + (n - 1) as int) as nat, payload[(n - 1)])
    }
}

/// A nonnegative stream base keeps the inserted keys distinct. The map
/// gains exactly the payload run; keys outside it retain membership/value.
pub proof fn put_seq_useful(m: Map<nat, u8>, payload: Seq<u8>, base: int, n: nat)
    requires
        0 <= base,
        n <= payload.len(),
    ensures
        forall |k: nat| (k < n)
            ==> put_seq(m, payload, base, n).dom().contains((base + k) as nat)
                && put_seq(m, payload, base, n)[(base + k) as nat] == payload[k as int],
        forall |k: nat| (base <= k && k < base + n)
            ==> put_seq(m, payload, base, n).dom().contains(k),
        forall |k: nat| (k < base || k >= base + n)
            ==> (#[trigger] put_seq(m, payload, base, n).dom().contains(k) == m.dom().contains(k))
                && (m.dom().contains(k) ==> put_seq(m, payload, base, n)[k] == m[k]),
    decreases n,
{
    if n > 0 {
        let i = (n - 1) as nat;
        let key = (base + i) as nat;
        let prev = put_seq(m, payload, base, i);
        put_seq_useful(m, payload, base, i);
        let result = put_seq(m, payload, base, n);
        assert(result == prev.insert(key, payload[i as int]));
        assert forall |k: nat| k < n
            implies result.dom().contains((base + k) as nat)
                && result[(base + k) as nat] == payload[k as int] by {
            if k < i {
                assert(prev.dom().contains((base + k) as nat));
                assert(prev[(base + k) as nat] == payload[k as int]);
                assert((base + k) as nat != key);
            } else {
                assert(k == i);
            }
        };
        assert forall |k: nat| base <= k && k < base + n
            implies result.dom().contains(k) by {
            let j = (k - base) as nat;
            assert(j < n);
            assert(k == (base + j) as nat);
        };
        assert forall |k: nat| k < base || k >= base + n
            implies (result.dom().contains(k) == m.dom().contains(k))
                && (m.dom().contains(k) ==> result[k] == m[k]) by {
            assert(k != key);
            assert(k < base || k >= base + i);
            assert(prev.dom().contains(k) == m.dom().contains(k));
            if m.dom().contains(k) {
                assert(prev[k] == m[k]);
            }
        };
    }
}

// tcp.rs:1856: payload_offset is measured from window_start (RCV.NXT),
// not from segment_start. The map is indexed by stream offsets.
pub open spec fn store_base(s: Socket, seg: Segment, payload_offset: nat) -> int {
    rcv_nxt(s) as int + payload_offset as int
}

/// (tcp.rs:2131-2336) The common tail: snd-window update, snd-side ACK
/// processing, and the assembler data path.
pub open spec fn finish(
    s: Socket,
    seg: Segment,
    drop: bool,
    contig_len: nat,
    holes_after: nat,
    payload_offset: nat,
    trimmed_len: nat,
) -> Effect {
    // (tcp.rs:2131-2140) Peer window in unscaled field octets (window
    // scaling is a rate mechanism; roadmap §4). The SYN scale-0 case folds in.
    let s_w = if seg.ack.is_some() && ack_all_lt(s, seg.ack.unwrap()) { s }
        else { Socket { snd_wnd: seg.window as nat, ..s } };

    // (tcp.rs:2143-2262) ACK processing.
    let ack = seg.ack;
    let s_a = match ack {
        None => s_w,
        Some(a) => super::finish::acknowledge(s_w, a),
    };

    // (tcp.rs:2337) No trimmed payload: no assembler step.
    if trimmed_len == 0 {
        Effect { socket: s_a, replies: Seq::empty() }
    } else if drop {
        // (assembler.rs:198-210, :299-312) TooManyHolesError: the assembler
        // and the ring buffer keep their exact prior state
        // The independent model consumes FIN only after the data path.
        Effect { socket: s_a, replies: Seq::empty() }
    } else {
        // (tcp.rs:2342-2366) Store the trimmed octets
        // (`rx_buffer.write_unallocated` over the whole trimmed payload;
        // the capacity fit is a safety obligation, ledger note). The
        // store base is the trimmed payload's left edge in stream
        // coordinates — uniform for both in-order and out-of-order
        // placements — and the account extent grows to the store's end
        // (the FIN-slot ledger keeps `fin_shape`'s marker beyond every
        // stored octet on the store path).
        let trimmed = trimmed_payload(s_a, seg, payload_offset, trimmed_len);
        let store_start = store_base(s_a, seg, payload_offset);
        let data0 = put_seq(s_a.rcv_data, trimmed, store_start, trimmed.len() as nat);
        // (tcp.rs:2373-2380) `enqueue_unallocated(contig_len)` — the
        // allocated region grows by the assembler's contiguous run.
        let s_d0 = Socket {
            rcv_data: data0,
            rx_len: s_a.rx_len + contig_len,
            rcv_end: nat_max(s_a.rcv_end, (store_start + trimmed.len() as int) as nat),
            rcv_holes: holes_after,
            ..s_a
        };
        // (tcp.rs:2385-2395) ACK on any assembler activity: `is_empty`
        // before or after. Decoded: before = `assembler_has_data(s)`,
        // after = the model keeps the same predicate on the new extent.
        Effect { socket: s_d0, replies: Seq::empty() }
    }
}

pub open spec fn nat_max(a: nat, b: nat) -> nat { if a >= b { a } else { b } }

/// tcp.rs:1855-1856 uses two coordinates: the returned offset is relative
/// to RCV.NXT, whereas the payload slice is relative to SEG.SEQ.
pub open spec fn trimmed_payload(s: Socket, seg: Segment, payload_offset: nat, trimmed_len: nat) -> Seq<u8> {
    let skip = store_base(s, seg, payload_offset) - rcv_off(s, seg.seq);
    seg.payload.subrange(skip, skip + trimmed_len as int)
}

/// The assembler holds octets iff some buffered octet lies at or beyond
/// RCV.NXT (allocated octets live strictly below RCV.NXT by the
/// buffer invariant).
pub open spec fn assembler_has_data(s: Socket) -> bool {
    exists |i: nat| rcv_nxt(s) <= i && i < s.rcv_end && s.rcv_data.dom().contains(i)
}

} // verus!
