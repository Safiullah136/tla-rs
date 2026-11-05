//! [Q0] One QUIC endpoint's stream layer as an abstract state machine (docs/ghost-log/quinn/roadmap.md §3).
//!
//! Written from RFC 9000 §2–4, not from any implementation. Each action is one guarded transition: an application
//! call, the emission of one frame, or the reception of one frame. The spec says what QUIC allows an endpoint to do,
//! not how an implementation schedules it: there are no packets, acknowledgements, retransmission timers, priorities
//! or buffer layouts. The two places where RFC 9000 leaves a choice to the receiver are explicit policies:
//! - connection credit (`EmitMaxData`): MAX_DATA stays within the configured receive window beyond the bytes
//!   consumed (read, or discarded on stop or reset), each byte counted once;
//! - discarding state (`Free`): a stream whose receive part is over may be forgotten, and frames for it ignored.
//!
//! Streams of one kind (who opened them, which directionality) are numbered densely from 0, so the spec keeps them
//! in sequences indexed by the stream index; opening a stream appends to its sequence. Connection totals (the bytes
//! received, consumed and sent) are sums over these sequences (`sums.rs`), not separate counters.
use vstd::prelude::*;
use super::types::*;
use super::sums::*;

verus! {

/// The receive part of a stream (RFC 9000 §3.2).
pub struct Rx {
    /// Bytes received, by offset (ghost: the reassembly buffer's contents, before any read or discard).
    pub data: Map<nat, u8>,
    /// One past the largest offset received (the "largest received offset" of §4.5).
    pub hw: nat,
    /// The final size, once a STREAM frame with FIN or a RESET_STREAM fixed it (§4.5).
    pub final_size: Option<nat>,
    /// RESET_STREAM received ("Reset Recvd", §3.2).
    pub reset: bool,
    /// The application asked to stop (STOP_SENDING, §3.5).
    pub stopped: bool,
    /// Ordered reads: every offset below `read` has been delivered in order.
    pub read: nat,
    /// The offsets delivered to the application, by ordered or unordered reads.
    pub delivered: Set<nat>,
    /// Bytes counted as consumed for connection flow control: read, or discarded on stop or reset (§4.1, §4.5).
    pub consumed: nat,
    /// The stream-level limit in force: the largest MAX_STREAM_DATA advertised, or the initial one (§4.1).
    pub credit: nat,
    /// The endpoint discarded the stream's receive state (§3.2: "Data Read" and "Reset Read" are terminal).
    pub freed: bool,
}

/// The send part of a stream (RFC 9000 §3.1).
pub struct Tx {
    /// Bytes written by the application.
    pub out: Seq<u8>,
    /// The application finished the stream; its final size is `out.len()`.
    pub fin: bool,
    /// One past the largest offset that counts against flow control: emitted in a STREAM frame, or covered by the
    /// final size of a RESET_STREAM (§4.5: the final size is the flow control credit the stream consumed).
    pub sent_hw: nat,
    /// The peer's stream-level limit: the largest MAX_STREAM_DATA received, or the initial one (§4.1).
    pub peer_credit: nat,
    /// The application reset the stream (RESET_STREAM, "Reset Sent" §3.1), with this final size.
    pub reset: Option<nat>,
    /// STOP_SENDING received (§3.5).
    pub stop_rcvd: bool,
}

/// The transport parameters (RFC 9000 §18.2) that fix the initial stream-level limits, and the receive windows.
pub struct Config {
    /// Our initial_max_stream_data_bidi_local, _bidi_remote, _uni: what the peer may send on a new stream.
    pub rx_init_local_bi: nat,
    pub rx_init_remote_bi: nat,
    pub rx_init_remote_uni: nat,
    /// The peer's: what we may send on a new stream.
    pub tx_init_local_bi: nat,
    pub tx_init_local_uni: nat,
    pub tx_init_remote_bi: nat,
}

/// Which of the endpoint's stream sequences a stream belongs to.
pub enum Kind {
    LocalBi,
    LocalUni,
    RemoteBi,
    RemoteUni,
}

pub open spec fn kind(me: Side, id: Sid) -> Kind {
    if id.initiator == me {
        match id.dir {
            Dir::Bi => Kind::LocalBi,
            Dir::Uni => Kind::LocalUni,
        }
    } else {
        match id.dir {
            Dir::Bi => Kind::RemoteBi,
            Dir::Uni => Kind::RemoteUni,
        }
    }
}

pub struct Endpoint {
    pub me: Side,
    /// The receive parts: our bidirectional streams, and the peer's bidirectional and unidirectional ones.
    pub rx_lb: Seq<Rx>,
    pub rx_rb: Seq<Rx>,
    pub rx_ru: Seq<Rx>,
    /// The send parts: our bidirectional and unidirectional streams, and the peer's bidirectional ones.
    pub tx_lb: Seq<Tx>,
    pub tx_lu: Seq<Tx>,
    pub tx_rb: Seq<Tx>,
    /// MAX_STREAMS received from the peer: how many streams of each kind we may open (§4.6).
    pub local_limit: DirPair,
    /// MAX_STREAMS we advertised: how many streams the peer may open (§4.6).
    pub remote_limit: DirPair,
    /// MAX_DATA we advertised (the largest, or the initial one).
    pub max_data: nat,
    /// MAX_DATA received from the peer.
    pub peer_max_data: nat,
    /// The connection receive window (configurable at any time) and the largest one ever configured.
    pub window: nat,
    pub window_hi: nat,
    /// The connection was closed with this error.
    pub closed: Option<Error>,
}

pub open spec fn fresh_rx(credit: nat) -> Rx {
    Rx {
        data: Map::empty(),
        hw: 0,
        final_size: None,
        reset: false,
        stopped: false,
        read: 0,
        delivered: Set::empty(),
        consumed: 0,
        credit,
        freed: false,
    }
}

pub open spec fn fresh_tx(peer_credit: nat) -> Tx {
    Tx { out: Seq::empty(), fin: false, sent_hw: 0, peer_credit, reset: None, stop_rcvd: false }
}

/// An endpoint before any stream: MAX_STREAMS and MAX_DATA as the transport parameters set them.
pub open spec fn init_endpoint(me: Side, local_limit: DirPair, remote_limit: DirPair, window: nat,
    peer_max_data: nat) -> Endpoint
{
    Endpoint {
        me,
        rx_lb: Seq::empty(),
        rx_rb: Seq::empty(),
        rx_ru: Seq::empty(),
        tx_lb: Seq::empty(),
        tx_lu: Seq::empty(),
        tx_rb: Seq::empty(),
        local_limit,
        remote_limit,
        max_data: window,
        peer_max_data,
        window,
        window_hi: window,
        closed: None,
    }
}

// ---- streams and their parts

/// How many streams of each kind exist (were opened, by us or implicitly by the peer, §3.2).
pub open spec fn local_opened(s: Endpoint, d: Dir) -> nat {
    match d {
        Dir::Bi => s.tx_lb.len(),
        Dir::Uni => s.tx_lu.len(),
    }
}

pub open spec fn remote_opened(s: Endpoint, d: Dir) -> nat {
    match d {
        Dir::Bi => s.rx_rb.len(),
        Dir::Uni => s.rx_ru.len(),
    }
}

pub open spec fn opened(s: Endpoint, id: Sid) -> bool {
    if id.initiator == s.me { id.index < local_opened(s, id.dir) } else { id.index < remote_opened(s, id.dir) }
}

/// The stream has a receive part (it is bidirectional or the peer's unidirectional one).
pub open spec fn can_recv(me: Side, id: Sid) -> bool {
    id.dir == Dir::Bi || id.initiator != me
}

/// The stream has a send part (it is bidirectional or our unidirectional one).
pub open spec fn can_send(me: Side, id: Sid) -> bool {
    id.dir == Dir::Bi || id.initiator == me
}

pub open spec fn rx_seq(s: Endpoint, k: Kind) -> Seq<Rx> {
    match k {
        Kind::LocalBi => s.rx_lb,
        Kind::RemoteBi => s.rx_rb,
        Kind::RemoteUni => s.rx_ru,
        Kind::LocalUni => Seq::empty(),
    }
}

pub open spec fn tx_seq(s: Endpoint, k: Kind) -> Seq<Tx> {
    match k {
        Kind::LocalBi => s.tx_lb,
        Kind::LocalUni => s.tx_lu,
        Kind::RemoteBi => s.tx_rb,
        Kind::RemoteUni => Seq::empty(),
    }
}

pub open spec fn rx_of(s: Endpoint, id: Sid) -> Rx {
    rx_seq(s, kind(s.me, id))[id.index as int]
}

pub open spec fn tx_of(s: Endpoint, id: Sid) -> Tx {
    tx_seq(s, kind(s.me, id))[id.index as int]
}

pub open spec fn with_rx(s: Endpoint, id: Sid, r: Rx) -> Endpoint {
    let i = id.index as int;
    match kind(s.me, id) {
        Kind::LocalBi => Endpoint { rx_lb: s.rx_lb.update(i, r), ..s },
        Kind::RemoteBi => Endpoint { rx_rb: s.rx_rb.update(i, r), ..s },
        Kind::RemoteUni => Endpoint { rx_ru: s.rx_ru.update(i, r), ..s },
        Kind::LocalUni => s,
    }
}

pub open spec fn with_tx(s: Endpoint, id: Sid, t: Tx) -> Endpoint {
    let i = id.index as int;
    match kind(s.me, id) {
        Kind::LocalBi => Endpoint { tx_lb: s.tx_lb.update(i, t), ..s },
        Kind::LocalUni => Endpoint { tx_lu: s.tx_lu.update(i, t), ..s },
        Kind::RemoteBi => Endpoint { tx_rb: s.tx_rb.update(i, t), ..s },
        Kind::RemoteUni => s,
    }
}

/// The peer opens its streams of `id`'s kind up to and including `id` (RFC 9000 §3.2: "the opening of a stream
/// causes all streams of the same type with lower-numbered stream IDs to be opened").
pub open spec fn open_remote(c: Config, s: Endpoint, id: Sid) -> Endpoint {
    if id.initiator == s.me || id.index < remote_opened(s, id.dir) {
        s
    } else {
        let k = (id.index + 1 - remote_opened(s, id.dir)) as nat;
        match id.dir {
            Dir::Bi => Endpoint {
                rx_rb: s.rx_rb + Seq::new(k, |i: int| fresh_rx(c.rx_init_remote_bi)),
                tx_rb: s.tx_rb + Seq::new(k, |i: int| fresh_tx(c.tx_init_remote_bi)),
                ..s
            },
            Dir::Uni => Endpoint { rx_ru: s.rx_ru + Seq::new(k, |i: int| fresh_rx(c.rx_init_remote_uni)), ..s },
        }
    }
}

// ---- flow control quantities (RFC 9000 §4.1, §4.5)

/// The bytes a stream's receive part counts against connection flow control: its final size once known, else
/// the largest offset received.
pub open spec fn extent(r: Rx) -> nat {
    match r.final_size {
        Some(f) => f,
        None => r.hw,
    }
}

/// The summed quantities, named so that every use is the same function.
pub open spec fn f_extent() -> spec_fn(Rx) -> nat {
    |r: Rx| extent(r)
}

pub open spec fn f_consumed() -> spec_fn(Rx) -> nat {
    |r: Rx| r.consumed
}

pub open spec fn f_sent() -> spec_fn(Tx) -> nat {
    |t: Tx| t.sent_hw
}

pub open spec fn sum_extent(s: Seq<Rx>) -> nat {
    sum_of(s, f_extent())
}

pub open spec fn sum_consumed(s: Seq<Rx>) -> nat {
    sum_of(s, f_consumed())
}

pub open spec fn sum_sent(s: Seq<Tx>) -> nat {
    sum_of(s, f_sent())
}

/// The sum over all receive parts of `extent`, of `consumed`, and over all send parts of `sent_hw`.
pub open spec fn recv_total(s: Endpoint) -> nat {
    sum_extent(s.rx_lb) + sum_extent(s.rx_rb) + sum_extent(s.rx_ru)
}

pub open spec fn consumed_total(s: Endpoint) -> nat {
    sum_consumed(s.rx_lb) + sum_consumed(s.rx_rb) + sum_consumed(s.rx_ru)
}

pub open spec fn sent_total(s: Endpoint) -> nat {
    sum_sent(s.tx_lb) + sum_sent(s.tx_lu) + sum_sent(s.tx_rb)
}

pub open spec fn max_nat(a: nat, b: nat) -> nat {
    if a >= b { a } else { b }
}

// ---- reception (RFC 9000 §19)

/// The stream-state check of a frame that names a stream as something we receive on (STREAM, RESET_STREAM).
pub open spec fn recv_id_error(s: Endpoint, id: Sid) -> Option<Error> {
    if !can_recv(s.me, id) {
        // §19.4, §19.8: on a locally initiated, send-only stream
        Some(Error::StreamState)
    } else if id.initiator == s.me && !opened(s, id) {
        // §19.8: on a locally initiated stream that has not yet been created
        Some(Error::StreamState)
    } else if id.initiator != s.me && id.index >= s.remote_limit.get(id.dir) {
        // §4.6: a stream above the advertised limit
        Some(Error::StreamLimit)
    } else {
        None
    }
}

/// The same check for a frame that names a stream as something we send on (MAX_STREAM_DATA, STOP_SENDING).
pub open spec fn send_id_error(s: Endpoint, id: Sid) -> Option<Error> {
    if !can_send(s.me, id) {
        // §19.5, §19.10: on a receive-only stream
        Some(Error::StreamState)
    } else if id.initiator == s.me && !opened(s, id) {
        // §19.5, §19.10: on a locally initiated stream that has not yet been created
        Some(Error::StreamState)
    } else if id.initiator != s.me && id.index >= s.remote_limit.get(id.dir) {
        // §4.6
        Some(Error::StreamLimit)
    } else {
        None
    }
}

/// The flow-control and final-size checks of data or a final size reaching `end` on a stream (§4.1, §4.5).
/// `s1` is the endpoint after the implicit opening, so the stream exists.
pub open spec fn data_error(s1: Endpoint, id: Sid, end: nat, fin: bool) -> Option<Error> {
    let r = rx_of(s1, id);
    let grow = if end > r.hw { (end - r.hw) as nat } else { 0nat };
    match r.final_size {
        Some(f) if end > f || (fin && end != f) => Some(Error::FinalSize),
        _ => if fin && end < r.hw {
            // a final size below data already received (§4.5)
            Some(Error::FinalSize)
        } else if end > r.credit || recv_total(s1) + grow > s1.max_data {
            Some(Error::FlowControl)
        } else {
            None
        },
    }
}

/// The error a frame requires, if any.
pub open spec fn frame_error(c: Config, s: Endpoint, f: Frame) -> Option<Error> {
    match f {
        Frame::Stream { id, off, data, fin } => match recv_id_error(s, id) {
            Some(e) => Some(e),
            None => data_error(open_remote(c, s, id), id, frame_end(off, data), fin),
        },
        Frame::ResetStream { id, final_size } => match recv_id_error(s, id) {
            Some(e) => Some(e),
            None => data_error(open_remote(c, s, id), id, final_size, true),
        },
        Frame::StopSending { id } => send_id_error(s, id),
        Frame::MaxData { max } => None,
        Frame::MaxStreamData { id, max } => send_id_error(s, id),
        Frame::MaxStreams { dir, max } => if max > max_stream_count() { Some(Error::FrameEncoding) } else { None },
    }
}

/// The first `n` bytes of `data` stored at offsets `off..off + n` (one insert per offset, as in the TCP spec).
pub open spec fn store(m: Map<nat, u8>, off: nat, data: Seq<u8>, n: nat) -> Map<nat, u8>
    decreases n,
{
    if n == 0 || n > data.len() { m } else { store(m, off, data, (n - 1) as nat).insert((off + n - 1) as nat, data[n - 1]) }
}

/// The offsets `lo..lo + n` added to `d`.
pub open spec fn mark(d: Set<nat>, lo: nat, n: nat) -> Set<nat>
    decreases n,
{
    if n == 0 { d } else { mark(d, lo, (n - 1) as nat).insert((lo + n - 1) as nat) }
}

/// The update a frame makes when it is not an error.
pub open spec fn frame_apply(c: Config, s: Endpoint, f: Frame) -> Endpoint {
    match f {
        Frame::Stream { id, off, data, fin } => {
            let s1 = open_remote(c, s, id);
            let r = rx_of(s1, id);
            let end = frame_end(off, data);
            let r1 = Rx {
                // a stopped stream need not keep data (§3.5)
                data: if r.stopped { r.data } else { store(r.data, off, data, data.len()) },
                hw: max_nat(r.hw, end),
                final_size: if fin { Some(end) } else { r.final_size },
                ..r
            };
            // on a stopped stream every byte that arrives is discarded at once, so it counts as consumed (§3.5)
            with_rx(s1, id, Rx { consumed: if r.stopped { extent(r1) } else { r.consumed }, ..r1 })
        },
        Frame::ResetStream { id, final_size } => {
            let s1 = open_remote(c, s, id);
            let r = rx_of(s1, id);
            // "Reset Recvd": the data received is discarded, and the stream consumed its final size (§3.2, §4.5)
            with_rx(s1, id, Rx {
                hw: max_nat(r.hw, final_size),
                final_size: Some(final_size),
                reset: true,
                consumed: final_size,
                ..r
            })
        },
        Frame::StopSending { id } => {
            let s1 = open_remote(c, s, id);
            with_tx(s1, id, Tx { stop_rcvd: true, ..tx_of(s1, id) })
        },
        Frame::MaxData { max } => Endpoint { peer_max_data: max_nat(s.peer_max_data, max), ..s },
        Frame::MaxStreamData { id, max } => {
            let s1 = open_remote(c, s, id);
            let t = tx_of(s1, id);
            with_tx(s1, id, Tx { peer_credit: max_nat(t.peer_credit, max), ..t })
        },
        Frame::MaxStreams { dir, max } => Endpoint {
            local_limit: s.local_limit.set(dir, max_nat(s.local_limit.get(dir), max)),
            ..s
        },
    }
}

/// The stream a frame names, if any.
pub open spec fn frame_sid(f: Frame) -> Option<Sid> {
    match f {
        Frame::Stream { id, .. } => Some(id),
        Frame::ResetStream { id, .. } => Some(id),
        Frame::StopSending { id } => Some(id),
        Frame::MaxStreamData { id, .. } => Some(id),
        _ => None,
    }
}

/// A frame for a stream whose receive state was discarded may be ignored (§3.2; the final-size check of §4.5 is a
/// SHOULD). A frame for a stream that was never opened may not.
pub open spec fn ignorable(s: Endpoint, f: Frame) -> bool {
    match f {
        Frame::Stream { id, .. } => can_recv(s.me, id) && opened(s, id) && rx_of(s, id).freed,
        Frame::ResetStream { id, .. } => can_recv(s.me, id) && opened(s, id) && rx_of(s, id).freed,
        _ => false,
    }
}

pub open spec fn close(s: Endpoint, e: Error) -> Endpoint {
    Endpoint { closed: Some(e), ..s }
}

// ---- the actions

#[allow(inconsistent_fields)]
pub enum Step {
    // ---- the application (RFC 9000 §2.4)
    /// Open a stream of ours (§2.4, within the peer's MAX_STREAMS, §4.6).
    Open { dir: Dir },
    Write { id: Sid, bytes: Seq<u8> },
    Finish { id: Sid },
    /// Abandon sending, with a final size between what was sent and what was written (§3.1, §4.5).
    Reset { id: Sid, final_size: nat },
    /// Read `n` bytes in order.
    Read { id: Sid, n: nat },
    /// Read `n` bytes at `off`, in any order.
    ReadAny { id: Sid, off: nat, n: nat },
    /// Stop receiving: unread data is discarded (§3.5).
    Stop { id: Sid },
    /// Discard the receive state of a stream that is over (§3.2).
    Free { id: Sid },
    /// Configure the connection receive window.
    SetWindow { window: nat },
    /// Close the connection on the endpoint's own account, with INTERNAL_ERROR (§10.2 immediate close, §20.1): a
    /// resource limit, for one. Closing is always safe; no property needs it excluded (decision D18, 2026-11-05).
    Close,
    // ---- emission
    Emit,
    // ---- reception
    Recv,
}

/// The frames an endpoint may emit (§19), given its state; what they change.
pub open spec fn emit(s: Endpoint, f: Frame, s2: Endpoint) -> bool {
    match f {
        Frame::Stream { id, off, data, fin } => {
            let t = tx_of(s, id);
            let end = frame_end(off, data);
            let grow = if end > t.sent_hw { (end - t.sent_hw) as nat } else { 0nat };
            &&& can_send(s.me, id) && opened(s, id)
            // no STREAM frame after RESET_STREAM (§3.1)
            &&& t.reset.is_none()
            // the bytes are the application's, at their offsets; FIN only at the end of a finished stream
            &&& end <= t.out.len()
            &&& data == t.out.subrange(off as int, end as int)
            &&& fin ==> t.fin && end == t.out.len()
            // within the peer's limits (§4.1)
            &&& end <= t.peer_credit
            &&& sent_total(s) + grow <= s.peer_max_data
            &&& s2 == with_tx(s, id, Tx { sent_hw: max_nat(t.sent_hw, end), ..t })
        },
        Frame::ResetStream { id, final_size } => {
            &&& can_send(s.me, id) && opened(s, id)
            &&& tx_of(s, id).reset == Some(final_size)
            &&& s2 == s
        },
        Frame::StopSending { id } => {
            &&& can_recv(s.me, id) && opened(s, id)
            &&& rx_of(s, id).stopped
            &&& s2 == s
        },
        // The receiver's policy (§4.2): credit up to the window beyond the bytes consumed. MAX_DATA never goes down.
        // The window is the largest one configured (`window_hi`): shrinking it does not take back credit already
        // computed (D8, coupling.md §8.7).
        Frame::MaxData { max } => {
            &&& max <= s.window_hi + consumed_total(s)
            &&& s2 == Endpoint { max_data: max_nat(s.max_data, max), ..s }
        },
        Frame::MaxStreamData { id, max } => {
            &&& can_recv(s.me, id) && opened(s, id)
            &&& s2 == with_rx(s, id, Rx { credit: max_nat(rx_of(s, id).credit, max), ..rx_of(s, id) })
        },
        Frame::MaxStreams { dir, max } => {
            &&& max <= max_stream_count()
            &&& s2 == Endpoint { remote_limit: s.remote_limit.set(dir, max_nat(s.remote_limit.get(dir), max)), ..s }
        },
    }
}

/// The receive part may be read or stopped: it exists, is still there, and was not stopped.
pub open spec fn rx_live(s: Endpoint, id: Sid) -> bool {
    can_recv(s.me, id) && opened(s, id) && !rx_of(s, id).freed && !rx_of(s, id).stopped
}

pub open spec fn tx_live(s: Endpoint, id: Sid) -> bool {
    can_send(s.me, id) && opened(s, id) && tx_of(s, id).reset.is_none()
}

pub open spec fn endpoint_step(c: Config, s: Endpoint, s2: Endpoint, recv: Option<Frame>, sent: Option<Frame>,
    step: Step) -> bool
{
    &&& s.closed.is_none()
    &&& (step == Step::Recv) == recv.is_some()
    &&& (step == Step::Emit) == sent.is_some()
    &&& match step {
        Step::Open { dir } => {
            &&& local_opened(s, dir) < s.local_limit.get(dir)
            &&& s2 == match dir {
                Dir::Bi => Endpoint {
                    rx_lb: s.rx_lb.push(fresh_rx(c.rx_init_local_bi)),
                    tx_lb: s.tx_lb.push(fresh_tx(c.tx_init_local_bi)),
                    ..s
                },
                Dir::Uni => Endpoint { tx_lu: s.tx_lu.push(fresh_tx(c.tx_init_local_uni)), ..s },
            }
        },
        Step::Write { id, bytes } => {
            &&& tx_live(s, id) && !tx_of(s, id).fin
            &&& s2 == with_tx(s, id, Tx { out: tx_of(s, id).out + bytes, ..tx_of(s, id) })
        },
        Step::Finish { id } => {
            &&& tx_live(s, id)
            &&& s2 == with_tx(s, id, Tx { fin: true, ..tx_of(s, id) })
        },
        Step::Reset { id, final_size } => {
            let t = tx_of(s, id);
            let grow = if final_size > t.sent_hw { (final_size - t.sent_hw) as nat } else { 0nat };
            // the final size covers what was sent and lies within what was written and the peer's limits
            &&& tx_live(s, id)
            &&& t.sent_hw <= final_size && final_size <= t.out.len()
            &&& final_size <= t.peer_credit && sent_total(s) + grow <= s.peer_max_data
            &&& s2 == with_tx(s, id, Tx { reset: Some(final_size), sent_hw: final_size, ..t })
        },
        Step::Read { id, n } => {
            let r = rx_of(s, id);
            &&& rx_live(s, id) && !r.reset
            // in order: the bytes at `read..read + n` have all arrived and none was delivered out of order
            &&& forall|k: nat| r.read <= k < r.read + n ==> #[trigger] r.data.contains_key(k)
                && !r.delivered.contains(k)
            &&& s2 == with_rx(s, id, Rx {
                read: r.read + n,
                delivered: mark(r.delivered, r.read, n),
                consumed: r.consumed + n,
                ..r
            })
        },
        Step::ReadAny { id, off, n } => {
            let r = rx_of(s, id);
            &&& rx_live(s, id) && !r.reset
            &&& forall|k: nat| off <= k < off + n ==> #[trigger] r.data.contains_key(k) && !r.delivered.contains(k)
            &&& s2 == with_rx(s, id, Rx {
                delivered: mark(r.delivered, off, n),
                consumed: r.consumed + n,
                ..r
            })
        },
        Step::Stop { id } => {
            let r = rx_of(s, id);
            // the unread data is discarded: everything received so far counts as consumed (§3.5, §4.5)
            &&& rx_live(s, id)
            &&& s2 == with_rx(s, id, Rx { stopped: true, consumed: max_nat(r.consumed, extent(r)), ..r })
        },
        Step::Free { id } => {
            let r = rx_of(s, id);
            // over: all data read up to the final size ("Data Read"), or a reset seen ("Reset Read"), or stopped with
            // the final size known; nothing left to count against flow control
            &&& can_recv(s.me, id) && opened(s, id) && !r.freed
            &&& r.final_size.is_some() && r.consumed == extent(r)
            &&& s2 == with_rx(s, id, Rx { freed: true, ..r })
        },
        Step::SetWindow { window } => s2 == Endpoint { window, window_hi: max_nat(s.window_hi, window), ..s },
        Step::Close => s2 == close(s, Error::Internal),
        Step::Emit => emit(s, sent.unwrap(), s2),
        Step::Recv => {
            let f = recv.unwrap();
            ||| ignorable(s, f) && s2 == s
            ||| match frame_error(c, s, f) {
                Some(e) => s2 == close(s, e),
                None => s2 == frame_apply(c, s, f),
            }
        },
    }
}

} // verus!
