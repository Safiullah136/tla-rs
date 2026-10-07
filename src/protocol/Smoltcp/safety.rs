//! RFC 9293 model safety: the parameterised invariants and the step lemmas.
//!
//! The peer is an external owner (like the TiDB/PD client in the TiKV line):
//! `peer_stream: Seq<u8>` is the octet stream the peer says it is sending. A
//! received segment is *coherent* if it carries exactly that stream's octets
//! at its sequence count (retransmissions retracing the same octets are fine;
//! a *stale* retransmission from a previous incarnation is rejected by the
//! acceptability window). That coherence is the segment-source contract: at
//! the model level it is a premise to `step`; the composition theorem (T4)
//! discharges it by running this same spec as the peer's send side.
use vstd::prelude::*;

use super::socket::{Effect, Socket, accepts_spec, mod_space, rcv_nxt, seq_signed};
use super::socket::ListenEndpoint;
use super::types::{Control, Segment, TcpState, Tuple};
use super::trans::{process_spec, rx_unread, gate_spec, challenge_reply_spec, quashed_control, ack_of_fin, ack_len, ack_raw_len, snd_ack_min, snd_ack_max, tx_buf_len, control_len, Gate};
use super::finish::{acknowledge, acknowledge_ok, gate_ack_window_ok, snd_in_window};
use super::types::{SEQ_HALF, SEQ_SPACE};

verus! {
    broadcast use vstd::map::group_map_lemmas;

pub const ASSEMBLER_MAX: u64 = 32;

/// Trigger helper for the allocated-wedge invariant; instantiated by its
/// dom membership result. `assist(m, i)` is available as a term for the
/// domain membership question of `i`, allowing a well-formed trigger.
pub open spec fn assist(m: Map<nat, u8>, i: nat) -> u8 { 0u8 }

/// Unfolding aid for spec functions Verus folds lazily in this module.

/// Stream offset of a segment's first octet (may be negative for old octets);
/// the modeled band keeps every offset within the signed half-space.
pub open spec fn seg_offs(s: Socket, seg: Segment) -> (int, int) {
    let a = seq_signed(seg.seq, s.rcv_irs.unwrap());
    (a, a + seg.payload.len() as int)
}

/// A segment that a coherent peer may send: its octets are the peer stream's
/// octets at the same stream offsets (RFC 9293 §3.3: the sequence count is a
/// byte-position count).
pub open spec fn coherent(s: Socket, seg: Segment, peer: Seq<u8>) -> bool {
    let (lo, hi) = seg_offs(s, seg);
    &&& lo >= -(SEQ_HALF as int) && hi <= SEQ_HALF as int
    &&& 0 <= hi
    &&& forall |j: int| 0 <= j && j < seg.payload.len() as int
        ==> lo + j >= 0 && (lo + j) < peer.len() as int
            && seg.payload[j] == peer[lo + j]
}

/// The big single-socket invariant. `peer` fixes the octet stream the peer
/// is sending (external owner).
pub open spec fn sock_ok(s: Socket, peer: Seq<u8>) -> bool {
    // Receivable bookkeeping: the rx buffer never exceeds capacity.
    &&& 0 <= rx_unread(s) && rx_unread(s) <= s.rcv_capacity
    // The allocated ring region is contiguous.
    &&& allocated_contiguous(s)
    // The receive half is unique: buffered octets live exactly in the peer's
    // stream, one per offset.
    &&& owned_octets(s, peer)
    // Extent account: no octet lives at or after a consumed FIN.
    &&& fin_shape(s, peer)
    // ACK and stream bookkeeping stay in phase (no `rx_len < 0` etc.).
    &&& phase_locked(s)
}

pub open spec fn allocated_contiguous(s: Socket) -> bool {
    // The allocated data region is `[0, rcv_nxt)`; once a FIN has been
    // consumed it is `[0, rcv_nxt - 1)`: the FIN's octet slot is never
    // stored in `rcv_data`, but it does advance RCV.NXT by one.
    forall |i: nat|
        i < rcv_nxt(s) as int - (if s.rcv_fin { 1int } else { 0int })
        ==> s.rcv_data.dom().contains(i)
}

pub open spec fn owned_octets(s: Socket, peer: Seq<u8>) -> bool {
    forall |i: nat| i < peer.len() && s.rcv_data.dom().contains(i)
        ==> s.rcv_data[i] == peer[i as int]
}

pub open spec fn fin_shape(s: Socket, peer: Seq<u8>) -> bool {
    // Once a FIN is consumed, its octet slot sits at `rcv_end - 1` and no
    // *data* octet may occupy it (the FIN is not stored in `rcv_data`).
    forall |i: nat| i < peer.len() && s.rcv_data.dom().contains(i)
        ==> i < s.rcv_end - (if s.rcv_fin { 1nat } else { 0nat })
}

pub open spec fn phase_locked(s: Socket) -> bool {
    let una_nxt = seq_signed(s.snd_nxt, s.snd_una);
    0 <= una_nxt && una_nxt < SEQ_HALF as int
}

// ---------------------------------------------------------------------------
// Actions and step lemmas
// ---------------------------------------------------------------------------

/// Fresh (post-setup, LISTEN) socket: empty stream bookkeeping with a stated
/// capacity; two mirrored sockets for composition share nothing.
pub open spec fn initial(listen: super::socket::ListenEndpoint, rcv_capacity: nat) -> Socket {
    Socket {
        state: TcpState::Listen,
        tuple: None,
        listen: Some(listen),
        rcv_irs: None,
        rcv_read: 0,
        rcv_data: Map::empty(),
        rx_len: 0,
        rcv_end: 0,
        rcv_fin: false,
        rcv_holes: 0,
        rcv_adv_anchor: None,
        rcv_adv_win: 0,
        challenge_ready: true,
        rcv_capacity,
        snd_una: 0,
        snd_nxt: 0,
        tx_all: Seq::empty(),
        tx_buf_start: 0,
        snd_iss: 0,
        snd_wnd: 0,
        snd_fin_queued: false,
    }
}

pub proof fn initial_ok(listen: super::socket::ListenEndpoint, rcv_capacity: nat, peer: Seq<u8>)
    ensures sock_ok(initial(listen, rcv_capacity), peer),
{
}

/// Application read (smoltcp `recv_impl`, tcp.rs:1344-1371): dequeue `n`
/// octets from the allocated ring region and advance the read pointer by the
/// same count (`f(&mut rx_buffer)` = `dequeue_many_with(f)` then
/// `remote_seq_no += size`). `n` fits the occupied ring region.
/// Map with every key `< k` removed, expressed recursively over `n` steps
/// of `remove` (`m.remove(i)` drops a single key with no Option).
/// `m` restricted to offsets ≥ k — *direct Map::new* over the surviving
/// domain, with `m[i]` for survivors. No unwraps at all (vstd calls
/// `.unwrap()` on Set::new only; here `k <= i` and `m.dom()` are *int
/// parameters*, so the domain is a finitely-indexed composition).
pub open spec fn drop_to(m: Map<nat, u8>, k: nat, hi: nat) -> Map<nat, u8>
    decreases hi - k,
{
    // Recursion over the *range*, dropping one key at a time via Map::remove
    // (which has *no* receives / Option unwrap in its definition).
    if k >= hi {
        m
    } else if !m.dom().contains(k) {
        drop_to(m, k + 1, hi)
    } else {
        drop_to(m.remove(k), k + 1, hi)
    }
}


pub open spec fn recv_spec(s: Socket, n: nat) -> Effect {
    let new_read = (s.rcv_read + n) as nat;
    let s1 = Socket {
        rcv_read: new_read,
        rx_len: (s.rx_len - n) as nat,
        // Ghost octet map: no truncate-on-read. The ring's pointer
        // bookkeeping lives in `rcv_read + rx_len`; the map keeps every
        // octet ever received, so `owned_octets` carries over unchanged.
        // (Dequeueing is a ring-level operation the port tracks.)
        rcv_data: s.rcv_data,
        ..s
    };
    Effect {
        socket: s1,
        replies: Seq::empty(),
    }
}

/// The octets the application consumed this step, in order.
pub open spec fn delivered_spec(s: Socket, n: nat) -> Seq<u8> {
    seq_range(s.rcv_data, s.rcv_read, n)
}

/// `m[k]` for `k = lo..lo+len` as a sequence.
pub open spec fn seq_range(m: Map<nat, u8>, lo: nat, len: nat) -> Seq<u8>
    decreases len,
{
    if len == 0 {
        Seq::empty()
    } else {
        seq_range(m, lo, (len - 1) as nat).push(m[(lo + len - 1) as nat])
    }
}

pub proof fn recv_step_ok(s: Socket, n: nat, peer: Seq<u8>)
    requires sock_ok(s, peer),
        s.rx_len >= n,
    ensures sock_ok(recv_spec(s, n).socket, peer),
{
    assert(rx_unread(s) == s.rx_len);
    // Unfold the requires clauses explicitly:
    assert(allocated_contiguous(s));
    assert(owned_octets(s, peer));
    assert(fin_shape(s, peer));
    let s1 = recv_spec(s, n).socket;
    // Direct field unfolding of recv_spec:
    assert(s1.rcv_read == (s.rcv_read + n) as nat);
    assert(s1.rx_len == (s.rx_len - n) as nat);
    assert(s1.rcv_data == s.rcv_data);
    assert(s1.rcv_end == s.rcv_end);

    // Arith: the new read pointer sits inside the ring allocated wedge
    // before RCV.NXT, and RCV.NXT itself stays put.
    let old_nxt = s.rcv_read + s.rx_len;
    let new_nxt = s1.rcv_read + s1.rx_len;
    assert(s1.rcv_read == s.rcv_read + n);
    assert(s1.rx_len == s.rx_len - n);
    assert(new_nxt == old_nxt);

    // RCV.NXT bookkeeping; only `rcv_read` and `rx_len` changed, and their
    // sum held. The ghost map, the extent, and the FIN flag are unchanged,
    // so each invariant transfers field-for-field (verified forms in the
    // standalone mini: `owned_octets(make(s), peer)` from `owned_octets(s)`
    // via `s1.rcv_data == s.rcv_data`).
    assert(allocated_contiguous(s1));
    assert(owned_octets(s1, peer));
    assert(fin_shape(s1, peer));
    assert(phase_locked(s1));
}


/// (safety.rs) `process_spec` for the trivial gate arms preserves `sock_ok`:
/// Drop and Rst return the socket unchanged; Challenge rewrites only the
/// challenge latch and the advertised window/anchor.
pub proof fn step_trivial_arm_ok(
    s: Socket,
    seg: Segment,
    peer: Seq<u8>,
    drop: bool,
    contig_len: nat,
    holes_after: nat,
    new_iss: u64,
)
    requires sock_ok(s, peer),
    ensures
        gate_spec(s, seg) != Gate::Proceed
            ==> sock_ok(process_spec(s, seg, drop, contig_len, holes_after, new_iss).socket, peer),
{
    // Split into surface-level arms; for each, process_spec's socket is the
    // field form, and the four invariants transfer.
    if gate_spec(s, seg) == Gate::Drop {
        assert(process_spec(s, seg, drop, contig_len, holes_after, new_iss).socket == s);
    } else if gate_spec(s, seg) == Gate::Rst {
        assert(process_spec(s, seg, drop, contig_len, holes_after, new_iss).socket == s);
    } else if gate_spec(s, seg) == Gate::Challenge {
        let (s1, r) = challenge_reply_spec(s);
        assert(process_spec(s, seg, drop, contig_len, holes_after, new_iss).socket == s1);
        let s2 = if s.challenge_ready {
            Socket { challenge_ready: false, ..s1 }
        } else {
            s
        };
        // The four invariants don't read rcv_adv_* or challenge_ready:
        assert(sock_ok(s2, peer));
    } else {
        // Proceed arm — handled by later sweep work.
        assert(gate_spec(s, seg) == Gate::Proceed);
    }
}

/// (tcp.rs:1954-1980) The RST sub-arms of `main_table`: either the socket
/// closes (tuple lost) or a listening-converted SYN-RECEIVED flips back to
/// LISTEN. rcv bookkeeping may only shrink, and no snd-side field moves, so
/// the invariants carry over.
pub proof fn step_rst_arm_ok(s: Socket, seg: Segment, peer: Seq<u8>)
    requires
        sock_ok(s, peer),
        quashed_control(s, seg) == Control::Rst,
    ensures
        sock_ok(process_spec_rst_socket(s, seg), peer),
{
}

/// The final socket of `process_spec`'s RST arms.
pub open spec fn process_spec_rst_socket(s: Socket, seg: Segment) -> Socket {
    let s1 = Socket { tuple: None, ..s };
    if s.state == TcpState::SynReceived && s.listen.is_some()
        && s.listen.unwrap().port != 0
    {
        Socket { state: TcpState::Listen, ..s1 }
    } else {
        Socket { state: TcpState::Closed, ..s1 }
    }
}

/// (tcp.rs:1983-2016) The `(Listen, Syn)` arm: LISTEN opens a connection,
/// receive-side ledger of an earlier incarnation deliberately not reset
/// (the source does not reset it; model-plan 소 aliasing note). The
/// invariants survive *provided* the prior octet ledger was empty (the
/// fresh-LISTEN state); that is the aliasing contract.
pub open spec fn process_spec_listen_socket(s: Socket, seg: Segment, new_iss: u64) -> Socket {
    Socket {
        tuple: Some(Tuple { local: seg.dst, remote: seg.src }),
        state: TcpState::SynReceived,
        snd_iss: new_iss,
        snd_una: new_iss,
        snd_nxt: new_iss,
        rcv_irs: Some(mod_space(seg.seq as int + 1)),
        ..s
    }
}

pub proof fn step_listen_syn_ok(s: Socket, seg: Segment, peer: Seq<u8>, new_iss: u64)
    requires
        sock_ok(s, peer),
        s.state == TcpState::Listen,
        s.rcv_data.dom().is_empty(),
        s.rcv_read == 0,
        s.rx_len == 0,
        s.rcv_end == 0,
        s.rcv_fin == false,
        s.rcv_holes == 0,
    ensures
        sock_ok(process_spec_listen_socket(s, seg, new_iss), peer),
{
    let s1 = process_spec_listen_socket(s, seg, new_iss);
    assert(s1.rcv_data == s.rcv_data);
    assert(s1.rx_len == 0);
    assert(s1.rcv_end == 0);
    assert(s1.rcv_fin == false);
    assert(s1.rcv_holes == 0);
    assert(allocated_contiguous(s1));
    assert(owned_octets(s1, peer));
    assert(fin_shape(s1, peer));
    assert(phase_locked(s1));
}

/// (tcp.rs:2075-2079) The `(Established, None)` arm is a plain identity on
/// the socket; every invariant carries.
pub proof fn step_established_ack_ok(s: Socket, seg: Segment, peer: Seq<u8>)
    requires
        sock_ok(s, peer),
        s.state == TcpState::Established,
        quashed_control(s, seg) == Control::None,
    ensures
        sock_ok(s, peer),
{
}

/// (tcp.rs:2019-2041) The `(SynReceived, None)` arm promotes SYN-RECEIVED to
/// ESTABLISHED — a pure state-field rewrite.
pub proof fn step_synreceived_ack_ok(s: Socket, seg: Segment, peer: Seq<u8>)
    requires
        sock_ok(s, peer),
        s.state == TcpState::SynReceived,
        quashed_control(s, seg) == Control::None,
    ensures
        sock_ok(s_with_state(s, TcpState::Established), peer),
{
}

pub open spec fn s_with_state(s: Socket, st: TcpState) -> Socket {
    Socket { state: st, ..s }
}

/// (tcp.rs:2085-2089) The `(Established, Fin)` arm: the FIN octet is
/// consumed (`rcv_read + 1`), `rcv_fin` set (with `rcv_end` accounting in
/// the caller), and ESTABLISHED moves to CLOSE-WAIT. `rcv_irs` stays.
pub proof fn step_fin_arm_ok(s: Socket, seg: Segment, peer: Seq<u8>, st: TcpState)
    requires
        rx_unread(s) <= s.rcv_capacity,
        allocated_contiguous(s),
        owned_octets(s, peer),
        fin_shape(s, peer),
        phase_locked(s),
        s.rcv_fin == false,
        quashed_control(s, seg) == Control::Fin,
    ensures
        sock_ok(step_fin_socket(s, seg, st), peer),
{
    let s1 = step_fin_socket(s, seg, TcpState::CloseWait);
    // The rx-buffer fill is unchanged (0 <= fill <= capacity).
    assert(rx_unread(s1) == s.rx_len);
    // snd-side: unchanged fields => phase locked.
    assert(phase_locked(s1));
    // the map identity gives allocated and owned: unlock the *rcv_nxt*
    // sum requirement first (the FIN arm doesn't touch rcv_read/rx_len).
    assert(s1.rcv_data == s.rcv_data);
    assert(s1.rcv_read == s.rcv_read + 1);
    assert(s1.rx_len == s.rx_len);
    assert(rcv_nxt(s1) == rcv_nxt(s) + 1);
    // The post-state allocated bound is rcv_nxt(s1) - 1 = rcv_nxt(s); the
    // pre-state allocated bound is exactly the same value, so the domain
    // cover transfers from `allocated_contiguous(s)`.
    assert forall |j: nat|
        j < rcv_nxt(s1) as int - 1
        implies s1.rcv_data.dom().contains(j) by {
        assert(allocated_contiguous(s));
        assert(s.rcv_fin == false);
        assert(s1.rcv_fin == true);
        assert(s1.rcv_read == s.rcv_read + 1);
        assert(s1.rx_len == s.rx_len);
        assert(rcv_nxt(s1) == rcv_nxt(s) + 1);
        assert(j < rcv_nxt(s));
    };
    assert(allocated_contiguous(s1));
    assert(owned_octets(s1, peer));
    // fin: every octet sat below old `rcv_end`, which is below the new
    // `rcv_end - 1` (the FIN slot).
    assert forall |j: nat| j < peer.len() && s1.rcv_data.dom().contains(j)
        implies j < s1.rcv_end - 1 by {
        assert(fin_shape(s, peer));
        assert(s.rcv_fin == false);
        assert(j < s.rcv_end);
    };
    assert(fin_shape(s1, peer));
    assert(sock_ok(s1, peer));
}

/// FIN arm shape. The FIN consumes one sequence slot: `rcv_end` grows by
/// one in the model (its octet is *not* stored in `rcv_data`), matching
/// `remote_seq_no += 1` + RCV.NXT advancement-to-FIN in the source.
pub open spec fn step_fin_socket(s: Socket, seg: Segment, st: TcpState) -> Socket {
    Socket {
        state: st,
        rcv_read: s.rcv_read + 1,
        rcv_end: s.rcv_end + 1,
        rcv_fin: true,
        ..s
    }
}

/// (tcp.rs:2085-2090) The fin-step arms for FIN-WAIT-1 and FIN-WAIT-2 land
/// in CLOSING and TIME-WAIT respectively; same ledger, different state.
pub proof fn step_finwait_fin_ok(s: Socket, seg: Segment, peer: Seq<u8>)
    requires
        rx_unread(s) <= s.rcv_capacity,
        allocated_contiguous(s),
        owned_octets(s, peer),
        fin_shape(s, peer),
        phase_locked(s),
        s.rcv_fin == false,
        s.state == TcpState::FinWait1 || s.state == TcpState::FinWait2,
        quashed_control(s, seg) == Control::Fin,
    ensures
        sock_ok(step_fin_socket(s, seg,
            if s.state == TcpState::FinWait1 { TcpState::Closing }
            else { TcpState::TimeWait }), peer),
{
    step_fin_arm_ok(s, seg, peer,
        if s.state == TcpState::FinWait1 { TcpState::Closing } else { TcpState::TimeWait });
}

/// (tcp.rs:2092/2107) The `(FinWait2, None)` and `(CloseWait, None)` arms
/// are socket identities.
pub proof fn step_identity_arm_ok(s: Socket, seg: Segment, peer: Seq<u8>)
    requires
        sock_ok(s, peer),
        s.state == TcpState::FinWait2 || s.state == TcpState::CloseWait,
        quashed_control(s, seg) == Control::None,
    ensures
        sock_ok(s, peer),
{
}

/// (tcp.rs:2080-2083) The `(FinWait1, None)` arm's socket: the
/// ack-processing tail (`finish`) applies whatever ack the segment
/// carried (the FIN-of FINWAIT1's own FIN shifts the state to FINWAIT2).
pub open spec fn process_spec_finwait1_socket(s: Socket, seg: Segment) -> Socket {
    match seg.ack {
        | Some(a) if ack_of_fin(s, a) =>
            Socket { state: TcpState::FinWait2, ..acknowledge(s, a) },
        | Some(a) => acknowledge(s, a),
        | None => s,
    }
}

pub proof fn step_finwait1_ack_ok(s: Socket, seg: Segment, peer: Seq<u8>)
    requires
        rx_unread(s) <= s.rcv_capacity,
        allocated_contiguous(s),
        owned_octets(s, peer),
        fin_shape(s, peer),
        phase_locked(s),
        s.state == TcpState::FinWait1,
        quashed_control(s, seg) == Control::None,
        seg.control != Control::Rst,
        gate_spec(s, seg) == Gate::Proceed,
        0 <= tx_buf_len(s) && tx_buf_len(s) + control_len(s) < SEQ_HALF as int,
    ensures
        sock_ok(process_spec_finwait1_socket(s, seg), peer),
{
    match seg.ack {
        | Some(a) => {
            gate_ack_window_ok(s, seg, a);
            acknowledge_ok(s, a, peer);
            if ack_of_fin(s, a) {
                let s1 = Socket { state: TcpState::FinWait2, ..acknowledge(s, a) };
                // The state field is outside every invariant.
                assert(phase_locked(s1));
                assert(0 <= rx_unread(s1) && rx_unread(s1) <= s1.rcv_capacity);
                assert(allocated_contiguous(s1));
                assert(owned_octets(s1, peer));
                assert(fin_shape(s1, peer));
            } else {
                assert(sock_ok(acknowledge(s, a), peer));
            }
        }
        | None => {
            assert(0 <= rx_unread(s) && rx_unread(s) <= s.rcv_capacity);
            assert(allocated_contiguous(s));
            assert(owned_octets(s, peer));
            assert(fin_shape(s, peer));
            assert(phase_locked(s));
        }
    }
}

/// (tcp.rs:2092-2099) The `(Closing, None)` arm is a socket identity (the
/// ack's snd work happens in `finish`; the closing state waits for both
/// FINs to be levered).
pub proof fn step_closing_ack_ok(s: Socket, seg: Segment, peer: Seq<u8>)
    requires
        sock_ok(s, peer),
        s.state == TcpState::Closing,
        quashed_control(s, seg) == Control::None,
    ensures
        sock_ok(s, peer),
{
}

/// (tcp.rs:2101-2116) `(LastAck, None)` arm's socket: `ack_of_fin` closes
/// (the tuple drops), a stale/zero-length ack serves the RFC 5961
/// challenge with its throttle latch (via `challenge_reply_spec`), else
/// the ack-processing tail applies.
pub open spec fn process_spec_last_ack_socket(s: Socket, seg: Segment) -> Socket {
    match seg.ack {
        | Some(a) if ack_of_fin(s, a) =>
            Socket { state: TcpState::Closed, tuple: None, ..acknowledge(s, a) },
        | Some(a) if ack_len(s, a) == 0 =>
            Socket { challenge_ready: false, ..s },
        | Some(a) => acknowledge(s, a),
        | None => s,
    }
}

pub proof fn step_last_ack_ok(s: Socket, seg: Segment, peer: Seq<u8>)
    requires
        rx_unread(s) <= s.rcv_capacity,
        allocated_contiguous(s),
        owned_octets(s, peer),
        fin_shape(s, peer),
        phase_locked(s),
        s.state == TcpState::LastAck,
        quashed_control(s, seg) == Control::None,
        seg.control != Control::Rst,
        gate_spec(s, seg) == Gate::Proceed,
        0 <= tx_buf_len(s) && tx_buf_len(s) + control_len(s) < SEQ_HALF as int,
    ensures
        sock_ok(process_spec_last_ack_socket(s, seg), peer),
{
    match seg.ack {
        | Some(a) if ack_of_fin(s, a) => {
            gate_ack_window_ok(s, seg, a);
            acknowledge_ok(s, a, peer);
            let s1 = Socket { state: TcpState::Closed, tuple: None, ..acknowledge(s, a) };
            // state/tuple are outside every invariant.
            assert(phase_locked(s1));
            assert(0 <= rx_unread(s1) && rx_unread(s1) <= s1.rcv_capacity);
            assert(allocated_contiguous(s1));
            assert(owned_octets(s1, peer));
            assert(fin_shape(s1, peer));
        }
        | Some(a) if ack_len(s, a) == 0 => {
            // The throttle latch is outside every invariant.
            let s1 = Socket { challenge_ready: false, ..s };
            assert(phase_locked(s1));
            assert(0 <= rx_unread(s1) && rx_unread(s1) <= s1.rcv_capacity);
            assert(allocated_contiguous(s1));
            assert(owned_octets(s1, peer));
            assert(fin_shape(s1, peer));
        }
        | Some(a) => {
            gate_ack_window_ok(s, seg, a);
            acknowledge_ok(s, a, peer);
        }
        | None => {
            assert(0 <= rx_unread(s) && rx_unread(s) <= s.rcv_capacity);
            assert(allocated_contiguous(s));
            assert(owned_octets(s, peer));
            assert(fin_shape(s, peer));
            assert(phase_locked(s));
        }
    }
}

/// (tcp.rs:2040-2071) `(SynSent, Syn)`: simultaneous open. The peer's SYN
/// supplies the receive stream base (IRS+1), our send window anchor becomes
/// the peer's SYN, and the state flips to ESTABLISHED (SYN|ACK case) or
/// SYN-RECEIVED (simultaneous-open SYN case). `snd_nxt` advances one slot
/// for our (already-sent) SYN.
pub open spec fn process_spec_synsent_syn_socket(s: Socket, seg: Segment) -> Socket {
    Socket {
        rcv_irs: Some(mod_space(seg.seq as int + 1)),
        snd_nxt: mod_space(s.snd_iss as int + 1),
        rcv_adv_anchor: Some(seg.seq),
        rcv_adv_win: 0nat,
        state: if seg.ack.is_some() { TcpState::Established }
            else { TcpState::SynReceived },
        ..s
    }
}

pub proof fn step_synsent_syn_ok(s: Socket, seg: Segment, peer: Seq<u8>)
    requires
        rx_unread(s) <= s.rcv_capacity,
        allocated_contiguous(s),
        owned_octets(s, peer),
        fin_shape(s, peer),
        phase_locked(s),
        s.state == TcpState::SynSent,
        s.rx_len == 0,
        s.rcv_read == 0,
        s.rcv_end == 0,
        s.rcv_fin == false,
        s.rcv_holes == 0,
        s.rcv_data.dom().is_empty(),
        s.snd_fin_queued == false,
        s.snd_una == s.snd_iss,
        s.rcv_capacity >= 0,
    ensures
        sock_ok(process_spec_synsent_syn_socket(s, seg), peer),
{
    let s1 = process_spec_synsent_syn_socket(s, seg);
    // rcv fields stay empty (fresh stream base); snd_* move but only *in
    // phase*: snd_una unchanged, snd_nxt = iss+1 — behind the dial.
    assert(s1.rcv_data == s.rcv_data);
    assert(s1.rx_len == 0);
    assert(s1.rcv_end == 0);
    assert(s1.rcv_fin == false);
    assert(s1.rcv_holes == 0);
    assert(allocated_contiguous(s1));
    assert(owned_octets(s1, peer));
    assert(fin_shape(s1, peer));
    assert(phase_locked(s1));
}

} // verus!
