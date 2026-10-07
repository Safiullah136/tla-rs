//! Byte-stream invariants for the atomic RFC model. Packet coherence is
//! discharged by the two-endpoint emission rule, not by the receiver.
use vstd::prelude::*;
use super::socket::{Effect, ListenEndpoint, Socket, rcv_nxt, rcv_off, seq_signed};
use super::types::{Segment, TcpState, SEQ_HALF};
use super::trans::{finish, put_seq, put_seq_useful, store_base, trimmed_payload,
    nat_max, rx_unread, tx_buf_len, control_len, gate_spec, Gate};
use super::finish::{finish_ack_ok, gate_ack_window_ok, snd_in_window};

verus! {

pub open spec fn data_nxt(s: Socket) -> nat { s.rcv_read + s.rx_len }

pub open spec fn coherent(s: Socket, seg: Segment, peer: Seq<u8>) -> bool {
    let lo = rcv_off(s, seg.seq);
    let delta = seq_signed(seg.seq, super::socket::rcv_nxt_seq(s));
    &&& -(SEQ_HALF as int) < delta
    &&& delta + seg.payload.len() < SEQ_HALF as int
    &&& forall |j: int| 0 <= j < seg.payload.len()
        ==> 0 <= lo + j < peer.len() && seg.payload[j] == peer[lo + j]
}

pub open spec fn allocated_contiguous(s: Socket) -> bool {
    forall |i: nat| i < data_nxt(s) ==> s.rcv_data.dom().contains(i)
}

pub open spec fn owned_octets(s: Socket, peer: Seq<u8>) -> bool {
    forall |i: nat| #[trigger] s.rcv_data.dom().contains(i)
        ==> i < peer.len() && s.rcv_data[i] == peer[i as int]
}

pub open spec fn fin_shape(s: Socket, peer: Seq<u8>) -> bool {
    forall |i: nat| #[trigger] s.rcv_data.dom().contains(i)
        ==> i < s.rcv_end as int - (if s.rcv_fin { 1int } else { 0int })
}

pub open spec fn phase_locked(s: Socket) -> bool {
    0 <= seq_signed(s.snd_nxt, s.snd_una) < SEQ_HALF as int
}

pub open spec fn sock_ok(s: Socket, peer: Seq<u8>) -> bool {
    &&& rx_unread(s) <= s.rcv_capacity
    &&& allocated_contiguous(s)
    &&& owned_octets(s, peer)
    &&& fin_shape(s, peer)
    &&& phase_locked(s)
}

pub open spec fn initial(listen: ListenEndpoint, rcv_capacity: nat) -> Socket {
    Socket {
        state: TcpState::Listen, tuple: None, listen: Some(listen),
        rcv_irs: None, rcv_read: 0, rcv_data: Map::empty(), rx_len: 0,
        rcv_end: 0, rcv_fin: false, rcv_holes: 0,
        rcv_adv_anchor: None, rcv_adv_win: 0, challenge_ready: true,
        rcv_capacity, snd_una: 0, snd_nxt: 0, tx_all: Seq::empty(),
        tx_buf_start: 0, snd_iss: 0, snd_wnd: 0, snd_fin_queued: false,
    }
}

pub proof fn initial_ok(listen: ListenEndpoint, capacity: nat, peer: Seq<u8>)
    ensures sock_ok(initial(listen, capacity), peer),
{}

pub open spec fn seq_range(m: Map<nat, u8>, lo: nat, len: nat) -> Seq<u8> {
    Seq::new(len, |i: int| m[(lo + i) as nat])
}

pub open spec fn delivered_spec(s: Socket, n: nat) -> Seq<u8> {
    seq_range(s.rcv_data, s.rcv_read, n)
}

pub open spec fn recv_spec(s: Socket, n: nat) -> Effect {
    Effect {
        socket: Socket { rcv_read: s.rcv_read + n,
            rx_len: (s.rx_len - n) as nat, ..s },
        replies: Seq::empty(),
    }
}

pub proof fn recv_step_ok(s: Socket, n: nat, peer: Seq<u8>)
    requires sock_ok(s, peer), n <= s.rx_len,
    ensures sock_ok(recv_spec(s, n).socket, peer),
        data_nxt(recv_spec(s, n).socket) == data_nxt(s),
        recv_spec(s, n).socket.rcv_read == s.rcv_read + n,
{}

/// Coverage is stated on the OLD map outside the incoming run. It permits
/// contig_len > payload.len(): a gap fill may release an existing tail.
pub open spec fn store_guard(s: Socket, payload: Seq<u8>, base: int, contig_len: nat) -> bool {
    &&& !s.rcv_fin
    &&& data_nxt(s) <= base
    &&& base + payload.len() <= s.rcv_read + s.rcv_capacity
    &&& s.rx_len + contig_len <= s.rcv_capacity
    &&& forall |i: nat| data_nxt(s) <= i < data_nxt(s) + contig_len
        && !(base <= i < base + payload.len())
        ==> s.rcv_data.dom().contains(i)
}

pub open spec fn store_spec(s: Socket, payload: Seq<u8>, base: int, contig_len: nat, holes: nat) -> Socket {
    Socket {
        rcv_data: put_seq(s.rcv_data, payload, base, payload.len() as nat),
        rx_len: s.rx_len + contig_len,
        rcv_end: nat_max(s.rcv_end, (base + payload.len()) as nat),
        rcv_holes: holes,
        ..s
    }
}

pub proof fn store_step_ok(s: Socket, payload: Seq<u8>, base: int,
    contig_len: nat, holes: nat, peer: Seq<u8>)
    requires
        sock_ok(s, peer), store_guard(s, payload, base, contig_len),
        forall |j: int| 0 <= j < payload.len()
            ==> base + j < peer.len() && payload[j] == peer[base + j],
    ensures sock_ok(store_spec(s, payload, base, contig_len, holes), peer),
{
    put_seq_useful(s.rcv_data, payload, base, payload.len() as nat);
    let t = store_spec(s, payload, base, contig_len, holes);
    assert forall |i: nat| i < data_nxt(t)
        implies t.rcv_data.dom().contains(i) by {
        if base <= i < base + payload.len() {
            assert(t.rcv_data.dom().contains(i));
        } else {
            if i < data_nxt(s) {
                assert(s.rcv_data.dom().contains(i));
            } else {
                assert(store_guard(s, payload, base, contig_len));
                assert(s.rcv_data.dom().contains(i));
            }
        }
    };
    assert forall |i: nat| t.rcv_data.dom().contains(i)
        implies i < peer.len() && t.rcv_data[i] == peer[i as int] by {
        if base <= i < base + payload.len() {
            let j = (i - base) as nat;
            assert(j < payload.len());
            assert(t.rcv_data[i] == payload[j as int]);
            assert(payload[j as int] == peer[base + j]);
        } else {
            assert(s.rcv_data.dom().contains(i));
            assert(t.rcv_data[i] == s.rcv_data[i]);
        }
    };
    assert forall |i: nat| t.rcv_data.dom().contains(i)
        implies i < t.rcv_end as int by {
        if !(base <= i < base + payload.len()) {
            assert(s.rcv_data.dom().contains(i));
            assert(i < s.rcv_end);
        }
    };
    assert(allocated_contiguous(t));
    assert(owned_octets(t, peer));
    assert(fin_shape(t, peer));
    assert(phase_locked(t));
}

/// Application byte count does not advance when consuming FIN. Only the
/// wire's RCV.NXT advances. FIN is accepted after every peer byte is buffered.
pub open spec fn consume_fin(s: Socket) -> Socket {
    Socket { rcv_fin: true, rcv_end: data_nxt(s) + 1, ..s }
}

pub proof fn fin_step_ok(s: Socket, peer: Seq<u8>)
    requires sock_ok(s, peer), !s.rcv_fin, data_nxt(s) == peer.len(),
    ensures sock_ok(consume_fin(s), peer),
        consume_fin(s).rcv_read == s.rcv_read,
        rcv_nxt(consume_fin(s)) == rcv_nxt(s) + 1,
{}

/// Source-derived trimming bounds, not a presumed post-state invariant.
pub open spec fn trim_guard(s: Socket, seg: Segment, offset: nat, len: nat) -> bool {
    let skip = store_base(s, seg, offset) - rcv_off(s, seg.seq);
    0 <= skip && skip + len <= seg.payload.len()
}

pub proof fn trimmed_coherent(s: Socket, seg: Segment, offset: nat, len: nat, peer: Seq<u8>)
    requires coherent(s, seg, peer), trim_guard(s, seg, offset, len), len > 0,
    ensures trimmed_payload(s, seg, offset, len).len() == len,
        store_base(s, seg, offset) + len <= peer.len(),
        forall |j: int| 0 <= j < len
            ==> #[trigger] trimmed_payload(s, seg, offset, len)[j] == peer[store_base(s, seg, offset) + j],
{
    let skip = store_base(s, seg, offset) - rcv_off(s, seg.seq);
    let last = skip + len - 1;
    assert(0 <= last < seg.payload.len());
    assert(seg.payload[last] == peer[rcv_off(s, seg.seq) + last]);
    assert(rcv_off(s, seg.seq) + last < peer.len());
    assert forall |j: int| 0 <= j < len
        implies #[trigger] trimmed_payload(s, seg, offset, len)[j] == peer[store_base(s, seg, offset) + j] by {
        assert(0 <= skip + j < seg.payload.len());
        assert(seg.payload[skip + j] == peer[rcv_off(s, seg.seq) + skip + j]);
    };
}

/// Common tail safety in every TCP state, including SYN/FIN accounting.
/// The caller establishes ACK, clipping and assembler guards independently.
#[verifier::rlimit(20)]
pub proof fn finish_guarded_ok(s: Socket, seg: Segment, drop: bool,
    contig_len: nat, holes: nat, offset: nat, len: nat, peer: Seq<u8>)
    requires sock_ok(s, peer), coherent(s, seg, peer),
        seg.ack.is_some() ==> (super::trans::ack_all_lt(s, seg.ack.unwrap()) || snd_in_window(s, seg.ack.unwrap())),
        0 <= tx_buf_len(s), tx_buf_len(s) + control_len(s) < SEQ_HALF as int,
        len == 0 || drop || (trim_guard(s, seg, offset, len)
            && store_guard(s, trimmed_payload(s, seg, offset, len), store_base(s, seg, offset), contig_len)),
    ensures sock_ok(finish(s, seg, drop, contig_len, holes, offset, len).socket, peer),
{
    finish_ack_ok(s, seg, peer);
    let sa = finish(s, seg, false, 0, s.rcv_holes, 0, 0).socket;
    if len > 0 && !drop {
        trimmed_coherent(s, seg, offset, len, peer);
        let payload = trimmed_payload(s, seg, offset, len);
        let base = store_base(s, seg, offset);
        assert(store_guard(sa, payload, base, contig_len));
        store_step_ok(sa, payload, base, contig_len, holes, peer);
        assert(finish(s, seg, drop, contig_len, holes, offset, len).socket
            == store_spec(sa, payload, base, contig_len, holes));
    } else {
        assert(finish(s, seg, drop, contig_len, holes, offset, len).socket == sa);
    }
}

/// Authenticated FIN ends exactly the sender's stream. Data is received before
/// consuming its sequence slot; text arriving after FIN is not received.
pub proof fn table_common_guarded_ok(s: Socket, seg: Segment, drop: bool,
    contig_len: nat, holes: nat, offset: nat, len: nat,
    c: super::types::Control, peer: Seq<u8>)
    requires sock_ok(s, peer), coherent(s, seg, peer), s.state != TcpState::SynSent,
        c == super::types::Control::None || c == super::types::Control::Fin,
        seg.ack.is_some() ==> (super::trans::ack_all_lt(s, seg.ack.unwrap()) || snd_in_window(s, seg.ack.unwrap())),
        0 <= tx_buf_len(s), tx_buf_len(s) + control_len(s) < SEQ_HALF as int,
        len == 0 || drop || (trim_guard(s, seg, offset, len)
            && store_guard(s, trimmed_payload(s, seg, offset, len), store_base(s, seg, offset), contig_len)),
        c == super::types::Control::Fin && !s.rcv_fin
            ==> rcv_off(s, seg.seq) + seg.payload.len() == peer.len(),
    ensures sock_ok(super::trans::table_common(s, seg, drop,
        contig_len, holes, offset, len, c).socket, peer),
{
    if s.state != TcpState::TimeWait && !(s.rcv_fin && c == super::types::Control::Fin) {
        let receiving = !s.rcv_fin && (s.state == TcpState::SynReceived
            || s.state == TcpState::Established || s.state == TcpState::FinWait1 || s.state == TcpState::FinWait2);
        let n = if receiving { len } else { 0nat };
        finish_guarded_ok(s, seg, drop, contig_len, holes, offset, n, peer);
        let s1 = finish(s, seg, drop, contig_len, holes, offset, n).socket;
        if c == super::types::Control::Fin && !s.rcv_fin
            && rcv_off(s, seg.seq) + seg.payload.len() == data_nxt(s1) && receiving {
            fin_step_ok(s1, peer);
        }
    }
}

/// The receive data branch covers in-order, overlap, hole storage, and gap
/// fill. The sender ACK is verified independently before receiving bytes.
pub proof fn step_established_data_ok(s: Socket, seg: Segment, drop: bool,
    contig_len: nat, holes: nat, offset: nat, len: nat, peer: Seq<u8>)
    requires
        sock_ok(s, peer), coherent(s, seg, peer),
        s.state == TcpState::Established, seg.ack.is_some(),
        gate_spec(s, seg) == Gate::Proceed,
        seg.control == super::types::Control::None || seg.control == super::types::Control::Psh,
        0 <= tx_buf_len(s), tx_buf_len(s) + control_len(s) < SEQ_HALF as int,
        seq_signed(s.snd_nxt, s.snd_una) <= tx_buf_len(s) + control_len(s),
        len == 0 || drop || (trim_guard(s, seg, offset, len)
            && store_guard(s, trimmed_payload(s, seg, offset, len), store_base(s, seg, offset), contig_len)),
    ensures sock_ok(finish(s, seg, drop, contig_len, holes, offset, len).socket, peer),
{
    let a = seg.ack.unwrap();
    if !super::trans::ack_all_lt(s, a) { gate_ack_window_ok(s, seg, a); }
    finish_guarded_ok(s, seg, drop, contig_len, holes, offset, len, peer);
}

/// Every allocated byte is within the sending history, including when the
/// application has consumed the entire allocated region.
pub proof fn allocated_bound(s: Socket, peer: Seq<u8>)
    requires sock_ok(s, peer),
    ensures data_nxt(s) <= peer.len(),
{
    if data_nxt(s) > 0 {
        let last = (data_nxt(s) - 1) as nat;
        assert(s.rcv_data.dom().contains(last));
        assert(last < peer.len());
    }
}

pub proof fn delivered_prefix(s: Socket, peer: Seq<u8>)
    requires sock_ok(s, peer),
    ensures s.rcv_read <= peer.len(),
        seq_range(s.rcv_data, 0, s.rcv_read) == peer.take(s.rcv_read as int),
{
    allocated_bound(s, peer);
    assert(seq_range(s.rcv_data, 0, s.rcv_read) =~= peer.take(s.rcv_read as int)) by {
        assert forall |i: int| 0 <= i < s.rcv_read
            implies seq_range(s.rcv_data, 0, s.rcv_read)[i] == peer.take(s.rcv_read as int)[i] by {
            assert(s.rcv_data.dom().contains(i as nat));
        };
    };
}

/// SYN consumes sequence space, not an application TX octet. This also
/// covers simultaneous open (a SYN without an ACK) at the active endpoint.
pub proof fn open_handshake_bookkeeping(s: Socket, seg: Segment)
    requires s.state == TcpState::SynSent, s.snd_iss == 10000, s.snd_una == 10000,
        s.tx_buf_start == 0, s.tx_all.len() == 0,
        seg.control == super::types::Control::Syn,
        seg.ack.is_none() || seg.ack == Some(10001),
    ensures ({
        let e = super::trans::table_common(s, seg, true, 0, 0, 0, 0, super::types::Control::Syn);
        e.socket.tx_buf_start == 0 && e.socket.snd_una == if seg.ack.is_some() { 10001u64 } else { 10000u64 }
            && e.socket.state == if seg.ack.is_some() { TcpState::Established } else { TcpState::SynReceived }
            && phase_locked(e.socket)
    }),
{}

/// RFC 5961's selected SYN protection precedes receive-window rejection.
pub proof fn synchronized_syn_precedes_window(s: Socket, seg: Segment)
    requires s.state == TcpState::Established, s.challenge_ready, s.snd_nxt == 10001,
        s.rcv_irs == Some(20001), s.rcv_read == 0, s.rx_len == 0, !s.rcv_fin,
        s.rcv_adv_anchor == Some(20001), s.rcv_adv_win == 64, s.rcv_capacity == 64,
        super::socket::accepts_spec(s, seg), seg.seq == 20100,
        seg.control == super::types::Control::Syn, seg.payload.len() == 0,
    ensures ({
        let e = super::trans::process_spec(s, seg, false, 0, 0, 10000);
        !e.socket.challenge_ready && e.replies.len() == 1
            && e.socket.rcv_read == s.rcv_read && e.socket.rx_len == s.rx_len
    }),
{}

/// A stale ACK is ignored, not the packet's otherwise acceptable data.
pub proof fn duplicate_ack_keeps_text(s: Socket, seg: Segment)
    requires s.state == TcpState::Established, s.snd_una == 10002, s.snd_nxt == 10002,
        s.tx_buf_start == 1, s.tx_all.len() == 1,
        s.rcv_irs == Some(20001), s.rcv_read == 0, s.rx_len == 0, !s.rcv_fin,
        s.rcv_adv_anchor == Some(20001), s.rcv_adv_win == 64, s.rcv_capacity == 64,
        super::socket::accepts_spec(s, seg), seg.seq == 20001, seg.ack == Some(10001),
        seg.control == super::types::Control::None, seg.payload.len() == 1,
    ensures ({
        let e = super::trans::process_spec(s, seg, false, 1, 0, 10000);
        e.socket.snd_una == 10002 && e.socket.tx_buf_start == 1
            && e.socket.rx_len == 1 && e.socket.rcv_data[0] == seg.payload[0]
    }),
{}

} // verus!
