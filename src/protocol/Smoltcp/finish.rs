//! RFC 9293 send-side finish tail: the snd-window/ACK processing model
//! used by `process_spec`'s common tail (`finish`), isolated so the
//! knowledge-quantifier load in `safety.rs` stays bounded (rlimit lesson
//! from the TiKV line: isolate, don't raise the global limit).
use vstd::prelude::*;

use super::safety::{allocated_contiguous, fin_shape, owned_octets, phase_locked, sock_ok};
use super::socket::Socket;
use super::trans::{
    ack_all_gt, ack_all_lt, ack_len, ack_of_fin, ack_raw_len, control_len, gate_spec, rx_unread,
    snd_ack_max, snd_ack_min, sent_syn, tx_buf_len, Gate,
};
use super::socket::seq_signed;
use super::types::{Control, Segment, TcpState, SEQ_HALF, SEQ_SPACE};

verus!{

/// Half-space case of `seq_signed` normalization: a principal `q` that is
/// ≤ HALF *is* the signed value, and a value > HALF normalizes down by a
/// whole space step. Both cases say exactly one of two remainder forms.
pub proof fn signed_repr(x: u64, y: u64, d: int)
    requires
        d == seq_signed(x, y),
        -(SEQ_HALF as int) <= d && d <= SEQ_HALF as int,
    ensures
        ((x as int) - (y as int)) % (SEQ_SPACE as int) == d
            || ((x as int) - (y as int)) % (SEQ_SPACE as int) == d + (SEQ_SPACE as int),
{
    let SP = SEQ_SPACE as int;
    let HM = SEQ_HALF as int;
    let q = ((x as int) - (y as int)) % SP;
    assert(q >= 0 && q < SP);
    seq_signed(x, y);
    if q <= HM {
        assert(d == q);
    } else {
        assert(d == q - SP);
    }
}

/// `seq_signed(x, y) == −seq_signed(y, x)` unless the pair sits at the
/// half-space tie — a tied dial reads +HALF in *both* directions, the one
/// corner this helper excludes via `d != HALF`.
pub proof fn signed_neg_pair(x: u64, y: u64, d: int)
    requires
        d == seq_signed(x, y),
        d != SEQ_HALF as int,
    ensures
        seq_signed(y, x) == -d,
{
    let SP = SEQ_SPACE as int;
    let HM = SEQ_HALF as int;
    let q = ((x as int) - (y as int)) % SP;
    assert(q >= 0 && q < SP);
    signed_repr(x, y, d);
    if q <= HM {
        if q == 0 {
            assert(seq_signed(y, x) == 0);
        } else {
            assert(SP - q > HM);
            assert(seq_signed(y, x) == SP - q - SP);
        }
    } else {
        assert(SP - q <= HM);
        assert(seq_signed(y, x) == SP - q);
    }
}

/// The gate's tail case (what the ack-processing arms look at: non-RST,
/// non-LISTEN/SYNSENT/SYNRECEIVED) discharges the two-sided ack window and
/// the bookkeeping bounds. The fence's half-tie corners die on the raw
/// window facts alone: a tied dial reads +HALF in *both* directions,
/// which `ack_all_lt`/`ack_all_gt` forbids.
pub proof fn gate_ack_window_ok(s: Socket, seg: Segment, ack: u64)
    requires
        seg.ack.is_some(),
        seg.ack.unwrap() == ack,
        seg.control != Control::Rst,
        s.state != TcpState::Listen,
        s.state != TcpState::SynSent,
        s.state != TcpState::SynReceived,
        gate_spec(s, seg) == Gate::Proceed,
        // The tx bookkeeping contract (same abstract bound every arm
        // carries; the dial-chain calibration needs the range).
        0 <= tx_buf_len(s) && tx_buf_len(s) + control_len(s) < SEQ_HALF as int,
    ensures
        snd_in_window(s, ack),
        ack_raw_len(s, ack) >= 0,
        ack_raw_len(s, ack) <= tx_buf_len(s) + control_len(s),
{
    let HM = SEQ_HALF as int;
    let SP = SEQ_SPACE as int;
    // Proceed's tail (tcp.rs:1765-1780): not ack_all_lt, not ack_all_gt.
    assert(!ack_all_lt(s, ack)); // signed(snd_ack_min, ack) ≤ 0
    assert(!ack_all_gt(s, ack)); // signed(ack, snd_ack_max) ≤ 0
    let d_lb = seq_signed(snd_ack_min(s), ack);
    let d_ub = seq_signed(ack, snd_ack_max(s));
    assert(d_lb <= 0 && d_ub <= 0);

    // Both pairs are tie-free (a tie would read +HALF, contradicting the
    // ≤ 0 window facts) ⇒ each window side is the signed negative.
    signed_neg_pair(snd_ack_min(s), ack, d_lb);
    signed_neg_pair(ack, snd_ack_max(s), d_ub);
    assert(seq_signed(ack, snd_ack_min(s)) == -d_lb);
    assert(seq_signed(snd_ack_max(s), ack) == -d_ub);
    assert(0 <= seq_signed(ack, snd_ack_min(s)));
    assert(seq_signed(ack, snd_ack_min(s)) < HM);
    assert(0 <= seq_signed(snd_ack_max(s), ack));
    assert(seq_signed(snd_ack_max(s), ack) < HM);
    // (the conjunct pair is exactly `snd_in_window`)

    // Bookkeeping: ack_raw_len == signed(ack, minv) (definitional alias:
    // snd_ack_min == tx_data_base), ≥ 0 from the window, ≤ t + ctrl from
    // the dial chain ack − minv = (ack − maxv) + (maxv − minv) pinned by
    // the ranges to the exact integer identity d1 − d2 − d3 == 0.
    let u = s.snd_una as int;
    let syn = if sent_syn(s) { 1int } else { 0int };
    let t = tx_buf_len(s) + control_len(s);
    assert(0 <= t && t < HM);
    assert(snd_ack_min(s) as int == (u + syn) % SP);
    assert(snd_ack_max(s) as int == (u + t) % SP);

    let d1 = seq_signed(ack, snd_ack_min(s));
    let d2 = seq_signed(ack, snd_ack_max(s));
    let d3 = seq_signed(snd_ack_max(s), snd_ack_min(s));
    signed_repr(ack, snd_ack_min(s), d1);
    signed_repr(ack, snd_ack_max(s), d2);
    signed_repr(snd_ack_max(s), snd_ack_min(s), d3);
    // maxv−minv ≡ t−syn modulo; in-entry ⇒ the signed value is t−syn.
    assert((snd_ack_max(s) as int - snd_ack_min(s) as int) % SP == (t - syn) % SP);
    assert(-HM < t - syn && t - syn < HM);
    assert(d3 == t - syn);
    assert(-HM < d2 && d2 <= 0);
    assert((d1 - d2 - d3) % SP == 0);
    assert(-HM < d1 - d2 - d3 && d1 - d2 - d3 < SP);
    assert(d1 - d2 - d3 == 0);
    assert(ack_raw_len(s, ack) == d1);
    assert(control_len(s) >= 0);
    assert(d1 <= t - syn);
    assert(d1 <= t + control_len(s));
}

/// `finish`'s tail for **zero trimmed payload** (or a drop): snd-side ack
/// processing only. The required ack must be in-window (the gate
/// established it); the transfer shows `phase_locked` over the *moved*
/// snd_una and the (possibly clamped) snd_nxt, plus the tx-buffer
/// bookkeeping (the dequeued remainder stays inside the tx stream).
pub open spec fn snd_in_window(s: Socket, ack: u64) -> bool {
    // The gate's two-sided window test with `snd_ack_min/max` inlined.
    0 <= seq_signed(ack, snd_ack_min(s))
        && seq_signed(ack, snd_ack_min(s)) < SEQ_HALF as int
        && 0 <= seq_signed(snd_ack_max(s), ack)
        && seq_signed(snd_ack_max(s), ack) < SEQ_HALF as int
}

/// (tcp.rs:2151-2262 / trans.rs `finish`) The snd-side step: dequeue the
/// acknowledged octets from `tx_all` (`advance == ack_len`, which folds the
/// FIN adjustment), dial `snd_una` to the ack, and clamp `snd_nxt` down to
/// the ack when the ack rewound it (the `remote_last_seq < local_seq_no`
/// source edge). rx fields are untouched.
pub open spec fn acknowledge(s: Socket, ack: u64) -> Socket {
    let advance = ack_len(s, ack);
    let s1 = if advance > 0 {
        Socket { tx_buf_start: (s.tx_buf_start + advance as nat) as nat, ..s }
    } else {
        s
    };
    let s2 = Socket { snd_una: ack, ..s1 };
    let clamped = seq_signed(s2.snd_nxt, ack) < 0;
    if clamped { Socket { snd_nxt: ack, ..s2 } } else { s2 }
}

/// The rx-side identity: `acknowledge` leaves all rx-listed fields
/// untouched, so each invariant transfers verbatim.
pub proof fn acknowledge_rx_ok(s: Socket, ack: u64, peer: Seq<u8>)
    requires
        rx_unread(s) <= s.rcv_capacity,
        allocated_contiguous(s),
        owned_octets(s, peer),
        fin_shape(s, peer),
    ensures
        rx_unread(acknowledge(s, ack)) <= acknowledge(s, ack).rcv_capacity,
        allocated_contiguous(acknowledge(s, ack)),
        owned_octets(acknowledge(s, ack), peer),
        fin_shape(acknowledge(s, ack), peer),
{
    let s1 = acknowledge(s, ack);
    assert(s1.rcv_data == s.rcv_data);
    assert(s1.rx_len == s.rx_len);
    assert(s1.rcv_read == s.rcv_read);
    assert(s1.rcv_end == s.rcv_end);
    assert(s1.rcv_fin == s.rcv_fin);
    assert(s1.rcv_holes == s.rcv_holes);
    assert(s1.rcv_capacity == s.rcv_capacity);
    assert(allocated_contiguous(s1));
    assert(owned_octets(s1, peer));
    assert(fin_shape(s1, peer));
}

/// The window arithmetic backbone: from the two one-sided window facts and
/// the tx bookkeeping bound, no wrap term survives — the ack's offset from
/// una is exactly `syn + f`, and the una-side offset toward ack_max is
/// exactly `w`, so `t == syn + f + w` with `m = syn + f ∈ [0, HALF)`.
pub proof fn ack_window_arith(s: Socket, ack: u64)
    requires
        snd_in_window(s, ack),
        0 <= tx_buf_len(s) && tx_buf_len(s) + control_len(s) < SEQ_HALF as int,
    ensures
        // The ack's offset from una, read *mod-correct*: syn + f.
        seq_signed(ack, s.snd_una)
            == (if sent_syn(s) { 1int } else { 0int })
                + seq_signed(ack, snd_ack_min(s)),
        // The ack_max's offset from una, in flight, exactly equals the
        // window extents: t == syn + f + w.
        tx_buf_len(s) + control_len(s)
            == (if sent_syn(s) { 1int } else { 0int })
                + seq_signed(ack, snd_ack_min(s))
                + seq_signed(snd_ack_max(s), ack),
{
    let SP = SEQ_SPACE as int;
    let HM = SEQ_HALF as int;
    let u = s.snd_una as int;
    let ap = (ack as int) % SP; // the ack's principal (mod_space value)
    let syn = if sent_syn(s) { 1int } else { 0int };
    let t = tx_buf_len(s) + control_len(s);
    let f = seq_signed(ack, snd_ack_min(s));  // ∈ [0, HALF): snd_in_window
    let w = seq_signed(snd_ack_max(s), ack);  // ∈ [0, HALF): snd_in_window

    assert(0 <= f && f < HM);
    assert(0 <= w && w < HM);
    assert(0 <= t && t < HM);
    assert(0 <= syn && syn <= 1);
    assert(snd_ack_min(s) as int == (u + syn) % SP);
    assert(snd_ack_max(s) as int == (u + t) % SP);
    signed_repr(ack, snd_ack_min(s), f);
    signed_repr(ack, s.snd_una, seq_signed(ack, s.snd_una));
    signed_repr(snd_ack_max(s), ack, w);

    // Every dial difference here is principal in [0, HALF) or the SP-part
    // wraps out (Euclid); the two-sided window bounds pin the *sum*:
    // `t - syn - f - w ≡ 0 (mod SP)` and `t - syn - f - w ∈ [1 - SP, HM)`
    // — a single multiple of SP — so it must be 0.
    assert((t - syn - f - w) % SP == 0);
    assert(1 - SP <= t - syn - f - w && t - syn - f - w < HM);
    // Consequences for the principal parts modulo SP (the wrap-agnostic
    // channel facts the phase lemma rides on):
    assert((ack as int - u) % SP == (syn + f) % SP);
    assert(syn + f >= 0 && syn + f < HM);
}

/// Phase through the ack step: una moves to ack; snd_nxt only via the
/// clamp. `signed(nxt, ack) = n - m` (both congruent in (-HALF, HALF] so
/// no SP correction applies), `m` being the ack's principal offset from
/// una (the window arithmetic lemma). In-flight extent `< HALF` keeps
/// `m < HALF`; the dequeued remainder `>= 0` keeps `m >= 0`.
pub proof fn acknowledge_phase_ok(s: Socket, ack: u64)
    requires
        phase_locked(s),
        snd_in_window(s, ack),
        0 <= tx_buf_len(s) && tx_buf_len(s) + control_len(s) < SEQ_HALF as int,
    ensures
        phase_locked(acknowledge(s, ack)),
{
    let HM = SEQ_HALF as int;
    let syn = if sent_syn(s) { 1int } else { 0int };

    ack_window_arith(s, ack);
    let n = seq_signed(s.snd_nxt, s.snd_una);
    let m = syn + seq_signed(ack, snd_ack_min(s)); // == signed(ack, una)
    let w = seq_signed(snd_ack_max(s), ack);
    assert(0 <= n && n < HM);
    assert(m + w == tx_buf_len(s) + control_len(s)); // from the arith lemma
    assert(0 <= m && m < HM);                        // m ≤ t < HALF, w ≥ 0
    let l0 = seq_signed(s.snd_nxt, ack);
    assert(m == seq_signed(ack, s.snd_una));         // the mod-correct channel
    assert(-HM < n - m && n - m < HM);
    assert(l0 == n - m);
    assert(acknowledge(s, ack).snd_una == ack);
    if l0 < 0 {
        assert(acknowledge(s, ack).snd_nxt == ack);
        assert(seq_signed(acknowledge(s, ack).snd_nxt, acknowledge(s, ack).snd_una) == 0);
    } else {
        assert(acknowledge(s, ack).snd_nxt == s.snd_nxt);
        assert(0 <= l0 && l0 < HM);
    }
}

pub proof fn acknowledge_ok(s: Socket, ack: u64, peer: Seq<u8>)
    requires
        sock_ok(s, peer),
        snd_in_window(s, ack),
        ack_raw_len(s, ack) >= 0,
        ack_raw_len(s, ack) <= tx_buf_len(s) + control_len(s),
        // tx-buffer bookkeeping: the dequeued remainder is inside the
        // buffer, and the in-flight extent cannot reach the sequence
        // space's half-turn (RFC 9293's practical bound; upstream enforces
        // it with byte-range buffers).
        0 <= tx_buf_len(s) && tx_buf_len(s) + control_len(s) < SEQ_HALF as int,
    ensures
        sock_ok(acknowledge(s, ack), peer),
{
    let s1 = acknowledge(s, ack);

    // Composition of the three bounded transfer cells; the assembly
    // asserts re-tie the conjuncts to s1 for the postcondition.
    acknowledge_rx_ok(s, ack, peer);
    acknowledge_phase_ok(s, ack);
    assert(0 <= rx_unread(s1) && rx_unread(s1) <= s1.rcv_capacity);
    assert(allocated_contiguous(s1));
    assert(owned_octets(s1, peer));
    assert(fin_shape(s1, peer));
    assert(phase_locked(s1));
    assert(sock_ok(s1, peer));
}

} // verus!
