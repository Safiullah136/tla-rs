//! RFC 9293 send-side finish tail: the snd-window/ACK processing model
//! used by `process_spec`'s common tail (`finish`), isolated so the
//! knowledge-quantifier load in `safety.rs` stays bounded (rlimit lesson
//! from the TiKV line: isolate, don't raise the global limit).
use vstd::prelude::*;

use super::safety::sock_ok;
use super::socket::Socket;
use super::trans::{ack_of_fin, ack_raw_len, control_len, snd_ack_max, snd_ack_min, tx_buf_len};
use super::socket::seq_signed;
use super::types::SEQ_HALF;

verus! {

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

pub open spec fn acknowledge(s: Socket, ack: u64) -> Socket {
    let raw = ack_raw_len(s, ack);
    let fin_of = ack_of_fin(s, ack);
    let advance = if raw < 0 { 0int } else if fin_of { raw - 1 } else { raw };
    let s1 = if advance > 0 {
        Socket { tx_buf_start: (s.tx_buf_start + advance as nat) as nat, ..s }
    } else {
        s
    };
    let s2 = Socket { snd_una: ack, ..s1 };
    let clamped = seq_signed(s2.snd_nxt, ack) < 0;
    if clamped { Socket { snd_nxt: ack, ..s2 } } else { s2 }
}

pub proof fn acknowledge_ok(s: Socket, ack: u64, peer: Seq<u8>)
    requires
        sock_ok(s, peer),
        snd_in_window(s, ack),
        ack_raw_len(s, ack) >= 0,
        ack_raw_len(s, ack) <= tx_buf_len(s) + control_len(s),
    ensures
        sock_ok(acknowledge(s, ack), peer),
{
}

} // verus!
