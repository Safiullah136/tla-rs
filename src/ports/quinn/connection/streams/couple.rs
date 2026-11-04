//! [port, own, Q3-2] The coupling of `StreamsState` with the spec's endpoint (`src/protocol/Quic`):
//! the views of ids, frames and errors, and `rel`, the relation between the code's fields and the ghost endpoint
//! (docs/ghost-log/quinn/coupling.md §2–3). Q3a: the counters, limits, flags and stream existence; the contents
//! (`Tx.out`'s bytes, `Rx.data`, `Rx.delivered`) are Q3b.
use vstd::prelude::*;

use crate::protocol::Quic::types as qt;
use crate::protocol::Quic::endpoint as qe;
use crate::protocol::Quic::sums::sum_of;
use crate::ports::quinn::{Dir, Side, StreamId, VarInt};
use crate::ports::quinn::support_specs::vi;
use crate::ports::quinn::connection::assembler::asm_read;

use super::recv::{Recv, RecvState};
use super::send::{Send, SendState};
use super::state::{peer_of, StreamRecv, StreamsState};

verus! {

// ---- ids

pub open spec fn side_v(s: Side) -> qt::Side {
    match s {
        Side::Client => qt::Side::Client,
        Side::Server => qt::Side::Server,
    }
}

pub open spec fn dir_v(d: Dir) -> qt::Dir {
    match d {
        Dir::Bi => qt::Dir::Bi,
        Dir::Uni => qt::Dir::Uni,
    }
}

/// A stream id as the spec's (initiator, directionality, index).
pub open spec fn sid(id: StreamId) -> qt::Sid {
    qt::Sid { initiator: side_v(id.spec_initiator()), dir: dir_v(id.spec_dir()), index: id.spec_index() as nat }
}

// ---- stream parts

/// A receive part the code holds (`Free` ones are fresh) against its spec part: its flags, its final size, its credit,
/// its largest offset (until a reset, after which only the final size counts), and what it has consumed (read; all
/// received, once stopped; the final size, once reset).
pub(super) open spec fn recv_ok(rs: Recv, r: qe::Rx) -> bool {
    &&& !r.freed
    &&& r.stopped == rs.stopped
    &&& r.credit == rs.sent_max_stream_data as nat
    &&& r.reset == (rs.state is ResetRecvd)
    &&& r.final_size == (match rs.spec_final() { Some(f) => Some(f as nat), None => None })
    &&& !r.reset ==> r.hw == rs.end as nat
    &&& r.consumed == (match rs.state {
            RecvState::ResetRecvd { size, .. } => size as nat,
            RecvState::Recv { .. } => if rs.stopped { rs.end as nat } else { asm_read(&rs.assembler) as nat },
        })
}

/// A receive slot (`recv` map entry, `None` once freed) against its spec part; `w` is the initial credit.
pub(super) open spec fn rx_view_ok(slot: Option<Option<StreamRecv>>, r: qe::Rx, w: u64) -> bool {
    match slot {
        None => r.freed,
        Some(None) => r == qe::fresh_rx(w as nat),
        Some(Some(sr)) => recv_ok(sr.inner(), r),
    }
}

/// A send part the code holds against its spec part: the bytes written, the peer's credit, STOP_SENDING, the reset
/// (whose final size is everything written), and before a reset the FIN and the largest offset sent.
pub(super) open spec fn send_ok(s: Send, t: qe::Tx) -> bool {
    &&& t.out.len() == s.pending.spec_offset() as nat
    &&& t.peer_credit == s.max_data as nat
    &&& t.stop_rcvd == (s.stop_reason is Some)
    &&& t.reset == (if s.state == SendState::ResetSent { Some(t.out.len()) } else { None })
    &&& s.state == SendState::ResetSent ==> t.sent_hw == t.out.len()
    &&& s.state != SendState::ResetSent ==> t.fin == (s.state is DataSent) && t.sent_hw == s.pending.spec_unsent() as nat
}

/// A send slot (`send` map entry, `None` once freed: everything acknowledged, or the reset) against its spec part; `c`
/// is the peer's initial credit for the stream's kind.
pub(super) open spec fn tx_view_ok(slot: Option<Option<Box<Send>>>, t: qe::Tx, c: u64) -> bool {
    match slot {
        None => true,
        Some(None) => t == qe::fresh_tx(c as nat),
        Some(Some(s)) => send_ok(*s, t),
    }
}

// ---- the connection

pub(super) open spec fn f_out() -> spec_fn(qe::Tx) -> nat {
    |t: qe::Tx| t.out.len()
}

/// The bytes written on all send parts (what the code's `data_sent` counts against the peer's MAX_DATA).
pub(super) open spec fn out_total(g: qe::Endpoint) -> nat {
    sum_of(g.tx_lb, f_out()) + sum_of(g.tx_lu, f_out()) + sum_of(g.tx_rb, f_out())
}

/// The spec constants the code's configuration fixes: our initial stream-level credit (the stream receive window)
/// and the peer's (its transport parameters).
pub(super) open spec fn config_ok(s: StreamsState, c: qe::Config) -> bool {
    &&& c.rx_init_local_bi == s.stream_receive_window as nat
    &&& c.rx_init_remote_bi == s.stream_receive_window as nat
    &&& c.rx_init_remote_uni == s.stream_receive_window as nat
    &&& c.tx_init_local_bi == vi(s.initial_max_stream_data_bidi_remote) as nat
    &&& c.tx_init_local_uni == vi(s.initial_max_stream_data_uni) as nat
    &&& c.tx_init_remote_bi == vi(s.initial_max_stream_data_bidi_local) as nat
}

/// `rel` (coupling.md §2): the code's fields read as the ghost endpoint `g`.
pub(super) open spec fn rel(s: StreamsState, g: qe::Endpoint, c: qe::Config) -> bool {
    let me = s.side;
    let peer = peer_of(s.side);
    &&& config_ok(s, c)
    &&& g.me == side_v(me)
    &&& g.local_limit == (qt::DirPair { bi: s.max[0] as nat, uni: s.max[1] as nat })
    &&& g.remote_limit == (qt::DirPair { bi: s.sent_max_remote[0] as nat, uni: s.sent_max_remote[1] as nat })
    &&& g.max_data == vi(s.sent_max_data) as nat
    &&& g.peer_max_data == s.max_data as nat
    &&& g.window == s.receive_window as nat
    &&& s.data_recvd == qe::recv_total(g)
    &&& s.data_sent == out_total(g)
    &&& s.local_max_data == s.receive_window + qe::consumed_total(g) + s.receive_window_shrink_debt
    // the streams that exist
    &&& g.rx_lb.len() == s.next[0] && g.tx_lb.len() == s.next[0] && g.tx_lu.len() == s.next[1]
    &&& g.rx_rb.len() == s.next_remote[0] && g.tx_rb.len() == s.next_remote[0] && g.rx_ru.len() == s.next_remote[1]
    // each part
    &&& forall|i: int| 0 <= i < g.rx_lb.len() ==> rx_view_ok(s.recv@.get(StreamId::spec_new(me, Dir::Bi, i as u64)),
            #[trigger] g.rx_lb[i], s.stream_receive_window)
    &&& forall|i: int| 0 <= i < g.rx_rb.len() ==> rx_view_ok(s.recv@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)),
            #[trigger] g.rx_rb[i], s.stream_receive_window)
    &&& forall|i: int| 0 <= i < g.rx_ru.len() ==> rx_view_ok(s.recv@.get(StreamId::spec_new(peer, Dir::Uni, i as u64)),
            #[trigger] g.rx_ru[i], s.stream_receive_window)
    &&& forall|i: int| 0 <= i < g.tx_lb.len() ==> tx_view_ok(s.send@.get(StreamId::spec_new(me, Dir::Bi, i as u64)),
            #[trigger] g.tx_lb[i], vi(s.initial_max_stream_data_bidi_remote))
    &&& forall|i: int| 0 <= i < g.tx_lu.len() ==> tx_view_ok(s.send@.get(StreamId::spec_new(me, Dir::Uni, i as u64)),
            #[trigger] g.tx_lu[i], vi(s.initial_max_stream_data_uni))
    &&& forall|i: int| 0 <= i < g.tx_rb.len() ==> tx_view_ok(s.send@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)),
            #[trigger] g.tx_rb[i], vi(s.initial_max_stream_data_bidi_local))
}

/// The state `new` leaves and `set_params` starts the coupling from (coupling.md §5: no 0-RTT): no stream, nothing
/// received or sent, the advertised MAX_DATA the receive window, and the peer's MAX_STREAMS and MAX_DATA not yet known.
pub(super) open spec fn pristine(s: StreamsState) -> bool {
    &&& forall|id: StreamId| !#[trigger] s.send@.contains_key(id) && !s.recv@.contains_key(id)
    &&& s.next[0] == 0 && s.next[1] == 0 && s.next_remote[0] == 0 && s.next_remote[1] == 0
    &&& s.data_recvd == 0 && s.data_sent == 0 && s.max_data == 0
    &&& s.local_max_data == s.receive_window && vi(s.sent_max_data) == s.receive_window
    &&& s.receive_window_shrink_debt == 0
}

} // verus!
