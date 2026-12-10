//! [port, own, Q3-2] The coupling of `StreamsState` with the spec's endpoint (`src/protocol/Quic`):
//! the views of ids, frames and errors, and `rel`, the relation between the code's fields and the ghost endpoint
//! (docs/ghost-log/quinn/coupling.md §2–3). Q3a: the counters, limits, flags and stream existence; the contents
//! (`Tx.out`'s bytes, `Rx.data`, `Rx.delivered`) are Q3b.
use vstd::prelude::*;

use crate::protocol::Quic::types as qt;
use crate::protocol::Quic::endpoint as qe;
use crate::protocol::Quic::ghost_log as ql;
use crate::protocol::Quic::sums::sum_of;
use crate::ports::quinn::{Dir, Side, StreamId, VarInt};
use crate::ports::quinn::support_specs::{varint_bound, vi};
use crate::ports::quinn::{lemma_spec_new_fields, lemma_stream_id_of_fields};
use crate::ports::quinn::connection::assembler::{asm_read, asm_dview, asm_ordered};

use super::recv::{Recv, RecvState};
use super::send::{Send, SendState};
use super::state::{peer_of, StreamRecv, StreamsState};
use super::Retransmits;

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

/// `side_v` is one-to-one.
pub proof fn lemma_side_v(a: Side, b: Side)
    ensures (side_v(a) == side_v(b)) == (a == b),
{
}

/// A stream id as the spec's (initiator, directionality, index).
pub open spec fn sid(id: StreamId) -> qt::Sid {
    qt::Sid { initiator: side_v(id.spec_initiator()), dir: dir_v(id.spec_dir()), index: id.spec_index() as nat }
}

/// A connection error as the spec's (coupling.md §3); the codes the stream layer raises.
pub open spec fn err_v(e: crate::ports::quinn::TransportError) -> qt::Error {
    let c = crate::ports::quinn::support_specs::te_code(e);
    if c == 0x3 { qt::Error::FlowControl } else if c == 0x4 { qt::Error::StreamLimit } else if c == 0x5 {
        qt::Error::StreamState } else if c == 0x6 { qt::Error::FinalSize } else if c == 0x7 { qt::Error::FrameEncoding }
        else { qt::Error::Internal }
}

/// The coupling's ghost part (coupling.md §1): started; the log is a run of spec steps from a fresh endpoint and
/// replays to `g`. Opaque: it depends on the ghost fields only, which every helper keeps.
#[verifier::opaque]
pub open spec fn coupled_ghost(on: bool, g0: qe::Endpoint, c: qe::Config, log: Seq<crate::protocol::Quic::ghost_log::Entry>,
    g: qe::Endpoint) -> bool
{
    &&& on
    &&& crate::protocol::Quic::ghost_log::fresh_endpoint(g0)
    &&& crate::protocol::Quic::ghost_log::log_inv(c, g0, log)
    &&& g == crate::protocol::Quic::ghost_log::replay(g0, log)
}

// ---- [Q8-2] the I/O records (docs/ghost-log/quinn/roadmap.md §9): the frames handed to the receive entry points
// and the frames written through the send interfaces, as the log reads them

/// The frame an entry sends.
pub open spec fn sent_of() -> spec_fn(crate::protocol::Quic::ghost_log::Entry) -> Option<qt::Frame> {
    |e: crate::protocol::Quic::ghost_log::Entry| match e {
        crate::protocol::ghost_log_core::Entry::Send(_, f) => Option::Some(f),
        _ => Option::None,
    }
}

/// The frame an entry consumes: the one its segment's `Close` names.
pub open spec fn recv_of() -> spec_fn(crate::protocol::Quic::ghost_log::Entry) -> Option<qt::Frame> {
    |e: crate::protocol::Quic::ghost_log::Entry| match e {
        crate::protocol::ghost_log_core::Entry::Close(l) => l.recv,
        _ => Option::None,
    }
}

/// The frame a record consumes, as a sequence of at most one.
pub open spec fn recv_seq(r: crate::protocol::Quic::ghost_log::Rec) -> Seq<qt::Frame> {
    match r.recv { Some(f) => seq![f], None => Seq::<qt::Frame>::empty() }
}

/// IOMatch as an invariant: the send record is the log's sends, the receive record the frames its segments consumed.
pub open spec fn io_rec(log: Seq<crate::protocol::Quic::ghost_log::Entry>, sent: Seq<qt::Frame>, recvd: Seq<qt::Frame>) -> bool {
    &&& sent == crate::protocol::ghost_log_exec::picks(log, sent_of())
    &&& recvd == crate::protocol::ghost_log_exec::picks(log, recv_of())
}

/// One more entry: the record gains what the entry carries.
pub proof fn lemma_picks_push<W>(l: Seq<crate::protocol::Quic::ghost_log::Entry>, e: crate::protocol::Quic::ghost_log::Entry,
    f: spec_fn(crate::protocol::Quic::ghost_log::Entry) -> Option<W>)
    ensures crate::protocol::ghost_log_exec::picks(l.push(e), f) == (match f(e) { Option::Some(w) => crate::protocol::ghost_log_exec::picks(l, f).push(w), Option::None => crate::protocol::ghost_log_exec::picks(l, f) }),
{
    assert(l.push(e).drop_last() =~= l);
}

/// One more segment: the send record gains its frame, the receive record the frame it consumed.
pub proof fn lemma_io_append(l: Seq<crate::protocol::Quic::ghost_log::Entry>, r: crate::protocol::Quic::ghost_log::Rec)
    ensures
        crate::protocol::ghost_log_exec::picks(l + crate::protocol::Quic::ghost_log::rec_entries(r), sent_of()) == crate::protocol::ghost_log_exec::picks(l, sent_of()) + crate::protocol::Quic::ghost_log::sent_seq(r),
        crate::protocol::ghost_log_exec::picks(l + crate::protocol::Quic::ghost_log::rec_entries(r), recv_of()) == crate::protocol::ghost_log_exec::picks(l, recv_of()) + recv_seq(r),
{
    let es = crate::protocol::Quic::ghost_log::rec_entries(r);
    let l1 = l.push(es[0]);
    let l2 = l1.push(es[1]);
    lemma_picks_push(l, es[0], sent_of()); lemma_picks_push(l, es[0], recv_of());
    lemma_picks_push(l1, es[1], sent_of()); lemma_picks_push(l1, es[1], recv_of());
    if r.sent is Some {
        let l3 = l2.push(es[2]);
        lemma_picks_push(l2, es[2], sent_of()); lemma_picks_push(l2, es[2], recv_of());
        lemma_picks_push(l3, es[3], sent_of()); lemma_picks_push(l3, es[3], recv_of());
        assert(l + es =~= l3.push(es[3]));
        assert(crate::protocol::ghost_log_exec::picks(l, sent_of()).push(r.sent->Some_0) =~= crate::protocol::ghost_log_exec::picks(l, sent_of()) + crate::protocol::Quic::ghost_log::sent_seq(r));
    } else {
        lemma_picks_push(l2, es[2], sent_of()); lemma_picks_push(l2, es[2], recv_of());
        assert(l + es =~= l2.push(es[2]));
        assert(crate::protocol::ghost_log_exec::picks(l, sent_of()) =~= crate::protocol::ghost_log_exec::picks(l, sent_of()) + crate::protocol::Quic::ghost_log::sent_seq(r));
    }
    if r.recv is Some {
        assert(crate::protocol::ghost_log_exec::picks(l, recv_of()).push(r.recv->Some_0) =~= crate::protocol::ghost_log_exec::picks(l, recv_of()) + recv_seq(r));
    } else {
        assert(crate::protocol::ghost_log_exec::picks(l, recv_of()) =~= crate::protocol::ghost_log_exec::picks(l, recv_of()) + recv_seq(r));
    }
}

/// [A24] A run of segments: the send record gains the frames they send; a run that consumes nothing leaves the
/// receive record as it was. What a step that writes frames states of its records (`logged_emits_io`).
pub proof fn lemma_io_grows(l0: Seq<crate::protocol::Quic::ghost_log::Entry>, rs: Seq<crate::protocol::Quic::ghost_log::Rec>)
    ensures
        crate::protocol::ghost_log_exec::picks(l0 + crate::protocol::Quic::ghost_log::entries_of(rs), sent_of())
            == crate::protocol::ghost_log_exec::picks(l0, sent_of()) + crate::protocol::Quic::ghost_log::rec_sends(rs),
        crate::protocol::Quic::ghost_log::no_recv(rs) ==>
            crate::protocol::ghost_log_exec::picks(l0 + crate::protocol::Quic::ghost_log::entries_of(rs), recv_of())
                == crate::protocol::ghost_log_exec::picks(l0, recv_of()),
    decreases rs.len(),
{
    if rs.len() == 0 {
        assert(l0 + crate::protocol::Quic::ghost_log::entries_of(rs) =~= l0);
        assert(crate::protocol::ghost_log_exec::picks(l0, sent_of()) + crate::protocol::Quic::ghost_log::rec_sends(rs)
            =~= crate::protocol::ghost_log_exec::picks(l0, sent_of()));
    } else {
        let r = rs[0];
        let rest = rs.drop_first();
        let l1 = l0 + crate::protocol::Quic::ghost_log::rec_entries(r);
        lemma_io_append(l0, r);
        lemma_io_grows(l1, rest);
        assert(l0 + crate::protocol::Quic::ghost_log::entries_of(rs) =~= l1 + crate::protocol::Quic::ghost_log::entries_of(rest));
        assert(crate::protocol::ghost_log_exec::picks(l0, sent_of()) + crate::protocol::Quic::ghost_log::rec_sends(rs)
            =~= (crate::protocol::ghost_log_exec::picks(l0, sent_of()) + crate::protocol::Quic::ghost_log::sent_seq(r))
                + crate::protocol::Quic::ghost_log::rec_sends(rest));
        if crate::protocol::Quic::ghost_log::no_recv(rs) {
            assert(rs[0].recv is None);
            assert forall|i: int| 0 <= i < rest.len() implies (#[trigger] rest[i]).recv is None by { assert(rest[i] == rs[i + 1]); }
            assert(crate::protocol::ghost_log_exec::picks(l0, recv_of()) + recv_seq(r) =~= crate::protocol::ghost_log_exec::picks(l0, recv_of()));
        }
    }
}

/// [Q8-1, Q8-2] One closed segment is recorded, and with it the frame it consumed (the receive record): the one
/// way the port's code extends the log. The log with the segment refines (the handle's requirement).
pub proof fn glog_rec(tracked glog: &mut crate::protocol::ghost_log_handle::GLog<crate::protocol::Quic::ghost_log::QuicP>, tracked recvd: &mut crate::protocol::ghost_log_io::IoRec<qt::Frame>,
    r: crate::protocol::Quic::ghost_log::Rec)
    requires
        crate::protocol::Quic::ghost_log::log_inv(old(glog).consts(), old(glog).start(), old(glog)@),
        crate::protocol::Quic::ghost_log::log_inv(old(glog).consts(), old(glog).start(), old(glog)@ + crate::protocol::Quic::ghost_log::rec_entries(r)),
    ensures
        *glog == crate::protocol::ghost_log_handle::GLog::<crate::protocol::Quic::ghost_log::QuicP>::spec_of_from(old(glog).start(), old(glog)@ + crate::protocol::Quic::ghost_log::rec_entries(r), old(glog).consts()),
        recvd@ == old(recvd)@ + recv_seq(r),
        crate::protocol::ghost_log_io::recvd_equal(old(recvd)@, recvd@, crate::protocol::ghost_log_io::as_is::<qt::Frame>(), recv_seq(r)), // [contract-framework 8.6] against the log: the record's gain is the frame the logged segment consumes
        r.recv is None ==> recvd@ == old(recvd)@, // [A24] a segment that consumes nothing leaves the record
        r.recv matches Some(f) ==> recvd@ == old(recvd)@.push(f),
        crate::protocol::ghost_log_exec::picks(old(glog)@ + crate::protocol::Quic::ghost_log::rec_entries(r), sent_of()) == crate::protocol::ghost_log_exec::picks(old(glog)@, sent_of()) + crate::protocol::Quic::ghost_log::sent_seq(r),
        crate::protocol::ghost_log_exec::picks(old(glog)@ + crate::protocol::Quic::ghost_log::rec_entries(r), recv_of()) == crate::protocol::ghost_log_exec::picks(old(glog)@, recv_of()) + recv_seq(r),
        r.sent is None ==> crate::protocol::ghost_log_exec::picks(old(glog)@ + crate::protocol::Quic::ghost_log::rec_entries(r), sent_of()) == crate::protocol::ghost_log_exec::picks(old(glog)@, sent_of()),
        r.sent matches Some(f) ==> crate::protocol::ghost_log_exec::picks(old(glog)@ + crate::protocol::Quic::ghost_log::rec_entries(r), sent_of()) == crate::protocol::ghost_log_exec::picks(old(glog)@, sent_of()).push(f),
{
    lemma_io_append(glog@, r);
    if r.sent is None { assert(crate::protocol::ghost_log_exec::picks(glog@, sent_of()) + crate::protocol::Quic::ghost_log::sent_seq(r) =~= crate::protocol::ghost_log_exec::picks(glog@, sent_of())); }
    else { assert(crate::protocol::ghost_log_exec::picks(glog@, sent_of()) + crate::protocol::Quic::ghost_log::sent_seq(r) =~= crate::protocol::ghost_log_exec::picks(glog@, sent_of()).push(r.sent->Some_0)); }
    // [experiment] the segment recorded event by event under its permission
    let es = crate::protocol::Quic::ghost_log::rec_entries(r);
    assert forall|k: int| 0 <= k < es.len() implies !crate::protocol::ghost_log_core::is_mark::<crate::protocol::Quic::ghost_log::QuicP>(#[trigger] es[k]) by {}
    crate::protocol::ghost_log_stepwise::lemma_marks_plain_none::<crate::protocol::Quic::ghost_log::QuicP>(glog@, es);
    crate::protocol::ghost_log_stepwise::record_closed::<crate::protocol::Quic::ghost_log::QuicP>(glog, es);
    recvd.cross(recv_seq(r)); // [A24] the frame the segment consumes, if any, crosses into the receive record
    crate::protocol::ghost_log_io::lemma_recvd_equal_as_is(old(recvd)@, recvd@, recv_seq(r));
    if r.recv is Some { assert(old(recvd)@ + recv_seq(r) =~= old(recvd)@.push(r.recv->Some_0)); }
    else { assert(old(recvd)@ + recv_seq(r) =~= old(recvd)@); }
}

/// One application step of the log (no frame consumed or emitted).
pub open spec fn app_rec(step: qe::Step, post: qe::Endpoint) -> crate::protocol::Quic::ghost_log::Rec {
    crate::protocol::Quic::ghost_log::Rec { step, recv: None, sent: None, post }
}

/// One reception step of the log: the frame consumed and the endpoint after it.
pub open spec fn recv_rec(f: qt::Frame, post: qe::Endpoint) -> crate::protocol::Quic::ghost_log::Rec {
    crate::protocol::Quic::ghost_log::Rec { step: qe::Step::Recv, recv: Some(f), sent: None, post }
}

/// The endpoint after the spec's reception of `f` (coupling.md §4): nothing for a frame on a freed stream, else the
/// error it requires, else its effect. Opaque: each frame kind has an outcome lemma below.
#[verifier::opaque]
pub open spec fn recv_post(c: qe::Config, s: qe::Endpoint, f: qt::Frame) -> qe::Endpoint {
    if qe::ignorable(s, f) { s } else {
        match qe::frame_error(c, s, f) {
            Some(e) => qe::close(s, e),
            None => qe::frame_apply(c, s, f),
        }
    }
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
    // after a reset only the final size counts; the spec's largest offset stays within it
    &&& r.reset ==> (r.final_size matches Some(f) && r.hw <= f)
    &&& r.consumed == (match rs.state {
            RecvState::ResetRecvd { size, .. } => size as nat,
            RecvState::Recv { .. } => if rs.stopped { rs.end as nat } else { asm_read(&rs.assembler) as nat },
        })
    // the contents (Q3b): the bytes buffered are the spec's received bytes, apart from those delivered, and an
    // ordered stream's read index is the spec's
    &&& (rs.state is Recv && !rs.stopped) ==> asm_dview(&rs.assembler, r.data, r.delivered)
        && (asm_ordered(&rs.assembler) ==> r.read == asm_read(&rs.assembler) as nat)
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
    // the code raises the credit only while `Ready` (a finished or reset stream sends nothing new)
    &&& s.max_data as nat <= t.peer_credit
    &&& t.stop_rcvd == (s.stop_reason is Some)
    &&& t.reset == (if s.state == SendState::ResetSent { Some(t.out.len()) } else { None })
    &&& s.state == SendState::ResetSent ==> t.sent_hw == t.out.len()
    &&& s.state != SendState::ResetSent ==> t.fin == (s.state is DataSent) && t.sent_hw == s.pending.spec_unsent() as nat
    // what is queued for retransmission was sent (the host's contract on `retransmit`), so a retransmission does not
    // move the largest offset sent
    &&& forall|y: u64| #[trigger] s.pending.spec_lost(y) ==> y < s.pending.spec_unsent()
    // the bytes held (unacknowledged) are the stream's bytes from the first unacknowledged offset on (Q3b)
    &&& t.out.subrange(s.pending.spec_base(), t.out.len() as int) == s.pending.spec_data()
}

/// A send slot (`send` map entry, `None` once freed: everything acknowledged, or the reset) against its spec part; `c`
/// is the peer's initial credit for the stream's kind.
pub(super) open spec fn tx_view_ok(slot: Option<Option<Box<Send>>>, t: qe::Tx, c: u64) -> bool {
    match slot {
        // freed (everything acknowledged, or the reset): nothing past the bytes written was sent
        None => t.sent_hw <= t.out.len(),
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

/// The peer's initial credit for a send part of `id`'s kind (the transport parameters are named from the peer's
/// side: our bidirectional streams are its remote ones).
pub(super) open spec fn init_credit(s: StreamsState, id: StreamId) -> u64 {
    match id.spec_dir() {
        Dir::Uni => vi(s.initial_max_stream_data_uni),
        Dir::Bi => if id.spec_initiator() != s.side { vi(s.initial_max_stream_data_bidi_local) } else {
            vi(s.initial_max_stream_data_bidi_remote) },
    }
}

/// The connection-level fields `rel` reads, but for the maps and `data_sent`, are `s0`'s.
pub(super) open spec fn conn_same(s0: StreamsState, s1: StreamsState) -> bool {
    &&& s1.side == s0.side && s1.max == s0.max && s1.sent_max_remote == s0.sent_max_remote
    &&& s1.sent_max_data == s0.sent_max_data && s1.max_data == s0.max_data && s1.receive_window == s0.receive_window
    &&& s1.data_recvd == s0.data_recvd && s1.local_max_data == s0.local_max_data
    &&& s1.receive_window_shrink_debt == s0.receive_window_shrink_debt
    &&& s1.next == s0.next && s1.next_remote == s0.next_remote && s1.stream_receive_window == s0.stream_receive_window
    &&& s1.initial_max_stream_data_uni == s0.initial_max_stream_data_uni
    &&& s1.initial_max_stream_data_bidi_local == s0.initial_max_stream_data_bidi_local
    &&& s1.initial_max_stream_data_bidi_remote == s0.initial_max_stream_data_bidi_remote
    &&& s1.free_recv == s0.free_recv
}

/// As `conn_same`, but the receive counters and the free list may move (a receive slot changes).
pub(super) open spec fn conn_same_rx(s0: StreamsState, s1: StreamsState) -> bool {
    &&& s1.side == s0.side && s1.max == s0.max && s1.sent_max_remote == s0.sent_max_remote
    &&& s1.sent_max_data == s0.sent_max_data && s1.max_data == s0.max_data && s1.receive_window == s0.receive_window
    &&& s1.next == s0.next && s1.next_remote == s0.next_remote && s1.stream_receive_window == s0.stream_receive_window
    &&& s1.initial_max_stream_data_uni == s0.initial_max_stream_data_uni
    &&& s1.initial_max_stream_data_bidi_local == s0.initial_max_stream_data_bidi_local
    &&& s1.initial_max_stream_data_bidi_remote == s0.initial_max_stream_data_bidi_remote
    &&& s1.data_sent == s0.data_sent
}

/// The recycled receive parts are fresh.
pub(super) open spec fn free_ok(s: StreamsState) -> bool {
    forall|j: int| 0 <= j < s.free_recv@.len() ==> (#[trigger] s.free_recv@[j]) is Free
        && s.free_recv@[j].inner().fresh(s.stream_receive_window)
}

/// `rel` (coupling.md §2): the code's fields read as the ghost endpoint `g`. Opaque: the lemmas below reveal it.
#[verifier::opaque]
pub(super) open spec fn rel_v(s: StreamsState, recv: Map<StreamId, Option<StreamRecv>>, local: nat, g: qe::Endpoint,
    c: qe::Config) -> bool
{
    let me = s.side;
    let peer = peer_of(s.side);
    &&& config_ok(s, c)
    &&& free_ok(s)
    &&& g.me == side_v(me)
    &&& g.local_limit == (qt::DirPair { bi: s.max[0] as nat, uni: s.max[1] as nat })
    &&& g.remote_limit == (qt::DirPair { bi: s.sent_max_remote[0] as nat, uni: s.sent_max_remote[1] as nat })
    &&& g.max_data == vi(s.sent_max_data) as nat
    &&& g.peer_max_data == s.max_data as nat
    &&& g.window == s.receive_window as nat
    &&& s.data_recvd == qe::recv_total(g)
    &&& s.data_sent == out_total(g)
    // the internal limit is at most the window beyond what was consumed, plus the shrink debt (saturating arithmetic
    // only lowers it)
    &&& local <= s.receive_window + qe::consumed_total(g) + s.receive_window_shrink_debt
    // the debt is what shrinking took off a window configured before: the two stay within the largest one (D8; QW, the
    // finding Q9, breaks this by expanding with a debt outstanding)
    &&& s.receive_window + s.receive_window_shrink_debt <= g.window_hi
    // the streams that exist
    &&& g.rx_lb.len() == s.next[0] && g.tx_lb.len() == s.next[0] && g.tx_lu.len() == s.next[1]
    &&& g.rx_rb.len() == s.next_remote[0] && g.tx_rb.len() == s.next_remote[0] && g.rx_ru.len() == s.next_remote[1]
    // each part
    &&& forall|i: int| 0 <= i < g.rx_lb.len() ==> rx_view_ok(recv.get(StreamId::spec_new(me, Dir::Bi, i as u64)),
            #[trigger] g.rx_lb[i], s.stream_receive_window)
    &&& forall|i: int| 0 <= i < g.rx_rb.len() ==> rx_view_ok(recv.get(StreamId::spec_new(peer, Dir::Bi, i as u64)),
            #[trigger] g.rx_rb[i], s.stream_receive_window)
    &&& forall|i: int| 0 <= i < g.rx_ru.len() ==> rx_view_ok(recv.get(StreamId::spec_new(peer, Dir::Uni, i as u64)),
            #[trigger] g.rx_ru[i], s.stream_receive_window)
    &&& forall|i: int| 0 <= i < g.tx_lb.len() ==> tx_view_ok(s.send@.get(StreamId::spec_new(me, Dir::Bi, i as u64)),
            #[trigger] g.tx_lb[i], vi(s.initial_max_stream_data_bidi_remote))
    &&& forall|i: int| 0 <= i < g.tx_lu.len() ==> tx_view_ok(s.send@.get(StreamId::spec_new(me, Dir::Uni, i as u64)),
            #[trigger] g.tx_lu[i], vi(s.initial_max_stream_data_uni))
    &&& forall|i: int| 0 <= i < g.tx_rb.len() ==> tx_view_ok(s.send@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)),
            #[trigger] g.tx_rb[i], vi(s.initial_max_stream_data_bidi_local))
}

/// The coupling relation of the state's own receive map and credit (`rel_v` also serves a read in progress, whose
/// receive part is out of the map and whose credit is not yet returned).
pub(super) open spec fn rel(s: StreamsState, g: qe::Endpoint, c: qe::Config) -> bool {
    rel_v(s, s.recv@, s.local_max_data as nat, g, c)
}

// ---------------------------------------------------------------------------------------------------------------
// [StateMatch] The one format (theory/contract-framework.md §8.4; coupling.md §9): StateMatch is
// `ep_view(s, recv, g) == g`, where every field of the view is read off the code (`[code]`) or is the replay's
// (`[replay]`); `replay_fields_inv` ties the replay's fields to the code; `code_inv` is what the code keeps of itself.
// `lemma_rel_format`: together they are `rel_v`, the relation the proofs below work with.
// ---------------------------------------------------------------------------------------------------------------

/// A receive part as the spec's, from its slot of the code's map and the replay's part `r`.
pub(super) open spec fn rx_view(slot: Option<Option<StreamRecv>>, r: qe::Rx, w: u64) -> qe::Rx {
    match slot {
        // freed: the code keeps nothing of the part
        None => qe::Rx {
            freed: true,   // [code]
            ..r            // [replay] every other field
        },
        // opened, nothing received yet: all [code]
        Some(None) => qe::fresh_rx(w as nat),
        Some(Some(sr)) => {
            let rs = sr.inner();
            qe::Rx {
                data: r.data,   // [replay]
                hw: if rs.state is ResetRecvd { r.hw } else { rs.end as nat },   // [mixed: code until a reset; replay after]
                final_size: (match rs.spec_final() { Some(f) => Some(f as nat), None => None }),   // [code]
                reset: rs.state is ResetRecvd,   // [code]
                stopped: rs.stopped,   // [code]
                read: if rs.state is Recv && !rs.stopped && asm_ordered(&rs.assembler) { asm_read(&rs.assembler) as nat } else { r.read },   // [mixed: code for a live ordered part; replay otherwise]
                delivered: r.delivered,   // [replay]
                consumed: (match rs.state { RecvState::ResetRecvd { size, .. } => size as nat, RecvState::Recv { .. } => if rs.stopped { rs.end as nat } else { asm_read(&rs.assembler) as nat } }),   // [code]
                credit: rs.sent_max_stream_data as nat,   // [code]
                freed: false,   // [code]
            }
        },
    }
}

/// The ties of a receive part's replay fields.
/// - `hw` after a reset: within the final size. when: ResetRecvd; relation: bound.
/// - `data`, `delivered`: the assembler holds the received bytes apart from the delivered ones (`asm_dview`).
///   when: a live, unstopped part; relation: window-eq.
/// - `read` outside a live, unstopped, ordered part: none. when: -; relation: true. reason: the code keeps no read
///   index there (a stopped or reset part takes no reads; an unordered part's reads are tied through `delivered`).
/// - a freed part: none. reason: the code keeps nothing of it.
pub(super) open spec fn tie_rx(slot: Option<Option<StreamRecv>>, r: qe::Rx) -> bool {
    match slot {
        Some(Some(sr)) => {
            let rs = sr.inner();
            &&& rs.state is ResetRecvd ==> (r.final_size matches Some(f) && r.hw <= f)
            &&& (rs.state is Recv && !rs.stopped) ==> asm_dview(&rs.assembler, r.data, r.delivered)
        },
        _ => true,
    }
}

/// A send part as the spec's, from its slot of the code's map and the replay's part `t`.
pub(super) open spec fn tx_view(slot: Option<Option<Box<Send>>>, t: qe::Tx, c: u64) -> qe::Tx {
    match slot {
        // freed (everything acknowledged, or the reset): all [replay]
        None => t,
        // opened, nothing written yet: all [code]
        Some(None) => qe::fresh_tx(c as nat),
        Some(Some(s)) => qe::Tx {
            out: t.out,   // [replay]
            fin: if s.state == SendState::ResetSent { t.fin } else { s.state is DataSent },   // [mixed: code before a reset; replay after]
            sent_hw: if s.state == SendState::ResetSent { t.out.len() } else { s.pending.spec_unsent() as nat },   // [mixed: code before a reset; the replay's `out` after]
            peer_credit: t.peer_credit,   // [replay]
            reset: if s.state == SendState::ResetSent { Some(t.out.len()) } else { None },   // [mixed: the code's state, and the replay's `out` for the final size]
            stop_rcvd: s.stop_reason is Some,   // [code]
        },
    }
}

/// The ties of a send part's replay fields.
/// - `out`: its length is the buffer's offset; from the first unacknowledged offset on it is the buffer's data.
///   when: a live part; relation: eq (length), window-eq.
/// - `peer_credit`: the code's limit is at most it (the code raises its own only while `Ready`). when: a live part;
///   relation: le.
/// - a freed part: nothing past the bytes written was sent. when: freed; relation: le (replay against replay).
/// - `fin`, `sent_hw`, `reset` after a reset: none beyond the view (`sent_hw` and the final size are `|out|`, `fin` is
///   the replay's). when: ResetSent; relation: true. reason: the code keeps no FIN or sent offset once reset.
pub(super) open spec fn tie_tx(slot: Option<Option<Box<Send>>>, t: qe::Tx) -> bool {
    match slot {
        None => t.sent_hw <= t.out.len(),
        Some(None) => true,
        Some(Some(s)) => {
            &&& t.out.len() == s.pending.spec_offset() as nat
            &&& s.max_data as nat <= t.peer_credit
            &&& t.out.subrange(s.pending.spec_base(), t.out.len() as int) == s.pending.spec_data()
        },
    }
}

/// What a live send part keeps of itself: what is queued for retransmission was sent (the host's contract on
/// `retransmit`), so a retransmission does not move the largest offset sent.
pub(super) open spec fn code_tx(slot: Option<Option<Box<Send>>>) -> bool {
    match slot {
        Some(Some(s)) => forall|y: u64| #[trigger] s.pending.spec_lost(y) ==> y < s.pending.spec_unsent(),
        _ => true,
    }
}

/// The endpoint as the spec's (`Endpoint`), from the code's state `s`, the receive map `recv` (the state's own, or
/// a read's: its part is out of the map) and the replay `r`.
pub(super) open spec fn ep_view(s: StreamsState, recv: Map<StreamId, Option<StreamRecv>>, r: qe::Endpoint) -> qe::Endpoint {
    let me = s.side;
    let peer = peer_of(s.side);
    qe::Endpoint {
        me: side_v(me),   // [code]
        rx_lb: Seq::new(s.next[0] as nat, |i: int| rx_view(recv.get(StreamId::spec_new(me, Dir::Bi, i as u64)), r.rx_lb[i], s.stream_receive_window)),   // [mixed: by sub-field and slot, `rx_view`]
        rx_rb: Seq::new(s.next_remote[0] as nat, |i: int| rx_view(recv.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), r.rx_rb[i], s.stream_receive_window)),   // [mixed: by sub-field and slot, `rx_view`]
        rx_ru: Seq::new(s.next_remote[1] as nat, |i: int| rx_view(recv.get(StreamId::spec_new(peer, Dir::Uni, i as u64)), r.rx_ru[i], s.stream_receive_window)),   // [mixed: by sub-field and slot, `rx_view`]
        tx_lb: Seq::new(s.next[0] as nat, |i: int| tx_view(s.send@.get(StreamId::spec_new(me, Dir::Bi, i as u64)), r.tx_lb[i], vi(s.initial_max_stream_data_bidi_remote))),   // [mixed: by sub-field and slot, `tx_view`]
        tx_lu: Seq::new(s.next[1] as nat, |i: int| tx_view(s.send@.get(StreamId::spec_new(me, Dir::Uni, i as u64)), r.tx_lu[i], vi(s.initial_max_stream_data_uni))),   // [mixed: by sub-field and slot, `tx_view`]
        tx_rb: Seq::new(s.next_remote[0] as nat, |i: int| tx_view(s.send@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), r.tx_rb[i], vi(s.initial_max_stream_data_bidi_local))),   // [mixed: by sub-field and slot, `tx_view`]
        local_limit: qt::DirPair { bi: s.max[0] as nat, uni: s.max[1] as nat },   // [code]
        remote_limit: qt::DirPair { bi: s.sent_max_remote[0] as nat, uni: s.sent_max_remote[1] as nat },   // [code]
        max_data: vi(s.sent_max_data) as nat,   // [code]
        peer_max_data: s.max_data as nat,   // [code]
        window: s.receive_window as nat,   // [code]
        window_hi: r.window_hi,   // [replay]
        closed: r.closed,   // [replay]
    }
}

/// - each part's ties (`tie_rx`). when: always; relation: by sub-field.
/// - the bytes received on all receive parts are the code's counter (the three sequences together; `tie_rx_rb` and
///   `tie_rx_ru` name it). when: always; relation: eq (a sum).
/// - the code's internal limit is at most the window beyond what was consumed, plus the shrink debt (the three
///   sequences together). when: always; relation: le (a sum).
pub(super) open spec fn tie_rx_lb(s: StreamsState, recv: Map<StreamId, Option<StreamRecv>>, local: nat, r: qe::Endpoint) -> bool {
    &&& forall|i: int| 0 <= i < r.rx_lb.len() ==> tie_rx(recv.get(StreamId::spec_new(s.side, Dir::Bi, i as u64)), #[trigger] r.rx_lb[i])
    &&& s.data_recvd == qe::recv_total(r)
    &&& local <= s.receive_window + qe::consumed_total(r) + s.receive_window_shrink_debt
}

/// Each part's ties (`tie_rx`). when: always; relation: by sub-field. The two sums over the receive parts are
/// under `tie_rx_lb`.
pub(super) open spec fn tie_rx_rb(s: StreamsState, recv: Map<StreamId, Option<StreamRecv>>, r: qe::Endpoint) -> bool {
    forall|i: int| 0 <= i < r.rx_rb.len() ==> tie_rx(recv.get(StreamId::spec_new(peer_of(s.side), Dir::Bi, i as u64)), #[trigger] r.rx_rb[i])
}

/// Each part's ties (`tie_rx`). when: always; relation: by sub-field. The two sums over the receive parts are
/// under `tie_rx_lb`.
pub(super) open spec fn tie_rx_ru(s: StreamsState, recv: Map<StreamId, Option<StreamRecv>>, r: qe::Endpoint) -> bool {
    forall|i: int| 0 <= i < r.rx_ru.len() ==> tie_rx(recv.get(StreamId::spec_new(peer_of(s.side), Dir::Uni, i as u64)), #[trigger] r.rx_ru[i])
}

/// - each part's ties (`tie_tx`). when: always; relation: by sub-field.
/// - the bytes written on all send parts are the code's counter (the three sequences together; `tie_tx_lu` and
///   `tie_tx_rb` name it). when: always; relation: eq (a sum).
pub(super) open spec fn tie_tx_lb(s: StreamsState, r: qe::Endpoint) -> bool {
    &&& forall|i: int| 0 <= i < r.tx_lb.len() ==> tie_tx(s.send@.get(StreamId::spec_new(s.side, Dir::Bi, i as u64)), #[trigger] r.tx_lb[i])
    &&& s.data_sent == out_total(r)
}

/// Each part's ties (`tie_tx`). when: always; relation: by sub-field. The sum over the send parts is under `tie_tx_lb`.
pub(super) open spec fn tie_tx_lu(s: StreamsState, r: qe::Endpoint) -> bool {
    forall|i: int| 0 <= i < r.tx_lu.len() ==> tie_tx(s.send@.get(StreamId::spec_new(s.side, Dir::Uni, i as u64)), #[trigger] r.tx_lu[i])
}

/// Each part's ties (`tie_tx`). when: always; relation: by sub-field. The sum over the send parts is under `tie_tx_lb`.
pub(super) open spec fn tie_tx_rb(s: StreamsState, r: qe::Endpoint) -> bool {
    forall|i: int| 0 <= i < r.tx_rb.len() ==> tie_tx(s.send@.get(StreamId::spec_new(peer_of(s.side), Dir::Bi, i as u64)), #[trigger] r.tx_rb[i])
}

/// The window and its shrink debt stay within the largest window ever configured (D8). when: always; relation: le.
pub(super) open spec fn tie_window_hi(s: StreamsState, r: qe::Endpoint) -> bool {
    s.receive_window + s.receive_window_shrink_debt <= r.window_hi
}

/// when: -; relation: true. reason: `closed` is the condition StateMatch holds under (`coupled`: while the connection
/// is open); the code's own error is tied to it where it is raised (`conn_err`, IOMatch).
pub(super) open spec fn tie_closed(s: StreamsState, r: qe::Endpoint) -> bool { true }

/// The ties, together: all the coupling says of the replay's fields against the code.
pub(super) open spec fn replay_fields_inv(s: StreamsState, recv: Map<StreamId, Option<StreamRecv>>, local: nat, r: qe::Endpoint) -> bool {
    &&& tie_rx_lb(s, recv, local, r)
    &&& tie_rx_rb(s, recv, r)
    &&& tie_rx_ru(s, recv, r)
    &&& tie_tx_lb(s, r)
    &&& tie_tx_lu(s, r)
    &&& tie_tx_rb(s, r)
    &&& tie_window_hi(s, r)
    &&& tie_closed(s, r)
}

/// What the code keeps of itself (no replay field): the spec constants are the configuration's, the recycled receive
/// parts are fresh, and every live send part's retransmission queue is within what was sent.
pub(super) open spec fn code_inv(s: StreamsState, c: qe::Config) -> bool {
    &&& config_ok(s, c)
    &&& free_ok(s)
    &&& forall|i: int| 0 <= i < s.next[0] ==> code_tx(#[trigger] s.send@.get(StreamId::spec_new(s.side, Dir::Bi, i as u64)))
    &&& forall|i: int| 0 <= i < s.next[1] ==> code_tx(#[trigger] s.send@.get(StreamId::spec_new(s.side, Dir::Uni, i as u64)))
    &&& forall|i: int| 0 <= i < s.next_remote[0] ==> code_tx(#[trigger] s.send@.get(StreamId::spec_new(peer_of(s.side), Dir::Bi, i as u64)))
}

/// StateMatch in the format, at a receive map and a credit: the view is the replay, with the ties and the code's
/// own invariant. Opaque, as `rel_v` is: a step's proof sees it through `lemma_rel_format`.
#[verifier::opaque]
pub(super) open spec fn state_match(s: StreamsState, recv: Map<StreamId, Option<StreamRecv>>, local: nat, g: qe::Endpoint, c: qe::Config) -> bool {
    &&& ep_view(s, recv, g) == g
    &&& replay_fields_inv(s, recv, local, g)
    &&& code_inv(s, c)
}

/// A receive slot's relation is its view and its ties.
pub(super) proof fn lemma_rx_format(slot: Option<Option<StreamRecv>>, r: qe::Rx, w: u64)
    ensures rx_view_ok(slot, r, w) <==> (rx_view(slot, r, w) == r && tie_rx(slot, r)),
{
}

/// A send slot's relation is its view, its ties and the code's own clause.
pub(super) proof fn lemma_tx_format(slot: Option<Option<Box<Send>>>, t: qe::Tx, c: u64)
    ensures tx_view_ok(slot, t, c) <==> (tx_view(slot, t, c) == t && tie_tx(slot, t) && code_tx(slot)),
{
}

/// The relation the proofs work with is StateMatch in the format.
pub(super) broadcast proof fn lemma_rel_format(s: StreamsState, recv: Map<StreamId, Option<StreamRecv>>, local: nat, g: qe::Endpoint, c: qe::Config)
    ensures #![trigger rel_v(s, recv, local, g, c)] #![trigger state_match(s, recv, local, g, c)]
        rel_v(s, recv, local, g, c) <==> state_match(s, recv, local, g, c),
{
    reveal(rel_v);
    reveal(state_match);
    let me = s.side;
    let peer = peer_of(s.side);
    let w = s.stream_receive_window;
    let v = ep_view(s, recv, g);
    assert forall|i: int| 0 <= i < g.rx_lb.len() implies (rx_view_ok(recv.get(StreamId::spec_new(me, Dir::Bi, i as u64)), #[trigger] g.rx_lb[i], w)
        <==> (rx_view(recv.get(StreamId::spec_new(me, Dir::Bi, i as u64)), g.rx_lb[i], w) == g.rx_lb[i] && tie_rx(recv.get(StreamId::spec_new(me, Dir::Bi, i as u64)), g.rx_lb[i]))) by {
        lemma_rx_format(recv.get(StreamId::spec_new(me, Dir::Bi, i as u64)), g.rx_lb[i], w);
    }
    assert forall|i: int| 0 <= i < g.rx_rb.len() implies (rx_view_ok(recv.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), #[trigger] g.rx_rb[i], w)
        <==> (rx_view(recv.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), g.rx_rb[i], w) == g.rx_rb[i] && tie_rx(recv.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), g.rx_rb[i]))) by {
        lemma_rx_format(recv.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), g.rx_rb[i], w);
    }
    assert forall|i: int| 0 <= i < g.rx_ru.len() implies (rx_view_ok(recv.get(StreamId::spec_new(peer, Dir::Uni, i as u64)), #[trigger] g.rx_ru[i], w)
        <==> (rx_view(recv.get(StreamId::spec_new(peer, Dir::Uni, i as u64)), g.rx_ru[i], w) == g.rx_ru[i] && tie_rx(recv.get(StreamId::spec_new(peer, Dir::Uni, i as u64)), g.rx_ru[i]))) by {
        lemma_rx_format(recv.get(StreamId::spec_new(peer, Dir::Uni, i as u64)), g.rx_ru[i], w);
    }
    let c1 = vi(s.initial_max_stream_data_bidi_remote);
    let c2 = vi(s.initial_max_stream_data_uni);
    let c3 = vi(s.initial_max_stream_data_bidi_local);
    assert forall|i: int| 0 <= i < g.tx_lb.len() implies (tx_view_ok(s.send@.get(StreamId::spec_new(me, Dir::Bi, i as u64)), #[trigger] g.tx_lb[i], c1)
        <==> (tx_view(s.send@.get(StreamId::spec_new(me, Dir::Bi, i as u64)), g.tx_lb[i], c1) == g.tx_lb[i] && tie_tx(s.send@.get(StreamId::spec_new(me, Dir::Bi, i as u64)), g.tx_lb[i])
            && code_tx(s.send@.get(StreamId::spec_new(me, Dir::Bi, i as u64))))) by {
        lemma_tx_format(s.send@.get(StreamId::spec_new(me, Dir::Bi, i as u64)), g.tx_lb[i], c1);
    }
    assert forall|i: int| 0 <= i < g.tx_lu.len() implies (tx_view_ok(s.send@.get(StreamId::spec_new(me, Dir::Uni, i as u64)), #[trigger] g.tx_lu[i], c2)
        <==> (tx_view(s.send@.get(StreamId::spec_new(me, Dir::Uni, i as u64)), g.tx_lu[i], c2) == g.tx_lu[i] && tie_tx(s.send@.get(StreamId::spec_new(me, Dir::Uni, i as u64)), g.tx_lu[i])
            && code_tx(s.send@.get(StreamId::spec_new(me, Dir::Uni, i as u64))))) by {
        lemma_tx_format(s.send@.get(StreamId::spec_new(me, Dir::Uni, i as u64)), g.tx_lu[i], c2);
    }
    assert forall|i: int| 0 <= i < g.tx_rb.len() implies (tx_view_ok(s.send@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), #[trigger] g.tx_rb[i], c3)
        <==> (tx_view(s.send@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), g.tx_rb[i], c3) == g.tx_rb[i] && tie_tx(s.send@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), g.tx_rb[i])
            && code_tx(s.send@.get(StreamId::spec_new(peer, Dir::Bi, i as u64))))) by {
        lemma_tx_format(s.send@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), g.tx_rb[i], c3);
    }
    if rel_v(s, recv, local, g, c) {
        assert(v.rx_lb =~= g.rx_lb);
        assert(v.rx_rb =~= g.rx_rb);
        assert(v.rx_ru =~= g.rx_ru);
        assert(v.tx_lb =~= g.tx_lb);
        assert(v.tx_lu =~= g.tx_lu);
        assert(v.tx_rb =~= g.tx_rb);
        assert(v == g);
        assert forall|i: int| 0 <= i < s.next[0] implies code_tx(#[trigger] s.send@.get(StreamId::spec_new(s.side, Dir::Bi, i as u64))) by { let _ = g.tx_lb[i]; }
        assert forall|i: int| 0 <= i < s.next[1] implies code_tx(#[trigger] s.send@.get(StreamId::spec_new(s.side, Dir::Uni, i as u64))) by { let _ = g.tx_lu[i]; }
        assert forall|i: int| 0 <= i < s.next_remote[0] implies code_tx(#[trigger] s.send@.get(StreamId::spec_new(peer_of(s.side), Dir::Bi, i as u64))) by { let _ = g.tx_rb[i]; }
        assert(code_inv(s, c));
        assert(tie_rx_lb(s, recv, local, g));
        assert(tie_rx_rb(s, recv, g));
        assert(tie_rx_ru(s, recv, g));
        assert(tie_tx_lb(s, g));
        assert(tie_tx_lu(s, g));
        assert(tie_tx_rb(s, g));
        assert(tie_window_hi(s, g));
        assert(replay_fields_inv(s, recv, local, g));
        assert(state_match(s, recv, local, g, c));
    }
    if state_match(s, recv, local, g, c) {
        assert(g.rx_lb.len() == s.next[0] && g.tx_lb.len() == s.next[0] && g.tx_lu.len() == s.next[1]);
        assert(g.rx_rb.len() == s.next_remote[0] && g.tx_rb.len() == s.next_remote[0] && g.rx_ru.len() == s.next_remote[1]);
        assert forall|i: int| 0 <= i < g.rx_lb.len() implies rx_view(recv.get(StreamId::spec_new(me, Dir::Bi, i as u64)), g.rx_lb[i], w) == #[trigger] g.rx_lb[i] by { assert(v.rx_lb[i] == g.rx_lb[i]); }
        assert forall|i: int| 0 <= i < g.rx_rb.len() implies rx_view(recv.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), g.rx_rb[i], w) == #[trigger] g.rx_rb[i] by { assert(v.rx_rb[i] == g.rx_rb[i]); }
        assert forall|i: int| 0 <= i < g.rx_ru.len() implies rx_view(recv.get(StreamId::spec_new(peer, Dir::Uni, i as u64)), g.rx_ru[i], w) == #[trigger] g.rx_ru[i] by { assert(v.rx_ru[i] == g.rx_ru[i]); }
        assert forall|i: int| 0 <= i < g.tx_lb.len() implies tx_view(s.send@.get(StreamId::spec_new(me, Dir::Bi, i as u64)), g.tx_lb[i], c1) == #[trigger] g.tx_lb[i] by { assert(v.tx_lb[i] == g.tx_lb[i]); }
        assert forall|i: int| 0 <= i < g.tx_lu.len() implies tx_view(s.send@.get(StreamId::spec_new(me, Dir::Uni, i as u64)), g.tx_lu[i], c2) == #[trigger] g.tx_lu[i] by { assert(v.tx_lu[i] == g.tx_lu[i]); }
        assert forall|i: int| 0 <= i < g.tx_rb.len() implies tx_view(s.send@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), g.tx_rb[i], c3) == #[trigger] g.tx_rb[i] by { assert(v.tx_rb[i] == g.tx_rb[i]); }
        assert(rel_v(s, recv, local, g, c));
    }
}

/// The state `new` leaves and `set_params` starts the coupling from (coupling.md §5: no 0-RTT): no stream, nothing
/// received or sent, the advertised MAX_DATA the receive window, and the peer's MAX_STREAMS and MAX_DATA not yet known.
pub(super) open spec fn pristine(s: StreamsState) -> bool {
    &&& forall|id: StreamId| !#[trigger] s.send@.contains_key(id) && !s.recv@.contains_key(id)
    &&& s.next[0] == 0 && s.next[1] == 0 && s.next_remote[0] == 0 && s.next_remote[1] == 0
    &&& s.data_recvd == 0 && s.data_sent == 0 && s.max_data == 0
    &&& s.local_max_data == s.receive_window && vi(s.sent_max_data) == s.receive_window
    &&& s.receive_window_shrink_debt == 0
    &&& s.free_recv@.len() == 0
}

// ---- lemmas

/// A fresh receive part reads as a fresh spec part.
pub(super) proof fn lemma_fresh_recv(rs: Recv, w: u64)
    requires rs.fresh(w),
    ensures recv_ok(rs, qe::fresh_rx(w as nat)),
{
    crate::ports::quinn::connection::assembler::lemma_fresh_dview(&rs.assembler, Map::<nat, u8>::empty());
}

/// `insert_remote(id)` is the spec's `open_remote`: the streams it opens are fresh on both sides, and nothing else
/// changes that `rel` reads.
/// (`w` witnesses `s0`'s invariant: the same code fields, possibly other ghost ones, so that the caller need not
/// re-prove it for a state whose ghost fields it just changed.)
pub(super) proof fn lemma_rel_open_remote(w: StreamsState, s0: StreamsState, s1: StreamsState, id: StreamId,
    g: qe::Endpoint, c: qe::Config)
    requires
        w.wf(), s0 == (StreamsState { glog: s0.glog, gon: s0.gon, gsent: s0.gsent, grecvd: s0.grecvd, ..w }),
        rel(s0, g, c), s0.remote_opened_by(s1, id), id.spec_value() < varint_bound(),
        id.spec_initiator() == s0.side || id.spec_index() < s0.max_remote[id.spec_dir() as int],
    ensures rel(s1, qe::open_remote(c, g, sid(id)), c),
{
    reveal(rel_v);
    reveal(StreamsState::remote_opened_by);
    broadcast use super::state::lemma_wf_def;
    assert(w.wf_open());
    assert(s0.ids_ok()) by { assert(w.ids_ok()); }
    lemma_stream_id_of_fields(id);
    let d = id.spec_dir();
    let me = s0.side;
    let peer = peer_of(s0.side);
    let n0 = s0.next_remote[d as int];
    let w = s0.stream_receive_window;
    if id.spec_initiator() == me || id.spec_index() < n0 {
        assert(s1 == s0);
        if id.spec_initiator() != me {
            assert(qe::remote_opened(g, dir_v(d)) == n0) by { if d == Dir::Bi {} else {} }
        }
        assert(qe::open_remote(c, g, sid(id)) == g);
        return;
    }
    let g1 = qe::open_remote(c, g, sid(id));
    let top = id.spec_index();
    assert(qe::remote_opened(g, dir_v(d)) == n0) by { if d == Dir::Bi {} else {} }
    let k = (top + 1 - n0) as nat;
    // the slots of ids the call did not open are unchanged
    assert forall|x: StreamId| !(x.spec_initiator() == peer && x.spec_dir() == d && n0 <= x.spec_index())
        implies #[trigger] s1.recv@.get(x) == s0.recv@.get(x) && s1.send@.get(x) == s0.send@.get(x) by {
        if s1.recv@.contains_key(x) { assert(s0.recv@.contains_key(x)); }
        if s1.send@.contains_key(x) { assert(s0.send@.contains_key(x)); }
    }
    // the ones it opened are new, fresh or recycled (fresh) receive slots and empty send slots
    assert forall|j: u64| n0 <= j <= top implies {
        let x = #[trigger] StreamId::spec_new(peer, d, j);
        &&& rx_view_ok(s1.recv@.get(x), qe::fresh_rx(w as nat), w)
        &&& d == Dir::Bi ==> s1.send@.get(x) == Some(None::<Box<Send>>)
    } by {
        let x = StreamId::spec_new(peer, d, j);
        lemma_spec_new_fields(peer, d, j);
        assert(!s0.recv@.contains_key(x)) by { if s0.recv@.contains_key(x) { assert(s0.id_ok(x)); } }
        assert(!s0.send@.contains_key(x)) by { if s0.send@.contains_key(x) { assert(s0.id_ok(x)); } }
        assert(s1.recv@.contains_key(x));
        if s1.recv@[x] is Some {
            let sr = s1.recv@[x]->0;
            assert(s0.free_recv@.contains(sr));
            let jj = choose|jj: int| 0 <= jj < s0.free_recv@.len() && s0.free_recv@[jj] == sr;
            assert(sr.inner().fresh(w));
            lemma_fresh_recv(sr.inner(), w);
        }
        if d == Dir::Bi { assert(s1.send@.contains_key(x)); }
    }
    // the totals: the parts appended are fresh, so they add nothing
    if d == Dir::Bi {
        let tr = Seq::new(k, |i: int| qe::fresh_rx(c.rx_init_remote_bi));
        let tt = Seq::new(k, |i: int| qe::fresh_tx(c.tx_init_remote_bi));
        crate::protocol::Quic::sums::lemma_sum_append_zero(g.rx_rb, qe::f_extent(), tr);
        crate::protocol::Quic::sums::lemma_sum_append_zero(g.rx_rb, qe::f_consumed(), tr);
        crate::protocol::Quic::sums::lemma_sum_append_zero(g.tx_rb, f_out(), tt);
        assert forall|i: int| 0 <= i < g1.rx_rb.len() implies rx_view_ok(
            s1.recv@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), #[trigger] g1.rx_rb[i], w) by {
            lemma_spec_new_fields(peer, Dir::Bi, i as u64);
            if i >= n0 { assert(n0 <= i as u64 <= top); }
        }
        assert forall|i: int| 0 <= i < g1.tx_rb.len() implies tx_view_ok(
            s1.send@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), #[trigger] g1.tx_rb[i],
            vi(s1.initial_max_stream_data_bidi_local)) by {
            lemma_spec_new_fields(peer, Dir::Bi, i as u64);
            if i >= n0 { assert(n0 <= i as u64 <= top); }
        }
        assert forall|i: int| 0 <= i < g1.rx_ru.len() implies rx_view_ok(
            s1.recv@.get(StreamId::spec_new(peer, Dir::Uni, i as u64)), #[trigger] g1.rx_ru[i], w) by {
            lemma_spec_new_fields(peer, Dir::Uni, i as u64);
        }
    } else {
        let tr = Seq::new(k, |i: int| qe::fresh_rx(c.rx_init_remote_uni));
        crate::protocol::Quic::sums::lemma_sum_append_zero(g.rx_ru, qe::f_extent(), tr);
        crate::protocol::Quic::sums::lemma_sum_append_zero(g.rx_ru, qe::f_consumed(), tr);
        assert forall|i: int| 0 <= i < g1.rx_ru.len() implies rx_view_ok(
            s1.recv@.get(StreamId::spec_new(peer, Dir::Uni, i as u64)), #[trigger] g1.rx_ru[i], w) by {
            lemma_spec_new_fields(peer, Dir::Uni, i as u64);
            if i >= n0 { assert(n0 <= i as u64 <= top); }
        }
        assert forall|i: int| 0 <= i < g1.rx_rb.len() implies rx_view_ok(
            s1.recv@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), #[trigger] g1.rx_rb[i], w) by {
            lemma_spec_new_fields(peer, Dir::Bi, i as u64);
        }
        assert forall|i: int| 0 <= i < g1.tx_rb.len() implies tx_view_ok(
            s1.send@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), #[trigger] g1.tx_rb[i],
            vi(s1.initial_max_stream_data_bidi_local)) by {
            lemma_spec_new_fields(peer, Dir::Bi, i as u64);
        }
    }
    assert forall|i: int| 0 <= i < g1.rx_lb.len() implies rx_view_ok(
        s1.recv@.get(StreamId::spec_new(me, Dir::Bi, i as u64)), #[trigger] g1.rx_lb[i], w) by {
        lemma_spec_new_fields(me, Dir::Bi, i as u64);
    }
    assert forall|i: int| 0 <= i < g1.tx_lb.len() implies tx_view_ok(
        s1.send@.get(StreamId::spec_new(me, Dir::Bi, i as u64)), #[trigger] g1.tx_lb[i],
        vi(s1.initial_max_stream_data_bidi_remote)) by {
        lemma_spec_new_fields(me, Dir::Bi, i as u64);
    }
    assert forall|i: int| 0 <= i < g1.tx_lu.len() implies tx_view_ok(
        s1.send@.get(StreamId::spec_new(me, Dir::Uni, i as u64)), #[trigger] g1.tx_lu[i],
        vi(s1.initial_max_stream_data_uni)) by {
        lemma_spec_new_fields(me, Dir::Uni, i as u64);
    }
    assert(free_ok(s1)) by {
        assert forall|j: int| 0 <= j < s1.free_recv@.len() implies (#[trigger] s1.free_recv@[j]) is Free
            && s1.free_recv@[j].inner().fresh(s1.stream_receive_window) by {
            assert(s1.free_recv@[j] == s0.free_recv@[j]);
        }
    }
}

/// One send slot changes, to one that reads as `t`: `rel` holds of the endpoint with `t` for that stream (and the
/// bytes written move by what `t` adds).
pub(super) proof fn lemma_rel_tx_update(s0: StreamsState, s1: StreamsState, id: StreamId, g: qe::Endpoint,
    c: qe::Config, t: qe::Tx)
    requires
        rel(s0, g, c), s0.wf(), conn_same(s0, s1), s1.recv@ == s0.recv@, id.spec_value() < varint_bound(),
        s1.send@.contains_key(id) ==> s1.send@ == s0.send@.insert(id, s1.send@[id]),
        !s1.send@.contains_key(id) ==> s1.send@ == s0.send@.remove(id),
        qe::can_send(g.me, sid(id)), qe::opened(g, sid(id)),
        tx_view_ok(s1.send@.get(id), t, init_credit(s0, id)),
        s1.data_sent == s0.data_sent + t.out.len() - qe::tx_of(g, sid(id)).out.len(),
    ensures rel(s1, qe::with_tx(g, sid(id), t), c),
{
    reveal(rel_v);
    broadcast use super::state::lemma_wf_def;
    lemma_stream_id_of_fields(id);
    assert forall|y: StreamId| y != id implies #[trigger] s1.send@.get(y) == s0.send@.get(y) by {
        if s1.send@.contains_key(id) { assert(s1.send@ == s0.send@.insert(id, s1.send@[id])); }
        else { assert(s1.send@ == s0.send@.remove(id)); }
    }
    let x = sid(id);
    let i0 = x.index as int;
    let g1 = qe::with_tx(g, x, t);
    let me = s0.side;
    let peer = peer_of(s0.side);
    let w = s0.stream_receive_window;
    assert(id.spec_initiator() == me <==> x.initiator == g.me) by {
        if id.spec_initiator() != me { assert(side_v(id.spec_initiator()) != side_v(me)) by {
            if me == Side::Client {} else {} } }
    }
    match qe::kind(g.me, x) {
        qe::Kind::LocalBi => {
            crate::protocol::Quic::sums::lemma_sum_update(g.tx_lb, f_out(), i0, t);
            assert(id.spec_dir() == Dir::Bi && id.spec_initiator() == me);
            assert forall|i: int| 0 <= i < g1.tx_lb.len() implies tx_view_ok(
                s1.send@.get(StreamId::spec_new(me, Dir::Bi, i as u64)), #[trigger] g1.tx_lb[i],
                vi(s1.initial_max_stream_data_bidi_remote)) by {
                lemma_spec_new_fields(me, Dir::Bi, i as u64);
            }
        },
        qe::Kind::LocalUni => {
            crate::protocol::Quic::sums::lemma_sum_update(g.tx_lu, f_out(), i0, t);
            assert(id.spec_dir() == Dir::Uni && id.spec_initiator() == me);
            assert forall|i: int| 0 <= i < g1.tx_lu.len() implies tx_view_ok(
                s1.send@.get(StreamId::spec_new(me, Dir::Uni, i as u64)), #[trigger] g1.tx_lu[i],
                vi(s1.initial_max_stream_data_uni)) by {
                lemma_spec_new_fields(me, Dir::Uni, i as u64);
            }
        },
        qe::Kind::RemoteBi => {
            crate::protocol::Quic::sums::lemma_sum_update(g.tx_rb, f_out(), i0, t);
            assert(id.spec_dir() == Dir::Bi && id.spec_initiator() == peer) by {
                if me == Side::Client { assert(id.spec_initiator() == Side::Server); } else {}
            }
            assert forall|i: int| 0 <= i < g1.tx_rb.len() implies tx_view_ok(
                s1.send@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), #[trigger] g1.tx_rb[i],
                vi(s1.initial_max_stream_data_bidi_local)) by {
                lemma_spec_new_fields(peer, Dir::Bi, i as u64);
            }
        },
        qe::Kind::RemoteUni => {},
    }
    assert forall|i: int| 0 <= i < g1.tx_lb.len() implies tx_view_ok(
        s1.send@.get(StreamId::spec_new(me, Dir::Bi, i as u64)), #[trigger] g1.tx_lb[i],
        vi(s1.initial_max_stream_data_bidi_remote)) by {
        lemma_spec_new_fields(me, Dir::Bi, i as u64);
    }
    assert forall|i: int| 0 <= i < g1.tx_lu.len() implies tx_view_ok(
        s1.send@.get(StreamId::spec_new(me, Dir::Uni, i as u64)), #[trigger] g1.tx_lu[i],
        vi(s1.initial_max_stream_data_uni)) by {
        lemma_spec_new_fields(me, Dir::Uni, i as u64);
    }
    assert forall|i: int| 0 <= i < g1.tx_rb.len() implies tx_view_ok(
        s1.send@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), #[trigger] g1.tx_rb[i],
        vi(s1.initial_max_stream_data_bidi_local)) by {
        lemma_spec_new_fields(peer, Dir::Bi, i as u64);
    }
}

/// `rel` reads the code's fields only (not the ghost ones).
pub(super) proof fn lemma_rel_code(s0: StreamsState, s1: StreamsState, g: qe::Endpoint, c: qe::Config)
    requires s1 == (StreamsState { glog: s1.glog, gon: s1.gon, gsent: s1.gsent, grecvd: s1.grecvd, ..s0 }),
    ensures rel(s1, g, c) == rel(s0, g, c),
{
    reveal(rel_v);
}

/// `rel` reads the maps through their views.
pub(super) proof fn lemma_rel_views(s0: StreamsState, s1: StreamsState, g: qe::Endpoint, c: qe::Config)
    requires
        conn_same(s0, s1), s1.data_sent == s0.data_sent, s1.send@ == s0.send@, s1.recv@ == s0.recv@,
    ensures rel(s1, g, c) == rel(s0, g, c),
{
    reveal(rel_v);
}

/// One send slot's view, out of `rel`.
pub(super) proof fn lemma_rel_tx_slot(s: StreamsState, g: qe::Endpoint, c: qe::Config, id: StreamId)
    requires rel(s, g, c), s.wf(), id.spec_value() < varint_bound(),
        qe::can_send(g.me, sid(id)), qe::opened(g, sid(id)),
    ensures tx_view_ok(s.send@.get(id), qe::tx_of(g, sid(id)), init_credit(s, id)),
{
    reveal(rel_v);
    broadcast use super::state::lemma_wf_def;
    lemma_stream_id_of_fields(id);
    lemma_side_v(s.side, id.spec_initiator());
    let x = sid(id);
    if id.spec_initiator() == s.side {
        if id.spec_dir() == Dir::Bi { assert(g.tx_lb[x.index as int] == qe::tx_of(g, x)); }
        else { assert(g.tx_lu[x.index as int] == qe::tx_of(g, x)); }
    } else {
        assert(id.spec_initiator() == peer_of(s.side)) by { if s.side == Side::Client {} else {} }
        assert(g.tx_rb[x.index as int] == qe::tx_of(g, x));
    }
}

/// The spec's view of a send part `ss` whose credit `increase_max_data` raised to `offset`, from the slot `old`
/// read as `t` (an empty slot is a new part with the initial credit).
pub(super) open spec fn raised(old: Option<Box<Send>>, ss: Send, init: u64, offset: u64) -> bool {
    let base_max = match old { Some(b) => b.max_data, None => init };
    let base_ready = match old { Some(b) => b.state == SendState::Ready, None => true };
    &&& ss.max_data == (if offset > base_max && base_ready { offset } else { base_max })
    &&& match old {
        Some(b) => ss.pending.spec_offset() == b.pending.spec_offset() && ss.pending.spec_unsent() == b.pending.spec_unsent()
            && ss.state == b.state && ss.stop_reason == b.stop_reason
            && (forall|y: u64| #[trigger] ss.pending.spec_lost(y) == b.pending.spec_lost(y))
            && ss.pending.spec_base() == b.pending.spec_base() && ss.pending.spec_data() == b.pending.spec_data(),
        None => ss.pending.spec_offset() == 0 && ss.pending.spec_unsent() == 0 && ss.state == SendState::Ready
            && ss.stop_reason is None && (forall|y: u64| !#[trigger] ss.pending.spec_lost(y))
            && ss.pending.spec_base() == 0 && ss.pending.spec_data() == Seq::<u8>::empty(),
    }
}

/// A send part just created: nothing written, sent, queued or held; the peer's initial credit.
pub(super) open spec fn fresh_part(b: Send, c: u64) -> bool {
    &&& b.pending.spec_offset() == 0 && b.pending.spec_unsent() == 0 && b.state == SendState::Ready
    &&& b.stop_reason is None && b.max_data == c
    &&& forall|y: u64| !#[trigger] b.pending.spec_lost(y)
    &&& b.pending.spec_base() == 0 && b.pending.spec_data() == Seq::<u8>::empty()
}

/// The part `get_or_insert_with` hands back for `id` (the one held, or a fresh one for an empty slot) reads as the
/// spec's part.
pub(super) proof fn lemma_slot_part(s: StreamsState, g: qe::Endpoint, c: qe::Config, id: StreamId, b: Send)
    requires
        rel(s, g, c), s.wf(), s.send@.contains_key(id),
        s.send@[id] matches Some(x) ==> *x == b,
        s.send@[id] is None ==> fresh_part(b, init_credit(s, id)),
    ensures send_ok(b, qe::tx_of(g, sid(id))),
{
    lemma_rel_tx_held(s, g, c, id);
    assert(Seq::<u8>::empty().subrange(0, 0) =~= Seq::<u8>::empty());
}

/// An acknowledgement (`Send::ack`, `b0` to `b1`) keeps the part's view.
pub(super) proof fn lemma_ack_send_ok(b0: Send, b1: Send, t: qe::Tx)
    requires
        send_ok(b0, t), b0.wf(), b1.wf(),
        b1.max_data == b0.max_data, b1.stop_reason == b0.stop_reason,
        b1.pending.spec_offset() == b0.pending.spec_offset(), b1.pending.spec_unsent() == b0.pending.spec_unsent(),
        forall|y: u64| #[trigger] b1.pending.spec_lost(y) == b0.pending.spec_lost(y),
        b1.pending.spec_base() >= b0.pending.spec_base(),
        b1.pending.spec_data() == b0.pending.spec_data().subrange(b1.pending.spec_base() - b0.pending.spec_base(),
            b0.pending.spec_data().len() as int),
        (b1.state == SendState::Ready) == (b0.state == SendState::Ready),
        (b1.state == SendState::ResetSent) == (b0.state == SendState::ResetSent),
    ensures send_ok(b1, t),
{
    b0.pending.lemma_wf_bounds();
    b1.pending.lemma_wf_bounds();
    assert(t.out.subrange(b1.pending.spec_base(), t.out.len() as int) =~= b0.pending.spec_data().subrange(
        b1.pending.spec_base() - b0.pending.spec_base(), b0.pending.spec_data().len() as int));
}

pub(super) proof fn lemma_raised(old: Option<Box<Send>>, ss: Send, t: qe::Tx, init: u64, offset: u64)
    requires tx_view_ok(Some(old), t, init), raised(old, ss, init, offset),
    ensures send_ok(ss, qe::Tx { peer_credit: qe::max_nat(t.peer_credit, offset as nat), ..t }),
{
    assert(Seq::<u8>::empty().subrange(0, 0) =~= Seq::<u8>::empty());
}

/// What the spec does with a MAX_STREAM_DATA (`send_id_error`, then `open_remote` and the credit), in the code's
/// terms.
pub(super) proof fn lemma_recv_post_msd(s: StreamsState, g: qe::Endpoint, c: qe::Config, id: StreamId, offset: u64)
    requires rel(s, g, c), g.closed is None,
    ensures ({
        let x = sid(id);
        let d = id.spec_dir();
        let f = qt::Frame::MaxStreamData { id: x, max: offset as nat };
        recv_post(c, g, f) == if id.spec_initiator() != s.side && d == Dir::Uni {
            qe::close(g, qt::Error::StreamState)
        } else if id.spec_initiator() == s.side && id.spec_index() >= s.next[d as int] {
            qe::close(g, qt::Error::StreamState)
        } else if id.spec_initiator() != s.side && id.spec_index() >= s.sent_max_remote[d as int] {
            qe::close(g, qt::Error::StreamLimit)
        } else {
            let gm = qe::open_remote(c, g, x);
            let t = qe::tx_of(gm, x);
            qe::with_tx(gm, x, qe::Tx { peer_credit: qe::max_nat(t.peer_credit, offset as nat), ..t })
        }
    }),
{
    reveal(rel_v);
    reveal(recv_post);
    lemma_side_v(s.side, id.spec_initiator());
    let d = id.spec_dir();
    if d == Dir::Bi {} else {}
}

/// MAX_DATA raises the peer's limit; the code's `received_max_data` does that.
pub(super) proof fn lemma_max_data(s0: StreamsState, s1: StreamsState, g: qe::Endpoint, c: qe::Config, n: u64)
    requires
        rel(s0, g, c), g.closed is None, s1.send@ == s0.send@, s1.recv@ == s0.recv@,
        s1 == (StreamsState { max_data: s1.max_data, send: s1.send, recv: s1.recv, glog: s1.glog, gsent: s1.gsent, grecvd: s1.grecvd, ..s0 }),
        s1.max_data == (if s0.max_data >= n { s0.max_data } else { n }),
    ensures ({
        let g1 = recv_post(c, g, qt::Frame::MaxData { max: n as nat });
        &&& g1 == (qe::Endpoint { peer_max_data: qe::max_nat(g.peer_max_data, n as nat), ..g })
        &&& rel(s1, g1, c)
    }),
{
    reveal(rel_v);
    reveal(recv_post);
}

/// MAX_STREAMS past 2^60 is an encoding error.
pub(super) proof fn lemma_recv_post_max_streams(c: qe::Config, g: qe::Endpoint, dir: Dir, count: u64)
    ensures
        count > 0x1000_0000_0000_0000 ==> recv_post(c, g, qt::Frame::MaxStreams { dir: dir_v(dir), max: count as nat })
            == qe::close(g, qt::Error::FrameEncoding),
{
    reveal(recv_post);
}

/// MAX_STREAMS: past 2^60 an encoding error, else it raises the limit for our streams.
pub(super) proof fn lemma_max_streams(s0: StreamsState, s1: StreamsState, g: qe::Endpoint, c: qe::Config, dir: Dir,
    count: u64)
    requires
        rel(s0, g, c), g.closed is None, s1.send@ == s0.send@, s1.recv@ == s0.recv@,
        s1 == (StreamsState { max: s1.max, send: s1.send, recv: s1.recv, streams_blocked: s1.streams_blocked,
            events: s1.events, glog: s1.glog, gsent: s1.gsent, grecvd: s1.grecvd, ..s0 }),
        count <= 0x1000_0000_0000_0000 ==> s1.max[dir as int] == (if count > s0.max[dir as int] { count } else {
            s0.max[dir as int] }) && s1.max[1 - dir as int] == s0.max[1 - dir as int],
    ensures ({
        let g1 = recv_post(c, g, qt::Frame::MaxStreams { dir: dir_v(dir), max: count as nat });
        &&& count > 0x1000_0000_0000_0000 ==> g1 == qe::close(g, qt::Error::FrameEncoding)
        &&& count <= 0x1000_0000_0000_0000 ==> g1.closed is None && rel(s1, g1, c)
    }),
{
    reveal(rel_v);
    reveal(recv_post);
    if dir == Dir::Bi {} else {}
}

/// What the spec does with a STOP_SENDING, in the code's terms.
pub(super) proof fn lemma_recv_post_stop(s: StreamsState, g: qe::Endpoint, c: qe::Config, id: StreamId)
    requires rel(s, g, c), g.closed is None,
    ensures ({
        let x = sid(id);
        let d = id.spec_dir();
        recv_post(c, g, qt::Frame::StopSending { id: x }) == if id.spec_initiator() != s.side && d == Dir::Uni {
            qe::close(g, qt::Error::StreamState)
        } else if id.spec_initiator() == s.side && id.spec_index() >= s.next[d as int] {
            qe::close(g, qt::Error::StreamState)
        } else if id.spec_initiator() != s.side && id.spec_index() >= s.sent_max_remote[d as int] {
            qe::close(g, qt::Error::StreamLimit)
        } else {
            let gm = qe::open_remote(c, g, x);
            qe::with_tx(gm, x, qe::Tx { stop_rcvd: true, ..qe::tx_of(gm, x) })
        }
    }),
{
    reveal(rel_v);
    reveal(recv_post);
    lemma_side_v(s.side, id.spec_initiator());
    if id.spec_dir() == Dir::Bi {} else {}
}

/// The spec's view of a send part `ss` that STOP_SENDING marked, from the slot `old` (an empty slot is a new part).
pub(super) open spec fn stop_marked(old: Option<Box<Send>>, ss: Send, init: u64) -> bool {
    &&& ss.stop_reason is Some
    &&& match old {
        Some(b) => ss.pending.spec_offset() == b.pending.spec_offset() && ss.pending.spec_unsent() == b.pending.spec_unsent()
            && ss.state == b.state && ss.max_data == b.max_data
            && (forall|y: u64| #[trigger] ss.pending.spec_lost(y) == b.pending.spec_lost(y))
            && ss.pending.spec_base() == b.pending.spec_base() && ss.pending.spec_data() == b.pending.spec_data(),
        None => ss.pending.spec_offset() == 0 && ss.pending.spec_unsent() == 0 && ss.state == SendState::Ready
            && ss.max_data == init && (forall|y: u64| !#[trigger] ss.pending.spec_lost(y))
            && ss.pending.spec_base() == 0 && ss.pending.spec_data() == Seq::<u8>::empty(),
    }
}

pub(super) proof fn lemma_stop_marked(old: Option<Box<Send>>, ss: Send, t: qe::Tx, init: u64)
    requires tx_view_ok(Some(old), t, init), stop_marked(old, ss, init),
    ensures send_ok(ss, qe::Tx { stop_rcvd: true, ..t }),
{
    assert(Seq::<u8>::empty().subrange(0, 0) =~= Seq::<u8>::empty());
}

/// One receive slot's view, out of `rel`.
pub(super) proof fn lemma_rel_rx_slot(s: StreamsState, g: qe::Endpoint, c: qe::Config, id: StreamId)
    requires rel(s, g, c), s.wf(), id.spec_value() < varint_bound(),
        qe::can_recv(g.me, sid(id)), qe::opened(g, sid(id)),
    ensures rx_view_ok(s.recv@.get(id), qe::rx_of(g, sid(id)), s.stream_receive_window),
{
    reveal(rel_v);
    broadcast use super::state::lemma_wf_def;
    lemma_stream_id_of_fields(id);
    lemma_side_v(s.side, id.spec_initiator());
    let x = sid(id);
    if id.spec_initiator() == s.side {
        assert(g.rx_lb[x.index as int] == qe::rx_of(g, x));
    } else {
        assert(id.spec_initiator() == peer_of(s.side)) by { if s.side == Side::Client {} else {} }
        if id.spec_dir() == Dir::Bi { assert(g.rx_rb[x.index as int] == qe::rx_of(g, x)); }
        else { assert(g.rx_ru[x.index as int] == qe::rx_of(g, x)); }
    }
}

/// The receive totals after one receive part changes to `r`.
pub(super) proof fn lemma_rx_totals(g: qe::Endpoint, x: qt::Sid, r: qe::Rx)
    requires qe::can_recv(g.me, x), (x.index as int) < qe::rx_seq(g, qe::kind(g.me, x)).len(),
    ensures
        qe::recv_total(qe::with_rx(g, x, r)) + qe::extent(qe::rx_of(g, x)) == qe::recv_total(g) + qe::extent(r),
        qe::consumed_total(qe::with_rx(g, x, r)) + qe::rx_of(g, x).consumed == qe::consumed_total(g) + r.consumed,
{
    let i = x.index as int;
    match qe::kind(g.me, x) {
        qe::Kind::LocalBi => {
            crate::protocol::Quic::sums::lemma_sum_update(g.rx_lb, qe::f_extent(), i, r);
            crate::protocol::Quic::sums::lemma_sum_update(g.rx_lb, qe::f_consumed(), i, r);
        },
        qe::Kind::RemoteBi => {
            crate::protocol::Quic::sums::lemma_sum_update(g.rx_rb, qe::f_extent(), i, r);
            crate::protocol::Quic::sums::lemma_sum_update(g.rx_rb, qe::f_consumed(), i, r);
        },
        qe::Kind::RemoteUni => {
            crate::protocol::Quic::sums::lemma_sum_update(g.rx_ru, qe::f_extent(), i, r);
            crate::protocol::Quic::sums::lemma_sum_update(g.rx_ru, qe::f_consumed(), i, r);
        },
        qe::Kind::LocalUni => {},
    }
}

/// One receive slot changes (or goes: freed), to one that reads as `r`; the receive counters and the free list are
/// as `rel` needs for the endpoint with `r`.
pub(super) proof fn lemma_rel_rx_update(s0: StreamsState, s1: StreamsState, id: StreamId, g: qe::Endpoint,
    c: qe::Config, r: qe::Rx)
    requires
        rel(s0, g, c), s0.wf(), conn_same_rx(s0, s1), s1.send@ == s0.send@, id.spec_value() < varint_bound(),
        s1.recv@.contains_key(id) ==> s1.recv@ == s0.recv@.insert(id, s1.recv@[id]),
        !s1.recv@.contains_key(id) ==> s1.recv@ == s0.recv@.remove(id),
        qe::can_recv(g.me, sid(id)), qe::opened(g, sid(id)),
        rx_view_ok(s1.recv@.get(id), r, s0.stream_receive_window),
        s1.data_recvd == qe::recv_total(qe::with_rx(g, sid(id), r)),
        s1.local_max_data <= s1.receive_window + qe::consumed_total(qe::with_rx(g, sid(id), r))
            + s1.receive_window_shrink_debt,
        s1.receive_window_shrink_debt <= s0.receive_window_shrink_debt,
        free_ok(s1),
    ensures rel(s1, qe::with_rx(g, sid(id), r), c),
{
    broadcast use super::state::lemma_wf_def;
    assert(idx_ok(s0));
    lemma_rel_v_rx_update(s0, s0.recv@, s0.local_max_data as nat, s1, s1.recv@, s1.local_max_data as nat, id, g, c, r);
}

/// The stream counts are within 2^60 (`wf` and `wf_freeing` give it), so every index of a part is an index.
pub(super) open spec fn idx_ok(s: StreamsState) -> bool {
    &&& s.next[0] <= super::state::stream_count_bound() && s.next[1] <= super::state::stream_count_bound()
    &&& s.next_remote[0] <= super::state::stream_count_bound() && s.next_remote[1] <= super::state::stream_count_bound()
}

/// `lemma_rel_rx_update` for any receive view and credit (a read in progress holds its part out of the map and its
/// credit back).
pub(super) proof fn lemma_rel_v_rx_update(s0: StreamsState, rv0: Map<StreamId, Option<StreamRecv>>, l0: nat,
    s1: StreamsState, rv1: Map<StreamId, Option<StreamRecv>>, l1: nat, id: StreamId, g: qe::Endpoint, c: qe::Config,
    r: qe::Rx)
    requires
        rel_v(s0, rv0, l0, g, c), idx_ok(s0), conn_same_rx(s0, s1), s1.send@ == s0.send@,
        id.spec_value() < varint_bound(),
        rv1.contains_key(id) ==> rv1 == rv0.insert(id, rv1[id]),
        !rv1.contains_key(id) ==> rv1 == rv0.remove(id),
        qe::can_recv(g.me, sid(id)), qe::opened(g, sid(id)),
        rx_view_ok(rv1.get(id), r, s0.stream_receive_window),
        s1.data_recvd == qe::recv_total(qe::with_rx(g, sid(id), r)),
        l1 <= s1.receive_window + qe::consumed_total(qe::with_rx(g, sid(id), r)) + s1.receive_window_shrink_debt,
        s1.receive_window_shrink_debt <= s0.receive_window_shrink_debt,
        free_ok(s1),
    ensures rel_v(s1, rv1, l1, qe::with_rx(g, sid(id), r), c),
{
    reveal(rel_v);
    lemma_stream_id_of_fields(id);
    let me0 = s0.side;
    let w0 = s0.stream_receive_window;
    // the parts' indices lie below the counts, within 2^60
    assert(qe::rx_seq(qe::with_rx(g, sid(id), r), qe::Kind::LocalBi).len() == s0.next[0]);
    assert forall|y: StreamId| y != id implies #[trigger] rv1.get(y) == rv0.get(y) by {
        if rv1.contains_key(id) { assert(rv1 == rv0.insert(id, rv1[id])); }
        else { assert(rv1 == rv0.remove(id)); }
    }
    let x = sid(id);
    let g1 = qe::with_rx(g, x, r);
    let me = s0.side;
    let peer = peer_of(s0.side);
    let w = s0.stream_receive_window;
    lemma_side_v(me, id.spec_initiator());
    if id.spec_initiator() != me {
        assert(id.spec_initiator() == peer) by { if me == Side::Client {} else {} }
    }
    assert forall|i: int| 0 <= i < g1.rx_lb.len() implies rx_view_ok(
        rv1.get(StreamId::spec_new(me, Dir::Bi, i as u64)), #[trigger] g1.rx_lb[i], w) by {
        lemma_spec_new_fields(me, Dir::Bi, i as u64);
    }
    assert forall|i: int| 0 <= i < g1.rx_rb.len() implies rx_view_ok(
        rv1.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), #[trigger] g1.rx_rb[i], w) by {
        lemma_spec_new_fields(peer, Dir::Bi, i as u64);
    }
    assert forall|i: int| 0 <= i < g1.rx_ru.len() implies rx_view_ok(
        rv1.get(StreamId::spec_new(peer, Dir::Uni, i as u64)), #[trigger] g1.rx_ru[i], w) by {
        lemma_spec_new_fields(peer, Dir::Uni, i as u64);
    }
}

/// `rel_v` does not read the ghost fields.
pub(super) proof fn lemma_rel_v_code(s0: StreamsState, s1: StreamsState, rv: Map<StreamId, Option<StreamRecv>>, l: nat,
    g: qe::Endpoint, c: qe::Config)
    requires s1 == (StreamsState { glog: s1.glog, gon: s1.gon, gsent: s1.gsent, grecvd: s1.grecvd, ..s0 }),
    ensures rel_v(s1, rv, l, g, c) == rel_v(s0, rv, l, g, c),
{
    reveal(rel_v);
}

/// One receive slot's view, out of `rel_v`.
pub(super) proof fn lemma_rel_v_rx_slot(s: StreamsState, rv: Map<StreamId, Option<StreamRecv>>, l: nat, g: qe::Endpoint,
    c: qe::Config, id: StreamId)
    requires rel_v(s, rv, l, g, c), id.spec_value() < varint_bound(), qe::can_recv(g.me, sid(id)), qe::opened(g, sid(id)),
    ensures
        rx_view_ok(rv.get(id), qe::rx_of(g, sid(id)), s.stream_receive_window),
        (sid(id).index as int) < qe::rx_seq(g, qe::kind(g.me, sid(id))).len(),
        s.data_recvd == qe::recv_total(g),
        l <= s.receive_window + qe::consumed_total(g) + s.receive_window_shrink_debt,
        free_ok(s),
{
    reveal(rel_v);
    lemma_stream_id_of_fields(id);
    lemma_side_v(s.side, id.spec_initiator());
    let x = sid(id);
    if id.spec_initiator() == s.side {
        assert(g.rx_lb[x.index as int] == qe::rx_of(g, x));
    } else {
        assert(id.spec_initiator() == peer_of(s.side)) by { if s.side == Side::Client {} else {} }
        if id.spec_dir() == Dir::Bi { assert(g.rx_rb[x.index as int] == qe::rx_of(g, x)); }
        else { assert(g.rx_ru[x.index as int] == qe::rx_of(g, x)); }
    }
}

/// Only the credit (and the shrink debt) moved; `rel_v` reads the receive map from `rv`, not from the state.
pub(super) proof fn lemma_rel_v_credit(s0: StreamsState, rv: Map<StreamId, Option<StreamRecv>>, l0: nat,
    s1: StreamsState, l1: nat, g: qe::Endpoint, c: qe::Config)
    requires
        rel_v(s0, rv, l0, g, c),
        s1 == (StreamsState { local_max_data: s1.local_max_data, recv: s1.recv,
            receive_window_shrink_debt: s1.receive_window_shrink_debt, ..s0 }),
        l1 <= s1.receive_window + qe::consumed_total(g) + s1.receive_window_shrink_debt,
        s1.receive_window_shrink_debt <= s0.receive_window_shrink_debt,
    ensures rel_v(s1, rv, l1, g, c),
{
    reveal(rel_v);
}

/// Appending an application step that the spec allows keeps the coupling's ghost part.
pub proof fn lemma_log_app(g0: qe::Endpoint, c: qe::Config, log: Seq<crate::protocol::Quic::ghost_log::Entry>,
    g: qe::Endpoint, step: qe::Step, post: qe::Endpoint)
    requires coupled_ghost(true, g0, c, log, g), qe::endpoint_step(c, g, post, None, None, step),
    ensures coupled_ghost(true, g0, c, log + crate::protocol::Quic::ghost_log::rec_entries(app_rec(step, post)), post),
{
    reveal(coupled_ghost);
    crate::protocol::Quic::ghost_log::lemma_push(c, g0, log, app_rec(step, post));
}

/// The connection-level clauses of `rel`, out of it.
pub(super) proof fn lemma_rel_counters(s: StreamsState, g: qe::Endpoint, c: qe::Config)
    requires rel(s, g, c),
    ensures
        s.data_recvd == qe::recv_total(g), s.data_sent == out_total(g),
        s.local_max_data <= s.receive_window + qe::consumed_total(g) + s.receive_window_shrink_debt,
        g.max_data == vi(s.sent_max_data) as nat, g.me == side_v(s.side), free_ok(s), config_ok(s, c),
        g.window == s.receive_window as nat, g.peer_max_data == s.max_data as nat,
        s.receive_window + s.receive_window_shrink_debt <= g.window_hi,
        g.rx_lb.len() == s.next[0], g.tx_lb.len() == s.next[0], g.tx_lu.len() == s.next[1],
        g.rx_rb.len() == s.next_remote[0], g.tx_rb.len() == s.next_remote[0], g.rx_ru.len() == s.next_remote[1],
        g.remote_limit == (qt::DirPair { bi: s.sent_max_remote[0] as nat, uni: s.sent_max_remote[1] as nat }),
{
    reveal(rel_v);
}

/// What the spec does with a RESET_STREAM, in the code's terms for the stream id (the final-size and credit checks
/// stay the spec's `data_error`).
pub(super) proof fn lemma_recv_post_reset(s: StreamsState, g: qe::Endpoint, c: qe::Config, id: StreamId, fs: nat)
    requires rel(s, g, c), g.closed is None,
    ensures ({
        let x = sid(id);
        let d = id.spec_dir();
        let f = qt::Frame::ResetStream { id: x, final_size: fs };
        recv_post(c, g, f) == if qe::ignorable(g, f) {
            g
        } else if id.spec_initiator() == s.side && d == Dir::Uni {
            qe::close(g, qt::Error::StreamState)
        } else if id.spec_initiator() == s.side && id.spec_index() >= s.next[d as int] {
            qe::close(g, qt::Error::StreamState)
        } else if id.spec_initiator() != s.side && id.spec_index() >= s.sent_max_remote[d as int] {
            qe::close(g, qt::Error::StreamLimit)
        } else {
            let gm = qe::open_remote(c, g, x);
            let r = qe::rx_of(gm, x);
            match qe::data_error(gm, x, fs, true) {
                Some(e) => qe::close(g, e),
                None => qe::with_rx(gm, x, qe::Rx { hw: qe::max_nat(r.hw, fs), final_size: Some(fs), reset: true,
                    consumed: fs, ..r }),
            }
        }
    }),
{
    reveal(rel_v);
    reveal(recv_post);
    lemma_side_v(s.side, id.spec_initiator());
    if id.spec_dir() == Dir::Bi {} else {}
}

/// Updating one receive part twice is updating it once, with the second value; reading it back gives the value.
pub proof fn lemma_with_rx_twice(g: qe::Endpoint, x: qt::Sid, a: qe::Rx, b: qe::Rx)
    requires qe::can_recv(g.me, x), (x.index as int) < qe::rx_seq(g, qe::kind(g.me, x)).len(),
    ensures
        qe::with_rx(qe::with_rx(g, x, a), x, b) == qe::with_rx(g, x, b),
        qe::rx_of(qe::with_rx(g, x, a), x) == a,
        qe::opened(qe::with_rx(g, x, a), x) == qe::opened(g, x),
        qe::with_rx(g, x, a).me == g.me, qe::with_rx(g, x, a).closed == g.closed,
{
    let i = x.index as int;
    match qe::kind(g.me, x) {
        qe::Kind::LocalBi => { assert(g.rx_lb.update(i, a).update(i, b) =~= g.rx_lb.update(i, b)); },
        qe::Kind::RemoteBi => { assert(g.rx_rb.update(i, a).update(i, b) =~= g.rx_rb.update(i, b)); },
        qe::Kind::RemoteUni => { assert(g.rx_ru.update(i, a).update(i, b) =~= g.rx_ru.update(i, b)); },
        qe::Kind::LocalUni => {},
    }
}

/// The spec's receive part after a STREAM frame `off..off + data.len()` (`frame_apply`'s update, with the consumed
/// bytes of a stopped stream).
pub open spec fn stream_rx(r: qe::Rx, off: nat, data: Seq<u8>, fin: bool) -> qe::Rx {
    let end = qt::frame_end(off, data);
    let r1 = qe::Rx {
        data: if r.stopped { r.data } else { qe::store(r.data, off, data, data.len()) },
        hw: qe::max_nat(r.hw, end),
        final_size: if fin { Some(end) } else { r.final_size },
        ..r
    };
    qe::Rx { consumed: if r.stopped { qe::extent(r1) } else { r.consumed }, ..r1 }
}

/// What the spec does with a STREAM frame, in the code's terms for the stream id.
pub(super) proof fn lemma_recv_post_stream(s: StreamsState, g: qe::Endpoint, c: qe::Config, id: StreamId, off: nat,
    data: Seq<u8>, fin: bool)
    requires rel(s, g, c), g.closed is None,
    ensures ({
        let x = sid(id);
        let d = id.spec_dir();
        let f = qt::Frame::Stream { id: x, off, data, fin };
        recv_post(c, g, f) == if qe::ignorable(g, f) {
            g
        } else if id.spec_initiator() == s.side && d == Dir::Uni {
            qe::close(g, qt::Error::StreamState)
        } else if id.spec_initiator() == s.side && id.spec_index() >= s.next[d as int] {
            qe::close(g, qt::Error::StreamState)
        } else if id.spec_initiator() != s.side && id.spec_index() >= s.sent_max_remote[d as int] {
            qe::close(g, qt::Error::StreamLimit)
        } else {
            let gm = qe::open_remote(c, g, x);
            match qe::data_error(gm, x, qt::frame_end(off, data), fin) {
                Some(e) => qe::close(g, e),
                None => qe::with_rx(gm, x, stream_rx(qe::rx_of(gm, x), off, data, fin)),
            }
        }
    }),
{
    reveal(rel_v);
    reveal(recv_post);
    lemma_side_v(s.side, id.spec_initiator());
    if id.spec_dir() == Dir::Bi {} else {}
}

/// The endpoint after the spec's `Open { dir }` (`endpoint_step`'s update).
pub open spec fn open_post(c: qe::Config, g: qe::Endpoint, dir: qt::Dir) -> qe::Endpoint {
    match dir {
        qt::Dir::Bi => qe::Endpoint {
            rx_lb: g.rx_lb.push(qe::fresh_rx(c.rx_init_local_bi)),
            tx_lb: g.tx_lb.push(qe::fresh_tx(c.tx_init_local_bi)),
            ..g
        },
        qt::Dir::Uni => qe::Endpoint { tx_lu: g.tx_lu.push(qe::fresh_tx(c.tx_init_local_uni)), ..g },
    }
}

/// `Streams::open`'s effect (the count raised, an empty send slot, a fresh or recycled receive slot for a
/// bidirectional stream) is the spec's `Open`.
pub(super) proof fn lemma_rel_open_local(s0: StreamsState, s1: StreamsState, id: StreamId, g: qe::Endpoint,
    c: qe::Config)
    requires
        rel(s0, g, c), s0.wf(), g.closed is None,
        id.spec_initiator() == s0.side, id.spec_index() == s0.next[id.spec_dir() as int],
        s0.next[id.spec_dir() as int] < s0.max[id.spec_dir() as int],
        s1.next[id.spec_dir() as int] == s0.next[id.spec_dir() as int] + 1,
        s1.next[1 - id.spec_dir() as int] == s0.next[1 - id.spec_dir() as int],
        s1 == (StreamsState { next: s1.next, send: s1.send, recv: s1.recv, free_recv: s1.free_recv,
            send_streams: s1.send_streams, ..s0 }),
        s1.send@ == s0.send@.insert(id, None),
        id.spec_dir() == Dir::Bi ==> s1.recv@ == s0.recv@.insert(id, s1.recv@[id])
            && (s1.recv@[id] matches Some(sr) ==> s0.free_recv@.contains(sr)),
        id.spec_dir() == Dir::Uni ==> s1.recv@ == s0.recv@,
        s1.free_recv@.len() <= s0.free_recv@.len(),
        forall|i: int| 0 <= i < s1.free_recv@.len() ==> #[trigger] s1.free_recv@[i] == s0.free_recv@[i],
    ensures
        rel(s1, open_post(c, g, dir_v(id.spec_dir())), c),
        qe::endpoint_step(c, g, open_post(c, g, dir_v(id.spec_dir())), None, None,
            qe::Step::Open { dir: dir_v(id.spec_dir()) }),
{
    reveal(rel_v);
    broadcast use super::state::lemma_wf_def;
    let d = id.spec_dir();
    let me = s0.side;
    let peer = peer_of(s0.side);
    let w = s0.stream_receive_window;
    let g1 = open_post(c, g, dir_v(d));
    lemma_stream_id_of_fields(id);
    assert(!s0.send@.contains_key(id)) by { if s0.send@.contains_key(id) { assert(s0.id_ok(id)); } }
    assert(!s0.recv@.contains_key(id)) by { if s0.recv@.contains_key(id) { assert(s0.id_ok(id)); } }
    assert forall|y: StreamId| y != id implies #[trigger] s1.send@.get(y) == s0.send@.get(y)
        && s1.recv@.get(y) == s0.recv@.get(y) by {
        if d == Dir::Bi { assert(s1.recv@ == s0.recv@.insert(id, s1.recv@[id])); }
    }
    if d == Dir::Bi {
        crate::protocol::Quic::sums::lemma_sum_push(g.rx_lb, qe::f_extent(), qe::fresh_rx(c.rx_init_local_bi));
        crate::protocol::Quic::sums::lemma_sum_push(g.rx_lb, qe::f_consumed(), qe::fresh_rx(c.rx_init_local_bi));
        crate::protocol::Quic::sums::lemma_sum_push(g.tx_lb, f_out(), qe::fresh_tx(c.tx_init_local_bi));
        if s1.recv@[id] is Some {
            let sr = s1.recv@[id]->0;
            let jj = choose|jj: int| 0 <= jj < s0.free_recv@.len() && s0.free_recv@[jj] == sr;
            lemma_fresh_recv(sr.inner(), w);
        }
        assert forall|i: int| 0 <= i < g1.rx_lb.len() implies rx_view_ok(
            s1.recv@.get(StreamId::spec_new(me, Dir::Bi, i as u64)), #[trigger] g1.rx_lb[i], w) by {
            lemma_spec_new_fields(me, Dir::Bi, i as u64);
        }
        assert forall|i: int| 0 <= i < g1.tx_lb.len() implies tx_view_ok(
            s1.send@.get(StreamId::spec_new(me, Dir::Bi, i as u64)), #[trigger] g1.tx_lb[i],
            vi(s1.initial_max_stream_data_bidi_remote)) by {
            lemma_spec_new_fields(me, Dir::Bi, i as u64);
        }
        assert forall|i: int| 0 <= i < g1.tx_lu.len() implies tx_view_ok(
            s1.send@.get(StreamId::spec_new(me, Dir::Uni, i as u64)), #[trigger] g1.tx_lu[i],
            vi(s1.initial_max_stream_data_uni)) by {
            lemma_spec_new_fields(me, Dir::Uni, i as u64);
        }
    } else {
        crate::protocol::Quic::sums::lemma_sum_push(g.tx_lu, f_out(), qe::fresh_tx(c.tx_init_local_uni));
        assert forall|i: int| 0 <= i < g1.tx_lu.len() implies tx_view_ok(
            s1.send@.get(StreamId::spec_new(me, Dir::Uni, i as u64)), #[trigger] g1.tx_lu[i],
            vi(s1.initial_max_stream_data_uni)) by {
            lemma_spec_new_fields(me, Dir::Uni, i as u64);
        }
        assert forall|i: int| 0 <= i < g1.rx_lb.len() implies rx_view_ok(
            s1.recv@.get(StreamId::spec_new(me, Dir::Bi, i as u64)), #[trigger] g1.rx_lb[i], w) by {
            lemma_spec_new_fields(me, Dir::Bi, i as u64);
        }
        assert forall|i: int| 0 <= i < g1.tx_lb.len() implies tx_view_ok(
            s1.send@.get(StreamId::spec_new(me, Dir::Bi, i as u64)), #[trigger] g1.tx_lb[i],
            vi(s1.initial_max_stream_data_bidi_remote)) by {
            lemma_spec_new_fields(me, Dir::Bi, i as u64);
        }
    }
    assert forall|i: int| 0 <= i < g1.rx_rb.len() implies rx_view_ok(
        s1.recv@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), #[trigger] g1.rx_rb[i], w) by {
        lemma_spec_new_fields(peer, Dir::Bi, i as u64);
    }
    assert forall|i: int| 0 <= i < g1.rx_ru.len() implies rx_view_ok(
        s1.recv@.get(StreamId::spec_new(peer, Dir::Uni, i as u64)), #[trigger] g1.rx_ru[i], w) by {
        lemma_spec_new_fields(peer, Dir::Uni, i as u64);
    }
    assert forall|i: int| 0 <= i < g1.tx_rb.len() implies tx_view_ok(
        s1.send@.get(StreamId::spec_new(peer, Dir::Bi, i as u64)), #[trigger] g1.tx_rb[i],
        vi(s1.initial_max_stream_data_bidi_local)) by {
        lemma_spec_new_fields(peer, Dir::Bi, i as u64);
    }
    assert(free_ok(s1)) by {
        assert forall|j: int| 0 <= j < s1.free_recv@.len() implies (#[trigger] s1.free_recv@[j]) is Free
            && s1.free_recv@[j].inner().fresh(s1.stream_receive_window) by {
            assert(s1.free_recv@[j] == s0.free_recv@[j]);
        }
    }
    if d == Dir::Bi {} else {}
}

/// `lemma_rel_counters`, by another name, for the handles.
pub(super) proof fn lemma_counters_of(s: StreamsState, g: qe::Endpoint, c: qe::Config)
    requires rel(s, g, c),
    ensures
        g.me == side_v(s.side), g.tx_lb.len() == s.next[0], g.tx_lu.len() == s.next[1],
        g.local_limit == (qt::DirPair { bi: s.max[0] as nat, uni: s.max[1] as nat }),
{
    reveal(rel_v);
}

/// Writing a part back unchanged changes nothing.
pub proof fn lemma_with_tx_same(g: qe::Endpoint, x: qt::Sid)
    requires qe::can_send(g.me, x), (x.index as int) < qe::tx_seq(g, qe::kind(g.me, x)).len(),
    ensures qe::with_tx(g, x, qe::tx_of(g, x)) == g,
{
    let i = x.index as int;
    match qe::kind(g.me, x) {
        qe::Kind::LocalBi => { assert(g.tx_lb.update(i, g.tx_lb[i]) =~= g.tx_lb); },
        qe::Kind::LocalUni => { assert(g.tx_lu.update(i, g.tx_lu[i]) =~= g.tx_lu); },
        qe::Kind::RemoteBi => { assert(g.tx_rb.update(i, g.tx_rb[i]) =~= g.tx_rb); },
        qe::Kind::RemoteUni => {},
    }
}

/// A send slot the state holds: its stream has a send part the spec opened, and the slot reads as that part.
pub(super) proof fn lemma_rel_tx_held(s: StreamsState, g: qe::Endpoint, c: qe::Config, id: StreamId)
    requires rel(s, g, c), s.wf(), s.send@.contains_key(id),
    ensures
        id.spec_value() < varint_bound(), qe::can_send(g.me, sid(id)), qe::opened(g, sid(id)),
        (sid(id).index as int) < qe::tx_seq(g, qe::kind(g.me, sid(id))).len(),
        tx_view_ok(s.send@.get(id), qe::tx_of(g, sid(id)), init_credit(s, id)),
{
    reveal(rel_v);
    broadcast use super::state::lemma_wf_def;
    assert(s.id_ok(id));
    lemma_stream_id_of_fields(id);
    lemma_side_v(s.side, id.spec_initiator());
    lemma_spec_new_fields(id.spec_initiator(), id.spec_dir(), id.spec_index());
    if id.spec_initiator() != s.side {
        assert(id.spec_initiator() == peer_of(s.side)) by { if s.side == Side::Client {} else {} }
    }
    lemma_rel_tx_slot(s, g, c, id);
}

/// Before a `?` whose error leaves the send slot of `id` holding `v` (reading as `t`): every state with those views
/// reads as the endpoint with `t`.
pub(super) proof fn lemma_rel_tx_forall(s0: StreamsState, id: StreamId, g: qe::Endpoint, c: qe::Config,
    v: Option<Box<Send>>, t: qe::Tx)
    requires
        rel(s0, g, c), s0.wf(), s0.send@.contains_key(id), id.spec_value() < varint_bound(),
        qe::can_send(g.me, sid(id)), qe::opened(g, sid(id)),
        tx_view_ok(Some(v), t, init_credit(s0, id)), t.out.len() == qe::tx_of(g, sid(id)).out.len(),
    ensures
        forall|s2: StreamsState| conn_same(s0, s2) && s2.data_sent == s0.data_sent && s2.recv@ == s0.recv@
            && s2.send@ == s0.send@.insert(id, v) ==> #[trigger] rel(s2, qe::with_tx(g, sid(id), t), c),
{
    assert forall|s2: StreamsState| conn_same(s0, s2) && s2.data_sent == s0.data_sent && s2.recv@ == s0.recv@
        && s2.send@ == s0.send@.insert(id, v) implies #[trigger] rel(s2, qe::with_tx(g, sid(id), t), c) by {
        lemma_rel_tx_update(s0, s2, id, g, c, t);
    }
}

/// Before an exit that leaves the send slot of `id` reading as its spec part (only fields outside the view
/// changed): every state with those views reads as the same endpoint.
pub(super) proof fn lemma_rel_tx_view_forall(s0: StreamsState, id: StreamId, g: qe::Endpoint, c: qe::Config)
    requires rel(s0, g, c), s0.wf(), s0.send@.contains_key(id),
    ensures
        forall|s2: StreamsState| conn_same(s0, s2) && s2.data_sent == s0.data_sent && s2.recv@ == s0.recv@
            && s2.send@.contains_key(id) && s2.send@ == s0.send@.insert(id, s2.send@[id])
            && tx_view_ok(s2.send@.get(id), qe::tx_of(g, sid(id)), init_credit(s0, id))
            ==> #[trigger] rel(s2, g, c),
{
    lemma_rel_tx_held(s0, g, c, id);
    let x = sid(id);
    lemma_with_tx_same(g, x);
    assert forall|s2: StreamsState| conn_same(s0, s2) && s2.data_sent == s0.data_sent && s2.recv@ == s0.recv@
        && s2.send@.contains_key(id) && s2.send@ == s0.send@.insert(id, s2.send@[id])
        && tx_view_ok(s2.send@.get(id), qe::tx_of(g, x), init_credit(s0, id))
        implies #[trigger] rel(s2, g, c) by {
        lemma_rel_tx_update(s0, s2, id, g, c, qe::tx_of(g, x));
    }
}

pub proof fn lemma_tx_of_with(g: qe::Endpoint, x: qt::Sid, t: qe::Tx)
    requires qe::can_send(g.me, x), (x.index as int) < qe::tx_seq(g, qe::kind(g.me, x)).len(),
    ensures qe::tx_of(qe::with_tx(g, x, t), x) == t, qe::with_tx(g, x, t).me == g.me,
{
}

/// The same, for a `?` that changes no view.
pub(super) proof fn lemma_rel_same_forall(s0: StreamsState, g: qe::Endpoint, c: qe::Config)
    requires rel(s0, g, c),
    ensures
        forall|s2: StreamsState| conn_same(s0, s2) && s2.data_sent == s0.data_sent && s2.recv@ == s0.recv@
            && s2.send@ == s0.send@ ==> #[trigger] rel(s2, g, c),
{
    assert forall|s2: StreamsState| conn_same(s0, s2) && s2.data_sent == s0.data_sent && s2.recv@ == s0.recv@
        && s2.send@ == s0.send@ implies #[trigger] rel(s2, g, c) by {
        lemma_rel_views(s0, s2, g, c);
    }
}

/// A receive slot the state holds: its stream has a receive part the spec opened, and the slot reads as that part.
pub(super) proof fn lemma_rel_rx_held(s: StreamsState, g: qe::Endpoint, c: qe::Config, id: StreamId)
    requires rel(s, g, c), s.wf(), s.recv@.contains_key(id),
    ensures
        id.spec_value() < varint_bound(), qe::can_recv(g.me, sid(id)), qe::opened(g, sid(id)),
        (sid(id).index as int) < qe::rx_seq(g, qe::kind(g.me, sid(id))).len(),
        rx_view_ok(s.recv@.get(id), qe::rx_of(g, sid(id)), s.stream_receive_window),
{
    reveal(rel_v);
    broadcast use super::state::lemma_wf_def;
    assert(s.id_ok(id));
    lemma_stream_id_of_fields(id);
    lemma_side_v(s.side, id.spec_initiator());
    lemma_spec_new_fields(id.spec_initiator(), id.spec_dir(), id.spec_index());
    if id.spec_initiator() != s.side {
        assert(id.spec_initiator() == peer_of(s.side)) by { if s.side == Side::Client {} else {} }
    }
    lemma_rel_rx_slot(s, g, c, id);
}

pub proof fn lemma_with_rx_same(g: qe::Endpoint, x: qt::Sid)
    requires qe::can_recv(g.me, x), (x.index as int) < qe::rx_seq(g, qe::kind(g.me, x)).len(),
    ensures qe::with_rx(g, x, qe::rx_of(g, x)) == g,
{
    let i = x.index as int;
    match qe::kind(g.me, x) {
        qe::Kind::LocalBi => { assert(g.rx_lb.update(i, g.rx_lb[i]) =~= g.rx_lb); },
        qe::Kind::RemoteBi => { assert(g.rx_rb.update(i, g.rx_rb[i]) =~= g.rx_rb); },
        qe::Kind::RemoteUni => { assert(g.rx_ru.update(i, g.rx_ru[i]) =~= g.rx_ru); },
        qe::Kind::LocalUni => {},
    }
}

/// Before a `?` whose error leaves the receive slot of `id` reading as its spec part (the slot's part re-opened, or
/// created fresh): every state with those views reads as the same endpoint.
pub(super) proof fn lemma_rel_rx_forall(s0: StreamsState, id: StreamId, g: qe::Endpoint, c: qe::Config)
    requires rel(s0, g, c), s0.wf(), s0.recv@.contains_key(id),
    ensures
        forall|s2: StreamsState| conn_same(s0, s2) && s2.data_sent == s0.data_sent && s2.send@ == s0.send@
            && s2.recv@.contains_key(id) && s2.recv@ == s0.recv@.insert(id, s2.recv@[id])
            && rx_view_ok(s2.recv@.get(id), qe::rx_of(g, sid(id)), s0.stream_receive_window)
            ==> #[trigger] rel(s2, g, c),
{
    lemma_rel_rx_held(s0, g, c, id);
    lemma_rel_counters(s0, g, c);
    let x = sid(id);
    lemma_with_rx_same(g, x);
    lemma_rx_totals(g, x, qe::rx_of(g, x));
    assert forall|s2: StreamsState| conn_same(s0, s2) && s2.data_sent == s0.data_sent && s2.send@ == s0.send@
        && s2.recv@.contains_key(id) && s2.recv@ == s0.recv@.insert(id, s2.recv@[id])
        && rx_view_ok(s2.recv@.get(id), qe::rx_of(g, x), s0.stream_receive_window)
        implies #[trigger] rel(s2, g, c) by {
        lemma_rel_rx_update(s0, s2, id, g, c, qe::rx_of(g, x));
    }
}

/// The spec's endpoint after `SetWindow`.
pub open spec fn window_post(g: qe::Endpoint, w: nat) -> qe::Endpoint {
    qe::Endpoint { window: w, window_hi: qe::max_nat(g.window_hi, w), ..g }
}

/// `set_receive_window`'s update (the window, and the internal limit or the shrink debt) reads as the spec's
/// `SetWindow`.
pub(super) proof fn lemma_rel_window(s0: StreamsState, s1: StreamsState, g: qe::Endpoint, c: qe::Config)
    requires
        rel(s0, g, c),
        s1 == (StreamsState { receive_window: s1.receive_window, local_max_data: s1.local_max_data,
            receive_window_shrink_debt: s1.receive_window_shrink_debt, ..s0 }),
        s1.local_max_data <= s1.receive_window + qe::consumed_total(g) + s1.receive_window_shrink_debt,
        s1.receive_window + s1.receive_window_shrink_debt <= qe::max_nat(g.window_hi, s1.receive_window as nat),
    ensures rel(s1, window_post(g, s1.receive_window as nat), c),
{
    reveal(rel_v);
}

/// The spec's receive part after `Stop`: stopped, everything received so far consumed.
pub open spec fn stop_rx(r: qe::Rx) -> qe::Rx {
    qe::Rx { stopped: true, consumed: qe::max_nat(r.consumed, qe::extent(r)), ..r }
}

/// `Recv::stop` (`rs0` to `rs1`) reads as the spec's `Stop` (`stop_rx`). The credit it returns is what `Stop` adds to
/// the consumed bytes, and the part can then be freed exactly when its final size is known.
pub(super) proof fn lemma_stop_part(rs0: Recv, rs1: Recv, r: qe::Rx)
    requires
        recv_ok(rs0, r), rs0.wf(), !rs0.stopped, rs1.stopped,
        rs1.state == rs0.state, rs1.end == rs0.end, rs1.sent_max_stream_data == rs0.sent_max_stream_data,
    ensures
        recv_ok(rs1, stop_rx(r)),
        stop_rx(r).consumed == qe::extent(r), qe::extent(stop_rx(r)) == qe::extent(r), !r.stopped, !r.freed,
        stop_rx(r).consumed - r.consumed == (if rs0.state is ResetRecvd { 0 } else {
            rs0.end - asm_read(&rs0.assembler) }),
        (rs1.state != RecvState::Recv { size: None }) == (r.final_size is Some),
{
    broadcast use crate::ports::quinn::connection::assembler::lemma_asm_read_le_end;
}

/// The spec's `Stop` on `x`'s receive part, then (when its final size is known) its `Free`.
pub proof fn lemma_stop_steps(c: qe::Config, g: qe::Endpoint, x: qt::Sid)
    requires
        g.closed is None, qe::can_recv(g.me, x), qe::opened(g, x),
        (x.index as int) < qe::rx_seq(g, qe::kind(g.me, x)).len(),
        !qe::rx_of(g, x).freed, !qe::rx_of(g, x).stopped,
    ensures ({
        let r1 = stop_rx(qe::rx_of(g, x));
        let g1 = qe::with_rx(g, x, r1);
        let rf = qe::Rx { freed: true, ..r1 };
        &&& qe::endpoint_step(c, g, g1, None, None, qe::Step::Stop { id: x })
        &&& qe::with_rx(g1, x, rf) == qe::with_rx(g, x, rf)
        &&& (r1.final_size is Some && r1.consumed == qe::extent(r1)
            ==> qe::endpoint_step(c, g1, qe::with_rx(g, x, rf), None, None, qe::Step::Free { id: x }))
    }),
{
    let r1 = stop_rx(qe::rx_of(g, x));
    lemma_with_rx_twice(g, x, r1, qe::Rx { freed: true, ..r1 });
}

/// Every send part has sent no more than was written (`rel` and the parts' invariants).
pub(super) open spec fn sent_le_out(g: qe::Endpoint) -> bool {
    &&& forall|i: int| 0 <= i < g.tx_lb.len() ==> (#[trigger] g.tx_lb[i]).sent_hw <= g.tx_lb[i].out.len()
    &&& forall|i: int| 0 <= i < g.tx_lu.len() ==> (#[trigger] g.tx_lu[i]).sent_hw <= g.tx_lu[i].out.len()
    &&& forall|i: int| 0 <= i < g.tx_rb.len() ==> (#[trigger] g.tx_rb[i]).sent_hw <= g.tx_rb[i].out.len()
}

pub(super) proof fn lemma_send_part_le(b: Send, t: qe::Tx)
    requires send_ok(b, t), b.wf(),
    ensures t.sent_hw <= t.out.len(), t.out.len() <= t.peer_credit,
{
    b.pending.lemma_wf_bounds();
}

pub(super) proof fn lemma_sent_le_out(s: StreamsState, g: qe::Endpoint, c: qe::Config)
    requires rel(s, g, c), s.wf(),
    ensures sent_le_out(g),
{
    reveal(rel_v);
    broadcast use super::state::lemma_wf_def;
    let me = s.side;
    let peer = peer_of(s.side);
    assert forall|i: int| 0 <= i < g.tx_lb.len() implies (#[trigger] g.tx_lb[i]).sent_hw <= g.tx_lb[i].out.len() by {
        let id = StreamId::spec_new(me, Dir::Bi, i as u64);
        if s.send@.contains_key(id) && s.send@[id] is Some { lemma_send_part_le(*s.send@[id]->0, g.tx_lb[i]); }
    }
    assert forall|i: int| 0 <= i < g.tx_lu.len() implies (#[trigger] g.tx_lu[i]).sent_hw <= g.tx_lu[i].out.len() by {
        let id = StreamId::spec_new(me, Dir::Uni, i as u64);
        if s.send@.contains_key(id) && s.send@[id] is Some { lemma_send_part_le(*s.send@[id]->0, g.tx_lu[i]); }
    }
    assert forall|i: int| 0 <= i < g.tx_rb.len() implies (#[trigger] g.tx_rb[i]).sent_hw <= g.tx_rb[i].out.len() by {
        let id = StreamId::spec_new(peer, Dir::Bi, i as u64);
        if s.send@.contains_key(id) && s.send@[id] is Some { lemma_send_part_le(*s.send@[id]->0, g.tx_rb[i]); }
    }
}

/// A sequence of send parts each of which sent no more than it wrote sent no more in all.
pub(super) proof fn lemma_sum_sent_le(q: Seq<qe::Tx>)
    requires forall|i: int| 0 <= i < q.len() ==> (#[trigger] q[i]).sent_hw <= q[i].out.len(),
    ensures qe::sum_sent(q) <= crate::protocol::Quic::sums::sum_of(q, f_out()),
{
    crate::protocol::Quic::sums::lemma_sum_le(q, qe::f_sent(), f_out());
}

/// The code's reset of `id`'s send part (`t` its spec part, not reset; `b` the code's part) is the spec's `Reset` with
/// the bytes written as the final size.
pub(super) proof fn lemma_reset_step(s: StreamsState, g: qe::Endpoint, c: qe::Config, id: StreamId, b: Send)
    requires
        rel(s, g, c), s.wf(), g.closed is None, s.send@.contains_key(id),
        send_ok(b, qe::tx_of(g, sid(id))), b.wf(), b.state != SendState::ResetSent,
    ensures ({
        let x = sid(id);
        let t = qe::tx_of(g, x);
        let fs = t.out.len();
        qe::endpoint_step(c, g, qe::with_tx(g, x, qe::Tx { reset: Some(fs), sent_hw: fs, ..t }), None, None,
            qe::Step::Reset { id: x, final_size: fs })
    }),
{
    let x = sid(id);
    let t = qe::tx_of(g, x);
    let fs = t.out.len();
    let t2 = qe::Tx { reset: Some(fs), sent_hw: fs, ..t };
    lemma_rel_tx_held(s, g, c, id);
    lemma_send_part_le(b, t);
    lemma_sent_le_out(s, g, c);
    lemma_rel_counters(s, g, c);
    reveal(rel_v);
    broadcast use super::state::lemma_wf_def;
    assert(s.data_sent <= s.max_data);
    let i = x.index as int;
    match qe::kind(g.me, x) {
        qe::Kind::LocalBi => {
            crate::protocol::Quic::sums::lemma_sum_update(g.tx_lb, qe::f_sent(), i, t2);
            lemma_sum_sent_le(g.tx_lu); lemma_sum_sent_le(g.tx_rb);
            assert forall|j: int| 0 <= j < g.tx_lb.update(i, t2).len()
                implies (#[trigger] g.tx_lb.update(i, t2)[j]).sent_hw <= g.tx_lb.update(i, t2)[j].out.len() by {}
            lemma_sum_sent_le(g.tx_lb.update(i, t2));
            crate::protocol::Quic::sums::lemma_sum_update(g.tx_lb, f_out(), i, t2);
        },
        qe::Kind::LocalUni => {
            crate::protocol::Quic::sums::lemma_sum_update(g.tx_lu, qe::f_sent(), i, t2);
            lemma_sum_sent_le(g.tx_lb); lemma_sum_sent_le(g.tx_rb);
            assert forall|j: int| 0 <= j < g.tx_lu.update(i, t2).len()
                implies (#[trigger] g.tx_lu.update(i, t2)[j]).sent_hw <= g.tx_lu.update(i, t2)[j].out.len() by {}
            lemma_sum_sent_le(g.tx_lu.update(i, t2));
            crate::protocol::Quic::sums::lemma_sum_update(g.tx_lu, f_out(), i, t2);
        },
        qe::Kind::RemoteBi => {
            crate::protocol::Quic::sums::lemma_sum_update(g.tx_rb, qe::f_sent(), i, t2);
            lemma_sum_sent_le(g.tx_lb); lemma_sum_sent_le(g.tx_lu);
            assert forall|j: int| 0 <= j < g.tx_rb.update(i, t2).len()
                implies (#[trigger] g.tx_rb.update(i, t2)[j]).sent_hw <= g.tx_rb.update(i, t2)[j].out.len() by {}
            lemma_sum_sent_le(g.tx_rb.update(i, t2));
            crate::protocol::Quic::sums::lemma_sum_update(g.tx_rb, f_out(), i, t2);
        },
        qe::Kind::RemoteUni => {},
    }
}

// ---- emission (Q3-5)

/// [D20] A queued RESET_STREAM's stream is reset in the spec; a queued STOP_SENDING's stream is stopped (both
/// monotone: the core queues them after its `Reset`/`Stop` step).
pub open spec fn reset_queued(g: qe::Endpoint, id: StreamId) -> bool {
    let x = sid(id);
    qe::can_send(g.me, x) && qe::opened(g, x) && qe::tx_of(g, x).reset is Some
}

pub open spec fn stop_queued(g: qe::Endpoint, id: StreamId) -> bool {
    let x = sid(id);
    qe::can_recv(g.me, x) && qe::opened(g, x) && qe::rx_of(g, x).stopped
}

/// [D20, premise on the host] The host's emission queues hold only frames the core queued or wrote.
pub(in crate::ports::quinn::connection) open spec fn queued_ok(g: qe::Endpoint, pending: &Retransmits) -> bool {
    &&& forall|j: int| 0 <= j < pending.reset_stream@.len() ==> reset_queued(g, (#[trigger] pending.reset_stream@[j]).0)
    &&& forall|j: int| 0 <= j < pending.stop_sending@.len() ==> stop_queued(g, (#[trigger] pending.stop_sending@[j]).id)
}

/// A frame written: the spec's `Emit`.
pub open spec fn emit_rec(f: qt::Frame, post: qe::Endpoint) -> ql::Rec {
    ql::Rec { step: qe::Step::Emit, recv: None, sent: Some(f), post }
}

pub proof fn lemma_log_emit(g0: qe::Endpoint, c: qe::Config, log: Seq<ql::Entry>, g: qe::Endpoint, f: qt::Frame,
    post: qe::Endpoint)
    requires coupled_ghost(true, g0, c, log, g), qe::endpoint_step(c, g, post, None, Some(f), qe::Step::Emit),
    ensures coupled_ghost(true, g0, c, log + ql::rec_entries(emit_rec(f, post)), post),
{
    reveal(coupled_ghost);
    ql::lemma_push(c, g0, log, emit_rec(f, post));
}

/// RESET_STREAM for a queued stream whose send part the state holds: the spec's `Emit(ResetStream)`, with the bytes
/// written as the final size.
pub(super) proof fn lemma_emit_reset(s: StreamsState, g: qe::Endpoint, c: qe::Config, id: StreamId)
    requires rel(s, g, c), s.wf(), g.closed is None, s.send@.get(id) matches Some(Some(_)), reset_queued(g, id),
    ensures qe::endpoint_step(c, g, g, None,
        Some(qt::Frame::ResetStream { id: sid(id), final_size: s.send@[id]->0.pending.spec_offset() as nat }),
        qe::Step::Emit),
{
    lemma_rel_tx_held(s, g, c, id);
}

/// MAX_DATA written: the advertised limit becomes the larger of the two.
pub(super) proof fn lemma_rel_max_data_sent(s0: StreamsState, s1: StreamsState, g: qe::Endpoint, c: qe::Config,
    m: nat)
    requires
        rel(s0, g, c), s1 == (StreamsState { sent_max_data: s1.sent_max_data, ..s0 }),
        vi(s1.sent_max_data) as nat == qe::max_nat(vi(s0.sent_max_data) as nat, m),
    ensures rel(s1, qe::Endpoint { max_data: qe::max_nat(g.max_data, m), ..g }, c),
{
    reveal(rel_v);
}

/// MAX_STREAMS written for `d`: the advertised limit becomes the internal one (never below it).
pub(super) proof fn lemma_rel_max_streams_sent(s0: StreamsState, s1: StreamsState, g: qe::Endpoint, c: qe::Config,
    d: Dir)
    requires
        rel(s0, g, c), s1 == (StreamsState { sent_max_remote: s1.sent_max_remote, ..s0 }),
        s0.sent_max_remote[d as int] <= s0.max_remote[d as int],
        s1.sent_max_remote[d as int] == s0.max_remote[d as int],
        s1.sent_max_remote[1 - d as int] == s0.sent_max_remote[1 - d as int],
    ensures rel(s1, qe::Endpoint { remote_limit: g.remote_limit.set(dir_v(d),
        qe::max_nat(g.remote_limit.get(dir_v(d)), s0.max_remote[d as int] as nat)), ..g }, c),
{
    reveal(rel_v);
    let g1 = qe::Endpoint { remote_limit: g.remote_limit.set(dir_v(d),
        qe::max_nat(g.remote_limit.get(dir_v(d)), s0.max_remote[d as int] as nat)), ..g };
    assert(g1.remote_limit == (qt::DirPair { bi: s1.sent_max_remote[0] as nat, uni: s1.sent_max_remote[1] as nat }))
        by { if d == Dir::Bi {} else {} }
}

/// The spec's STREAM frame for the range `start..end` of `id`'s send part: its data the spec's bytes at those offsets
/// (that `buf` holds the same bytes is Q3b), FIN as the code sets it.
pub open spec fn stream_frame(g: qe::Endpoint, id: StreamId, start: u64, end: u64, fin: bool) -> qt::Frame {
    let x = sid(id);
    qt::Frame::Stream { id: x, off: start as nat, data: qe::tx_of(g, x).out.subrange(start as int, end as int), fin }
}

/// A send part after sending up to `end`.
pub open spec fn sent_tx(t: qe::Tx, end: u64) -> qe::Tx {
    qe::Tx { sent_hw: qe::max_nat(t.sent_hw, end as nat), ..t }
}

/// A STREAM frame for a range of a held send part that is not reset, FIN only at the end of a finished stream: the
/// spec's `Emit(Stream)`. Its credit guards are the code's invariants (what was written lies within the peer's
/// stream credit, and `data_sent`, the bytes written, within its connection credit).
pub(super) proof fn lemma_emit_stream(s: StreamsState, g: qe::Endpoint, c: qe::Config, id: StreamId, start: u64,
    end: u64, fin: bool)
    requires
        rel(s, g, c), s.wf(), g.closed is None, s.send@.get(id) matches Some(Some(_)),
        s.send@[id]->0.wf(), s.send@[id]->0.state != SendState::ResetSent,
        start <= end, end <= s.send@[id]->0.pending.spec_offset(),
        fin ==> end == s.send@[id]->0.pending.spec_offset() && s.send@[id]->0.state is DataSent,
    ensures
        qe::endpoint_step(c, g, qe::with_tx(g, sid(id), sent_tx(qe::tx_of(g, sid(id)), end)), None,
            Some(stream_frame(g, id, start, end, fin)), qe::Step::Emit),
{
    let x = sid(id);
    let t = qe::tx_of(g, x);
    let b = *s.send@[id]->0;
    let t2 = sent_tx(t, end);
    lemma_rel_tx_held(s, g, c, id);
    lemma_send_part_le(b, t);
    lemma_sent_le_out(s, g, c);
    lemma_rel_counters(s, g, c);
    reveal(rel_v);
    broadcast use super::state::lemma_wf_def;
    assert(s.data_sent <= s.max_data);
    assert(qt::frame_end(start as nat, t.out.subrange(start as int, end as int)) == end as nat);
    let i = x.index as int;
    match qe::kind(g.me, x) {
        qe::Kind::LocalBi => {
            crate::protocol::Quic::sums::lemma_sum_update(g.tx_lb, qe::f_sent(), i, t2);
            lemma_sum_sent_le(g.tx_lu); lemma_sum_sent_le(g.tx_rb);
            assert forall|j: int| 0 <= j < g.tx_lb.update(i, t2).len()
                implies (#[trigger] g.tx_lb.update(i, t2)[j]).sent_hw <= g.tx_lb.update(i, t2)[j].out.len() by {}
            lemma_sum_sent_le(g.tx_lb.update(i, t2));
            crate::protocol::Quic::sums::lemma_sum_update(g.tx_lb, f_out(), i, t2);
        },
        qe::Kind::LocalUni => {
            crate::protocol::Quic::sums::lemma_sum_update(g.tx_lu, qe::f_sent(), i, t2);
            lemma_sum_sent_le(g.tx_lb); lemma_sum_sent_le(g.tx_rb);
            assert forall|j: int| 0 <= j < g.tx_lu.update(i, t2).len()
                implies (#[trigger] g.tx_lu.update(i, t2)[j]).sent_hw <= g.tx_lu.update(i, t2)[j].out.len() by {}
            lemma_sum_sent_le(g.tx_lu.update(i, t2));
            crate::protocol::Quic::sums::lemma_sum_update(g.tx_lu, f_out(), i, t2);
        },
        qe::Kind::RemoteBi => {
            crate::protocol::Quic::sums::lemma_sum_update(g.tx_rb, qe::f_sent(), i, t2);
            lemma_sum_sent_le(g.tx_lb); lemma_sum_sent_le(g.tx_lu);
            assert forall|j: int| 0 <= j < g.tx_rb.update(i, t2).len()
                implies (#[trigger] g.tx_rb.update(i, t2)[j]).sent_hw <= g.tx_rb.update(i, t2)[j].out.len() by {}
            lemma_sum_sent_le(g.tx_rb.update(i, t2));
            crate::protocol::Quic::sums::lemma_sum_update(g.tx_rb, f_out(), i, t2);
        },
        qe::Kind::RemoteUni => {},
    }
}

// ---- IOMatch for emission (Q3-7): the bytes written are the encodings of the frames logged

/// `w` is the encoding (the codec's, trusted support) of a frame the code built whose spec view is `f`.
pub(crate) open spec fn wire_of(f: qt::Frame, w: Seq<u8>) -> bool {
    match f {
        qt::Frame::ResetStream { id, final_size } => exists|rs: crate::ports::quinn::frame::ResetStream|
            #[trigger] crate::ports::quinn::support_specs::reset_enc(rs) == w && sid(rs.spec_id()) == id
            && vi(rs.spec_final_offset()) as nat == final_size,
        qt::Frame::StopSending { id } => exists|ss: crate::ports::quinn::frame::StopSending|
            #[trigger] crate::ports::quinn::support_specs::stop_enc(ss) == w
            && sid(crate::ports::quinn::support_specs::stop_id(ss)) == id,
        qt::Frame::MaxData { max } =>
            w == crate::ports::quinn::support_specs::var_enc(0x10) + crate::ports::quinn::support_specs::var_enc(max as u64),
        qt::Frame::MaxStreamData { id, max } => exists|i: StreamId| #[trigger] sid(i) == id
            && w == crate::ports::quinn::support_specs::var_enc(0x11) + crate::ports::quinn::support_specs::var_enc(
                i.spec_value()) + crate::ports::quinn::support_specs::var_enc(max as u64),
        qt::Frame::MaxStreams { dir, max } =>
            w == crate::ports::quinn::support_specs::var_enc(if dir == qt::Dir::Bi { 0x12 } else { 0x13 })
                + crate::ports::quinn::support_specs::var_enc(max as u64),
        qt::Frame::Stream { id, off, data, fin } => exists|m: crate::ports::quinn::frame::StreamMeta, len: bool|
            #[trigger] crate::ports::quinn::support_specs::meta_enc(m, len) + data == w
            && sid(crate::ports::quinn::support_specs::meta_id(m)) == id
            && crate::ports::quinn::support_specs::meta_start(m) == off
            && crate::ports::quinn::support_specs::meta_end(m) == off + data.len()
            && crate::ports::quinn::support_specs::meta_fin(m) == fin,
    }
}

/// The frames written, and their bytes concatenated.
pub open spec fn wframes(ws: Seq<(qt::Frame, Seq<u8>)>) -> Seq<qt::Frame> {
    ws.map_values(|p: (qt::Frame, Seq<u8>)| p.0)
}

pub open spec fn wcat(ws: Seq<(qt::Frame, Seq<u8>)>) -> Seq<u8>
    decreases ws.len(),
{
    if ws.len() == 0 { Seq::empty() } else { wcat(ws.drop_last()) + ws.last().1 }
}

pub(crate) open spec fn wires_ok(ws: Seq<(qt::Frame, Seq<u8>)>) -> bool {
    forall|i: int| 0 <= i < ws.len() ==> wire_of(#[trigger] ws[i].0, ws[i].1)
}

/// One more frame written.
pub(crate) proof fn lemma_ws_push(ws: Seq<(qt::Frame, Seq<u8>)>, f: qt::Frame, w: Seq<u8>)
    requires wires_ok(ws), wire_of(f, w),
    ensures
        wires_ok(ws.push((f, w))), wcat(ws.push((f, w))) == wcat(ws) + w,
        wframes(ws.push((f, w))) == wframes(ws) + seq![f],
{
    let ws2 = ws.push((f, w));
    assert(ws2.drop_last() =~= ws);
    assert forall|i: int| 0 <= i < ws2.len() implies wire_of(#[trigger] ws2[i].0, ws2[i].1) by {
        if i < ws.len() { assert(ws2[i] == ws[i]); }
    }
    assert(wframes(ws2) =~= wframes(ws) + seq![f]);
}

pub(crate) proof fn lemma_ws_empty()
    ensures wires_ok(Seq::<(qt::Frame, Seq<u8>)>::empty()), wcat(Seq::<(qt::Frame, Seq<u8>)>::empty()) == Seq::<u8>::empty(),
        wframes(Seq::<(qt::Frame, Seq<u8>)>::empty()) == Seq::<qt::Frame>::empty(),
{
    assert(wframes(Seq::<(qt::Frame, Seq<u8>)>::empty()) =~= Seq::<qt::Frame>::empty());
}

/// One frame written: the bytes the buffer gained after `bb` (the buffer's bytes before) are its encoding.
pub(crate) proof fn lemma_ws_step(b0: Seq<u8>, ws: Seq<(qt::Frame, Seq<u8>)>, bb: Seq<u8>, b1: Seq<u8>, f: qt::Frame)
    requires
        bb == b0 + wcat(ws), wires_ok(ws), b1.len() >= bb.len(), b1.subrange(0, bb.len() as int) == bb,
        wire_of(f, b1.subrange(bb.len() as int, b1.len() as int)),
    ensures ({
        let ws2 = ws.push((f, b1.subrange(bb.len() as int, b1.len() as int)));
        &&& b1 == b0 + wcat(ws2) && wires_ok(ws2) && wframes(ws2) == wframes(ws) + seq![f]
    }),
{
    let w = b1.subrange(bb.len() as int, b1.len() as int);
    lemma_ws_push(ws, f, w);
    assert(b1 =~= bb + w);
}

/// Bytes appended keep a prefix a prefix.
pub(crate) proof fn lemma_prefix_extend(p: Seq<u8>, a: Seq<u8>, b: Seq<u8>)
    requires p.is_prefix_of(a), b.len() >= a.len(), b.subrange(0, a.len() as int) == a,
    ensures p.is_prefix_of(b),
{
    assert(b.subrange(0, p.len() as int) =~= a.subrange(0, p.len() as int));
}

} // verus!
