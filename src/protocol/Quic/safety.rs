//! [Q0] The stream layer's safety properties (docs/ghost-log/quinn/roadmap.md §3) from one inductive invariant of
//! `endpoint_step`. Phase 1 proved P1 (stream limit), P2 (receive credit), P4 (send credit) and P5 (final size, one
//! state). [Q4] P3 (credit returned once) and P5's transition form are proved here (spec.md §4); P6 (delivery) needs
//! the peer and is proved on the two-endpoint model (`delivery.rs`), from `kept` below.
use vstd::prelude::*;
use super::types::*;
use super::sums::*;
use super::bytes::*;
use super::endpoint::*;

verus! {

/// A receive part's flow control: within its credit (P2), and at most its final size (P5).
pub open spec fn flow_ok(r: Rx) -> bool {
    &&& r.hw <= r.credit
    &&& match r.final_size {
        Some(f) => r.hw <= f && f <= r.credit,
        None => true,
    }
}

/// [Q4] P3, per stream: the bytes counted as consumed are the offsets delivered, each once, until the stream is
/// stopped or reset; from then on its extent (every byte up to it is discarded). Never more than the extent.
pub open spec fn consumed_ok(r: Rx) -> bool {
    &&& r.consumed <= extent(r)
    &&& r.reset ==> r.final_size.is_some()
    &&& (r.stopped || r.reset) ==> r.consumed == extent(r)
    &&& !(r.stopped || r.reset) ==> r.delivered.finite() && r.consumed == r.delivered.len()
}

/// [Q4] What was received lies below the largest offset received, what was delivered was received (P6), and an
/// ordered read delivered every offset below `read`.
pub open spec fn stored_ok(r: Rx) -> bool {
    &&& forall|k: nat| #[trigger] r.data.contains_key(k) ==> k < r.hw
    &&& forall|k: nat| #[trigger] r.delivered.contains(k) ==> r.data.contains_key(k)
    &&& forall|k: nat| k < r.read ==> #[trigger] r.delivered.contains(k)
}

/// A receive part: its flow control (P2, P5), what it consumed (P3) and what it stored and delivered (P6).
pub open spec fn rx_ok(r: Rx) -> bool {
    &&& flow_ok(r)
    &&& consumed_ok(r)
    &&& stored_ok(r)
}

/// A send part: within the peer's credit and what was written (P4).
pub open spec fn tx_ok(t: Tx) -> bool {
    &&& t.sent_hw <= t.peer_credit
    &&& t.sent_hw <= t.out.len()
}

pub open spec fn all_rx_ok(q: Seq<Rx>) -> bool {
    forall|i: int| 0 <= i < q.len() ==> rx_ok(#[trigger] q[i])
}

pub open spec fn all_tx_ok(q: Seq<Tx>) -> bool {
    forall|i: int| 0 <= i < q.len() ==> tx_ok(#[trigger] q[i])
}

pub open spec fn inv(s: Endpoint) -> bool {
    // the bidirectional streams have both parts
    &&& s.rx_lb.len() == s.tx_lb.len()
    &&& s.rx_rb.len() == s.tx_rb.len()
    &&& all_rx_ok(s.rx_lb) && all_rx_ok(s.rx_rb) && all_rx_ok(s.rx_ru)
    &&& all_tx_ok(s.tx_lb) && all_tx_ok(s.tx_lu) && all_tx_ok(s.tx_rb)
    // P1: the peer opened no more streams than we allowed, nor we more than it allowed (§4.6)
    &&& s.rx_rb.len() <= s.remote_limit.bi && s.rx_ru.len() <= s.remote_limit.uni
    &&& s.tx_lb.len() <= s.local_limit.bi && s.tx_lu.len() <= s.local_limit.uni
    // P2 (connection): the bytes received stay within the MAX_DATA we advertised (§4.1)
    &&& recv_total(s) <= s.max_data
    // P4 (connection): the bytes sent stay within the peer's MAX_DATA (§4.1)
    &&& sent_total(s) <= s.peer_max_data
    // [Q4] P3 (connection): MAX_DATA stays within the largest window configured beyond the bytes consumed (§4.2)
    &&& s.window <= s.window_hi
    &&& s.max_data <= s.window_hi + consumed_total(s)
}

// ---- the properties, as statements about one state

/// P1: peer-initiated streams opened ≤ the MAX_STREAMS we advertised, per directionality.
pub open spec fn p1_stream_limit(s: Endpoint) -> bool {
    remote_opened(s, Dir::Bi) <= s.remote_limit.bi && remote_opened(s, Dir::Uni) <= s.remote_limit.uni
}

/// P2: per stream, the largest offset received (or the final size) ≤ its MAX_STREAM_DATA; in sum ≤ MAX_DATA.
pub open spec fn p2_receive_credit(s: Endpoint) -> bool {
    &&& forall|id: Sid| can_recv(s.me, id) && opened(s, id) ==> extent(#[trigger] rx_of(s, id)) <= rx_of(s, id).credit
    &&& recv_total(s) <= s.max_data
}

/// [Q4] P3: the MAX_DATA we advertised ≤ the largest window configured + the bytes consumed, and each byte is consumed
/// once: per stream, the bytes consumed ≤ its extent, so in sum ≤ the bytes received (§4.1, §4.2, §4.5).
pub open spec fn p3_credit_once(s: Endpoint) -> bool {
    &&& s.max_data <= s.window_hi + consumed_total(s)
    &&& consumed_total(s) <= recv_total(s)
    &&& forall|id: Sid| can_recv(s.me, id) && opened(s, id) ==> (#[trigger] rx_of(s, id)).consumed <= extent(rx_of(s, id))
}

/// P4: per stream, bytes sent ≤ the peer's MAX_STREAM_DATA; in sum ≤ the peer's MAX_DATA.
pub open spec fn p4_send_credit(s: Endpoint) -> bool {
    &&& forall|id: Sid| can_send(s.me, id) && opened(s, id) ==> (#[trigger] tx_of(s, id)).sent_hw <= tx_of(s, id).peer_credit
    &&& sent_total(s) <= s.peer_max_data
}

/// P5 (one state): no byte at or past a known final size was received.
pub open spec fn p5_final_size(s: Endpoint) -> bool {
    forall|id: Sid| can_recv(s.me, id) && opened(s, id) ==> match (#[trigger] rx_of(s, id)).final_size {
        Some(f) => rx_of(s, id).hw <= f,
        None => true,
    }
}

/// [Q4] P5 (transition): once a stream's final size is known, no step changes it (§4.5).
pub open spec fn p5_final_size_kept(s: Endpoint, s2: Endpoint) -> bool {
    forall|id: Sid| can_recv(s.me, id) && opened(s, id) && (#[trigger] rx_of(s, id)).final_size.is_some()
        ==> opened(s2, id) && rx_of(s2, id).final_size == rx_of(s, id).final_size
}

// ---- the initial state

pub proof fn lemma_init(me: Side, local_limit: DirPair, remote_limit: DirPair, window: nat, peer_max_data: nat)
    ensures inv(init_endpoint(me, local_limit, remote_limit, window, peer_max_data)),
{
}

// ---- helper lemmas: one stream changes

pub proof fn lemma_kind_rx(me: Side, id: Sid)
    requires can_recv(me, id),
    ensures kind(me, id) != Kind::LocalUni,
{
}

pub proof fn lemma_kind_tx(me: Side, id: Sid)
    requires can_send(me, id),
    ensures kind(me, id) != Kind::RemoteUni,
{
}

/// The index of an opened stream is inside its sequences.
pub proof fn lemma_opened_index(s: Endpoint, id: Sid)
    requires inv(s), opened(s, id),
    ensures
        can_recv(s.me, id) ==> 0 <= id.index < rx_seq(s, kind(s.me, id)).len(),
        can_send(s.me, id) ==> 0 <= id.index < tx_seq(s, kind(s.me, id)).len(),
{
}

/// Replacing an opened stream's receive part: the totals move by the difference of extents, the rest stays.
proof fn lemma_with_rx(s: Endpoint, id: Sid, r: Rx)
    requires inv(s), can_recv(s.me, id), opened(s, id), rx_ok(r),
    ensures
        ({
            let s2 = with_rx(s, id, r);
            &&& s2.rx_lb.len() == s.rx_lb.len() && s2.rx_rb.len() == s.rx_rb.len() && s2.rx_ru.len() == s.rx_ru.len()
            &&& s2.tx_lb == s.tx_lb && s2.tx_lu == s.tx_lu && s2.tx_rb == s.tx_rb
            &&& s2.me == s.me && s2.local_limit == s.local_limit && s2.remote_limit == s.remote_limit
            &&& s2.max_data == s.max_data && s2.peer_max_data == s.peer_max_data
            &&& s2.window == s.window && s2.window_hi == s.window_hi && s2.closed == s.closed
            &&& all_rx_ok(s2.rx_lb) && all_rx_ok(s2.rx_rb) && all_rx_ok(s2.rx_ru)
            &&& recv_total(s2) + extent(rx_of(s, id)) == recv_total(s) + extent(r)
            &&& consumed_total(s2) + rx_of(s, id).consumed == consumed_total(s) + r.consumed
            &&& sent_total(s2) == sent_total(s)
            &&& rx_of(s2, id) == r
        }),
{
    lemma_kind_rx(s.me, id);
    lemma_opened_index(s, id);
    let i = id.index as int;
    match kind(s.me, id) {
        Kind::LocalBi => {
            lemma_sum_update(s.rx_lb, f_extent(), i, r);
            lemma_sum_update(s.rx_lb, f_consumed(), i, r);
            assert(all_rx_ok(s.rx_lb.update(i, r)));
        },
        Kind::RemoteBi => {
            lemma_sum_update(s.rx_rb, f_extent(), i, r);
            lemma_sum_update(s.rx_rb, f_consumed(), i, r);
            assert(all_rx_ok(s.rx_rb.update(i, r)));
        },
        Kind::RemoteUni => {
            lemma_sum_update(s.rx_ru, f_extent(), i, r);
            lemma_sum_update(s.rx_ru, f_consumed(), i, r);
            assert(all_rx_ok(s.rx_ru.update(i, r)));
        },
        Kind::LocalUni => {},
    }
}

/// Replacing an opened stream's send part: the sent total moves by the difference of `sent_hw`.
proof fn lemma_with_tx(s: Endpoint, id: Sid, t: Tx)
    requires inv(s), can_send(s.me, id), opened(s, id), tx_ok(t),
    ensures
        ({
            let s2 = with_tx(s, id, t);
            &&& s2.tx_lb.len() == s.tx_lb.len() && s2.tx_lu.len() == s.tx_lu.len() && s2.tx_rb.len() == s.tx_rb.len()
            &&& s2.rx_lb == s.rx_lb && s2.rx_rb == s.rx_rb && s2.rx_ru == s.rx_ru
            &&& s2.me == s.me && s2.local_limit == s.local_limit && s2.remote_limit == s.remote_limit
            &&& s2.max_data == s.max_data && s2.peer_max_data == s.peer_max_data
            &&& s2.window == s.window && s2.window_hi == s.window_hi && s2.closed == s.closed
            &&& all_tx_ok(s2.tx_lb) && all_tx_ok(s2.tx_lu) && all_tx_ok(s2.tx_rb)
            &&& sent_total(s2) + tx_of(s, id).sent_hw == sent_total(s) + t.sent_hw
            &&& recv_total(s2) == recv_total(s)
            &&& consumed_total(s2) == consumed_total(s)
            &&& tx_of(s2, id) == t
        }),
{
    lemma_kind_tx(s.me, id);
    lemma_opened_index(s, id);
    let i = id.index as int;
    match kind(s.me, id) {
        Kind::LocalBi => {
            lemma_sum_update(s.tx_lb, f_sent(), i, t);
            assert(all_tx_ok(s.tx_lb.update(i, t)));
        },
        Kind::LocalUni => {
            lemma_sum_update(s.tx_lu, f_sent(), i, t);
            assert(all_tx_ok(s.tx_lu.update(i, t)));
        },
        Kind::RemoteBi => {
            lemma_sum_update(s.tx_rb, f_sent(), i, t);
            assert(all_tx_ok(s.tx_rb.update(i, t)));
        },
        Kind::RemoteUni => {},
    }
}

/// The peer's implicit opening, when the stream is within the limit we advertised: the invariant holds, the totals
/// stay, and the stream is now open.
pub proof fn lemma_open_remote(c: Config, s: Endpoint, id: Sid)
    requires inv(s), id.initiator != s.me ==> id.index < s.remote_limit.get(id.dir),
    ensures
        ({
            let s1 = open_remote(c, s, id);
            &&& inv(s1)
            &&& s1.me == s.me && s1.local_limit == s.local_limit && s1.remote_limit == s.remote_limit
            &&& s1.max_data == s.max_data && s1.peer_max_data == s.peer_max_data
            &&& s1.window == s.window && s1.window_hi == s.window_hi && s1.closed == s.closed
            &&& recv_total(s1) == recv_total(s) && sent_total(s1) == sent_total(s)
            &&& consumed_total(s1) == consumed_total(s)
            &&& id.initiator != s.me ==> opened(s1, id)
            &&& forall|j: Sid| opened(s, j) ==> opened(s1, j) && (can_recv(s.me, j) ==> #[trigger] rx_of(s1, j) == rx_of(s, j))
                && (can_send(s.me, j) ==> tx_of(s1, j) == tx_of(s, j))
        }),
{
    if id.initiator == s.me || id.index < remote_opened(s, id.dir) {
    } else {
        let k = (id.index + 1 - remote_opened(s, id.dir)) as nat;
        match id.dir {
            Dir::Bi => {
                let nr = Seq::new(k, |i: int| fresh_rx(c.rx_init_remote_bi));
                let nt = Seq::new(k, |i: int| fresh_tx(c.tx_init_remote_bi));
                lemma_sum_append_zero(s.rx_rb, f_extent(), nr);
                lemma_sum_append_zero(s.rx_rb, f_consumed(), nr);
                lemma_sum_append_zero(s.tx_rb, f_sent(), nt);
                assert(all_rx_ok(s.rx_rb + nr));
                assert(all_tx_ok(s.tx_rb + nt));
            },
            Dir::Uni => {
                let nr = Seq::new(k, |i: int| fresh_rx(c.rx_init_remote_uni));
                lemma_sum_append_zero(s.rx_ru, f_extent(), nr);
                lemma_sum_append_zero(s.rx_ru, f_consumed(), nr);
                assert(all_rx_ok(s.rx_ru + nr));
            },
        }
    }
}


// ---- the steps preserve the invariant

/// Closing changes nothing but `closed`.
proof fn lemma_close(s: Endpoint, e: Error)
    requires inv(s),
    ensures inv(close(s, e)),
{
    assert(recv_total(close(s, e)) == recv_total(s));
    assert(sent_total(close(s, e)) == sent_total(s));
    assert(consumed_total(close(s, e)) == consumed_total(s));
}

/// Data reaching `end` (with or without FIN) on a stream the checks accepted: the new largest offset and final size
/// keep the flow-control facts, the extent grows by at most what the connection credit allows, and a known final size
/// stays.
proof fn lemma_recv_extent(s: Endpoint, id: Sid, end: nat, fin: bool, r2: Rx)
    requires
        inv(s), can_recv(s.me, id), opened(s, id),
        data_error(s, id, end, fin).is_none(),
        r2.hw == max_nat(rx_of(s, id).hw, end),
        r2.final_size == (if fin { Some(end) } else { rx_of(s, id).final_size }),
        r2.credit == rx_of(s, id).credit,
    ensures
        flow_ok(r2),
        rx_of(s, id).hw <= r2.hw,
        extent(rx_of(s, id)) <= extent(r2),
        recv_total(s) + extent(r2) <= s.max_data + extent(rx_of(s, id)),
        rx_of(s, id).final_size.is_some() ==> r2.final_size == rx_of(s, id).final_size,
{
    let r = rx_of(s, id);
    lemma_rx_of_ok(s, id);
    let grow = if end > r.hw { (end - r.hw) as nat } else { 0nat };
    assert(extent(r2) <= extent(r) + grow);
}

/// What the data a STREAM frame stores keeps: the offsets stored lie below the new largest offset, and what was
/// delivered is still stored.
proof fn lemma_recv_stored(r: Rx, off: nat, data: Seq<u8>, r2: Rx)
    requires
        stored_ok(r),
        r2.data == store(r.data, off, data, data.len()),
        r2.hw >= r.hw, r2.hw >= off + data.len(),
        r2.delivered == r.delivered, r2.read == r.read,
    ensures stored_ok(r2),
{
    lemma_store(r.data, off, data, data.len());
    assert forall|k: nat| #[trigger] r2.data.contains_key(k) implies k < r2.hw by {
        if !(off <= k < off + data.len()) {
            assert(r.data.contains_key(k));
        }
    }
    assert forall|k: nat| #[trigger] r2.delivered.contains(k) implies r2.data.contains_key(k) by {
        assert(r.data.contains_key(k));
    }
}

/// A STREAM frame the checks accepted.
proof fn lemma_recv_stream(c: Config, s: Endpoint, id: Sid, off: nat, data: Seq<u8>, fin: bool)
    requires inv(s), frame_error(c, s, Frame::Stream { id, off, data, fin }).is_none(),
    ensures inv(frame_apply(c, s, Frame::Stream { id, off, data, fin })),
{
    lemma_open_remote(c, s, id);
    let s1 = open_remote(c, s, id);
    let r = rx_of(s1, id);
    let end = frame_end(off, data);
    let r1 = Rx {
        data: if r.stopped { r.data } else { store(r.data, off, data, data.len()) },
        hw: max_nat(r.hw, end),
        final_size: if fin { Some(end) } else { r.final_size },
        ..r
    };
    let r2 = Rx { consumed: if r.stopped { extent(r1) } else { r.consumed }, ..r1 };
    lemma_rx_of_ok(s1, id);
    lemma_recv_extent(s1, id, end, fin, r2);
    if !r.stopped {
        lemma_recv_stored(r, off, data, r2);
    }
    assert(rx_ok(r2));
    lemma_with_rx(s1, id, r2);
}

/// A RESET_STREAM frame the checks accepted.
proof fn lemma_recv_reset(c: Config, s: Endpoint, id: Sid, final_size: nat)
    requires inv(s), frame_error(c, s, Frame::ResetStream { id, final_size }).is_none(),
    ensures inv(frame_apply(c, s, Frame::ResetStream { id, final_size })),
{
    lemma_open_remote(c, s, id);
    let s1 = open_remote(c, s, id);
    let r = rx_of(s1, id);
    let r2 = Rx { hw: max_nat(r.hw, final_size), final_size: Some(final_size), reset: true, consumed: final_size, ..r };
    lemma_rx_of_ok(s1, id);
    lemma_recv_extent(s1, id, final_size, true, r2);
    assert(rx_ok(r2));
    lemma_with_rx(s1, id, r2);
}

proof fn lemma_recv_inv(c: Config, s: Endpoint, s2: Endpoint, f: Frame)
    requires inv(s), endpoint_step(c, s, s2, Some(f), None, Step::Recv),
    ensures inv(s2),
{
    if ignorable(s, f) && s2 == s {
        return;
    }
    match frame_error(c, s, f) {
        Some(e) => { lemma_close(s, e); },
        None => {
            match f {
                Frame::Stream { id, off, data, fin } => lemma_recv_stream(c, s, id, off, data, fin),
                Frame::ResetStream { id, final_size } => lemma_recv_reset(c, s, id, final_size),
                Frame::StopSending { id } => {
                    lemma_open_remote(c, s, id);
                    let s1 = open_remote(c, s, id);
                    lemma_kind_tx(s1.me, id);
                    lemma_opened_index(s1, id);
                    let t = Tx { stop_rcvd: true, ..tx_of(s1, id) };
                    lemma_with_tx(s1, id, t);
                },
                Frame::MaxData { max } => {
                    assert(recv_total(s2) == recv_total(s));
                    assert(sent_total(s2) == sent_total(s));
                    assert(consumed_total(s2) == consumed_total(s));
                },
                Frame::MaxStreamData { id, max } => {
                    lemma_open_remote(c, s, id);
                    let s1 = open_remote(c, s, id);
                    lemma_kind_tx(s1.me, id);
                    lemma_opened_index(s1, id);
                    let t = tx_of(s1, id);
                    lemma_with_tx(s1, id, Tx { peer_credit: max_nat(t.peer_credit, max), ..t });
                },
                Frame::MaxStreams { dir, max } => {
                    assert(recv_total(s2) == recv_total(s));
                    assert(sent_total(s2) == sent_total(s));
                    assert(consumed_total(s2) == consumed_total(s));
                },
            }
        },
    }
}

proof fn lemma_emit_inv(c: Config, s: Endpoint, s2: Endpoint, f: Frame)
    requires inv(s), endpoint_step(c, s, s2, None, Some(f), Step::Emit),
    ensures inv(s2),
{
    match f {
        Frame::Stream { id, off, data, fin } => {
            let t = tx_of(s, id);
            lemma_kind_tx(s.me, id);
            lemma_opened_index(s, id);
            assert(tx_ok(t));
            let end = frame_end(off, data);
            lemma_with_tx(s, id, Tx { sent_hw: max_nat(t.sent_hw, end), ..t });
        },
        Frame::ResetStream { .. } => {},
        Frame::StopSending { .. } => {},
        Frame::MaxData { max } => {
            assert(recv_total(s2) == recv_total(s));
            assert(sent_total(s2) == sent_total(s));
            assert(consumed_total(s2) == consumed_total(s));
        },
        Frame::MaxStreamData { id, max } => {
            let r = rx_of(s, id);
            lemma_kind_rx(s.me, id);
            lemma_opened_index(s, id);
            assert(rx_ok(r));
            lemma_with_rx(s, id, Rx { credit: max_nat(r.credit, max), ..r });
        },
        Frame::MaxStreams { dir, max } => {
            assert(recv_total(s2) == recv_total(s));
            assert(sent_total(s2) == sent_total(s));
            assert(consumed_total(s2) == consumed_total(s));
        },
    }
}

proof fn lemma_app_rx(s: Endpoint, id: Sid, r2: Rx)
    requires
        inv(s), can_recv(s.me, id), opened(s, id), rx_ok(r2),
        r2.hw == rx_of(s, id).hw, r2.final_size == rx_of(s, id).final_size,
        rx_of(s, id).consumed <= r2.consumed,
    ensures inv(with_rx(s, id, r2)),
{
    lemma_kind_rx(s.me, id);
    lemma_opened_index(s, id);
    lemma_with_rx(s, id, r2);
}

/// [Q4] A read of `n` offsets from `lo` that the guard allows: they were stored and not delivered, so marking them
/// adds `n` to the delivered count, which stays within the offsets stored, below the largest offset received.
pub proof fn lemma_deliver(r: Rx, lo: nat, n: nat)
    requires
        rx_ok(r), !r.stopped, !r.reset,
        forall|k: nat| lo <= k < lo + n ==> #[trigger] r.data.contains_key(k) && !r.delivered.contains(k),
    ensures
        mark(r.delivered, lo, n).finite(),
        mark(r.delivered, lo, n).len() == r.consumed + n,
        r.consumed + n <= extent(r),
        forall|k: nat| #[trigger] mark(r.delivered, lo, n).contains(k) ==> r.data.contains_key(k),
        forall|k: nat| #[trigger] mark(r.delivered, lo, n).contains(k) <==> (r.delivered.contains(k) || (lo <= k < lo + n)),
{
    let d2 = mark(r.delivered, lo, n);
    lemma_mark(r.delivered, lo, n);
    assert forall|k: nat| lo <= k < lo + n implies !#[trigger] r.delivered.contains(k) by {
        assert(r.data.contains_key(k));
    }
    lemma_mark_len(r.delivered, lo, n);
    assert forall|k: nat| #[trigger] d2.contains(k) implies r.data.contains_key(k) by {
        if !(lo <= k < lo + n) {
            assert(r.delivered.contains(k));
        }
    }
    assert forall|k: nat| #[trigger] d2.contains(k) implies k < r.hw by {
        assert(r.data.contains_key(k));
    }
    lemma_len_below(d2, r.hw);
}

proof fn lemma_app_tx(s: Endpoint, id: Sid, t2: Tx)
    requires
        inv(s), can_send(s.me, id), opened(s, id), tx_ok(t2),
        sent_total(s) + t2.sent_hw <= s.peer_max_data + tx_of(s, id).sent_hw,
    ensures inv(with_tx(s, id, t2)),
{
    lemma_kind_tx(s.me, id);
    lemma_opened_index(s, id);
    lemma_with_tx(s, id, t2);
}

proof fn lemma_app_inv(c: Config, s: Endpoint, s2: Endpoint, step: Step)
    requires
        inv(s), endpoint_step(c, s, s2, None, None, step),
        step != Step::Emit, step != Step::Recv,
    ensures inv(s2),
{
    match step {
        Step::Open { dir } => {
            match dir {
                Dir::Bi => {
                    lemma_sum_push(s.rx_lb, f_extent(), fresh_rx(c.rx_init_local_bi));
                    lemma_sum_push(s.rx_lb, f_consumed(), fresh_rx(c.rx_init_local_bi));
                    lemma_sum_push(s.tx_lb, f_sent(), fresh_tx(c.tx_init_local_bi));
                    assert(all_rx_ok(s2.rx_lb));
                    assert(all_tx_ok(s2.tx_lb));
                },
                Dir::Uni => {
                    lemma_sum_push(s.tx_lu, f_sent(), fresh_tx(c.tx_init_local_uni));
                    assert(all_tx_ok(s2.tx_lu));
                },
            }
            assert(recv_total(s2) == recv_total(s));
            assert(sent_total(s2) == sent_total(s));
            assert(consumed_total(s2) == consumed_total(s));
        },
        Step::Write { id, bytes } => {
            lemma_kind_tx(s.me, id);
            lemma_opened_index(s, id);
            assert(tx_ok(tx_of(s, id)));
            lemma_app_tx(s, id, Tx { out: tx_of(s, id).out + bytes, ..tx_of(s, id) });
        },
        Step::Finish { id } => {
            lemma_kind_tx(s.me, id);
            lemma_opened_index(s, id);
            assert(tx_ok(tx_of(s, id)));
            lemma_app_tx(s, id, Tx { fin: true, ..tx_of(s, id) });
        },
        Step::Reset { id, final_size } => {
            let t = tx_of(s, id);
            lemma_app_tx(s, id, Tx { reset: Some(final_size), sent_hw: final_size, ..t });
        },
        Step::Read { id, n } => {
            let r = rx_of(s, id);
            lemma_rx_of_ok(s, id);
            lemma_deliver(r, r.read, n);
            let r2 = Rx { read: r.read + n, delivered: mark(r.delivered, r.read, n), consumed: r.consumed + n, ..r };
            assert forall|k: nat| k < r2.read implies #[trigger] r2.delivered.contains(k) by {
                if k < r.read {
                    assert(r.delivered.contains(k));
                }
            }
            assert(rx_ok(r2));
            lemma_app_rx(s, id, r2);
        },
        Step::ReadAny { id, off, n } => {
            let r = rx_of(s, id);
            lemma_rx_of_ok(s, id);
            lemma_deliver(r, off, n);
            let r2 = Rx { delivered: mark(r.delivered, off, n), consumed: r.consumed + n, ..r };
            assert forall|k: nat| k < r2.read implies #[trigger] r2.delivered.contains(k) by {
                assert(r.delivered.contains(k));
            }
            assert(rx_ok(r2));
            lemma_app_rx(s, id, r2);
        },
        Step::Stop { id } => {
            let r = rx_of(s, id);
            lemma_rx_of_ok(s, id);
            lemma_app_rx(s, id, Rx { stopped: true, consumed: max_nat(r.consumed, extent(r)), ..r });
        },
        Step::Free { id } => {
            let r = rx_of(s, id);
            lemma_rx_of_ok(s, id);
            lemma_app_rx(s, id, Rx { freed: true, ..r });
        },
        Step::SetWindow { window } => {
            assert(recv_total(s2) == recv_total(s));
            assert(sent_total(s2) == sent_total(s));
            assert(consumed_total(s2) == consumed_total(s));
        },
        Step::Close => lemma_close(s, Error::Internal),
        Step::Emit => {},
        Step::Recv => {},
    }
}

/// Every step preserves the invariant.
pub proof fn lemma_step_inv(c: Config, s: Endpoint, s2: Endpoint, recv: Option<Frame>, sent: Option<Frame>,
    step: Step)
    requires inv(s), endpoint_step(c, s, s2, recv, sent, step),
    ensures inv(s2),
{
    match step {
        Step::Recv => lemma_recv_inv(c, s, s2, recv.unwrap()),
        Step::Emit => lemma_emit_inv(c, s, s2, sent.unwrap()),
        _ => lemma_app_inv(c, s, s2, step),
    }
}

// ---- the properties

pub proof fn lemma_rx_of_ok(s: Endpoint, id: Sid)
    requires inv(s), can_recv(s.me, id), opened(s, id),
    ensures rx_ok(rx_of(s, id)),
{
    lemma_kind_rx(s.me, id);
    lemma_opened_index(s, id);
}

pub proof fn lemma_tx_of_ok(s: Endpoint, id: Sid)
    requires inv(s), can_send(s.me, id), opened(s, id),
    ensures tx_ok(tx_of(s, id)),
{
    lemma_kind_tx(s.me, id);
    lemma_opened_index(s, id);
}

pub proof fn theorem_p1(s: Endpoint)
    requires inv(s),
    ensures p1_stream_limit(s),
{
}

pub proof fn theorem_p2(s: Endpoint)
    requires inv(s),
    ensures p2_receive_credit(s),
{
    assert forall|id: Sid| can_recv(s.me, id) && opened(s, id) implies extent(#[trigger] rx_of(s, id)) <= rx_of(s, id).credit by {
        lemma_rx_of_ok(s, id);
    }
}

pub proof fn theorem_p4(s: Endpoint)
    requires inv(s),
    ensures p4_send_credit(s),
{
    assert forall|id: Sid| can_send(s.me, id) && opened(s, id) implies (#[trigger] tx_of(s, id)).sent_hw <= tx_of(s, id).peer_credit by {
        lemma_tx_of_ok(s, id);
    }
}

pub proof fn theorem_p5(s: Endpoint)
    requires inv(s),
    ensures p5_final_size(s),
{
    assert forall|id: Sid| can_recv(s.me, id) && opened(s, id) implies match (#[trigger] rx_of(s, id)).final_size {
        Some(f) => rx_of(s, id).hw <= f,
        None => true,
    } by {
        lemma_rx_of_ok(s, id);
    }
}


/// [Q4] P3.
pub proof fn theorem_p3(s: Endpoint)
    requires inv(s),
    ensures p3_credit_once(s),
{
    assert forall|id: Sid| can_recv(s.me, id) && opened(s, id) implies (#[trigger] rx_of(s, id)).consumed <= extent(rx_of(s, id)) by {
        lemma_rx_of_ok(s, id);
    }
    assert forall|j: int| 0 <= j < s.rx_lb.len() implies f_consumed()(#[trigger] s.rx_lb[j]) <= f_extent()(s.rx_lb[j]) by {
        assert(rx_ok(s.rx_lb[j]));
    }
    assert forall|j: int| 0 <= j < s.rx_rb.len() implies f_consumed()(#[trigger] s.rx_rb[j]) <= f_extent()(s.rx_rb[j]) by {
        assert(rx_ok(s.rx_rb[j]));
    }
    assert forall|j: int| 0 <= j < s.rx_ru.len() implies f_consumed()(#[trigger] s.rx_ru[j]) <= f_extent()(s.rx_ru[j]) by {
        assert(rx_ok(s.rx_ru[j]));
    }
    lemma_sum_le(s.rx_lb, f_consumed(), f_extent());
    lemma_sum_le(s.rx_rb, f_consumed(), f_extent());
    lemma_sum_le(s.rx_ru, f_consumed(), f_extent());
}

// ---- [Q4] what a step keeps: P5's transition form, and what P6 needs of both parts

/// One stream's receive part across a step: still open, its final size kept once known (P5), nothing delivered taken
/// back (P6's "once").
pub open spec fn rx_kept_at(s: Endpoint, s2: Endpoint, id: Sid) -> bool {
    &&& opened(s2, id)
    &&& rx_of(s, id).final_size.is_some() ==> rx_of(s2, id).final_size == rx_of(s, id).final_size
    &&& rx_of(s, id).delivered.subset_of(rx_of(s2, id).delivered)
}

/// One stream's send part across a step: still open, and what the application had written is a prefix of what it has
/// written now.
pub open spec fn tx_kept_at(s: Endpoint, s2: Endpoint, id: Sid) -> bool {
    &&& opened(s2, id)
    &&& tx_of(s, id).out.len() <= tx_of(s2, id).out.len()
    &&& forall|i: int| 0 <= i < tx_of(s, id).out.len() ==> #[trigger] tx_of(s2, id).out[i] == tx_of(s, id).out[i]
}

pub open spec fn kept(s: Endpoint, s2: Endpoint) -> bool {
    &&& s2.me == s.me
    &&& forall|id: Sid| can_recv(s.me, id) && opened(s, id) ==> #[trigger] rx_kept_at(s, s2, id)
    &&& forall|id: Sid| can_send(s.me, id) && opened(s, id) ==> #[trigger] tx_kept_at(s, s2, id)
}

pub proof fn lemma_kept_refl(s: Endpoint)
    ensures kept(s, s),
{
    assert forall|id: Sid| can_recv(s.me, id) && opened(s, id) implies #[trigger] rx_kept_at(s, s, id) by {
        assert(rx_of(s, id).delivered.subset_of(rx_of(s, id).delivered));
    }
}

pub proof fn lemma_kept_trans(s1: Endpoint, s2: Endpoint, s3: Endpoint)
    requires kept(s1, s2), kept(s2, s3),
    ensures kept(s1, s3),
{
    assert forall|id: Sid| can_recv(s1.me, id) && opened(s1, id) implies #[trigger] rx_kept_at(s1, s3, id) by {
        assert(rx_kept_at(s1, s2, id));
        assert(rx_kept_at(s2, s3, id));
    }
    assert forall|id: Sid| can_send(s1.me, id) && opened(s1, id) implies #[trigger] tx_kept_at(s1, s3, id) by {
        assert(tx_kept_at(s1, s2, id));
        assert(tx_kept_at(s2, s3, id));
        assert forall|i: int| 0 <= i < tx_of(s1, id).out.len() implies #[trigger] tx_of(s3, id).out[i] == tx_of(s1, id).out[i] by {
            assert(tx_of(s3, id).out[i] == tx_of(s2, id).out[i]);
        }
    }
}

/// A step that leaves every stream as it is.
proof fn lemma_kept_fields(s: Endpoint, s2: Endpoint)
    requires
        s2.me == s.me,
        s2.rx_lb == s.rx_lb, s2.rx_rb == s.rx_rb, s2.rx_ru == s.rx_ru,
        s2.tx_lb == s.tx_lb, s2.tx_lu == s.tx_lu, s2.tx_rb == s.tx_rb,
    ensures kept(s, s2),
{
    assert forall|id: Sid| can_recv(s.me, id) && opened(s, id) implies #[trigger] rx_kept_at(s, s2, id) by {
        assert(rx_of(s2, id) == rx_of(s, id));
        assert(rx_of(s, id).delivered.subset_of(rx_of(s, id).delivered));
    }
    assert forall|id: Sid| can_send(s.me, id) && opened(s, id) implies #[trigger] tx_kept_at(s, s2, id) by {
        assert(tx_of(s2, id) == tx_of(s, id));
    }
}

/// Replacing one opened stream's receive part touches no other stream.
pub proof fn lemma_rx_of_with_rx(s: Endpoint, id: Sid, r: Rx, j: Sid)
    requires inv(s), can_recv(s.me, id), opened(s, id), can_recv(s.me, j), opened(s, j),
    ensures
        rx_of(with_rx(s, id, r), j) == (if j == id { r } else { rx_of(s, j) }),
        opened(with_rx(s, id, r), j),
{
    lemma_kind_rx(s.me, id);
    lemma_kind_rx(s.me, j);
    lemma_opened_index(s, id);
    lemma_opened_index(s, j);
    if j != id && kind(s.me, j) == kind(s.me, id) {
        assert(j.index != id.index);
    }
}

/// Replacing one opened stream's send part touches no other stream.
pub proof fn lemma_tx_of_with_tx(s: Endpoint, id: Sid, t: Tx, j: Sid)
    requires inv(s), can_send(s.me, id), opened(s, id), can_send(s.me, j), opened(s, j),
    ensures
        tx_of(with_tx(s, id, t), j) == (if j == id { t } else { tx_of(s, j) }),
        opened(with_tx(s, id, t), j),
{
    lemma_kind_tx(s.me, id);
    lemma_kind_tx(s.me, j);
    lemma_opened_index(s, id);
    lemma_opened_index(s, j);
    if j != id && kind(s.me, j) == kind(s.me, id) {
        assert(j.index != id.index);
    }
}

proof fn lemma_kept_with_rx(s: Endpoint, id: Sid, r: Rx)
    requires
        inv(s), can_recv(s.me, id), opened(s, id),
        rx_of(s, id).final_size.is_some() ==> r.final_size == rx_of(s, id).final_size,
        rx_of(s, id).delivered.subset_of(r.delivered),
    ensures kept(s, with_rx(s, id, r)),
{
    let s2 = with_rx(s, id, r);
    lemma_kind_rx(s.me, id);
    assert forall|j: Sid| can_recv(s.me, j) && opened(s, j) implies #[trigger] rx_kept_at(s, s2, j) by {
        lemma_rx_of_with_rx(s, id, r, j);
        assert(rx_of(s, j).delivered.subset_of(rx_of(s, j).delivered));
    }
    assert forall|j: Sid| can_send(s.me, j) && opened(s, j) implies #[trigger] tx_kept_at(s, s2, j) by {
        assert(tx_of(s2, j) == tx_of(s, j));
    }
}

proof fn lemma_kept_with_tx(s: Endpoint, id: Sid, t: Tx)
    requires
        inv(s), can_send(s.me, id), opened(s, id),
        tx_of(s, id).out.len() <= t.out.len(),
        forall|i: int| 0 <= i < tx_of(s, id).out.len() ==> #[trigger] t.out[i] == tx_of(s, id).out[i],
    ensures kept(s, with_tx(s, id, t)),
{
    let s2 = with_tx(s, id, t);
    lemma_kind_tx(s.me, id);
    assert forall|j: Sid| can_recv(s.me, j) && opened(s, j) implies #[trigger] rx_kept_at(s, s2, j) by {
        assert(rx_of(s2, j) == rx_of(s, j));
        assert(rx_of(s, j).delivered.subset_of(rx_of(s, j).delivered));
    }
    assert forall|j: Sid| can_send(s.me, j) && opened(s, j) implies #[trigger] tx_kept_at(s, s2, j) by {
        lemma_tx_of_with_tx(s, id, t, j);
    }
}

proof fn lemma_kept_open_remote(c: Config, s: Endpoint, id: Sid)
    requires inv(s), id.initiator != s.me ==> id.index < s.remote_limit.get(id.dir),
    ensures kept(s, open_remote(c, s, id)),
{
    let s1 = open_remote(c, s, id);
    lemma_open_remote(c, s, id);
    assert forall|j: Sid| can_recv(s.me, j) && opened(s, j) implies #[trigger] rx_kept_at(s, s1, j) by {
        assert(rx_of(s1, j) == rx_of(s, j));
        assert(rx_of(s, j).delivered.subset_of(rx_of(s, j).delivered));
    }
    assert forall|j: Sid| can_send(s.me, j) && opened(s, j) implies #[trigger] tx_kept_at(s, s1, j) by {
        assert(opened(s1, j) && (can_recv(s.me, j) ==> rx_of(s1, j) == rx_of(s, j)));
        assert(tx_of(s1, j) == tx_of(s, j));
    }
}

/// Opening a stream of ours touches no other stream.
proof fn lemma_kept_open(c: Config, s: Endpoint, s2: Endpoint, dir: Dir)
    requires inv(s), endpoint_step(c, s, s2, None, None, Step::Open { dir }),
    ensures kept(s, s2),
{
    assert forall|j: Sid| can_recv(s.me, j) && opened(s, j) implies #[trigger] rx_kept_at(s, s2, j) by {
        lemma_kind_rx(s.me, j);
        lemma_opened_index(s, j);
        assert(rx_of(s2, j) == rx_of(s, j));
        assert(rx_of(s, j).delivered.subset_of(rx_of(s, j).delivered));
    }
    assert forall|j: Sid| can_send(s.me, j) && opened(s, j) implies #[trigger] tx_kept_at(s, s2, j) by {
        lemma_kind_tx(s.me, j);
        lemma_opened_index(s, j);
        assert(tx_of(s2, j) == tx_of(s, j));
    }
}

/// A received frame the checks accepted.
proof fn lemma_kept_apply(c: Config, s: Endpoint, f: Frame)
    requires inv(s), frame_error(c, s, f).is_none(),
    ensures kept(s, frame_apply(c, s, f)),
{
    let s2 = frame_apply(c, s, f);
    match f {
        Frame::Stream { id, off, data, fin } => {
            lemma_open_remote(c, s, id);
            lemma_kept_open_remote(c, s, id);
            let s1 = open_remote(c, s, id);
            let r = rx_of(s1, id);
            let end = frame_end(off, data);
            let r1 = Rx {
                data: if r.stopped { r.data } else { store(r.data, off, data, data.len()) },
                hw: max_nat(r.hw, end),
                final_size: if fin { Some(end) } else { r.final_size },
                ..r
            };
            let r2 = Rx { consumed: if r.stopped { extent(r1) } else { r.consumed }, ..r1 };
            lemma_recv_extent(s1, id, end, fin, r2);
            assert(r.delivered.subset_of(r2.delivered));
            lemma_kept_with_rx(s1, id, r2);
            lemma_kept_trans(s, s1, s2);
        },
        Frame::ResetStream { id, final_size } => {
            lemma_open_remote(c, s, id);
            lemma_kept_open_remote(c, s, id);
            let s1 = open_remote(c, s, id);
            let r = rx_of(s1, id);
            let r2 = Rx { hw: max_nat(r.hw, final_size), final_size: Some(final_size), reset: true, consumed: final_size, ..r };
            lemma_recv_extent(s1, id, final_size, true, r2);
            assert(r.delivered.subset_of(r2.delivered));
            lemma_kept_with_rx(s1, id, r2);
            lemma_kept_trans(s, s1, s2);
        },
        Frame::StopSending { id } => {
            lemma_open_remote(c, s, id);
            lemma_kept_open_remote(c, s, id);
            let s1 = open_remote(c, s, id);
            lemma_kind_tx(s1.me, id);
            lemma_kept_with_tx(s1, id, Tx { stop_rcvd: true, ..tx_of(s1, id) });
            lemma_kept_trans(s, s1, s2);
        },
        Frame::MaxStreamData { id, max } => {
            lemma_open_remote(c, s, id);
            lemma_kept_open_remote(c, s, id);
            let s1 = open_remote(c, s, id);
            lemma_kind_tx(s1.me, id);
            let t = tx_of(s1, id);
            lemma_kept_with_tx(s1, id, Tx { peer_credit: max_nat(t.peer_credit, max), ..t });
            lemma_kept_trans(s, s1, s2);
        },
        Frame::MaxData { max } => lemma_kept_fields(s, s2),
        Frame::MaxStreams { dir, max } => lemma_kept_fields(s, s2),
    }
}

/// Every step keeps every stream's final size, what it delivered, and what the application wrote.
pub proof fn lemma_step_kept(c: Config, s: Endpoint, s2: Endpoint, recv: Option<Frame>, sent: Option<Frame>,
    step: Step)
    requires inv(s), endpoint_step(c, s, s2, recv, sent, step),
    ensures kept(s, s2),
{
    match step {
        Step::Open { dir } => lemma_kept_open(c, s, s2, dir),
        Step::Write { id, bytes } => {
            let t = tx_of(s, id);
            lemma_kept_with_tx(s, id, Tx { out: t.out + bytes, ..t });
        },
        Step::Finish { id } => lemma_kept_with_tx(s, id, Tx { fin: true, ..tx_of(s, id) }),
        Step::Reset { id, final_size } => {
            let t = tx_of(s, id);
            lemma_kept_with_tx(s, id, Tx { reset: Some(final_size), sent_hw: final_size, ..t });
        },
        Step::Read { id, n } => {
            let r = rx_of(s, id);
            lemma_mark(r.delivered, r.read, n);
            lemma_kept_with_rx(s, id, Rx { read: r.read + n, delivered: mark(r.delivered, r.read, n), consumed: r.consumed + n, ..r });
        },
        Step::ReadAny { id, off, n } => {
            let r = rx_of(s, id);
            lemma_mark(r.delivered, off, n);
            lemma_kept_with_rx(s, id, Rx { delivered: mark(r.delivered, off, n), consumed: r.consumed + n, ..r });
        },
        Step::Stop { id } => {
            let r = rx_of(s, id);
            assert(r.delivered.subset_of(r.delivered));
            lemma_kept_with_rx(s, id, Rx { stopped: true, consumed: max_nat(r.consumed, extent(r)), ..r });
        },
        Step::Free { id } => {
            let r = rx_of(s, id);
            assert(r.delivered.subset_of(r.delivered));
            lemma_kept_with_rx(s, id, Rx { freed: true, ..r });
        },
        Step::SetWindow { window } => lemma_kept_fields(s, s2),
        Step::Close => lemma_kept_fields(s, s2),
        Step::Emit => {
            match sent.unwrap() {
                Frame::Stream { id, off, data, fin } => {
                    let t = tx_of(s, id);
                    lemma_kept_with_tx(s, id, Tx { sent_hw: max_nat(t.sent_hw, frame_end(off, data)), ..t });
                },
                Frame::MaxStreamData { id, max } => {
                    let r = rx_of(s, id);
                    assert(r.delivered.subset_of(r.delivered));
                    lemma_kept_with_rx(s, id, Rx { credit: max_nat(r.credit, max), ..r });
                },
                _ => lemma_kept_fields(s, s2),
            }
        },
        Step::Recv => {
            let f = recv.unwrap();
            if ignorable(s, f) && s2 == s {
                lemma_kept_refl(s);
            } else {
                match frame_error(c, s, f) {
                    Some(e) => lemma_kept_fields(s, s2),
                    None => lemma_kept_apply(c, s, f),
                }
            }
        },
    }
}

/// [Q4] P5, transition form.
pub proof fn theorem_p5_step(c: Config, s: Endpoint, s2: Endpoint, recv: Option<Frame>, sent: Option<Frame>,
    step: Step)
    requires inv(s), endpoint_step(c, s, s2, recv, sent, step),
    ensures p5_final_size_kept(s, s2),
{
    lemma_step_kept(c, s, s2, recv, sent, step);
    assert forall|id: Sid| can_recv(s.me, id) && opened(s, id) && (#[trigger] rx_of(s, id)).final_size.is_some()
        implies opened(s2, id) && rx_of(s2, id).final_size == rx_of(s, id).final_size by {
        assert(rx_kept_at(s, s2, id));
    }
}

} // verus!
