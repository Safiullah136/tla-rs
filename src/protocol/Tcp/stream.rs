//! [N0b] The byte-stream theorems S1–S3 (docs/ghost-log/smoltcp/roadmap.md §3.4) on the two-endpoint
//! model of `dist.rs`: one connection over a network that loses, duplicates and reorders.
//!
//! - S1, prefix: what an application has read is a prefix of what the peer application wrote.
//! - S2, acknowledged means received: when SND.UNA passes a byte, the peer has received it.
//! - S3, clean close: once the peer's FIN is received, the received stream is exactly what the peer
//!   wrote before it closed.
//!
//! [first cut: history.rs::pair_ok] The skeleton is the first cut's: a packet invariant relating every
//! segment in flight to its sender's stream, and a receiver invariant relating what is stored to the
//! peer's stream. What is new is the acknowledgment side (`una <= rcv_point`), which is what makes a
//! keep-alive's garbage octet harmless, and the FIN.
use vstd::prelude::*;
use super::types::*;
use super::endpoint::*;
use super::robust::*;
use super::dist::*;

verus! {

/// One endpoint: R1–R3's invariant, and what holds before it ever opened.
pub open spec fn ep_ok(e: Endpoint) -> bool {
    &&& inv(e)
    &&& e.incarnation <= 1
    &&& e.incarnation == 0 ==> e.open == Open::Closed && e.una == 0 && e.max_sent == 0 && e.rcv_nxt == 0
        && e.peer_fin.is_none()
}

/// What `rcvd` holds is the sender's stream at the same index.
pub open spec fn agrees(rcvd: Map<nat, u8>, out: Seq<u8>) -> bool {
    forall|k: nat| #[trigger] rcvd.contains_key(k) ==> k < out.len() && rcvd[k] == out[k as int]
}

/// The direction from `x` (sender) to `y` (receiver).
pub open spec fn dir_ok(x: Endpoint, y: Endpoint) -> bool {
    &&& agrees(y.rcvd, x.out)
    &&& match y.peer_fin { Some(f) => x.fin_queued && f == x.out.len(), None => true }
    &&& x.una <= rcv_point(y)
    &&& x.incarnation == 0 ==> (forall|k: nat| !#[trigger] y.rcvd.contains_key(k)) && y.rcv_nxt == 0
        && y.peer_fin.is_none()
}

/// A keep-alive or another retransmission wholly inside acknowledged sequence space.
pub open spec fn garbage(x: Endpoint, seg: Segment) -> bool {
    !seg.syn && !seg.fin && seg_end(seg) <= x.una
}

/// A segment whose text is the sender's stream at its offsets.
pub open spec fn consistent(x: Endpoint, seg: Segment) -> bool {
    &&& 0 <= data_start(seg)
    &&& data_end(seg) <= x.out.len()
    &&& seg.payload == x.out.subrange(data_start(seg), data_end(seg))
    &&& seg.fin ==> x.fin_queued && data_end(seg) == x.out.len()
}

/// A segment in flight, against its sender's current state.
pub open spec fn pkt_ok(x: Endpoint, seg: Segment) -> bool {
    !seg.rst ==> {
        &&& x.incarnation == 1
        &&& match seg.ack { Some(a) => a <= rcv_point(x), None => true }
        &&& seg_len(seg) > 0 ==> garbage(x, seg) || consistent(x, seg)
    }
}

pub open spec fn dinv(s: DState) -> bool {
    &&& s.eps.len() == 2
    &&& ep_ok(s.eps[0]) && ep_ok(s.eps[1])
    &&& dir_ok(s.eps[0], s.eps[1]) && dir_ok(s.eps[1], s.eps[0])
    &&& forall|pk: Packet| #[trigger] s.net.contains(pk) ==> pk.src < 2 && pkt_ok(s.eps[pk.src as int], pk.seg)
}

/// What a step of one endpoint that does not open a connection keeps.
pub open spec fn grows(e: Endpoint, e2: Endpoint) -> bool {
    &&& e2.incarnation == e.incarnation
    &&& e.una <= e2.una
    &&& e.max_sent <= e2.max_sent
    &&& rcv_point(e) <= rcv_point(e2)
    &&& e.rcv_nxt <= e2.rcv_nxt
    &&& e.out.len() <= e2.out.len()
    &&& forall|i: int| 0 <= i < e.out.len() ==> #[trigger] e2.out[i] == e.out[i]
    &&& e.fin_queued ==> e2.fin_queued && e2.out == e.out
    &&& e.peer_fin.is_some() ==> e2.peer_fin == e.peer_fin
}

pub proof fn lemma_grows(c: Config, now: nat, e: Endpoint, e2: Endpoint, recv: Option<Segment>,
    sent: Option<Segment>, step: Step)
    requires
        endpoint_step(c, now, e, e2, recv, sent, step),
        !opens(step),
    ensures
        grows(e, e2),
{
}

pub proof fn lemma_pkt_grows(x: Endpoint, x2: Endpoint, seg: Segment)
    requires
        pkt_ok(x, seg),
        grows(x, x2),
    ensures
        pkt_ok(x2, seg),
{
    if !seg.rst && seg_len(seg) > 0 && consistent(x, seg) {
        assert(x2.out.subrange(data_start(seg), data_end(seg)) =~= x.out.subrange(data_start(seg), data_end(seg)));
    }
}

pub proof fn lemma_init(s: DState)
    requires init(s),
    ensures dinv(s),
{
    lemma_init_endpoint();
}

proof fn lemma_init_endpoint()
    ensures ep_ok(init_endpoint()),
{
    super::robust::lemma_init();
}

proof fn lemma_fresh(n: nat, o: Open)
    ensures inv(fresh(n, o)),
{
    assert(range(Map::<nat, u8>::empty(), 0, 0) =~= Seq::<u8>::empty());
}

/// The receiver's store keeps `agrees`: a garbage segment stores nothing, a consistent one stores the
/// sender's own bytes.
proof fn lemma_data_in(x: Endpoint, y: Endpoint, seg: Segment, lo: nat, hi: nat, nxt: nat)
    requires
        pkt_ok(x, seg),
        dir_ok(x, y),
        !seg.rst,
        y.peer_fin.is_none(),
        y.rcv_nxt <= lo && lo <= hi,
        data_start(seg) <= lo && hi <= data_end(seg),
    ensures
        agrees(store(y.rcvd, seg.payload, data_start(seg), lo, hi), x.out),
{
    let m2 = store(y.rcvd, seg.payload, data_start(seg), lo, hi);
    lemma_store(y.rcvd, seg.payload, data_start(seg), lo, hi);
    if lo < hi {
        assert(seg_len(seg) > 0);
        if garbage(x, seg) {
            // The text ends at offset `seg_end` <= SND.UNA <= RCV.NXT: below what the receiver stores.
            assert(data_end(seg) == seg_end(seg) - 1);
            assert(false);
        }
        assert(consistent(x, seg));
    }
    assert forall|k: nat| #[trigger] m2.contains_key(k) implies k < x.out.len() && m2[k] == x.out[k as int] by {
        if lo <= k < hi {
            assert(consistent(x, seg));
            assert(seg.payload[k - data_start(seg)] == x.out.subrange(data_start(seg), data_end(seg))[k - data_start(seg)]);
        } else {
            assert(y.rcvd.contains_key(k));
        }
    };
}

/// The step of endpoint `p` keeps the direction from the unchanged endpoint `x` to `p`.
proof fn lemma_dir_receiver(c: Config, s: DState, s2: DState, p: nat, now: nat, step: Step, recv: Option<Packet>,
    sent: Option<Packet>)
    requires
        dinv(s),
        next(c, s, s2, DStep::Ep { p, now, step, recv, sent }),
    ensures
        dir_ok(s.eps[other(p) as int], s2.eps[p as int]),
{
    let x = s.eps[other(p) as int];
    let y = s.eps[p as int];
    let y2 = s2.eps[p as int];
    if opens(step) {
        assert(rcv_point(y) == 1);
        return;
    }
    lemma_grows(c, now, y, y2, seg_of(recv), seg_of(sent), step);
    match step {
        Step::DataIn { lo, hi, nxt } => {
            let pk = recv.unwrap();
            assert(s.net.contains(pk));
            assert(pkt_ok(x, pk.seg));
            lemma_data_in(x, y, pk.seg, lo, hi, nxt);
        },
        Step::FinIn => {
            let pk = recv.unwrap();
            assert(s.net.contains(pk));
            assert(pkt_ok(x, pk.seg));
            assert(seg_len(pk.seg) > 0);
        },
        _ => {},
    }
}

/// The step of endpoint `p` keeps the direction from `p` to the unchanged endpoint `y`.
proof fn lemma_dir_sender(c: Config, s: DState, s2: DState, p: nat, now: nat, step: Step, recv: Option<Packet>,
    sent: Option<Packet>)
    requires
        dinv(s),
        next(c, s, s2, DStep::Ep { p, now, step, recv, sent }),
    ensures
        dir_ok(s2.eps[p as int], s.eps[other(p) as int]),
{
    let x = s.eps[p as int];
    let x2 = s2.eps[p as int];
    let y = s.eps[other(p) as int];
    if opens(step) {
        return;
    }
    lemma_grows(c, now, x, x2, seg_of(recv), seg_of(sent), step);
    if step == Step::AckIn {
        let pk = recv.unwrap();
        assert(s.net.contains(pk));
        assert(pkt_ok(y, pk.seg));
    }
    assert forall|k: nat| #[trigger] y.rcvd.contains_key(k) implies k < x2.out.len() && y.rcvd[k] == x2.out[k as int] by {
        assert(k < x.out.len());
    };
}

proof fn lemma_ep(c: Config, s: DState, s2: DState, p: nat, now: nat, step: Step, recv: Option<Packet>,
    sent: Option<Packet>)
    requires
        dinv(s),
        next(c, s, s2, DStep::Ep { p, now, step, recv, sent }),
    ensures
        ep_ok(s2.eps[p as int]),
{
    let e = s.eps[p as int];
    let e2 = s2.eps[p as int];
    if opens(step) {
        lemma_fresh(e.incarnation + 1, e2.open);
    } else {
        lemma_step_inv(c, now, e, e2, seg_of(recv), seg_of(sent), step);
        lemma_grows(c, now, e, e2, seg_of(recv), seg_of(sent), step);
    }
}

proof fn lemma_packets(c: Config, s: DState, s2: DState, p: nat, now: nat, step: Step, recv: Option<Packet>,
    sent: Option<Packet>)
    requires
        dinv(s),
        next(c, s, s2, DStep::Ep { p, now, step, recv, sent }),
    ensures
        forall|pk: Packet| #[trigger] s2.net.contains(pk) ==> pk.src < 2 && pkt_ok(s2.eps[pk.src as int], pk.seg),
{
    let e = s.eps[p as int];
    let e2 = s2.eps[p as int];
    if !opens(step) {
        lemma_grows(c, now, e, e2, seg_of(recv), seg_of(sent), step);
    }
    assert forall|pk: Packet| #[trigger] s2.net.contains(pk) implies pk.src < 2 && pkt_ok(s2.eps[pk.src as int], pk.seg) by {
        if sent == Some(pk) {
            // A fresh emission: `emit_ok` is `pkt_ok` against the state it left.
            assert(e2.incarnation == e.incarnation);
            assert(!pk.seg.rst ==> e.open == Open::Active);
        } else {
            assert(s.net.contains(pk));
            if pk.src == p {
                if opens(step) {
                    // Before an endpoint opens, it has emitted only resets.
                    assert(pk.seg.rst);
                } else {
                    lemma_pkt_grows(e, e2, pk.seg);
                }
            } else {
                assert(s2.eps[pk.src as int] == s.eps[pk.src as int]);
            }
        }
    };
}

/// Every step keeps `dinv`.
pub proof fn lemma_next(c: Config, s: DState, s2: DState, ds: DStep)
    requires
        dinv(s),
        next(c, s, s2, ds),
    ensures
        dinv(s2),
{
    match ds {
        DStep::Ep { p, now, step, recv, sent } => {
            let q = other(p);
            lemma_ep(c, s, s2, p, now, step, recv, sent);
            lemma_dir_receiver(c, s, s2, p, now, step, recv, sent);
            lemma_dir_sender(c, s, s2, p, now, step, recv, sent);
            lemma_packets(c, s, s2, p, now, step, recv, sent);
            assert(s2.eps[q as int] == s.eps[q as int]);
            if p == 0 {
                assert(dir_ok(s2.eps[1], s2.eps[0]));
                assert(dir_ok(s2.eps[0], s2.eps[1]));
            } else {
                assert(dir_ok(s2.eps[0], s2.eps[1]));
                assert(dir_ok(s2.eps[1], s2.eps[0]));
            }
        },
    }
}

pub proof fn lemma_behavior_inv(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int)
    requires
        is_behavior(c, b, steps),
        0 <= i < b.len(),
    ensures
        dinv(b[i]),
    decreases i,
{
    if i == 0 {
        lemma_init(b[0]);
    } else {
        let j = i - 1;
        lemma_behavior_inv(c, b, steps, j);
        assert(next(c, b[j], b[j + 1], steps[j]));
        lemma_next(c, b[j], b[j + 1], steps[j]);
    }
}

/// S1: an application's reads are a prefix of the peer application's writes.
pub proof fn theorem_s1_prefix(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int, p: nat)
    requires
        is_behavior(c, b, steps),
        0 <= i < b.len(),
        p < 2,
    ensures
        b[i].eps[p as int].consumed <= b[i].eps[other(p) as int].out.len(),
        b[i].eps[p as int].app_in == b[i].eps[other(p) as int].out.subrange(0, b[i].eps[p as int].consumed as int),
{
    lemma_behavior_inv(c, b, steps, i);
    let s = b[i];
    let y = s.eps[p as int];
    let x = s.eps[other(p) as int];
    assert(dir_ok(x, y));
    if y.consumed > 0 {
        assert(y.rcvd.contains_key((y.consumed - 1) as nat));
    }
    assert(y.app_in =~= x.out.subrange(0, y.consumed as int)) by {
        assert forall|j: int| 0 <= j < y.consumed implies #[trigger] y.app_in[j] == x.out.subrange(0, y.consumed as int)[j] by {
            assert(y.rcvd.contains_key(j as nat));
        };
    };
}

/// S2: every byte the sender counts as acknowledged has been received, with the sender's value.
pub proof fn theorem_s2_acked_received(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int, p: nat, k: nat)
    requires
        is_behavior(c, b, steps),
        0 <= i < b.len(),
        p < 2,
        k + 1 < b[i].eps[p as int].una,
        k < b[i].eps[p as int].out.len(),
    ensures
        k < b[i].eps[other(p) as int].rcv_nxt,
        b[i].eps[other(p) as int].rcvd.contains_key(k),
        b[i].eps[other(p) as int].rcvd[k] == b[i].eps[p as int].out[k as int],
{
    lemma_behavior_inv(c, b, steps, i);
    let s = b[i];
    let x = s.eps[p as int];
    let y = s.eps[other(p) as int];
    assert(dir_ok(x, y));
    assert(ep_ok(y)) by { if p == 0 { assert(other(p) == 1); } else { assert(other(p) == 0); } };
    // SND.UNA <= RCV.NXT + 1 (+1 after the FIN, which sits at the end of the sender's stream).
    assert(k < y.rcv_nxt);
    assert(y.rcvd.contains_key(k));
}

/// S3: once the peer's FIN is received, the received stream is exactly what the peer wrote.
pub proof fn theorem_s3_clean_close(c: Config, b: Seq<DState>, steps: Seq<DStep>, i: int, p: nat, f: nat)
    requires
        is_behavior(c, b, steps),
        0 <= i < b.len(),
        p < 2,
        b[i].eps[p as int].peer_fin == Some(f),
    ensures
        b[i].eps[other(p) as int].fin_queued,
        f == b[i].eps[other(p) as int].out.len(),
        range(b[i].eps[p as int].rcvd, 0, f) == b[i].eps[other(p) as int].out,
{
    lemma_behavior_inv(c, b, steps, i);
    let s = b[i];
    let y = s.eps[p as int];
    let x = s.eps[other(p) as int];
    assert(dir_ok(x, y));
    assert(range(y.rcvd, 0, f) =~= x.out) by {
        assert forall|j: int| 0 <= j < f implies #[trigger] range(y.rcvd, 0, f)[j] == x.out[j] by {
            assert(y.rcvd.contains_key(j as nat));
        };
    };
}

} // verus!
