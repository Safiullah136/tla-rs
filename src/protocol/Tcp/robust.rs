//! [N0a] The robustness theorems R1–R3 (docs/ghost-log/smoltcp/roadmap.md §3.4): one endpoint, against
//! any sequence of incoming segments. They need no network premise, which is TCP's threat model: a
//! peer or a middlebox may send anything.
//!
//! - R1, no phantom acknowledgment: SND.UNA never passes what was emitted (`una <= max_sent`), and
//!   neither goes back within a connection.
//! - R2, EOF is final: once the peer's FIN is received, the readable stream ends there for good.
//! - R3, in-order delivery: what the application has read is exactly the received bytes at indices
//!   `0..consumed`, and a later read only extends it.
//! - R4, window respect: text never sent before ends within the right window edge the peer has
//!   advertised (one octet more for a zero-window probe); the right edge only grows.
use vstd::prelude::*;
use super::types::*;
use super::endpoint::*;

verus! {

pub open spec fn inv(s: Endpoint) -> bool {
    &&& s.una <= s.max_sent
    &&& s.consumed <= s.rcv_nxt
    &&& forall|k: nat| k < s.rcv_nxt ==> #[trigger] s.rcvd.contains_key(k)
    &&& s.app_in == range(s.rcvd, 0, s.consumed)
    &&& s.peer_fin matches Some(f) ==> s.rcv_nxt == f
}

pub proof fn lemma_init()
    ensures inv(init_endpoint()),
{
    assert(range(Map::<nat, u8>::empty(), 0, 0) =~= Seq::<u8>::empty());
}

/// Reading `n` more bytes extends the read prefix by exactly those bytes.
proof fn lemma_range_split(m: Map<nat, u8>, c: nat, n: nat)
    ensures range(m, 0, c) + range(m, c, n) =~= range(m, 0, c + n),
{
}

/// What `store` writes and what it leaves alone.
/// [first cut: trans.rs::put_seq_useful] the same induction, over `hi`.
pub proof fn lemma_store(m: Map<nat, u8>, payload: Seq<u8>, d0: int, lo: nat, hi: nat)
    ensures
        forall|k: nat| lo <= k < hi ==> #[trigger] store(m, payload, d0, lo, hi).contains_key(k)
            && store(m, payload, d0, lo, hi)[k] == payload[k - d0],
        forall|k: nat| !(lo <= k < hi) ==>
            (#[trigger] store(m, payload, d0, lo, hi).contains_key(k) == m.contains_key(k))
            && (m.contains_key(k) ==> store(m, payload, d0, lo, hi)[k] == m[k]),
    decreases hi - lo,
{
    if hi > lo {
        let h1 = (hi - 1) as nat;
        lemma_store(m, payload, d0, lo, h1);
        let prev = store(m, payload, d0, lo, h1);
        let cur = store(m, payload, d0, lo, hi);
        assert(cur == prev.insert(h1, payload[h1 - d0]));
        assert forall|k: nat| lo <= k < hi implies #[trigger] cur.contains_key(k) && cur[k] == payload[k - d0] by {
            if k < h1 {
                assert(prev.contains_key(k));
            }
        };
        assert forall|k: nat| !(lo <= k < hi) implies
            (#[trigger] cur.contains_key(k) == m.contains_key(k)) && (m.contains_key(k) ==> cur[k] == m[k]) by {
            assert(prev.contains_key(k) == m.contains_key(k));
        };
    }
}

/// A store at or past `lo` leaves the bytes below `lo` alone.
proof fn lemma_store_below(m: Map<nat, u8>, payload: Seq<u8>, d0: int, lo: nat, hi: nat, c: nat)
    requires
        c <= lo,
        forall|k: nat| k < c ==> #[trigger] m.contains_key(k),
    ensures range(store(m, payload, d0, lo, hi), 0, c) =~= range(m, 0, c),
{
    lemma_store(m, payload, d0, lo, hi);
    assert forall|i: int| 0 <= i < c implies
        #[trigger] range(store(m, payload, d0, lo, hi), 0, c)[i] == range(m, 0, c)[i] by {
        assert(m.contains_key(i as nat));
        assert(store(m, payload, d0, lo, hi).contains_key(i as nat) == m.contains_key(i as nat));
    };
}

/// Every step preserves `inv`.
pub proof fn lemma_step_inv(c: Config, now: nat, s: Endpoint, s2: Endpoint, recv: Option<Segment>,
    sent: Option<Segment>, step: Step)
    requires
        inv(s),
        endpoint_step(c, now, s, s2, recv, sent, step),
    ensures
        inv(s2),
{
    match step {
        Step::Listen => {
            assert(range(Map::<nat, u8>::empty(), 0, 0) =~= Seq::<u8>::empty());
        },
        Step::Connect => {
            assert(range(Map::<nat, u8>::empty(), 0, 0) =~= Seq::<u8>::empty());
        },
        Step::Read { n, bytes } => {
            lemma_range_split(s.rcvd, s.consumed, n);
        },
        Step::DataIn { lo, hi, nxt } => {
            let seg = recv.unwrap();
            let rcvd2 = store(s.rcvd, seg.payload, data_start(seg), lo, hi);
            lemma_store(s.rcvd, seg.payload, data_start(seg), lo, hi);
            lemma_store_below(s.rcvd, seg.payload, data_start(seg), lo, hi, s.consumed);
            assert forall|k: nat| k < s2.rcv_nxt implies #[trigger] s2.rcvd.contains_key(k) by {
                if k < s.rcv_nxt {
                    assert(s.rcvd.contains_key(k));
                }
            };
        },
        _ => {},
    }
}

/// The step that starts a connection is the only one that changes the incarnation.
pub open spec fn same_conn(s: Endpoint, s2: Endpoint) -> bool {
    s2.incarnation == s.incarnation
}

/// R1: SND.UNA never passes what was emitted, and within a connection neither goes back.
pub proof fn theorem_r1_no_phantom_ack(c: Config, now: nat, s: Endpoint, s2: Endpoint,
    recv: Option<Segment>, sent: Option<Segment>, step: Step)
    requires
        inv(s),
        endpoint_step(c, now, s, s2, recv, sent, step),
    ensures
        s2.una <= s2.max_sent,
        same_conn(s, s2) ==> s.una <= s2.una && s.max_sent <= s2.max_sent,
{
    lemma_step_inv(c, now, s, s2, recv, sent, step);
}

/// R2: once the peer's FIN is received at index `f`, it stays at `f` for the rest of the connection,
/// and the application never reads past it.
pub proof fn theorem_r2_eof_final(c: Config, now: nat, s: Endpoint, s2: Endpoint,
    recv: Option<Segment>, sent: Option<Segment>, step: Step, f: nat)
    requires
        inv(s),
        endpoint_step(c, now, s, s2, recv, sent, step),
        s.peer_fin == Some(f),
        same_conn(s, s2),
    ensures
        s2.peer_fin == Some(f),
        s2.consumed <= f,
        s2.app_in.len() <= f,
{
    lemma_step_inv(c, now, s, s2, recv, sent, step);
}

/// R3: what the application has read is the received bytes at `0..consumed`, and within a connection
/// a step only extends it.
pub proof fn theorem_r3_in_order(c: Config, now: nat, s: Endpoint, s2: Endpoint,
    recv: Option<Segment>, sent: Option<Segment>, step: Step)
    requires
        inv(s),
        endpoint_step(c, now, s, s2, recv, sent, step),
    ensures
        s2.app_in == range(s2.rcvd, 0, s2.consumed),
        same_conn(s, s2) ==> s.app_in.len() <= s2.app_in.len()
            && s2.app_in.subrange(0, s.app_in.len() as int) == s.app_in,
{
    lemma_step_inv(c, now, s, s2, recv, sent, step);
    if same_conn(s, s2) {
        match step {
            Step::Read { n, bytes } => {
                assert(s2.app_in.subrange(0, s.app_in.len() as int) =~= s.app_in);
            },
            _ => {
                assert(s2.app_in.subrange(0, s.app_in.len() as int) =~= s.app_in);
            },
        }
    }
}

/// R4: new text stays within the window the peer advertised, plus one probe octet; within a
/// connection the advertised edge only grows.
pub proof fn theorem_r4_window(c: Config, now: nat, s: Endpoint, s2: Endpoint,
    recv: Option<Segment>, sent: Option<Segment>, step: Step)
    requires
        endpoint_step(c, now, s, s2, recv, sent, step),
    ensures
        sent.is_some() && !sent.unwrap().rst && sent.unwrap().payload.len() > 0
            && text_end(sent.unwrap()) > s.max_sent ==>
            text_end(sent.unwrap()) <= (if s.snd_edge >= s.una { s.snd_edge } else { s.una }) + 1,
        same_conn(s, s2) ==> s.snd_edge <= s2.snd_edge,
{
}

} // verus!
