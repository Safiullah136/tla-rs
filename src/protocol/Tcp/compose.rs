//! [N4, N10-4] Composition, on the shared library (docs/ghost-log/smoltcp/roadmap.md N10): two certified endpoint
//! logs, interleaved by a schedule under which the clock never goes back, every segment consumed is in the
//! network from the other endpoint, and each endpoint opens once, form a behavior of the two-endpoint model
//! (`dist.rs`); S1–S3 (`stream.rs`) then hold for what the logs replay to at every point of the schedule.
//!
//! The segments, the schedule, the fold of segments into model states and its invariant are the library's
//! (`protocol::ghost_log_compose`), over the endpoint logs of `ghost_log.rs`; this module is TCP's instance
//! (`impl ComposeProtocol for TcpP`): the model's state, one segment as a clock step followed by an endpoint
//! step, the environment premise, and the lemma that a certified segment is such a pair of steps. The
//! fine-grained behavior `stream.rs` consumes (two model steps per schedule entry) is built on the library's
//! fold and segment facts, as for kad (`Kademlia/compose.rs`).
use vstd::prelude::*;
use super::types::*;
use super::endpoint::*;
use super::dist::*;
use super::ghost_log::*;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::protocol::ghost_log_core::{is_mark, boundaries, lemma_boundaries_basic, lemma_replay_from_push_passive};
pub use crate::protocol::ghost_log_compose::count;

verus! {

// ---------------------------------------------------------------------------------------------------
// Segments: the library's views
// ---------------------------------------------------------------------------------------------------

pub open spec fn nsegs(log: Seq<Entry>) -> int { gc::nsegs::<TcpP>(log) }

pub open spec fn seg_label(log: Seq<Entry>, k: int) -> TcpLabel { gc::seg_label::<TcpP>(log, k) }

pub open spec fn seg_now(log: Seq<Entry>, k: int) -> nat { seg_label(log, k).now }

/// The segment segment `k` consumed, if any.
pub open spec fn seg_recv(log: Seq<Entry>, k: int) -> Option<Segment> { seg_label(log, k).recv }

pub open spec fn seg_step(log: Seq<Entry>, k: int) -> Step { seg_label(log, k).step }

/// The segment segment `k` sent, if any.
pub open spec fn seg_sent(log: Seq<Entry>, k: int) -> Option<Segment> { opt_sent(gc::seg_sent::<TcpP>(log, k)) }

pub open spec fn seg_pre(log: Seq<Entry>, k: int) -> Endpoint { gc::seg_pre_from::<TcpP>(init_endpoint(), log, k) }

pub open spec fn seg_post(log: Seq<Entry>, k: int) -> Endpoint { gc::seg_post_from::<TcpP>(init_endpoint(), log, k) }

/// A log that satisfies `log_inv` is a certified node log.
pub proof fn lemma_node_cert(c: Config, log: Seq<Entry>)
    requires log_inv(c, log),
    ensures gc::node_cert_from::<TcpP>(init_endpoint(), log, c),
{
}

/// Segment `k` of a certified log is the spec step its label names.
pub proof fn lemma_seg(c: Config, log: Seq<Entry>, k: int)
    requires log_inv(c, log), 0 <= k < nsegs(log),
    ensures
        endpoint_step(c, seg_now(log, k), seg_pre(log, k), seg_post(log, k), seg_recv(log, k), seg_sent(log, k),
            seg_step(log, k)),
        gc::seg_sent::<TcpP>(log, k).len() <= 1,
{
    gc::lemma_seg_facts::<TcpP>(init_endpoint(), log, c, k);
}

/// Marks do not move the replay.
proof fn lemma_replay_marks(log: Seq<Entry>, lo: int, hi: int)
    requires 0 <= lo <= hi <= log.len(), forall|k: int| lo <= k < hi ==> is_mark::<TcpP>(#[trigger] log[k]),
    ensures replay(log.take(hi)) == replay(log.take(lo)),
    decreases hi - lo,
{
    if hi > lo {
        lemma_replay_marks(log, lo, hi - 1);
        assert(log.take(hi) =~= log.take(hi - 1).push(log[hi - 1]));
        lemma_replay_from_push_passive::<TcpP>(init_endpoint(), log.take(hi - 1), log[hi - 1]);
    }
}

/// After its last segment, a certified log is where it replays to.
pub proof fn lemma_seg_pre_end(c: Config, log: Seq<Entry>)
    requires log_inv(c, log),
    ensures seg_pre(log, nsegs(log)) == replay(log),
{
    lemma_boundaries_basic::<TcpP>(log);
    let b = boundaries::<TcpP>(log);
    assert(b[b.len() - 1] == b.last());
    lemma_replay_marks(log, b.last(), log.len() as int);
    assert(log.take(log.len() as int) =~= log);
}

// ---------------------------------------------------------------------------------------------------
// TCP as an instance of the library's composition
// ---------------------------------------------------------------------------------------------------

pub open spec fn ds_init() -> DState {
    DState { now: 0, eps: seq![init_endpoint(), init_endpoint()], net: Set::empty() }
}

/// A packet of endpoint `i`'s network carrying `seg`.
pub open spec fn in_net(ds: DState, i: int, seg: Segment) -> bool {
    exists|pk: Packet| #[trigger] ds.net.contains(pk) && pk.src == other(i as nat) && pk.seg == seg
}

/// One packet `in_net` names.
pub open spec fn net_pk(ds: DState, i: int, seg: Segment) -> Packet {
    choose|pk: Packet| #[trigger] ds.net.contains(pk) && pk.src == other(i as nat) && pk.seg == seg
}

impl ComposeProtocol for TcpP {
    type Cfg = Config;
    type DState = DState;

    open spec fn n(c: Config) -> int { 2 }
    open spec fn cfg_ok(c: Config) -> bool { true }
    open spec fn consts(c: Config, i: int) -> Config { c }
    open spec fn init_of(c: Config, i: int) -> Endpoint { init_endpoint() }
    open spec fn node_of(ds: DState, i: int) -> Endpoint { ds.eps[i] }
    open spec fn dinit(c: Config) -> DState { ds_init() }
    /// Endpoint `i` runs segment `k`: the clock moves to the segment's reading, the endpoint to its state
    /// after the segment, the network gains the segment it sent.
    open spec fn dstep(c: Config, ds: DState, i: int, log: Seq<Entry>, k: int) -> DState {
        let label = gc::seg_label::<TcpP>(log, k);
        DState {
            now: label.now,
            eps: ds.eps.update(i, gc::seg_post_from::<TcpP>(init_endpoint(), log, k)),
            net: match opt_sent(gc::seg_sent::<TcpP>(log, k)) {
                Some(seg) => ds.net.insert(Packet { src: i as nat, seg, sent_at: label.now }),
                None => ds.net,
            },
        }
    }
    /// Two steps of the model: a clock tick, then one endpoint's step.
    open spec fn dnext(c: Config, ds: DState, ds_: DState) -> bool {
        exists|t: nat, p: nat, step: Step, recv: Option<Packet>, sent: Option<Packet>|
            next(c, ds, DState { now: t, ..ds }, DStep::Tick { t })
            && #[trigger] next(c, DState { now: t, ..ds }, ds_, DStep::Ep { p, step, recv, sent })
    }
    open spec fn dinv(c: Config, ds: DState) -> bool { ds.eps.len() == 2 }
    /// What the environment guarantees before the segment runs: the clock has not passed its reading, the
    /// segment it consumes is in the network from the other endpoint, and an endpoint opens once.
    open spec fn admits(c: Config, ds: DState, i: int, log: Seq<Entry>, k: int) -> bool {
        let label = gc::seg_label::<TcpP>(log, k);
        &&& ds.now <= label.now
        &&& label.recv matches Some(seg) ==> in_net(ds, i, seg)
        &&& opens(label.step) ==> ds.eps[i].incarnation == 0
    }

    proof fn lemma_init(c: Config) {
    }

    proof fn lemma_step(c: Config, ds: DState, i: int, log: Seq<Entry>, k: int) {
        gc::lemma_seg_facts::<TcpP>(init_endpoint(), log, c, k);
        let label = gc::seg_label::<TcpP>(log, k);
        let pre = gc::seg_pre_from::<TcpP>(init_endpoint(), log, k);
        let post = gc::seg_post_from::<TcpP>(init_endpoint(), log, k);
        let sent = opt_sent(gc::seg_sent::<TcpP>(log, k));
        let mid = DState { now: label.now, ..ds };
        let ds_ = Self::dstep(c, ds, i, log, k);
        let recv = match label.recv { Some(seg) => Some(net_pk(ds, i, seg)), None => None };
        let sentp = match sent { Some(seg) => Some(Packet { src: i as nat, seg, sent_at: label.now }), None => None };
        if let Some(seg) = label.recv {
            assert(in_net(ds, i, seg));
        }
        assert(seg_of(recv) == label.recv);
        assert(seg_of(sentp) == sent);
        assert(endpoint_step(c, label.now, pre, post, label.recv, sent, label.step));
        assert(ds_.eps =~= mid.eps.update(i, ds_.eps[i]));
        assert(next(c, ds, mid, DStep::Tick { t: label.now }));
        assert(next(c, mid, ds_, DStep::Ep { p: i as nat, step: label.step, recv, sent: sentp }));
        assert forall|j: int| 0 <= j < 2 && j != i implies #[trigger] ds_.eps[j] == ds.eps[j] by {}
    }
}

// ---------------------------------------------------------------------------------------------------
// The schedule and the fold: the port's names
// ---------------------------------------------------------------------------------------------------

/// Two certified endpoint logs.
pub open spec fn certs_ok(c: Config, logs: Seq<Seq<Entry>>) -> bool {
    &&& logs.len() == 2
    &&& forall|i: int| 0 <= i < 2 ==> log_inv(c, #[trigger] logs[i])
}

/// The clock reading of the `k`-th scheduled segment.
pub open spec fn now_at(logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> nat {
    seg_now(logs[sched[k]], count(sched, sched[k], k))
}

/// Every entry names an endpoint with a segment left to run, and the clock readings never go back.
pub open spec fn sched_ok(logs: Seq<Seq<Entry>>, sched: Seq<int>) -> bool {
    &&& forall|k: int| 0 <= k < sched.len() ==> 0 <= #[trigger] sched[k] < 2
            && count(sched, sched[k], k) < nsegs(logs[sched[k]])
    &&& forall|k: int| 0 < k < sched.len() ==> now_at(logs, sched, k - 1) <= #[trigger] now_at(logs, sched, k)
}

/// The model's state after the first `k` schedule entries (the library's fold).
pub open spec fn ds_at(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> DState {
    gc::ds_at::<TcpP>(c, logs, sched, k)
}

/// The environment (the network contract, NG-net and NG-host): a segment that consumes a segment runs after
/// the other endpoint sent it, and an endpoint opens once (one connection; several incarnations are S4's).
pub open spec fn causal(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() ==> {
        let i = sched[k];
        let j = count(sched, i, k);
        &&& (#[trigger] seg_recv(logs[sched[k]], count(sched, sched[k], k))) matches Some(seg) ==> in_net(ds_at(c, logs, sched, k), i, seg)
        &&& opens(seg_step(logs[i], j)) ==> ds_at(c, logs, sched, k).eps[i].incarnation == 0
    }
}

/// The packet schedule entry `k` consumes, if any.
pub open spec fn recv_pk(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> Option<Packet> {
    let i = sched[k];
    match seg_recv(logs[i], count(sched, i, k)) {
        Some(seg) => Some(net_pk(ds_at(c, logs, sched, k), i, seg)),
        None => None,
    }
}

/// The packet schedule entry `k` sends, if any.
pub open spec fn sent_pk(logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> Option<Packet> {
    let i = sched[k];
    match seg_sent(logs[i], count(sched, i, k)) {
        Some(seg) => Some(Packet { src: i as nat, seg, sent_at: now_at(logs, sched, k) }),
        None => None,
    }
}

/// Each schedule entry is two steps of the model: the clock moves to the segment's reading, then the
/// endpoint runs it.
pub open spec fn behavior_of(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> Seq<DState> {
    Seq::new((2 * sched.len() + 1) as nat, |m: int|
        if m % 2 == 0 { ds_at(c, logs, sched, m / 2) }
        else { DState { now: now_at(logs, sched, m / 2), ..ds_at(c, logs, sched, m / 2) } })
}

pub open spec fn steps_of(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> Seq<DStep> {
    Seq::new((2 * sched.len()) as nat, |m: int|
        if m % 2 == 0 { DStep::Tick { t: now_at(logs, sched, m / 2) } }
        else {
            let k = m / 2;
            let i = sched[k];
            DStep::Ep { p: i as nat, step: seg_step(logs[i], count(sched, i, k)), recv: recv_pk(c, logs, sched, k),
                sent: sent_pk(logs, sched, k) }
        })
}

pub proof fn lemma_count_bounds(sched: Seq<int>, i: int, k: int)
    requires 0 <= k <= sched.len(),
    ensures 0 <= count(sched, i, k) <= k,
    decreases k,
{
    if k > 0 { lemma_count_bounds(sched, i, k - 1); }
}

// ---------------------------------------------------------------------------------------------------
// The bridges to the library's premises
// ---------------------------------------------------------------------------------------------------

pub proof fn lemma_certs_ok(c: Config, logs: Seq<Seq<Entry>>)
    requires certs_ok(c, logs),
    ensures gc::certs_ok::<TcpP>(c, logs),
{
    assert forall|i: int| 0 <= i < 2 implies gc::node_cert_from::<TcpP>(init_endpoint(), #[trigger] logs[i], c) by {
        assert(log_inv(c, logs[i]));
    }
}

pub proof fn lemma_sched_ok(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>)
    requires logs.len() == 2, sched_ok(logs, sched),
    ensures gc::sched_ok::<TcpP>(c, logs, sched),
{
    assert forall|k: int| 0 <= k < sched.len() implies
        0 <= #[trigger] sched[k] < 2 && count(sched, sched[k], k) < gc::nsegs::<TcpP>(logs[sched[k]]) by {
        assert(0 <= sched[k] < 2 && count(sched, sched[k], k) < nsegs(logs[sched[k]]));
    }
}

/// What the fold keeps of the clock: after `k` entries it reads the `k - 1`-th segment's reading (0 at the start).
pub proof fn lemma_now_at(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int)
    requires logs.len() == 2, sched_ok(logs, sched), 0 <= k <= sched.len(),
    ensures
        k > 0 ==> ds_at(c, logs, sched, k).now == now_at(logs, sched, k - 1),
        k == 0 ==> ds_at(c, logs, sched, k).now == 0,
{
    if k > 0 {
        assert(0 <= sched[k - 1] < 2 && count(sched, sched[k - 1], k - 1) < nsegs(logs[sched[k - 1]]));
    }
}

/// The schedule and the network contract are the library's `causal`.
pub proof fn lemma_causal(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>)
    requires logs.len() == 2, sched_ok(logs, sched), causal(c, logs, sched),
    ensures gc::causal::<TcpP>(c, logs, sched),
{
    assert forall|k: int| 0 <= k < sched.len() implies
        TcpP::admits(c, gc::ds_at::<TcpP>(c, logs, sched, k), #[trigger] sched[k], logs[sched[k]], count(sched, sched[k], k)) by {
        let i = sched[k];
        let j = count(sched, i, k);
        assert(0 <= sched[k] < 2 && count(sched, sched[k], k) < nsegs(logs[sched[k]]));
        let ds = ds_at(c, logs, sched, k);
        lemma_now_at(c, logs, sched, k);
        if k > 0 { assert(now_at(logs, sched, k - 1) <= now_at(logs, sched, k)); }
        assert(ds.now <= seg_now(logs[i], j));
        if let Some(seg) = seg_recv(logs[i], j) {
            assert(in_net(ds, i, seg));
        }
    }
}

/// What the fold keeps: every endpoint is its log replayed to the start of the segment it runs next.
pub open spec fn ds_props(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> bool {
    let d = ds_at(c, logs, sched, k);
    &&& d.eps.len() == 2
    &&& forall|i: int| 0 <= i < 2 ==> #[trigger] d.eps[i] == seg_pre(logs[i], count(sched, i, k))
    &&& forall|i: int| 0 <= i < 2 ==> #[trigger] count(sched, i, k) <= nsegs(logs[i])
    &&& k > 0 ==> d.now == now_at(logs, sched, k - 1)
    &&& k == 0 ==> d.now == 0
}

pub proof fn lemma_ds_props(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int)
    requires certs_ok(c, logs), sched_ok(logs, sched), causal(c, logs, sched), 0 <= k <= sched.len(),
    ensures ds_props(c, logs, sched, k),
{
    lemma_certs_ok(c, logs);
    lemma_sched_ok(c, logs, sched);
    lemma_causal(c, logs, sched);
    gc::lemma_ds_at_props::<TcpP>(c, logs, sched, k);
    lemma_now_at(c, logs, sched, k);
    let d = ds_at(c, logs, sched, k);
    assert forall|i: int| 0 <= i < 2 implies #[trigger] d.eps[i] == seg_pre(logs[i], count(sched, i, k)) by {
        assert(TcpP::node_of(d, i) == d.eps[i]);
    }
}

// ---------------------------------------------------------------------------------------------------
// The fine-grained behavior: two model steps per schedule entry
// ---------------------------------------------------------------------------------------------------

/// The clock step of schedule entry `k`.
#[verifier::spinoff_prover]
proof fn lemma_tick_next(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int)
    requires certs_ok(c, logs), sched_ok(logs, sched), causal(c, logs, sched), 0 <= k < sched.len(),
    ensures next(c, behavior_of(c, logs, sched)[2 * k], behavior_of(c, logs, sched)[2 * k + 1], steps_of(c, logs, sched)[2 * k]),
{
    let b = behavior_of(c, logs, sched);
    let st = steps_of(c, logs, sched);
    lemma_ds_props(c, logs, sched, k);
    let d = ds_at(c, logs, sched, k);
    assert((2 * k) / 2 == k && (2 * k) % 2 == 0);
    assert((2 * k + 1) / 2 == k && (2 * k + 1) % 2 == 1);
    assert(b[2 * k] == d);
    assert(b[2 * k + 1] == (DState { now: now_at(logs, sched, k), ..d }));
    assert(st[2 * k] == (DStep::Tick { t: now_at(logs, sched, k) }));
    if k > 0 { assert(now_at(logs, sched, k - 1) <= now_at(logs, sched, k)); }
}

/// The endpoint step of schedule entry `k`.
#[verifier::spinoff_prover]
proof fn lemma_node_next(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int)
    requires certs_ok(c, logs), sched_ok(logs, sched), causal(c, logs, sched), 0 <= k < sched.len(),
    ensures next(c, behavior_of(c, logs, sched)[2 * k + 1], behavior_of(c, logs, sched)[2 * k + 2], steps_of(c, logs, sched)[2 * k + 1]),
{
    let b = behavior_of(c, logs, sched);
    let st = steps_of(c, logs, sched);
    lemma_ds_props(c, logs, sched, k);
    let d = ds_at(c, logs, sched, k);
    let i = sched[k];
    let j = count(sched, i, k);
    lemma_count_bounds(sched, i, k);
    assert((2 * k + 1) / 2 == k && (2 * k + 1) % 2 == 1);
    assert((2 * k + 2) / 2 == k + 1 && (2 * k + 2) % 2 == 0);
    let mid = DState { now: now_at(logs, sched, k), ..d };
    assert(b[2 * k + 1] == mid);
    assert(b[2 * k + 2] == ds_at(c, logs, sched, k + 1));
    assert(st[2 * k + 1] == (DStep::Ep { p: i as nat, step: seg_step(logs[i], j), recv: recv_pk(c, logs, sched, k),
        sent: sent_pk(logs, sched, k) }));
    assert(0 <= sched[k] < 2 && count(sched, sched[k], k) < nsegs(logs[sched[k]]));
    assert(log_inv(c, logs[i]));
    lemma_seg(c, logs[i], j);
    assert(d.eps[i] == seg_pre(logs[i], j));
    let d2 = ds_at(c, logs, sched, k + 1);
    assert(d2 == TcpP::dstep(c, d, i, logs[i], j));
    if let Some(seg) = seg_recv(logs[i], j) {
        assert(in_net(d, i, seg));
    }
    assert(seg_of(recv_pk(c, logs, sched, k)) == seg_recv(logs[i], j));
    assert(seg_of(sent_pk(logs, sched, k)) == seg_sent(logs[i], j));
    assert(d2.eps =~= mid.eps.update(i, d2.eps[i]));
}

/// THE COMPOSITION THEOREM: two certified endpoint logs, interleaved by a schedule whose clock never goes
/// back and under which every consumed segment had been sent by the other endpoint and each endpoint opens
/// once, form a behavior of the two-endpoint model.
#[verifier::spinoff_prover]
pub proof fn theorem_compose(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>)
    requires certs_ok(c, logs), sched_ok(logs, sched), causal(c, logs, sched),
    ensures is_behavior(c, behavior_of(c, logs, sched), steps_of(c, logs, sched)),
{
    let b = behavior_of(c, logs, sched);
    let st = steps_of(c, logs, sched);
    lemma_ds_props(c, logs, sched, 0);
    assert(b[0] == ds_at(c, logs, sched, 0));
    assert(init(b[0]));
    assert forall|m: int| 0 <= m < st.len() implies #[trigger] next(c, b[m], b[m + 1], st[m]) by {
        let k = m / 2;
        assert(m == 2 * k || m == 2 * k + 1) by (nonlinear_arith) requires k == m / 2, 0 <= m;
        assert(0 <= k < sched.len()) by (nonlinear_arith) requires k == m / 2, 0 <= m < 2 * sched.len();
        if m == 2 * k {
            lemma_tick_next(c, logs, sched, k);
        } else {
            lemma_node_next(c, logs, sched, k);
        }
    }
}

/// S1–S3 between a receiver `y` and the sender `x`.
pub open spec fn streams_ok(y: Endpoint, x: Endpoint) -> bool {
    // S1: what the application read is a prefix of what the peer application wrote
    &&& y.consumed <= x.out.len() && y.app_in == x.out.subrange(0, y.consumed as int)
    // S2: what the peer counts as acknowledged was received, with the peer's value
    &&& forall|j: nat| j + 1 < x.una && j < x.out.len() ==> #[trigger] y.rcvd.contains_key(j) && y.rcvd[j] == x.out[j as int]
    // S3: after the peer's FIN, the received stream is exactly what the peer wrote
    &&& y.peer_fin matches Some(f) ==> x.fin_queued && f == x.out.len() && range(y.rcvd, 0, f) == x.out
}

/// S1–S3 at any point `k` of the schedule, between endpoint `p` and the other, for what their logs replay
/// to there.
#[verifier::spinoff_prover]
pub proof fn theorem_compose_streams(c: Config, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int, p: nat)
    requires certs_ok(c, logs), sched_ok(logs, sched), causal(c, logs, sched), 0 <= k <= sched.len(), p < 2,
    ensures streams_ok(ds_at(c, logs, sched, k).eps[p as int], ds_at(c, logs, sched, k).eps[other(p) as int]),
{
    theorem_compose(c, logs, sched);
    let b = behavior_of(c, logs, sched);
    let st = steps_of(c, logs, sched);
    let i = 2 * k;
    assert(i / 2 == k && i % 2 == 0);
    assert(b[i] == ds_at(c, logs, sched, k));
    crate::protocol::Tcp::stream::theorem_s1_prefix(c, b, st, i, p);
    assert forall|j: nat| j + 1 < b[i].eps[other(p) as int].una && j < b[i].eps[other(p) as int].out.len()
        implies #[trigger] b[i].eps[p as int].rcvd.contains_key(j) && b[i].eps[p as int].rcvd[j] == b[i].eps[other(p) as int].out[j as int] by {
        assert(other(other(p)) == p);
        crate::protocol::Tcp::stream::theorem_s2_acked_received(c, b, st, i, other(p), j);
    }
    if let Some(f) = b[i].eps[p as int].peer_fin {
        crate::protocol::Tcp::stream::theorem_s3_clean_close(c, b, st, i, p, f);
    }
}

} // verus!
