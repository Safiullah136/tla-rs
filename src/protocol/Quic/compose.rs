//! [Q4c] Composition and the run theorem, on the shared library (docs/ghost-log/quinn/roadmap.md Q4c), as TCP's
//! (`protocol::Tcp::compose`). Two certified endpoint logs (what the port's coupling keeps: `log_inv` from a fresh
//! endpoint), interleaved by a schedule under which every frame consumed is in the network from the other side,
//! form a behavior of the two-endpoint model (`dist.rs`). On it, both endpoints satisfy `inv` (P1–P5) at every
//! point, and every read hands over what the peer application wrote, each offset once (P6, `delivery.rs`).
//!
//! The segments, the schedule, the fold and its invariant are the library's (`ghost_log_compose`); the run theorem,
//! which builds the schedule from a run, is `ghost_log_run`'s. This module is quinn's instance: the model's state,
//! one segment as one endpoint step, the environment premise, and the bridge from the port's `log_inv`.
use vstd::prelude::*;
use super::types::*;
use super::endpoint::*;
use super::safety::*;
use super::dist::*;
use super::delivery::*;
use super::ghost_log::*;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::protocol::ghost_log_run as gr;
use crate::protocol::ghost_log_run::RunProtocol;
use crate::protocol::ghost_log_core::{is_mark, boundaries, lemma_boundaries_basic, lemma_replay_from_push_passive, replay_from};
pub use crate::protocol::ghost_log_compose::count;

verus! {

/// The connection's configuration: each side's constants and its fresh initial endpoint (its transport parameters).
pub struct QCfg {
    pub cc: Config,
    pub cs: Config,
    pub ec: Endpoint,
    pub es: Endpoint,
}

/// Node 0 is the client, node 1 the server.
pub open spec fn side_of(i: int) -> Side {
    if i == 0 { Side::Client } else { Side::Server }
}

pub open spec fn with_ep(ds: DState, p: Side, e: Endpoint) -> DState {
    match p {
        Side::Client => DState { client: e, ..ds },
        Side::Server => DState { server: e, ..ds },
    }
}

pub open spec fn ds_init(q: QCfg) -> DState {
    DState { client: q.ec, server: q.es, net: Set::empty() }
}

impl ComposeProtocol for QuicP {
    type Cfg = QCfg;
    type DState = DState;

    open spec fn n(q: QCfg) -> int { 2 }
    open spec fn cfg_ok(q: QCfg) -> bool { fresh(q.ec, Side::Client) && fresh(q.es, Side::Server) }
    open spec fn consts(q: QCfg, i: int) -> Config { cfg(q.cc, q.cs, side_of(i)) }
    open spec fn init_of(q: QCfg, i: int) -> Endpoint { ep(ds_init(q), side_of(i)) }
    open spec fn node_of(ds: DState, i: int) -> Endpoint { ep(ds, side_of(i)) }
    open spec fn dinit(q: QCfg) -> DState { ds_init(q) }
    /// Endpoint `i` runs segment `k`: it moves to its state after the segment, and the network gains the frame the
    /// segment emitted.
    open spec fn dstep(q: QCfg, ds: DState, i: int, log: Seq<Entry>, k: int) -> DState {
        let p = side_of(i);
        let ds1 = with_ep(ds, p, gc::seg_post_from::<QuicP>(Self::init_of(q, i), log, k));
        match opt_sent(gc::seg_sent::<QuicP>(log, k)) {
            Some(f) => DState { net: ds.net.insert(Packet { src: p, frame: f }), ..ds1 },
            None => ds1,
        }
    }
    open spec fn dnext(q: QCfg, ds: DState, ds_: DState) -> bool {
        exists|d: DStep| #[trigger] next(q.cc, q.cs, ds, ds_, d)
    }
    open spec fn dinv(q: QCfg, ds: DState) -> bool { true }
    /// What the network guarantees before the segment runs: the frame it consumes was emitted by the other side.
    open spec fn admits(q: QCfg, ds: DState, i: int, log: Seq<Entry>, k: int) -> bool {
        gc::seg_label::<QuicP>(log, k).recv matches Some(f) ==> ds.net.contains(Packet { src: other(side_of(i)), frame: f })
    }

    proof fn lemma_init(q: QCfg) {
    }

    proof fn lemma_step(q: QCfg, ds: DState, i: int, log: Seq<Entry>, k: int) {
        gc::lemma_seg_facts::<QuicP>(Self::init_of(q, i), log, Self::consts(q, i), k);
        let label = gc::seg_label::<QuicP>(log, k);
        let p = side_of(i);
        let ds_ = Self::dstep(q, ds, i, log, k);
        let sent = opt_sent(gc::seg_sent::<QuicP>(log, k));
        let d = DStep { p, step: label.step, recv: label.recv, sent };
        assert(endpoint_step(cfg(q.cc, q.cs, p), ep(ds, p), ep(ds_, p), label.recv, sent, label.step));
        assert(ep(ds_, other(p)) == ep(ds, other(p)));
        assert(next(q.cc, q.cs, ds, ds_, d));
    }
}

// ---------------------------------------------------------------------------------------------------
// The bridge from the port's certificate, and the behavior with its steps
// ---------------------------------------------------------------------------------------------------

/// Two certified endpoint logs from fresh endpoints: what each side's port keeps while coupled (`coupled_live`).
pub open spec fn certs_ok(q: QCfg, logs: Seq<Seq<Entry>>) -> bool {
    &&& QuicP::cfg_ok(q)
    &&& logs.len() == 2
    &&& log_inv(q.cc, q.ec, logs[0])
    &&& log_inv(q.cs, q.es, logs[1])
}

/// The port's coupling starts from a fresh endpoint (`ghost_log::fresh_endpoint`, `couple::coupled_ghost`) of its own
/// side; that is `dist::fresh` for that side. So each side's `coupled_live` gives its half of `certs_ok`.
pub proof fn lemma_fresh_side(e: Endpoint, me: Side)
    requires fresh_endpoint(e), e.me == me,
    ensures fresh(e, me),
{
    let (m, ll, rl, w, pmd) = choose|m: Side, ll: DirPair, rl: DirPair, w: nat, pmd: nat|
        e == #[trigger] init_endpoint(m, ll, rl, w, pmd);
    assert(e == init_endpoint(m, ll, rl, w, pmd));
}

pub proof fn lemma_certs_ok(q: QCfg, logs: Seq<Seq<Entry>>)
    requires certs_ok(q, logs),
    ensures gc::certs_ok::<QuicP>(q, logs),
{
    assert forall|i: int| 0 <= i < 2 implies
        gc::node_cert_from::<QuicP>(QuicP::init_of(q, i), #[trigger] logs[i], QuicP::consts(q, i)) by {
        if i == 0 {
            assert(log_inv(q.cc, q.ec, logs[0]));
        } else {
            assert(log_inv(q.cs, q.es, logs[1]));
        }
    }
}

/// Marks do not move the replay.
proof fn lemma_replay_marks(s0: Endpoint, log: Seq<Entry>, lo: int, hi: int)
    requires 0 <= lo <= hi <= log.len(), forall|k: int| lo <= k < hi ==> is_mark::<QuicP>(#[trigger] log[k]),
    ensures replay_from::<QuicP>(s0, log.take(hi)) == replay_from::<QuicP>(s0, log.take(lo)),
    decreases hi - lo,
{
    if hi > lo {
        lemma_replay_marks(s0, log, lo, hi - 1);
        assert(log.take(hi) =~= log.take(hi - 1).push(log[hi - 1]));
        lemma_replay_from_push_passive::<QuicP>(s0, log.take(hi - 1), log[hi - 1]);
    }
}

/// After its last segment, a certified log is where it replays to.
pub proof fn lemma_seg_pre_end(c: Config, s0: Endpoint, log: Seq<Entry>)
    requires log_inv(c, s0, log),
    ensures gc::seg_pre_from::<QuicP>(s0, log, gc::nsegs::<QuicP>(log)) == replay(s0, log),
{
    lemma_boundaries_basic::<QuicP>(log);
    let b = boundaries::<QuicP>(log);
    assert(b[b.len() - 1] == b.last());
    lemma_replay_marks(s0, log, b.last(), log.len() as int);
    assert(log.take(log.len() as int) =~= log);
}

/// The model's state after the first `k` schedule entries.
pub open spec fn ds_at(q: QCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> DState {
    gc::ds_at::<QuicP>(q, logs, sched, k)
}

pub open spec fn behavior_of(q: QCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> Seq<DState> {
    gc::behavior_of::<QuicP>(q, logs, sched)
}

/// The model step each schedule entry takes.
pub open spec fn steps_of(q: QCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> Seq<DStep> {
    Seq::new(sched.len(), |k: int| choose|d: DStep| #[trigger] next(q.cc, q.cs,
        behavior_of(q, logs, sched)[k], behavior_of(q, logs, sched)[k + 1], d))
}

/// THE COMPOSITION THEOREM: two certified endpoint logs, interleaved by a schedule under which every consumed frame
/// had been emitted by the other side, form a behavior of the two-endpoint model; each endpoint is, at every point,
/// its log replayed to the start of the segment it runs next.
pub proof fn theorem_compose(q: QCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>)
    requires certs_ok(q, logs), gc::sched_ok::<QuicP>(q, logs, sched), gc::causal::<QuicP>(q, logs, sched),
    ensures
        is_behavior(q.cc, q.cs, behavior_of(q, logs, sched), steps_of(q, logs, sched)),
        forall|k: int| 0 <= k <= sched.len() ==> gc::ds_props::<QuicP>(q, logs, sched, k, #[trigger] ds_at(q, logs, sched, k)),
{
    lemma_certs_ok(q, logs);
    gc::theorem_compose::<QuicP>(q, logs, sched);
    let b = behavior_of(q, logs, sched);
    let st = steps_of(q, logs, sched);
    assert(init(b[0]));
    assert forall|k: int| 0 <= k < st.len() implies #[trigger] next(q.cc, q.cs, b[k], b[k + 1], st[k]) by {
        assert(QuicP::dnext(q, b[k], b[k + 1]));
    }
}

/// P1–P6 at one point of the composed behavior: both endpoints satisfy the invariant (P1–P5 follow from it,
/// `safety.rs`), and the step taken there, if it is a read, hands the application what the peer application wrote
/// at those offsets, none of them delivered before (P6).
pub open spec fn safe_at(q: QCfg, b: Seq<DState>, st: Seq<DStep>, k: int) -> bool {
    &&& inv(b[k].client) && inv(b[k].server)
    &&& p6_read(ep(b[k], other(st[k].p)), ep(b[k], st[k].p), ep(b[k + 1], st[k].p), st[k].step)
}

/// The composition with the properties: at every schedule entry, P1–P6 hold for the endpoints' replayed states.
pub proof fn theorem_compose_safety(q: QCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int)
    requires
        certs_ok(q, logs), gc::sched_ok::<QuicP>(q, logs, sched), gc::causal::<QuicP>(q, logs, sched),
        0 <= k < sched.len(),
    ensures safe_at(q, behavior_of(q, logs, sched), steps_of(q, logs, sched), k),
{
    theorem_compose(q, logs, sched);
    let b = behavior_of(q, logs, sched);
    let st = steps_of(q, logs, sched);
    lemma_behavior_dinv(q.cc, q.cs, b, st, k);
    theorem_p6(q.cc, q.cs, b, st, k);
}

// ---------------------------------------------------------------------------------------------------
// The run theorem's instance
// ---------------------------------------------------------------------------------------------------

impl RunProtocol for QuicP {
    /// A frame as the network carries it: its sender and the frame.
    type Pkt = Packet;

    open spec fn consumed(q: QCfg, i: int, log: Seq<Entry>, k: int) -> Option<Packet> {
        match gc::seg_label::<QuicP>(log, k).recv {
            Some(f) => Some(Packet { src: other(side_of(i)), frame: f }),
            None => None,
        }
    }
    open spec fn emits(q: QCfg, j: int, log: Seq<Entry>, k: int, p: Packet) -> bool {
        p.src == side_of(j) && opt_sent(gc::seg_sent::<QuicP>(log, k)) == Some(p.frame)
    }
    open spec fn in_net(q: QCfg, ds: DState, p: Packet) -> bool { ds.net.contains(p) }
    /// QUIC needs nothing of an endpoint's own log beyond the frame (TCP's one-incarnation scope has no analogue).
    open spec fn node_scope(q: QCfg, i: int, log: Seq<Entry>) -> bool { true }

    proof fn lemma_emits_in_net(q: QCfg, ds: DState, j: int, log: Seq<Entry>, k: int, p: Packet) {
        assert(p == Packet { src: side_of(j), frame: p.frame });
    }

    proof fn lemma_in_net_kept(q: QCfg, ds: DState, j: int, log: Seq<Entry>, k: int, p: Packet) {
    }

    proof fn lemma_admits(q: QCfg, ds: DState, i: int, log: Seq<Entry>, k: int) {
    }
}

/// THE RUN THEOREM FOR TWO ENDPOINTS: two certified endpoint logs of a run in which each endpoint runs one call at a
/// time and every frame consumed was emitted by the other side in a call that began earlier (`ghost_log_run::run_ok`)
/// have a schedule that runs every segment once, under which the logs form a behavior of the model and P1–P6 hold at
/// every point.
pub proof fn theorem_run_safety(q: QCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires certs_ok(q, logs), gr::run_ok::<QuicP>(q, logs, stamp),
    ensures
        gc::sched_ok::<QuicP>(q, logs, sched),
        gc::causal::<QuicP>(q, logs, sched),
        forall|i: int| 0 <= i < 2 ==> #[trigger] count(sched, i, sched.len() as int) == gc::nsegs::<QuicP>(logs[i]),
        is_behavior(q.cc, q.cs, behavior_of(q, logs, sched), steps_of(q, logs, sched)),
        forall|k: int| 0 <= k < sched.len() ==>
            #[trigger] safe_at(q, behavior_of(q, logs, sched), steps_of(q, logs, sched), k),
        // at the end, each endpoint is where its log replays to, and satisfies the invariant
        ds_at(q, logs, sched, sched.len() as int).client == replay(q.ec, logs[0]),
        ds_at(q, logs, sched, sched.len() as int).server == replay(q.es, logs[1]),
        inv(replay(q.ec, logs[0])) && inv(replay(q.es, logs[1])),
{
    lemma_certs_ok(q, logs);
    let sched = gr::theorem_run::<QuicP>(q, logs, stamp);
    theorem_compose(q, logs, sched);
    let n = sched.len() as int;
    let d = ds_at(q, logs, sched, n);
    assert(gc::ds_props::<QuicP>(q, logs, sched, n, d));
    assert(count(sched, 0, n) == gc::nsegs::<QuicP>(logs[0]));
    assert(count(sched, 1, n) == gc::nsegs::<QuicP>(logs[1]));
    assert(QuicP::node_of(d, 0) == replay_from::<QuicP>(QuicP::init_of(q, 0), logs[0].take(gc::seg_lo::<QuicP>(logs[0], count(sched, 0, n)))));
    assert(QuicP::node_of(d, 1) == replay_from::<QuicP>(QuicP::init_of(q, 1), logs[1].take(gc::seg_lo::<QuicP>(logs[1], count(sched, 1, n)))));
    lemma_seg_pre_end(q.cc, q.ec, logs[0]);
    lemma_seg_pre_end(q.cs, q.es, logs[1]);
    let b = behavior_of(q, logs, sched);
    let st = steps_of(q, logs, sched);
    lemma_behavior_dinv(q.cc, q.cs, b, st, n);
    assert(b[n] == d);
    assert forall|k: int| 0 <= k < sched.len() implies
        #[trigger] safe_at(q, behavior_of(q, logs, sched), steps_of(q, logs, sched), k) by {
        theorem_compose_safety(q, logs, sched, k);
    }
    sched
}

} // verus!
