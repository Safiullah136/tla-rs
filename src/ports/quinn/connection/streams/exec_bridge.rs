//! [Q8-6] quinn's stream layer as an instance of the run model (`protocol/ghost_log_exec.rs`;
//! docs/ghost-log/quinn/roadmap.md §9), as smoltcp's (`ports/smoltcp/exec_bridge.rs`), with one difference: the two
//! I/O records are the port's own (Q8-2), not read off the log. `StreamsState` keeps the frames it wrote through
//! its send interfaces and the frames its receive entry points were handed; the coupling says that they are the
//! log's sends and receipts (`couple::io_rec`), so the two halves of IOMatch at a call boundary follow from the
//! invariant instead of holding by construction.
//!
//! A segment of the log carries the frame it consumes in its `Close` label, and every entry point leaves the log
//! closed, so the receipt is read at the `Close` (`at_close`).
//!
//! What stays trusted (P1 to P3 at this wire): an endpoint's calls do not overlap; a frame a call was handed was
//! written by a call of the other endpoint that had returned before. C1 and C2 of `run_ok` are not premises.

use vstd::prelude::*;
use crate::protocol::Quic::types as qt;
use crate::protocol::Quic::types::{Side, Frame, other};
use crate::protocol::Quic::ghost_log::{QuicP, Entry, Rec, grows_by, log_inv};
use crate::protocol::Quic::dist::Packet;
use crate::protocol::Quic::compose as qcomp;
use crate::protocol::Quic::compose::{QCfg, side_of};
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_core as gk;
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::ExecBridge;
use crate::protocol::ghost_log_run::RunProtocol;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use super::couple;
use super::state::{StreamsState, port_cfg, port_logs, theorem_port_run};

verus! {

/// A frame as the network carries it, from side `s`.
pub open spec fn from_side(s: Side) -> spec_fn(Frame) -> Packet {
    |f: Frame| Packet { src: s, frame: f }
}

/// The node a side is.
pub open spec fn node_of(s: Side) -> int {
    match s { Side::Client => 0, Side::Server => 1 }
}

// ---------------------------------------------------------------
// The bridge
// ---------------------------------------------------------------

/// The run model's view of QUIC's wire: the model's packets (sending side, frame).
pub struct QuicWire;

impl ExecBridge<QuicP> for QuicWire {
    type Wire = Packet;

    open spec fn reads(&self, q: QCfg, i: int, e: Entry, w: Packet) -> bool {
        couple::recv_of()(e) == Option::Some(w.frame) && w.src == other(side_of(i))
    }

    open spec fn recorded(&self, q: QCfg, j: int, l: Seq<Entry>, w: Packet) -> bool {
        w.src == side_of(j) && exists|t: int| 0 <= t < l.len() && couple::sent_of()(#[trigger] l[t]) == Option::Some(w.frame)
    }

    open spec fn dst(&self, q: QCfg, w: Packet) -> int {
        node_of(other(w.src))
    }

    open spec fn is_rcv(&self, e: Entry) -> bool { e matches gk::Entry::Close(l) && l.recv is Some }

    open spec fn rcv_pos(&self, q: QCfg, log: Seq<Entry>, k: int) -> int { gc::seg_hi::<QuicP>(log, k) - 1 }

    open spec fn at_close(&self) -> bool { true }

    proof fn lemma_consumed_pos(&self, q: QCfg, i: int, log: Seq<Entry>, k: int) {
        gc::lemma_seg_facts::<QuicP>(QuicP::init_of(q, i), log, QuicP::consts(q, i), k);
    }

    proof fn lemma_bridge(&self, q: QCfg, i: int, li: Seq<Entry>, k: int, j: int, lj: Seq<Entry>, h: int, w: Packet) {
        gc::lemma_seg_facts::<QuicP>(QuicP::init_of(q, i), li, QuicP::consts(q, i), k);
        // The packet the step consumes is the one its Close names: `w`.
        assert(QuicP::consumed(q, i, li, k) == Option::Some(w));
        // `j` recorded it below `h`, inside a closed segment, which sends one frame at most.
        let lt = lj.take(h);
        let t = choose|t: int| 0 <= t < lt.len() && couple::sent_of()(#[trigger] lt[t]) == Option::Some(w.frame);
        assert(lt[t] == lj[t]);
        assert(lj[t] is Send && lj[t]->Send_1 == w.frame && w.src == side_of(j));
        let k1 = gx::lemma_seg_containing::<QuicP>(lj, t);
        gc::lemma_seg_facts::<QuicP>(QuicP::init_of(q, j), lj, QuicP::consts(q, j), k1);
        gx::lemma_send_between::<QuicP>(lj, gc::seg_lo::<QuicP>(lj, k1), gc::seg_hi::<QuicP>(lj, k1), t);
        let sent = gc::seg_sent::<QuicP>(lj, k1);
        assert(sent.contains(w.frame));
        assert(sent.len() <= 1);
        assert(sent[0] == w.frame);
        assert(QuicP::emits(q, j, lj, k1, w));
        assert(!gk::is_mark::<QuicP>(lj[t]));
        assert(0 <= k1 < gc::nsegs::<QuicP>(lj) && gc::seg_lo::<QuicP>(lj, k1) <= t < gc::seg_hi::<QuicP>(lj, k1) && t < h
            && !gk::is_mark::<QuicP>(lj[t]) && QuicP::emits(q, j, lj, k1, QuicP::consumed(q, i, li, k)->Some_0));
    }
}

// ---------------------------------------------------------------
// Runs of endpoints
// ---------------------------------------------------------------

/// One call of an endpoint's stream layer: what every verified entry point ensures while the coupling holds (the
/// step contract: `coupled` kept, the log extended by whole records, from the same start and constants).
pub open spec fn q_call(a: StreamsState, b: StreamsState) -> bool {
    &&& b.coupled()
    &&& b.spec_g0() == a.spec_g0() && b.spec_gc() == a.spec_gc()
    &&& exists|rs: Seq<Rec>| #[trigger] grows_by(a.spec_glog(), b.spec_glog(), rs)
}

/// An endpoint whose coupling has just started: what `set_params` ensures.
pub open spec fn q_fresh(a: StreamsState) -> bool {
    &&& a.coupled()
    &&& a.spec_glog() == Seq::<Entry>::empty()
}

/// Endpoint `i`'s run as the run model sees it: its logs at the call boundaries, its two I/O records there (tagged
/// with the side that sent each frame), and the calls' times.
pub open spec fn q_run(i: int, st: Seq<StreamsState>, ts: Seq<int>, te: Seq<int>) -> gx::NodeRun<QuicP, Packet> {
    gx::NodeRun {
        logs: Seq::new(st.len(), |x: int| st[x].spec_glog()),
        sent: Seq::new(st.len(), |x: int| st[x].sent_rec().map_values(from_side(side_of(i)))),
        recvd: Seq::new(st.len(), |x: int| st[x].recvd_rec().map_values(from_side(other(side_of(i))))),
        ts: ts,
        te: te,
    }
}

/// Endpoint `i`'s run: a freshly coupled endpoint, each call a verified entry point, one call at a time (P1).
pub open spec fn q_run_ok(i: int, st: Seq<StreamsState>, ts: Seq<int>, te: Seq<int>) -> bool {
    &&& st.len() == ts.len() + 1
    &&& te.len() == ts.len()
    &&& q_fresh(st[0])
    &&& forall|x: int| 0 <= x < ts.len() ==> #[trigger] q_call(st[x], st[x + 1])
    &&& gx::timing_ok(q_run(i, st, ts, te))
}

/// Every boundary keeps the coupling, the start and the constants.
pub proof fn lemma_q_kept(i: int, st: Seq<StreamsState>, ts: Seq<int>, te: Seq<int>, x: int)
    requires q_run_ok(i, st, ts, te), 0 <= x < st.len(),
    ensures st[x].coupled(), st[x].spec_g0() == st[0].spec_g0(), st[x].spec_gc() == st[0].spec_gc(),
    decreases x,
{
    if x > 0 {
        let x1 = x - 1;
        lemma_q_kept(i, st, ts, te, x1);
        assert(q_call(st[x1], st[x1 + 1]));
    }
}

/// A record that grows, tagged, grows.
pub proof fn lemma_map_grows(a: Seq<Frame>, b: Seq<Frame>, f: spec_fn(Frame) -> Packet)
    requires gx::grows(a, b),
    ensures gx::grows(a.map_values(f), b.map_values(f)),
{
    assert(b.map_values(f).take(a.len() as int) =~= a.map_values(f)) by {
        assert forall|k: int| 0 <= k < a.len() implies b.map_values(f).take(a.len() as int)[k] == #[trigger] a.map_values(f)[k] by {
            assert(b.take(a.len() as int)[k] == a[k]);
        }
    }
}

/// The step contracts and the coupling's IOMatch clause give the run model's per-call guarantees.
pub proof fn lemma_q_node_ok(i: int, st: Seq<StreamsState>, ts: Seq<int>, te: Seq<int>, q: QCfg)
    requires
        q_run_ok(i, st, ts, te), 0 <= i < 2,
        QuicP::init_of(q, i) == st[0].spec_g0(), QuicP::consts(q, i) == st[0].spec_gc(),
    ensures gx::node_ok::<QuicP, QuicWire>(QuicWire, q, i, q_run(i, st, ts, te)),
{
    let r = q_run(i, st, ts, te);
    let b = QuicWire;
    let fs = from_side(side_of(i));
    let fr = from_side(other(side_of(i)));
    assert(gx::shape_ok(r));
    st[0].lemma_exec_cert();
    assert(gx::picks::<QuicP, Frame>(Seq::<Entry>::empty(), couple::recv_of()) =~= Seq::<Frame>::empty());
    assert(r.recvd[0].len() == 0);
    assert forall|x: int| 0 <= x < gx::ncalls(r) implies #[trigger] gx::call_ok(r, x) by {
        assert(q_call(st[x], st[x + 1]));
        lemma_q_kept(i, st, ts, te, x);
        lemma_q_kept(i, st, ts, te, x + 1);
        st[x].lemma_exec_cert();
        st[x + 1].lemma_exec_cert();
        let la = st[x].spec_glog();
        let lb = st[x + 1].spec_glog();
        let rs = choose|rs: Seq<Rec>| #[trigger] grows_by(la, lb, rs);
        assert(lb.take(la.len() as int) =~= la);
        gx::lemma_picks_grows::<QuicP, Frame>(la, lb, couple::sent_of());
        gx::lemma_picks_grows::<QuicP, Frame>(la, lb, couple::recv_of());
        lemma_map_grows(st[x].sent_rec(), st[x + 1].sent_rec(), fs);
        lemma_map_grows(st[x].recvd_rec(), st[x + 1].recvd_rec(), fr);
    }
    assert forall|x: int| 0 <= x <= gx::ncalls(r) implies #[trigger] gx::bound_ok::<QuicP, QuicWire>(b, q, i, r, x) by {
        lemma_q_kept(i, st, ts, te, x);
        st[x].lemma_exec_cert();
        let l = st[x].spec_glog();
        let sent = st[x].sent_rec();
        let recvd = st[x].recvd_rec();
        assert(r.logs[x] == l && r.sent[x] == sent.map_values(fs) && r.recvd[x] == recvd.map_values(fr));
        assert forall|u: int| 0 <= u < r.sent[x].len() implies b.recorded(q, i, l, #[trigger] r.sent[x][u]) by {
            gx::lemma_picks_from::<QuicP, Frame>(l, couple::sent_of(), u);
            assert(r.sent[x][u] == Packet { src: side_of(i), frame: sent[u] });
        }
        assert forall|p: int| 0 <= p < l.len() && b.is_rcv(#[trigger] l[p]) implies
            exists|t: int| 0 <= t < r.recvd[x].len() && b.reads(q, i, l[p], #[trigger] r.recvd[x][t]) by {
            gx::lemma_picks_has::<QuicP, Frame>(l, couple::recv_of(), p);
            let t = choose|t: int| 0 <= t < recvd.len() && #[trigger] recvd[t] == couple::recv_of()(l[p])->Some_0;
            assert(r.recvd[x][t] == Packet { src: other(side_of(i)), frame: recvd[t] });
            assert(b.reads(q, i, l[p], r.recvd[x][t]));
        }
        assert(gk::fully_closed::<QuicP>(l));
    }
}

/// [Q8-6] quinn's stream layer, end to end, for every run: a client and a server whose couplings have just started,
/// each call a verified entry point, under P1 to P3 (`timing_ok` per endpoint, `net_ok` across them), have a schedule
/// of their calls under which their logs form a behavior of the two-endpoint model; at every step of it P1 to P6
/// hold, and it ends at the endpoints the two hold now. `run_ok` is not a premise.
pub proof fn theorem_exec_quinn(sa: Seq<StreamsState>, sb: Seq<StreamsState>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires
        ts.len() == 2, te.len() == 2,
        q_run_ok(0, sa, ts[0], te[0]),
        q_run_ok(1, sb, ts[1], te[1]),
        sa[0].spec_g0().me == Side::Client, sb[0].spec_g0().me == Side::Server,
        gx::net_ok::<QuicP, QuicWire>(QuicWire, port_cfg(sa[sa.len() - 1], sb[sb.len() - 1]),
            seq![q_run(0, sa, ts[0], te[0]), q_run(1, sb, ts[1], te[1])]),
    ensures
        crate::protocol::Quic::dist::is_behavior(sa[sa.len() - 1].spec_gc(), sb[sb.len() - 1].spec_gc(),
            qcomp::behavior_of(port_cfg(sa[sa.len() - 1], sb[sb.len() - 1]), port_logs(sa[sa.len() - 1], sb[sb.len() - 1]), sched),
            qcomp::steps_of(port_cfg(sa[sa.len() - 1], sb[sb.len() - 1]), port_logs(sa[sa.len() - 1], sb[sb.len() - 1]), sched)),
        forall|k: int| 0 <= k < sched.len() ==> #[trigger] qcomp::safe_at(port_cfg(sa[sa.len() - 1], sb[sb.len() - 1]),
            qcomp::behavior_of(port_cfg(sa[sa.len() - 1], sb[sb.len() - 1]), port_logs(sa[sa.len() - 1], sb[sb.len() - 1]), sched),
            qcomp::steps_of(port_cfg(sa[sa.len() - 1], sb[sb.len() - 1]), port_logs(sa[sa.len() - 1], sb[sb.len() - 1]), sched), k),
        crate::protocol::Quic::safety::inv(sa[sa.len() - 1].spec_g()) && crate::protocol::Quic::safety::inv(sb[sb.len() - 1].spec_g()),
{
    let a1 = sa[sa.len() - 1];
    let b1 = sb[sb.len() - 1];
    let q = port_cfg(a1, b1);
    let runs = seq![q_run(0, sa, ts[0], te[0]), q_run(1, sb, ts[1], te[1])];
    let b = QuicWire;
    let logs = port_logs(a1, b1);
    assert(gx::finals(runs) =~= logs);
    lemma_q_kept(0, sa, ts[0], te[0], sa.len() - 1);
    lemma_q_kept(1, sb, ts[1], te[1], sb.len() - 1);
    a1.lemma_exec_cert();
    b1.lemma_exec_cert();
    qcomp::lemma_fresh_side(a1.spec_g0(), Side::Client);
    qcomp::lemma_fresh_side(b1.spec_g0(), Side::Server);
    assert(qcomp::certs_ok(q, logs));
    qcomp::lemma_certs_ok(q, logs);
    lemma_q_node_ok(0, sa, ts[0], te[0], q);
    lemma_q_node_ok(1, sb, ts[1], te[1], q);
    assert forall|i: int| 0 <= i < runs.len() implies gx::node_ok::<QuicP, QuicWire>(b, q, i, #[trigger] runs[i]) by {}
    assert forall|i: int| 0 <= i < runs.len() implies gx::timing_ok(#[trigger] runs[i]) by {}
    assert forall|i: int| 0 <= i < runs.len() implies QuicP::node_scope(q, i, #[trigger] gx::final_log(runs[i])) by {}
    assert(gx::exec_ok::<QuicP, QuicWire>(b, q, runs));
    gx::theorem_exec_run_ok::<QuicP, QuicWire>(b, q, runs);
    theorem_port_run(a1, b1, gx::exec_stamp(runs))
}

} // verus!
