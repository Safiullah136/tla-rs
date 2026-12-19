//! [DL7-3, DL7-5] delta-rs as an instance of the run model (`protocol/ghost_log_exec.rs`) and of the composition
//! theorem (docs/ghost-log/delta-rs/roadmap.md §9): the writers' ghost logs and the store's, under the run model's
//! premises, form a behavior of the distributed spec (`protocol/Delta/dist.rs`), whose safety theorem then says
//! that the store's log is a run of the abstract model and that what every writer told agrees with it.
//!
//! The nodes. Node 0 is the object store: not our code, so its log is its contract (gate class 2): it is certified
//! as the spec's store (a conditional put lands or is refused; a read serves a prefix of the history), and it
//! keeps the run model's per-call guarantees. Nodes 1.. are writers: the commit loop
//! (`kernel/transaction/mod.rs`), whose log is `WLog`, behind its handle.
//!
//! A writer's run. Its boundaries are the points of the commit loop at which the log is closed: a call is the
//! stretch that ends when the loop has recorded a request and is about to hand it to the store (`wl_put`), or has
//! told (`wl_finish`). The record of what it handed out is the store shim's (`StoreView::puts`, extended at the
//! put, mapped to the spec's requests), which may lag the log by the one request recorded and not yet handed out
//! (`io_le`); the record of what it was handed is `WLog::recvd`.
//!
//! What stays trusted (P1 to P3 at this wire): a node's calls do not overlap; a message a call was handed was
//! handed out by a call, of some node, that had returned before; it is addressed to the node that reads it. This
//! replaces the closed world of the former store-level composition (`world_ok`, removed with `theorem_store`:
//! every version is some writer's put, every view a prefix
//! of the store's history), which is now a consequence: the store's certified log and the network's premises.
use crate::ports::deltars::coupling::store::StoreView;
use crate::ports::deltars::coupling::writer::*;
use crate::protocol::Delta::model::Outcome;
use crate::protocol::Delta::safety::inv;
use crate::protocol::Delta::compose::{is_run, run_of};
use crate::protocol::Delta::dist::*;
use crate::protocol::Delta::dist_compose::*;
use crate::protocol::Delta::dist_log::*;
use crate::protocol::ghost_log_core::{Entry, fully_closed, is_mark, log_grows, replay_from, boundaries, lemma_boundaries_basic};
use crate::protocol::ghost_log_local::routed;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::{ComposeProtocol, nsegs, seg_lo, seg_hi, lemma_boundaries_adjacent};
use crate::protocol::ghost_log_exec as gx;
use crate::protocol::ghost_log_exec::{ExecBridge, NodeRun};
use crate::protocol::ghost_log_run::RunProtocol;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------
// The bridge
// ---------------------------------------------------------------

/// The run model's view of the wire between the writers and the store: the spec's messages.
pub struct DeltaWire;

/// A request goes to the store (node 0); a history to the writer it names.
pub open spec fn wire_dst(w: DMsg) -> int {
    match w {
        DMsg::Put { .. } => 0,
        DMsg::Hist { to, .. } => to,
    }
}

impl ExecBridge<DeltaD> for DeltaWire {
    type Wire = DMsg;

    open spec fn reads(&self, cfg: DCfg, i: int, e: Entry<DeltaD>, w: DMsg) -> bool {
        recv_of()(e) == Some(w)
    }

    open spec fn recorded(&self, cfg: DCfg, j: int, l: Seq<Entry<DeltaD>>, w: DMsg) -> bool {
        exists|t: int| 0 <= t < l.len() && sent_of()(#[trigger] l[t]) == Some(w)
    }

    open spec fn dst(&self, cfg: DCfg, w: DMsg) -> int { wire_dst(w) }

    open spec fn is_rcv(&self, e: Entry<DeltaD>) -> bool { e is Recv }

    open spec fn rcv_pos(&self, cfg: DCfg, log: Seq<Entry<DeltaD>>, k: int) -> int { gx::trig_pos::<DeltaD>(log, k) }

    open spec fn at_close(&self) -> bool { false }

    proof fn lemma_consumed_pos(&self, cfg: DCfg, i: int, log: Seq<Entry<DeltaD>>, k: int) {
        lemma_boundaries_adjacent::<DeltaD>(log, k);
        gx::lemma_opener_pos::<DeltaD>(log, seg_hi::<DeltaD>(log, k) - 1);
    }

    proof fn lemma_bridge(&self, cfg: DCfg, i: int, li: Seq<Entry<DeltaD>>, k: int, j: int, lj: Seq<Entry<DeltaD>>, h: int, w: DMsg) {
        // The message the segment consumes is the one its trigger reads.
        lemma_boundaries_adjacent::<DeltaD>(li, k);
        gx::lemma_opener_pos::<DeltaD>(li, seg_hi::<DeltaD>(li, k) - 1);
        assert(DeltaD::consumed(cfg, i, li, k) == Some(w));
        // Its `Send` lies below `h`, in a closed segment of the sender, which emits it.
        let lh = lj.take(h);
        let t = choose|t: int| 0 <= t < lh.len() && sent_of()(#[trigger] lh[t]) == Some(w);
        assert(lj[t] == lh[t]);
        assert(lj[t] is Send && lj[t]->Send_1 == w);
        let k1 = gx::lemma_seg_containing::<DeltaD>(lj, t);
        lemma_boundaries_adjacent::<DeltaD>(lj, k1);
        gx::lemma_send_between::<DeltaD>(lj, seg_lo::<DeltaD>(lj, k1), seg_hi::<DeltaD>(lj, k1), t);
        assert(DeltaD::emits(cfg, j, lj, k1, DeltaD::consumed(cfg, i, li, k)->Some_0));
        assert(0 <= k1 < nsegs::<DeltaD>(lj) && seg_lo::<DeltaD>(lj, k1) <= t < seg_hi::<DeltaD>(lj, k1) && t < h
            && !is_mark::<DeltaD>(lj[t]) && DeltaD::emits(cfg, j, lj, k1, DeltaD::consumed(cfg, i, li, k)->Some_0));
    }
}

// ---------------------------------------------------------------
// A writer's run
// ---------------------------------------------------------------

/// A writer at a boundary of its run: its log and the store's view it holds.
pub struct WPoint {
    pub wl: WLog,
    pub sv: StoreView,
}

/// The requests the store was handed, as the spec's messages.
pub open spec fn puts_sent(i: int, sv: StoreView) -> Seq<DMsg> {
    Seq::new(sv.puts@@.len(), |j: int| put_msg(i, sv.puts@@[j]))
}

/// IOMatch at a boundary: the receive record is the log's receipts; every request the store was handed is one the
/// log records as sent, in order (the log may be ahead by the request recorded and not yet handed out).
pub open spec fn io_le(p: WPoint) -> bool {
    &&& recvs_answered(p.wl, p.sv) // [DL8] every receipt is the reading of one of the store's answers
    &&& p.sv.puts@@.len() <= sent_rec(p.wl.log@@).len()
    &&& forall|j: int| #![trigger p.sv.puts@@[j]] 0 <= j < p.sv.puts@@.len() ==> sent_rec(p.wl.log@@)[j] == put_msg(widx(p.wl), p.sv.puts@@[j])
}

/// A boundary of a writer's run: what `wl_put` and `wl_finish` leave (and `WLog::new`).
pub open spec fn w_bound(c: DConsts, p: WPoint) -> bool {
    &&& wlog_ok(p.wl.log@, c)
    &&& wcert(p.wl)
    &&& io_le(p)
}

/// The coupling the commit loop keeps gives a boundary.
pub proof fn lemma_coupled_bound(wl: WLog, K: crate::ports::deltars::coupling::landing::TxnIn, sv: StoreView)
    requires wl_coupled(wl, K, sv),
    ensures w_bound(wl.log@.consts(), WPoint { wl, sv }),
{
}

/// So does the point between `wl_put` and the put: the log is ahead by the request just recorded.
pub proof fn lemma_put_bound(wl: WLog, wl0: WLog, K: crate::ports::deltars::coupling::landing::TxnIn, sv: StoreView, m: DMsg)
    requires
        wl_coupled(wl0, K, sv),
        wlog_ok(wl.log@, wl0.log@.consts()), wcert(wl),
        recvs_answered(wl, sv),
        sent_rec(wl.log@@) == sent_rec(wl0.log@@).push(m),
    ensures w_bound(wl.log@.consts(), WPoint { wl, sv }),
{
}

/// One call: the log and the store's put record only grow.
pub open spec fn w_call(a: WPoint, b: WPoint) -> bool {
    &&& log_grows::<DeltaD>(a.wl.log@@, b.wl.log@@)
    &&& gx::grows(a.sv.puts@@, b.sv.puts@@)
    &&& gx::grows(a.sv.recvd@@, b.sv.recvd@@) // [DL8]
}

/// [DL8] The store's answers as the spec's messages to writer `i`.
pub open spec fn ans_msgs(i: int, rs: Seq<crate::ports::deltars::coupling::store::SAns>) -> Seq<DMsg> {
    Seq::new(rs.len(), |k: int| ans_msg(i, rs[k]))
}

/// Writer `i`'s run as the run model sees it.
pub open spec fn w_run(i: int, st: Seq<WPoint>, ts: Seq<int>, te: Seq<int>) -> NodeRun<DeltaD, DMsg> {
    NodeRun {
        logs: Seq::new(st.len(), |x: int| st[x].wl.log@@),
        sent: Seq::new(st.len(), |x: int| puts_sent(i, st[x].sv)),
        recvd: Seq::new(st.len(), |x: int| ans_msgs(i, st[x].sv.recvd@@)), // [DL8] the store's answers (was the learned receipts)
        ts: ts,
        te: te,
    }
}

/// Writer `i`'s run: a fresh log, every boundary as the commit loop leaves it, one call at a time (P1).
pub open spec fn w_run_ok(c: DConsts, i: int, st: Seq<WPoint>, ts: Seq<int>, te: Seq<int>) -> bool {
    &&& st.len() == ts.len() + 1
    &&& te.len() == ts.len()
    &&& c.me == i
    &&& st[0].wl.log@@ == Seq::<Entry<DeltaD>>::empty()
    &&& st[0].sv.recvd@@ == Seq::<crate::ports::deltars::coupling::store::SAns>::empty() // [DL8] a fresh writer was told nothing
    &&& forall|x: int| 0 <= x < st.len() ==> w_bound(c, #[trigger] st[x])
    &&& forall|x: int| 0 <= x < ts.len() ==> #[trigger] w_call(st[x], st[x + 1])
    &&& gx::timing_ok(w_run(i, st, ts, te))
}

/// The store's put record, mapped, grows with it.
proof fn lemma_puts_grow_sent(i: int, a: StoreView, b: StoreView)
    requires gx::grows(a.puts@@, b.puts@@),
    ensures gx::grows(puts_sent(i, a), puts_sent(i, b)),
{
    assert(puts_sent(i, b).take(a.puts@@.len() as int) =~= puts_sent(i, a)) by {
        assert forall|k: int| 0 <= k < a.puts@@.len() implies puts_sent(i, b).take(a.puts@@.len() as int)[k] == #[trigger] puts_sent(i, a)[k] by {
            assert(b.puts@@.take(a.puts@@.len() as int)[k] == a.puts@@[k]);
        }
    }
}

/// The boundaries give the run model's per-call guarantees.
pub proof fn lemma_w_node_ok(cfg: DCfg, i: int, st: Seq<WPoint>, ts: Seq<int>, te: Seq<int>)
    requires w_run_ok(consts_of(cfg, i), i, st, ts, te), 1 <= i < nn(cfg),
    ensures gx::node_ok::<DeltaD, DeltaWire>(DeltaWire, cfg, i, w_run(i, st, ts, te)),
{
    let c = consts_of(cfg, i);
    let r = w_run(i, st, ts, te);
    let b = DeltaWire;
    assert(gx::shape_ok(r));
    assert(w_bound(c, st[0]));
    assert(r.recvd[0].len() == 0);
    assert forall|x: int| 0 <= x < gx::ncalls(r) implies #[trigger] gx::call_ok(r, x) by {
        assert(w_call(st[x], st[x + 1]));
        assert(w_bound(c, st[x]) && w_bound(c, st[x + 1]));
        lemma_puts_grow_sent(i, st[x].sv, st[x + 1].sv);
        let (ra, rb) = (st[x].sv.recvd@@, st[x + 1].sv.recvd@@); // [DL8]
        assert(ans_msgs(i, rb).take(ra.len() as int) =~= ans_msgs(i, ra)) by {
            assert forall|k: int| 0 <= k < ra.len() implies rb[k] == ra[k] by { assert(rb.take(ra.len() as int)[k] == rb[k]); }
        }
    }
    assert forall|x: int| 0 <= x <= gx::ncalls(r) implies #[trigger] gx::bound_ok::<DeltaD, DeltaWire>(b, cfg, i, r, x) by {
        assert(w_bound(c, st[x]));
        let l = st[x].wl.log@@;
        let sv = st[x].sv;
        assert(r.logs[x] == l && r.sent[x] == puts_sent(i, sv) && r.recvd[x] == ans_msgs(i, sv.recvd@@));
        assert forall|u: int| 0 <= u < r.sent[x].len() implies b.recorded(cfg, i, l, #[trigger] r.sent[x][u]) by {
            assert(r.sent[x][u] == put_msg(i, sv.puts@@[u]));
            assert(sent_rec(l)[u] == put_msg(widx(st[x].wl), sv.puts@@[u]));
            gx::lemma_picks_from::<DeltaD, DMsg>(l, sent_of(), u);
        }
        assert forall|p: int| 0 <= p < l.len() && b.is_rcv(#[trigger] l[p]) implies
            exists|t: int| 0 <= t < r.recvd[x].len() && b.reads(cfg, i, l[p], #[trigger] r.recvd[x][t]) by {
            gx::lemma_picks_has::<DeltaD, DMsg>(l, recv_of(), p);
            let j = choose|j: int| 0 <= j < recv_rec(l).len() && #[trigger] recv_rec(l)[j] == recv_of()(l[p])->Some_0;
            let t = choose|t: int| 0 <= t < sv.recvd@@.len() && recv_rec(l)[j] == #[trigger] ans_msg(widx(st[x].wl), sv.recvd@@[t]); // [DL8]
            assert(b.reads(cfg, i, l[p], r.recvd[x][t]));
        }
    }
}

/// Every log of the spec is routed (the spec constrains no destination: a writer talks to the store only).
pub proof fn lemma_routed(log: Seq<Entry<DeltaD>>)
    ensures routed::<DeltaD>(log),
{
}

/// A writer's log at a boundary is certified.
pub proof fn lemma_w_cert(c: DConsts, p: WPoint)
    requires w_bound(c, p),
    ensures gc::node_cert_from::<DeltaD>(init_node(), p.wl.log@@, c),
{
    lemma_routed(p.wl.log@@);
}

/// A closed log that ends at a `Close` (or is empty) is all segments: its last boundary is its end.
pub proof fn lemma_all_segs(log: Seq<Entry<DeltaD>>)
    requires fully_closed::<DeltaD>(log), log.len() == 0 || log.last() is Close,
    ensures seg_lo::<DeltaD>(log, nsegs::<DeltaD>(log)) == log.len(),
{
    lemma_boundaries_basic::<DeltaD>(log);
    if boundaries::<DeltaD>(log).last() < log.len() {
        assert(!crate::protocol::ghost_log_core::is_close::<DeltaD>(log[log.len() - 1]));
    }
}

// ---------------------------------------------------------------
// The run
// ---------------------------------------------------------------

/// The runs of the store (node 0) and the writers (nodes 1..).
pub open spec fn d_runs(sr: NodeRun<DeltaD, DMsg>, ws: Seq<Seq<WPoint>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> Seq<NodeRun<DeltaD, DMsg>> {
    Seq::new(ws.len() + 1, |i: int| if i == 0 { sr } else { w_run(i, ws[i - 1], ts[i - 1], te[i - 1]) })
}

/// The store's contract (gate class 2): its log is certified as the spec's store, and its calls keep the run
/// model's per-call guarantees, one at a time.
pub open spec fn store_ok(cfg: DCfg, sr: NodeRun<DeltaD, DMsg>) -> bool {
    &&& gc::node_cert_from::<DeltaD>(init_node(), gx::final_log(sr), consts_of(cfg, 0))
    &&& gx::node_ok::<DeltaD, DeltaWire>(DeltaWire, cfg, 0, sr)
    &&& gx::timing_ok(sr)
}

/// The last point of writer `w`'s run.
pub open spec fn w_last(ws: Seq<Seq<WPoint>>, w: int) -> WPoint {
    ws[w][ws[w].len() - 1]
}

/// The premises of the end-to-end theorem.
pub open spec fn d_exec_pre(cfg: DCfg, sr: NodeRun<DeltaD, DMsg>, ws: Seq<Seq<WPoint>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> bool {
    &&& dcfg_ok(cfg)
    &&& ws.len() == cfg.ids.len() && ts.len() == ws.len() && te.len() == ws.len()
    &&& store_ok(cfg, sr)
    &&& forall|w: int| 0 <= w < ws.len() ==> w_run_ok(consts_of(cfg, w + 1), w + 1, #[trigger] ws[w], ts[w], te[w])
    &&& gx::net_ok::<DeltaD, DeltaWire>(DeltaWire, cfg, d_runs(sr, ws, ts, te))
}

/// Writer `w`'s final log is its last point's, certified.
proof fn lemma_d_final(cfg: DCfg, sr: NodeRun<DeltaD, DMsg>, ws: Seq<Seq<WPoint>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>, w: int)
    requires d_exec_pre(cfg, sr, ws, ts, te), 0 <= w < ws.len(),
    ensures
        gx::finals(d_runs(sr, ws, ts, te))[w + 1] == w_last(ws, w).wl.log@@,
        w_bound(consts_of(cfg, w + 1), w_last(ws, w)),
        gc::node_cert_from::<DeltaD>(init_node(), w_last(ws, w).wl.log@@, consts_of(cfg, w + 1)),
{
    assert(w_run_ok(consts_of(cfg, w + 1), w + 1, ws[w], ts[w], te[w]));
    assert(w_bound(consts_of(cfg, w + 1), ws[w][ws[w].len() - 1]));
    lemma_w_cert(consts_of(cfg, w + 1), w_last(ws, w));
    let r = d_runs(sr, ws, ts, te)[w + 1];
    assert(r == w_run(w + 1, ws[w], ts[w], te[w]));
    assert(gx::final_log(r) == ws[w][ws[w].len() - 1].wl.log@@);
}

/// The whole of writer `w`'s final log replays to its last point's node.
proof fn lemma_d_final_node(cfg: DCfg, sr: NodeRun<DeltaD, DMsg>, ws: Seq<Seq<WPoint>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>, w: int)
    requires d_exec_pre(cfg, sr, ws, ts, te), 0 <= w < ws.len(),
    ensures
        ({
            let l = gx::finals(d_runs(sr, ws, ts, te))[w + 1];
            replay_from::<DeltaD>(init_node(), l.take(seg_lo::<DeltaD>(l, nsegs::<DeltaD>(l)))) == wnode(w_last(ws, w).wl.log@)
        }),
{
    lemma_d_final(cfg, sr, ws, ts, te, w);
    let l = w_last(ws, w).wl.log@@;
    lemma_all_segs(l);
    assert(l.take(l.len() as int) =~= l);
}

/// The run model's premises hold of the runs, and every final log is certified.
proof fn lemma_d_exec_ok(cfg: DCfg, sr: NodeRun<DeltaD, DMsg>, ws: Seq<Seq<WPoint>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>)
    requires d_exec_pre(cfg, sr, ws, ts, te),
    ensures
        gc::certs_ok::<DeltaD>(cfg, gx::finals(d_runs(sr, ws, ts, te))),
        gx::exec_ok::<DeltaD, DeltaWire>(DeltaWire, cfg, d_runs(sr, ws, ts, te)),
{
    let runs = d_runs(sr, ws, ts, te);
    let logs = gx::finals(runs);
    let n = nn(cfg);
    assert(runs.len() == n);
    assert forall|i: int| 0 <= i < n implies gc::node_cert_from::<DeltaD>(init_node(), #[trigger] logs[i], consts_of(cfg, i)) by {
        if i > 0 {
            lemma_d_final(cfg, sr, ws, ts, te, i - 1);
        }
    }
    assert forall|i: int| 0 <= i < runs.len() implies gx::node_ok::<DeltaD, DeltaWire>(DeltaWire, cfg, i, #[trigger] runs[i]) by {
        if i > 0 {
            let w = i - 1;
            assert(w_run_ok(consts_of(cfg, w + 1), w + 1, ws[w], ts[w], te[w]));
            lemma_w_node_ok(cfg, i, ws[w], ts[w], te[w]);
        }
    }
    assert forall|i: int| 0 <= i < runs.len() implies gx::timing_ok(#[trigger] runs[i]) by {
        if i > 0 {
            let w = i - 1;
            assert(w_run_ok(consts_of(cfg, w + 1), w + 1, ws[w], ts[w], te[w]));
        }
    }
}

/// [DL7-5] delta-rs, end to end, for every run: a store that keeps its contract and writers whose commit loops are
/// the verified ones, under P1 to P3, have a schedule under which their logs form a behavior of the distributed
/// spec. It ends in a state that satisfies the distributed invariant, whose writers are the writers' logs replayed;
/// so the store's log there is a run of the abstract model (P1, P2, P4, P5 hold of it), and what every writer told
/// its application agrees with it: `Committed(v)` names its version, after `Conflict` it is in none.
pub proof fn theorem_exec_delta(cfg: DCfg, sr: NodeRun<DeltaD, DMsg>, ws: Seq<Seq<WPoint>>, ts: Seq<Seq<int>>, te: Seq<Seq<int>>) -> (r: (Seq<int>, DState))
    requires
        // the store's contract, the writers' verified loops, P1 to P3
        d_exec_pre(cfg, sr, ws, ts, te),
    ensures
        // a behavior of the distributed spec
        gc::behavior_of::<DeltaD>(cfg, gx::finals(d_runs(sr, ws, ts, te)), r.0)[0] == dinit_s(cfg),
        forall|k: int| #![trigger gc::behavior_of::<DeltaD>(cfg, gx::finals(d_runs(sr, ws, ts, te)), r.0)[k]] 0 <= k < r.0.len() ==>
            dnext_s(cfg, gc::behavior_of::<DeltaD>(cfg, gx::finals(d_runs(sr, ws, ts, te)), r.0)[k],
                gc::behavior_of::<DeltaD>(cfg, gx::finals(d_runs(sr, ws, ts, te)), r.0)[k + 1]),
        // that ends at the writers the hosts hold
        r.1 == gc::behavior_of::<DeltaD>(cfg, gx::finals(d_runs(sr, ws, ts, te)), r.0)[r.0.len() as int],
        dinv_s(cfg, r.1),
        forall|w: int| 0 <= w < ws.len() ==> r.1.nodes[w + 1] == wnode(#[trigger] w_last(ws, w).wl.log@),
        // safety, there
        is_run(run_of(clog(store_log(r.1)), txns_at(clog(store_log(r.1))), store_log(r.1).len() as int)),
        run_of(clog(store_log(r.1)), txns_at(clog(store_log(r.1))), store_log(r.1).len() as int).last().log == clog(store_log(r.1)),
        inv(run_of(clog(store_log(r.1)), txns_at(clog(store_log(r.1))), store_log(r.1).len() as int).last()),
        // LogRefines in the core's terms: the table's ghost log of the store's history refines the abstract spec
        table_refines(clog(store_log(r.1))),
        forall|w: int| 0 <= w < ws.len() ==> match wnode(#[trigger] w_last(ws, w).wl.log@).told {
            Some(Outcome::Committed(v)) => 0 <= v < store_log(r.1).len() && clog(store_log(r.1))[v].txn == idw(cfg, w + 1),
            Some(Outcome::Conflict) => forall|k: int| 0 <= k < store_log(r.1).len() ==> (#[trigger] clog(store_log(r.1))[k]).txn != idw(cfg, w + 1),
            _ => true,
        },
{
    let runs = d_runs(sr, ws, ts, te);
    let logs = gx::finals(runs);
    lemma_d_exec_ok(cfg, sr, ws, ts, te);
    let sched = gx::theorem_exec_run::<DeltaD, DeltaWire>(DeltaWire, cfg, runs);
    gc::theorem_compose::<DeltaD>(cfg, logs, sched);
    let m = sched.len() as int;
    let ds = gc::ds_at::<DeltaD>(cfg, logs, sched, m);
    assert(gc::ds_props::<DeltaD>(cfg, logs, sched, m, ds));
    assert(ds == gc::behavior_of::<DeltaD>(cfg, logs, sched)[m]);
    // the schedule ran every segment: the writers of the last state are the logs replayed
    assert forall|w: int| 0 <= w < ws.len() implies ds.nodes[w + 1] == wnode(#[trigger] w_last(ws, w).wl.log@) by {
        assert(gc::count(sched, w + 1, m) == nsegs::<DeltaD>(logs[w + 1]));
        lemma_d_final_node(cfg, sr, ws, ts, te, w);
        assert(DeltaD::node_of(ds, w + 1) == ds.nodes[w + 1]);
    }
    theorem_dist_safety(cfg, ds);
    assert forall|w: int| 0 <= w < ws.len() implies match wnode(#[trigger] w_last(ws, w).wl.log@).told {
        Some(Outcome::Committed(v)) => 0 <= v < store_log(ds).len() && clog(store_log(ds))[v].txn == idw(cfg, w + 1),
        Some(Outcome::Conflict) => forall|k: int| 0 <= k < store_log(ds).len() ==> (#[trigger] clog(store_log(ds))[k]).txn != idw(cfg, w + 1),
        _ => true,
    } by {
        assert(ds.nodes[w + 1] == wnode(w_last(ws, w).wl.log@));
    }
    (sched, ds)
}

} // verus!
