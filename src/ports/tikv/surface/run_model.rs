//! [TIO-5b] TiKV's run model (docs/ghost-log/tikv/coupling.md §4.43): runs of the nodes in the library's shape
//! (`ghost_log_exec::NodeRun`: the log and both I/O records at each call boundary, each call's start and return), and
//! the derivation of the run theorem's premise `evidence_earlier` (protocol/TiKV/run.rs) from what each store's run
//! records, P1 (a store's calls do not overlap) and one trusted premise for the client and the network (`req_ok`).
use vstd::prelude::*;
use crate::protocol::TiKV::ghost_log::*;
use crate::protocol::TiKV::run::*;
use crate::protocol::TiKV::compose::DState;
use crate::protocol::ghost_log_core::{Entry as CEntry, boundaries, is_close, replay_from};
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_exec::{NodeRun, ncalls, final_log, finals, timing_ok, handed_in, handed_out, call_of,
    seg_stamp, exec_stamp, first_pos, lemma_first_pos, lemma_first_pos_mono, lemma_ts_mono, lemma_reach, log_lens};
use crate::protocol::ghost_log_run::{nseg_seq, stamps_ok};
use crate::ports::tikv::storage::txn::commands::Command;
use crate::ports::tikv::surface::store::{Out, Reply, reply_matched};
use crate::ports::tikv::surface::codec::kid;

verus! {

/// [TIO-5b] What crosses a store's boundary: a request handed in, a reply handed out (with what crossed and its
/// reading, TIO-4c).
pub enum TWire {
    Req(Command),
    Rep(Out),
}

pub type TRun = NodeRun<TikvP, TWire>;

/// [TIO-5b] The facts a request of the slice carries (its evidence, `cmd_ready`): a commit, its transaction begun
/// and above the safe point, its ticket, and, when it names a key other than the primary, the primary's commit
/// status; a prewrite, its transaction begun and above the safe point.
pub open spec fn cmd_facts(cfg: TCfg, cmd: Command, f: Fact) -> bool {
    match cmd {
        Command::Commit(c) => {
            let t = c.lock_ts.0 as int;
            let cts = c.commit_ts.0 as int;
            ||| f == Fact::Begun(t)
            ||| f == Fact::AboveSp(t)
            ||| f == Fact::Ticket(t, cts)
            ||| (f == Fact::Commit(t, cts)
                && exists|j: int| 0 <= j < c.keys@.len() && kid((#[trigger] c.keys@[j]).0@) != cfg.c[t].primary)
        },
        Command::Prewrite(p) => {
            let t = p.start_ts.0 as int;
            f == Fact::Begun(t) || f == Fact::AboveSp(t)
        },
        _ => false,
    }
}

/// [TIO-5b] A reply the spec observes as a commit status.
pub open spec fn is_status(o: Out) -> bool {
    o.rep matches Some(Reply::Status { .. })
}

/// [TIO-5b] A commit status reply for transaction `t` at `v`.
pub open spec fn status_is(o: Out, t: int, v: int) -> bool {
    o.rep matches Some(Reply::Status { txn, cts, .. }) && txn == t && cts == v
}

// ---------------------------------------------------------------------------------------------------
// What a node's run must be (its shape; P1)
// ---------------------------------------------------------------------------------------------------

/// [TIO-5b] A run's shape: at least one call; every boundary's log a prefix of the final one; the calls do not
/// overlap (P1).
pub open spec fn run_shape(r: TRun) -> bool {
    &&& r.te.len() == r.ts.len()
    &&& r.logs.len() == r.ts.len() + 1
    &&& r.sent.len() == r.logs.len() && r.recvd.len() == r.logs.len()
    &&& ncalls(r) >= 1
    &&& forall|c: int| 0 <= c <= ncalls(r) ==> (#[trigger] r.logs[c]).is_prefix_of(final_log(r))
    &&& timing_ok(r)
}

/// [TIO-5b] What a store's run records (TIO-5c discharges it from `Host`'s step contracts). The receive half per
/// segment: a segment recorded in call `z` serves a request handed in at an earlier call, and the facts its label claims
/// are among those the request carries.
pub open spec fn rx_seg(cfg: TCfg, r: TRun) -> bool {
    forall|k: int| 0 <= k < gc::nsegs::<TikvP>(final_log(r)) ==> #[trigger] seg_served(cfg, r, k)
}

/// [TIO-5b] Segment `k` of the run's final log serves a request handed in before the call that recorded it.
pub open spec fn seg_served(cfg: TCfg, r: TRun, k: int) -> bool {
    exists|x: int, u: int| #[trigger] handed_in(r, x, u) && x < call_of(r, first_pos::<TikvP>(final_log(r), k))
        && r.recvd[x + 1][u] is Req
        && forall|f: Fact| #[trigger] claimed(gc::seg_label::<TikvP>(final_log(r), k), f) ==>
            cmd_facts(cfg, r.recvd[x + 1][u]->Req_0, f)
}

/// [TIO-5b] The send half at every boundary: a status reply handed out is for a transaction whose primary is this store,
/// and its record is in the log then (`reply_matched`, IOMatch's output half).
pub open spec fn tx_ok(cfg: TCfg, i: int, r: TRun) -> bool {
    forall|c: int, w: int| 0 <= c <= ncalls(r) && 0 <= w < r.sent[c].len() && (#[trigger] r.sent[c][w]) is Rep
        && is_status(r.sent[c][w]->Rep_0) ==>
        reply_matched(r.logs[c], r.sent[c][w]->Rep_0.rep->Some_0)
        && primary_home(cfg, r.sent[c][w]->Rep_0.rep->Some_0->Status_txn) == i
}

/// [TIO-5b] THE TRUSTED PREMISE (the client and the network): a request handed in at call `x` of a store carries only
/// facts that existed before `x` began: a timestamp above the initial safe point; a fact the environment made at a
/// stamp before it (the TSO issued the timestamp, and the client sent the request after it had it); a commit status a
/// primary handed out in a call that returned before it (the reply reached the client, which then sent the request).
pub open spec fn req_ok(cfg: TCfg, runs: Seq<TRun>) -> bool {
    forall|i: int, x: int, u: int, f: Fact| 0 <= i < cfg.n && #[trigger] handed_in(runs[i], x, u) && runs[i].recvd[x + 1][u] is Req
        && #[trigger] cmd_facts(cfg, runs[i].recvd[x + 1][u]->Req_0, f) ==>
        (f matches Fact::AboveSp(t) && t > 0)
        || (exists|e1: int| #[trigger] made(cfg, finals(runs), cfg.n, e1, f) && seg_stamp(runs[cfg.n], e1) < runs[i].ts[x])
        || (f is Commit && exists|j: int, y: int, w: int| 0 <= j < cfg.n && #[trigger] handed_out(runs[j], y, w)
            && runs[j].sent[y + 1][w] is Rep && status_is(runs[j].sent[y + 1][w]->Rep_0, f->Commit_0, f->Commit_1)
            && runs[j].te[y] < runs[i].ts[x])
}

// ---------------------------------------------------------------------------------------------------
// Positions, calls and stamps
// ---------------------------------------------------------------------------------------------------

/// [TIO-5b] A position before a call boundary's log end was recorded by that call or an earlier one.
pub proof fn lemma_call_of_basic(r: TRun, pos: int)
    requires run_shape(r), 0 <= pos < final_log(r).len(),
    ensures
        0 <= call_of(r, pos) < ncalls(r),
        pos < r.logs[call_of(r, pos) + 1].len(),
        forall|c2: int| 0 <= c2 < ncalls(r) && pos < #[trigger] r.logs[c2 + 1].len() ==> call_of(r, pos) <= c2,
{
    let lens = log_lens(r);
    lemma_reach(lens, pos, 0);
    assert(lens[lens.len() - 1] == final_log(r).len());
    assert(lens[call_of(r, pos) + 1] == r.logs[call_of(r, pos) + 1].len());
    assert forall|c2: int| 0 <= c2 < ncalls(r) && pos < #[trigger] r.logs[c2 + 1].len() implies call_of(r, pos) <= c2 by {
        assert(lens[c2 + 1] == r.logs[c2 + 1].len());
    }
}

/// [TIO-5b] Stamps do not decrease along a node's segments (C1).
pub proof fn lemma_seg_stamps_mono(r: TRun, k1: int, k2: int)
    requires run_shape(r), 0 <= k1 <= k2 < gc::nsegs::<TikvP>(final_log(r)),
    ensures seg_stamp(r, k1) <= seg_stamp(r, k2),
{
    let l = final_log(r);
    lemma_first_pos_mono::<TikvP>(l, k1, k2);
    lemma_first_pos::<TikvP>(l, k1);
    lemma_first_pos::<TikvP>(l, k2);
    lemma_call_of_basic(r, first_pos::<TikvP>(l, k1));
    lemma_call_of_basic(r, first_pos::<TikvP>(l, k2));
    assert(first_pos::<TikvP>(l, k1) < r.logs[call_of(r, first_pos::<TikvP>(l, k2)) + 1].len());
    lemma_ts_mono(r, call_of(r, first_pos::<TikvP>(l, k1)), call_of(r, first_pos::<TikvP>(l, k2)));
}

/// [TIO-5b] The run's stamps satisfy C1 for the schedule's construction.
pub proof fn lemma_exec_stamps_ok(cfg: TCfg, runs: Seq<TRun>)
    requires runs.len() == cfg.n + 1, forall|i: int| 0 <= i < runs.len() ==> run_shape(#[trigger] runs[i]),
    ensures stamps_ok(nseg_seq::<TikvP>(cfg, finals(runs)), exec_stamp(runs)),
{
    let ns = nseg_seq::<TikvP>(cfg, finals(runs));
    let st = exec_stamp(runs);
    assert forall|i: int| 0 <= i < ns.len() implies 0 <= #[trigger] ns[i] && st[i].len() == ns[i] by {
        crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(final_log(runs[i]));
        assert(finals(runs)[i] == final_log(runs[i]));
    }
    assert forall|i: int, k1: int, k2: int| #![trigger st[i][k1], st[i][k2]]
        0 <= i < ns.len() && 0 <= k1 <= k2 < ns[i] implies st[i][k1] <= st[i][k2] by {
        assert(finals(runs)[i] == final_log(runs[i]));
        lemma_seg_stamps_mono(runs[i], k1, k2);
    }
}

/// [TIO-5b] A Close at `p` ends a segment: `p + 1` is a segment's upper boundary.
pub proof fn lemma_close_is_seg_hi(log: Seq<Entry>, p: int) -> (k: int)
    requires 0 <= p < log.len(), is_close::<TikvP>(log[p]),
    ensures 0 <= k < gc::nsegs::<TikvP>(log), gc::seg_hi::<TikvP>(log, k) == p + 1,
    decreases log.len(),
{
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(log);
    if p == log.len() - 1 {
        assert(boundaries::<TikvP>(log) == boundaries::<TikvP>(log.drop_last()).push(log.len() as int));
        crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(log.drop_last());
        (boundaries::<TikvP>(log).len() - 2) as int
    } else {
        let d = log.drop_last();
        assert(d[p] == log[p]);
        let k = lemma_close_is_seg_hi(d, p);
        crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(d);
        if is_close::<TikvP>(log.last()) {
            assert(boundaries::<TikvP>(log) == boundaries::<TikvP>(d).push(log.len() as int));
            assert(boundaries::<TikvP>(log)[k + 1] == boundaries::<TikvP>(d)[k + 1]);
        } else {
            assert(boundaries::<TikvP>(log) == boundaries::<TikvP>(d));
        }
        k
    }
}

// ---------------------------------------------------------------------------------------------------
// The derivation
// ---------------------------------------------------------------------------------------------------

/// [TIO-5b] A commit status a primary handed out names a segment of its final log that made the commit authority,
/// stamped no later than the call that handed it out.
pub proof fn lemma_status_made(cfg: TCfg, runs: Seq<TRun>, j: int, y: int, w: int) -> (e1: int)
    requires
        runs.len() == cfg.n + 1, 0 <= j < cfg.n, run_shape(runs[j]), tx_ok(cfg, j, runs[j]),
        handed_out(runs[j], y, w), runs[j].sent[y + 1][w] is Rep,
        is_status(runs[j].sent[y + 1][w]->Rep_0),
    ensures ({
        let r = runs[j].sent[y + 1][w]->Rep_0.rep->Some_0;
        &&& made(cfg, finals(runs), j, e1, Fact::Commit(r->Status_txn, r->Status_cts))
        &&& seg_stamp(runs[j], e1) <= runs[j].ts[y]
    }),
{
    let rj = runs[j];
    let rep = rj.sent[y + 1][w]->Rep_0.rep->Some_0;
    let t = rep->Status_txn;
    let v = rep->Status_cts;
    let at = rep->Status_at;
    let l = rj.logs[y + 1];
    let fin = final_log(rj);
    assert(0 <= w < rj.sent[y + 1].len());
    assert(reply_matched(l, rep) && primary_home(cfg, t) == j);
    assert(l.is_prefix_of(fin));
    assert(fin[at - 1] == l[at - 1]);
    let e1 = lemma_close_is_seg_hi(fin, at - 1);
    assert(fin.take(at) =~= l.take(at));
    assert(finals(runs)[j] == fin);
    assert(gc::seg_post_from::<TikvP>(proj_init(), fin, e1) == replay(l.take(at)));
    lemma_first_pos::<TikvP>(fin, e1);
    lemma_call_of_basic(rj, first_pos::<TikvP>(fin, e1));
    assert(first_pos::<TikvP>(fin, e1) < rj.logs[y + 1].len());
    lemma_ts_mono(rj, call_of(rj, first_pos::<TikvP>(fin, e1)), y);
    e1
}

/// [TIO-5b] THE DERIVATION: from the stores' records, P1 and the trusted premise for the client and the network,
/// every fact a store segment claims was made by a segment stamped before it.
pub proof fn lemma_evidence_earlier(cfg: TCfg, runs: Seq<TRun>)
    requires
        runs.len() == cfg.n + 1,
        forall|i: int| 0 <= i < runs.len() ==> run_shape(#[trigger] runs[i]),
        forall|i: int| 0 <= i < cfg.n ==> rx_seg(cfg, #[trigger] runs[i]),
        forall|i: int| 0 <= i < cfg.n ==> tx_ok(cfg, i, #[trigger] runs[i]),
        req_ok(cfg, runs),
    ensures evidence_earlier(cfg, finals(runs), exec_stamp(runs)),
{
    let logs = finals(runs);
    let stamp = exec_stamp(runs);
    assert forall|i: int, k: int, f: Fact| 0 <= i < cfg.n && 0 <= k < gc::nsegs::<TikvP>(logs[i])
        && #[trigger] claimed(gc::seg_label::<TikvP>(logs[i], k), f) implies
        (f matches Fact::AboveSp(t) && t > 0)
        || exists|j: int, e1: int| #[trigger] made(cfg, logs, j, e1, f) && stamp[j][e1] < stamp[i][k] by {
        let ri = runs[i];
        let fin = final_log(ri);
        assert(logs[i] == fin);
        assert(rx_seg(cfg, ri));
        assert(seg_served(cfg, ri, k));
        let (x, u) = choose|x: int, u: int| #[trigger] handed_in(ri, x, u) && x < call_of(ri, first_pos::<TikvP>(fin, k))
            && ri.recvd[x + 1][u] is Req
            && forall|f2: Fact| #[trigger] claimed(gc::seg_label::<TikvP>(fin, k), f2) ==> cmd_facts(cfg, ri.recvd[x + 1][u]->Req_0, f2);
        let z = call_of(ri, first_pos::<TikvP>(fin, k));
        lemma_first_pos::<TikvP>(fin, k);
        lemma_call_of_basic(ri, first_pos::<TikvP>(fin, k));
        lemma_ts_mono(ri, x, z);
        assert(stamp[i][k] == seg_stamp(ri, k) && seg_stamp(ri, k) == ri.ts[z]);
        assert(cmd_facts(cfg, ri.recvd[x + 1][u]->Req_0, f));
        if !(f matches Fact::AboveSp(t) && t > 0) {
            if exists|e1: int| #[trigger] made(cfg, logs, cfg.n, e1, f) && seg_stamp(runs[cfg.n], e1) < ri.ts[x] {
                let e1 = choose|e1: int| #[trigger] made(cfg, logs, cfg.n, e1, f) && seg_stamp(runs[cfg.n], e1) < ri.ts[x];
                assert(stamp[cfg.n][e1] == seg_stamp(runs[cfg.n], e1));
            } else {
                let (j, y, w) = choose|j: int, y: int, w: int| 0 <= j < cfg.n && #[trigger] handed_out(runs[j], y, w)
                    && runs[j].sent[y + 1][w] is Rep && status_is(runs[j].sent[y + 1][w]->Rep_0, f->Commit_0, f->Commit_1)
                    && runs[j].te[y] < ri.ts[x];
                let e1 = lemma_status_made(cfg, runs, j, y, w);
                assert(runs[j].ts[y] <= runs[j].te[y]);
                assert(stamp[j][e1] == seg_stamp(runs[j], e1));
            }
        }
    }
}

} // verus!
