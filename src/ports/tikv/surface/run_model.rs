//! [TIO-5b] TiKV's run model (docs/ghost-log/tikv/coupling.md §4.43): runs of the nodes in the library's shape
//! (`ghost_log_exec::NodeRun`: the log and both I/O records at each call boundary, each call's start and return), and
//! the derivation of the run theorem's premise `evidence_earlier` (protocol/TiKV/run.rs) from what each store's run
//! records, P1 (a store's calls do not overlap) and one trusted premise for the client and the network (`req_ok`).
use vstd::prelude::*;
use crate::protocol::TiKV::ghost_log::*;
use crate::protocol::TiKV::run::*;
use crate::protocol::TiKV::model::Action;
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
/// primary handed out in a call that began before it (the reply left after the call that sent it began, reached the client,
/// which then sent the request). [TIO-6.0] Not "returned before it": a reply leaves in the middle of its call, so a
/// request can arrive elsewhere before that call returns; the proof reads the call's start only.
pub open spec fn req_ok(cfg: TCfg, runs: Seq<TRun>) -> bool {
    forall|i: int, x: int, u: int, f: Fact| 0 <= i < cfg.n && #[trigger] handed_in(runs[i], x, u) && runs[i].recvd[x + 1][u] is Req
        && #[trigger] cmd_facts(cfg, runs[i].recvd[x + 1][u]->Req_0, f) ==>
        (f matches Fact::AboveSp(t) && t > 0)
        || (exists|e1: int| #[trigger] made(cfg, finals(runs), cfg.n, e1, f) && seg_stamp(runs[cfg.n], e1) < runs[i].ts[x])
        || (f is Commit && exists|j: int, y: int, w: int| 0 <= j < cfg.n && #[trigger] handed_out(runs[j], y, w)
            && runs[j].sent[y + 1][w] is Rep && status_is(runs[j].sent[y + 1][w]->Rep_0, f->Commit_0, f->Commit_1)
            && runs[j].ts[y] < runs[i].ts[x])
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
                    && runs[j].ts[y] < ri.ts[x];
                let e1 = lemma_status_made(cfg, runs, j, y, w);
                assert(stamp[j][e1] == seg_stamp(runs[j], e1));
            }
        }
    }
}

/// [TIO-5b] THE RUN THEOREM (first slice): `n` stores' runs and the environment's, the stores recording what their step
/// contracts say (`rx_seg`, `tx_ok`), the calls of each node not overlapping (P1, in `run_shape`), requests carrying
/// only facts that existed before they arrived (`req_ok`, the client and the network), the environment's segments
/// admitted where they fall (the environment contract), all of the first slice: the nodes' final logs, ordered by the
/// stamps of the calls that recorded them, form a composed run of the spec.
pub proof fn theorem_exec_tikv(cfg: TCfg, runs: Seq<TRun>) -> (sched: Seq<int>)
    requires
        tcfg_ok(cfg),
        runs.len() == cfg.n + 1,
        forall|i: int| 0 <= i < runs.len() ==> run_shape(#[trigger] runs[i]),
        gc::certs_ok::<TikvP>(cfg, finals(runs)),
        forall|i: int| 0 <= i < cfg.n ==> rx_seg(cfg, #[trigger] runs[i]),
        forall|i: int| 0 <= i < cfg.n ==> tx_ok(cfg, i, #[trigger] runs[i]),
        req_ok(cfg, runs),
        slice_run(cfg, finals(runs)),
        env_admitted(cfg, finals(runs), crate::protocol::ghost_log_run::stamp_sched(nseg_seq::<TikvP>(cfg, finals(runs)), exec_stamp(runs))),
    ensures
        gc::sched_ok::<TikvP>(cfg, finals(runs), sched),
        gc::causal::<TikvP>(cfg, finals(runs), sched),
        forall|i: int| 0 <= i < cfg.n + 1 ==> #[trigger] gc::count(sched, i, sched.len() as int) == gc::nsegs::<TikvP>(finals(runs)[i]),
{
    lemma_exec_stamps_ok(cfg, runs);
    lemma_evidence_earlier(cfg, runs);
    theorem_stamp_causal(cfg, finals(runs), exec_stamp(runs))
}

// ---------------------------------------------------------------------------------------------------
// [TIO-5c] The receive half per segment, at the effect: every segment a command's effect adds claims only facts the
// command carries
// ---------------------------------------------------------------------------------------------------

/// [TIO-5c] Every segment of `l1` past those of `l0` claims only facts the command carries.
pub open spec fn segs_claim(cfg: TCfg, l0: Seq<Entry>, l1: Seq<Entry>, cmd: Command) -> bool {
    forall|k: int, f: Fact| gc::nsegs::<TikvP>(l0) <= k < gc::nsegs::<TikvP>(l1)
        && #[trigger] claimed(gc::seg_label::<TikvP>(l1, k), f) ==> cmd_facts(cfg, cmd, f)
}

/// [TIO-5c] The label claims only facts the command carries.
pub open spec fn label_of_cmd(cfg: TCfg, label: TLabel, cmd: Command) -> bool {
    forall|f: Fact| #[trigger] claimed(label, f) ==> cmd_facts(cfg, cmd, f)
}

pub proof fn lemma_segs_claim_refl(cfg: TCfg, l: Seq<Entry>, cmd: Command)
    ensures segs_claim(cfg, l, l, cmd),
{
}

/// [TIO-5c] A segment appended (`action_seg`) whose label claims only the command's facts keeps the property: the
/// segments before it keep their labels, the new one is the label's.
pub proof fn lemma_segs_claim_push(cfg: TCfg, l0: Seq<Entry>, l: Seq<Entry>, label: TLabel, cmd: Command)
    requires segs_claim(cfg, l0, l, cmd), gc::nsegs::<TikvP>(l0) <= gc::nsegs::<TikvP>(l), label_of_cmd(cfg, label, cmd),
    ensures
        segs_claim(cfg, l0, action_seg(cfg, l, label), cmd),
        gc::nsegs::<TikvP>(l0) <= gc::nsegs::<TikvP>(action_seg(cfg, l, label)),
{
    let l2 = action_seg(cfg, l, label);
    crate::protocol::TiKV::t0_instance::lemma_action_seg_boundaries(cfg, l, label);
    crate::protocol::TiKV::t0_instance::lemma_action_seg_prefix(cfg, l, label);
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(l);
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(l0);
    assert forall|k: int, f: Fact| gc::nsegs::<TikvP>(l0) <= k < gc::nsegs::<TikvP>(l2)
        && #[trigger] claimed(gc::seg_label::<TikvP>(l2, k), f) implies cmd_facts(cfg, cmd, f) by {
        if k < gc::nsegs::<TikvP>(l) {
            gc::lemma_boundaries_adjacent::<TikvP>(l, k);
            assert(boundaries::<TikvP>(l2)[k + 1] == boundaries::<TikvP>(l)[k + 1]);
            assert(0 < gc::seg_hi::<TikvP>(l, k) <= l.len());
            assert(l2[gc::seg_hi::<TikvP>(l, k) - 1] == l[gc::seg_hi::<TikvP>(l, k) - 1]);
            assert(gc::seg_label::<TikvP>(l2, k) == gc::seg_label::<TikvP>(l, k));
        } else {
            assert(gc::seg_hi::<TikvP>(l2, k) == l2.len());
            assert(gc::seg_label::<TikvP>(l2, k) == label);
            assert(claimed(label, f));
        }
    }
}

/// [TIO-5c] A commit's label at one of the command's keys, for a transaction this store has not decided: the primary's
/// `CommitPrimary` claims the transaction begun and its ticket, a secondary's `ResolveCommit` the primary's status.
pub proof fn lemma_commit_label_of_cmd(cfg: TCfg, s: Proj, c: crate::ports::tikv::storage::txn::commands::Commit, j: int)
    requires 0 <= j < c.keys@.len(), !s.decided.dom().contains(c.lock_ts.0 as int),
    ensures label_of_cmd(cfg, crate::ports::tikv::surface::couple::commit_label(cfg, s, kid(c.keys@[j].0@), c.lock_ts.0 as int,
        c.commit_ts.0 as int), Command::Commit(c)),
{
    let t = c.lock_ts.0 as int;
    let cts = c.commit_ts.0 as int;
    let k = kid(c.keys@[j].0@);
    let label = crate::ports::tikv::surface::couple::commit_label(cfg, s, k, t, cts);
    assert forall|f: Fact| #[trigger] claimed(label, f) implies cmd_facts(cfg, Command::Commit(c), f) by {
        if k != cfg.c[t].primary {
            assert(kid((c.keys@[j]).0@) != cfg.c[t].primary);
        }
    }
}

/// [TIO-5c] A commit's `ObserveStatus` claims the transaction begun.
pub proof fn lemma_observe_label_of_cmd(cfg: TCfg, c: crate::ports::tikv::storage::txn::commands::Commit)
    ensures label_of_cmd(cfg, crate::ports::tikv::surface::compose_bridge::observe_label(c.lock_ts.0 as int), Command::Commit(c)),
{
}

/// [TIO-5c] A prewrite's classic label claims the transaction begun and above the safe point.
pub proof fn lemma_prewrite_label_of_cmd(cfg: TCfg, p: crate::ports::tikv::storage::txn::commands::Prewrite, k: int)
    ensures label_of_cmd(cfg, crate::ports::tikv::surface::couple::prewrite_label(k, p.start_ts.0 as int), Command::Prewrite(p)),
{
}

/// [TIO-5c] An action of none of the slice's kinds claims nothing (`claimed`): an async prewrite, a pessimistic rollback.
pub open spec fn claims_nothing(a: Action) -> bool {
    !(a is Prewrite || a is CommitPrimary || a is ResolveCommit || a is ObserveStatus || a is ReadKey)
}

pub proof fn lemma_other_label_of_cmd(cfg: TCfg, label: TLabel, cmd: Command)
    requires claims_nothing(label.action),
    ensures label_of_cmd(cfg, label, cmd),
{
}

/// [TIO-5c] The effects the first slice reads: a classic commit of a TSO-ticketed transaction, a classic prewrite (not
/// one-phase, not async).
pub open spec fn slice_eff(env: Seq<Entry>, cmd: Command) -> bool {
    match cmd {
        Command::Commit(c) => crate::ports::tikv::surface::compose_bridge::ticketed(env, c.lock_ts.0 as int, c.commit_ts.0 as int),
        Command::Prewrite(p) => !p.try_one_pc && p.secondary_keys is None,
        _ => false,
    }
}

/// [TIO-5c] A commit chain's log claims only the command's facts, the transaction undecided at the store throughout.
pub proof fn lemma_commit_log_claims(cfg: TCfg, h: Seq<Entry>, c: crate::ports::tikv::storage::txn::commands::Commit,
    outs: Seq<Option<crate::ports::tikv::storage::mvcc::ReleasedLock>>, j: int)
    requires
        0 <= j <= c.keys@.len(),
        forall|j2: int| 0 <= j2 <= j ==> !(#[trigger] replay(crate::ports::tikv::surface::segments::commit_log(cfg, h, c.keys@,
            c.lock_ts.0 as int, c.commit_ts.0 as int, outs, j2))).decided.dom().contains(c.lock_ts.0 as int),
    ensures
        segs_claim(cfg, h, crate::ports::tikv::surface::segments::commit_log(cfg, h, c.keys@, c.lock_ts.0 as int, c.commit_ts.0 as int, outs, j), Command::Commit(c)),
        gc::nsegs::<TikvP>(h) <= gc::nsegs::<TikvP>(crate::ports::tikv::surface::segments::commit_log(cfg, h, c.keys@, c.lock_ts.0 as int, c.commit_ts.0 as int, outs, j)),
    decreases j,
{
    let t = c.lock_ts.0 as int;
    let cts = c.commit_ts.0 as int;
    if j == 0 {
        lemma_segs_claim_refl(cfg, h, Command::Commit(c));
    } else {
        lemma_commit_log_claims(cfg, h, c, outs, j - 1);
        let l = crate::ports::tikv::surface::segments::commit_log(cfg, h, c.keys@, t, cts, outs, j - 1);
        assert(!replay(l).decided.dom().contains(t));
        if outs[j - 1] is Some {
            if outs[j - 1].unwrap().commit_ts.0 == 0 {
                let label = crate::ports::tikv::surface::couple::pess_rollback_label(kid(c.keys@[j - 1].0@), t);
                lemma_other_label_of_cmd(cfg, label, Command::Commit(c));
                lemma_segs_claim_push(cfg, h, l, label, Command::Commit(c));
            } else {
                let label = crate::ports::tikv::surface::couple::commit_label(cfg, replay(l), kid(c.keys@[j - 1].0@), t, cts);
                lemma_commit_label_of_cmd(cfg, replay(l), c, j - 1);
                lemma_segs_claim_push(cfg, h, l, label, Command::Commit(c));
            }
        }
    }
}

/// [TIO-5c] A classic prewrite chain's log claims only the command's facts (each segment a classic prewrite label).
pub proof fn lemma_prewrite_log_claims(cfg: TCfg, h: Seq<Entry>, v: crate::ports::tikv::surface::views::MvccView,
    ms: Seq<crate::ports::tikv::txn_types::Mutation>, p: crate::ports::tikv::storage::txn::commands::Prewrite,
    outs: Seq<crate::ports::tikv::storage::mvcc::Result<(crate::ports::tikv::txn_types::TimeStamp, crate::ports::tikv::txn_types::OldValue)>>, j: int)
    requires 0 <= j,
    ensures
        segs_claim(cfg, h, crate::ports::tikv::surface::segments::prewrite_log(cfg, h, v, ms, p.start_ts, outs, j), Command::Prewrite(p)),
        gc::nsegs::<TikvP>(h) <= gc::nsegs::<TikvP>(crate::ports::tikv::surface::segments::prewrite_log(cfg, h, v, ms, p.start_ts, outs, j)),
    decreases j,
{
    if j == 0 {
        lemma_segs_claim_refl(cfg, h, Command::Prewrite(p));
    } else {
        lemma_prewrite_log_claims(cfg, h, v, ms, p, outs, j - 1);
        let l = crate::ports::tikv::surface::segments::prewrite_log(cfg, h, v, ms, p.start_ts, outs, j - 1);
        let kb = ms[j - 1].spec_key().0@;
        if crate::ports::tikv::surface::segments::prewrite_writes(v, kb, ms[j - 1], p.start_ts, outs[j - 1]) {
            let label = crate::ports::tikv::surface::couple::prewrite_label(kid(kb), p.start_ts.0 as int);
            lemma_prewrite_label_of_cmd(cfg, p, kid(kb));
            lemma_segs_claim_push(cfg, h, l, label, Command::Prewrite(p));
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// [TIO-5c] The segments of a log a closed prefix holds
// ---------------------------------------------------------------------------------------------------

/// [TIO-5c] Boundaries do not decrease.
pub proof fn lemma_bounds_mono(log: Seq<Entry>, j: int, k: int)
    requires 0 <= j <= k < boundaries::<TikvP>(log).len(),
    ensures boundaries::<TikvP>(log)[j] <= boundaries::<TikvP>(log)[k],
    decreases k - j,
{
    if j < k {
        lemma_bounds_mono(log, j, k - 1);
        gc::lemma_boundaries_adjacent::<TikvP>(log, k - 1);
    }
}

/// [TIO-5c] A log that extends another has the other's boundaries first, so at least its segments.
pub proof fn lemma_bounds_extends(l0: Seq<Entry>, l1: Seq<Entry>)
    requires crate::ports::tikv::surface::segments::extends(l0, l1),
    ensures
        boundaries::<TikvP>(l0).is_prefix_of(boundaries::<TikvP>(l1)),
        gc::nsegs::<TikvP>(l0) <= gc::nsegs::<TikvP>(l1),
{
    assert(l1.take(l0.len() as int) =~= l0);
    gc::lemma_boundaries_take::<TikvP>(l1, l0.len() as int);
}

/// [TIO-5c] A segment of `fin` that ends inside a prefix `l` of it is a segment of `l`, with its label.
pub proof fn lemma_seg_in_prefix(fin: Seq<Entry>, l: Seq<Entry>, k: int)
    requires
        crate::ports::tikv::surface::segments::extends(l, fin),
        0 <= k < gc::nsegs::<TikvP>(fin),
        gc::seg_hi::<TikvP>(fin, k) <= l.len(),
    ensures
        k < gc::nsegs::<TikvP>(l),
        gc::seg_hi::<TikvP>(l, k) == gc::seg_hi::<TikvP>(fin, k),
        gc::seg_label::<TikvP>(l, k) == gc::seg_label::<TikvP>(fin, k),
{
    let b = boundaries::<TikvP>(fin);
    let bl = boundaries::<TikvP>(l);
    let hi = b[k + 1];
    lemma_bounds_extends(l, fin);
    gc::lemma_boundaries_adjacent::<TikvP>(fin, k);
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(l);
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(fin);
    assert(l[hi - 1] == fin[hi - 1]);
    assert(is_close::<TikvP>(l[hi - 1]));
    // the prefix's last boundary is past the segment's Close
    assert(bl.last() >= hi) by {
        if bl.last() < hi { assert(bl.last() <= hi - 1 < l.len()); }
    }
    if bl.len() <= k + 1 {
        let m = bl.len() - 1;
        assert(bl[m] == b.subrange(0, bl.len() as int)[m]);
        lemma_bounds_mono(fin, m, k);
        assert(false);
    }
    assert(bl[k + 1] == b.subrange(0, bl.len() as int)[k + 1]);
}

/// [TIO-5c] A segment of `fin` that ends past a prefix `l` of it is none of `l`'s.
pub proof fn lemma_seg_past_prefix(fin: Seq<Entry>, l: Seq<Entry>, k: int)
    requires
        crate::ports::tikv::surface::segments::extends(l, fin),
        0 <= k < gc::nsegs::<TikvP>(fin),
        l.len() < gc::seg_hi::<TikvP>(fin, k),
    ensures gc::nsegs::<TikvP>(l) <= k,
{
    lemma_bounds_extends(l, fin);
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(l);
    if gc::nsegs::<TikvP>(l) > k {
        let bl = boundaries::<TikvP>(l);
        assert(bl[k + 1] == boundaries::<TikvP>(fin).subrange(0, bl.len() as int)[k + 1]);
    }
}

/// [TIO-6] A status reply matched in a store's certified history names a transaction whose primary is that store: its
/// record closes an `ObserveStatus` segment, whose local guard says so.
pub proof fn lemma_status_primary(cfg: TCfg, i: int, log: Seq<Entry>, rep: Reply)
    requires crate::ports::tikv::surface::store::log_refines(cfg, i, log), reply_matched(log, rep), rep is Status,
    ensures primary_home(cfg, rep->Status_txn) == i,
{
    let t = rep->Status_txn;
    let at = rep->Status_at;
    assert(log[at - 1] == CEntry::Close(crate::ports::tikv::surface::compose_bridge::observe_label(t)));
    let k = lemma_close_is_seg_hi(log, at - 1);
    gc::lemma_seg_facts::<TikvP>(proj_init(), log, (cfg, i), k);
    assert(gc::seg_label::<TikvP>(log, k) == crate::ports::tikv::surface::compose_bridge::observe_label(t));
}

// ---------------------------------------------------------------------------------------------------
// [§8.6] IOMatch at a step, the receive half against the history (theory/contract-framework.md §8.6)
// ---------------------------------------------------------------------------------------------------

/// [§8.6] How the history's records read the receive record: a segment's `Close` is a receipt (a store's segment is
/// recorded for a request), and it reads a request that is TSO-ticketed and, when it is a first-slice effect, carries
/// every fact the segment's label claims.
pub open spec fn seg_reads(cfg: TCfg, env: Seq<Entry>) -> spec_fn(Entry, Option<Command>) -> bool {
    |e: Entry, m: Option<Command>| match e {
        CEntry::Close(lab) => m is Some ==> crate::ports::tikv::surface::ready::cmd_ticketed(env, m->Some_0)
            && (slice_eff(env, m->Some_0) ==> label_of_cmd(cfg, lab, m->Some_0)),
        _ => false,
    }
}

/// [§8.6] A step whose new segments serve one request of the receive record (handed in by this step or an earlier
/// one): every receipt the history gained reads a request of the record (the library's `recvd_within`).
pub proof fn lemma_segs_read(cfg: TCfg, env: Seq<Entry>, l0: Seq<Entry>, l1: Seq<Entry>, ins0: Seq<Command>, ins1: Seq<Command>, cmd: Command)
    requires
        crate::ports::tikv::surface::segments::extends(l0, l1),
        ins0.is_prefix_of(ins1), ins0.contains(cmd),
        crate::ports::tikv::surface::ready::cmd_ticketed(env, cmd),
        slice_eff(env, cmd) ==> segs_claim(cfg, l0, l1, cmd),
    ensures crate::protocol::ghost_log_io::recvd_within(ins0, ins1, l0.len() as int, l1, seg_reads(cfg, env)),
{
    let u = choose|u: int| 0 <= u < ins0.len() && ins0[u] == cmd;
    assert(ins1[u] == ins0[u]) by { assert(ins0 =~= ins1.subrange(0, ins0.len() as int)); assert(ins1.subrange(0, ins0.len() as int)[u] == ins1[u]); }
    assert forall|q: int| l0.len() as int <= q < l1.len() && seg_reads(cfg, env)(#[trigger] l1[q], None) implies
        exists|t: int| 0 <= t < ins1.len() && seg_reads(cfg, env)(l1[q], Some(#[trigger] ins1[t])) by {
        let lab = l1[q]->Close_0;
        if slice_eff(env, cmd) {
            let k = lemma_close_is_seg_hi(l1, q);
            lemma_seg_past_prefix(l1, l0, k);
            assert(gc::seg_label::<TikvP>(l1, k) == lab);
            assert forall|f: Fact| #[trigger] claimed(lab, f) implies cmd_facts(cfg, cmd, f) by {
                assert(claimed(gc::seg_label::<TikvP>(l1, k), f));
            }
        }
        assert(seg_reads(cfg, env)(l1[q], Some(ins1[u])));
    }
}

} // verus!
