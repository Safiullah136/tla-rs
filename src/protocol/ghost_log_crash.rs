//! [O13-1] The run model for runs with restarts, for any protocol (docs/ghost-log/openraft/roadmap.md §0.6).
//!
//! `ghost_log_exec.rs` reads a node's run as a sequence of calls whose log only grows. A restart does not grow
//! the log: it keeps some entries of the crashed incarnation's log, in their order, and records its own after
//! them. So here every call comes with the positions of the old log it keeps (`keep[c]`: every position for an
//! ordinary call, the restart's certificate for a restart), and every entry of a log has a birth call (`born`),
//! traced back through the restarts. A segment's stamp is the start of the call that bore its first record.
//!
//! What the verified code guarantees, call by call (`cnode_ok`): the kept positions are increasing and the new
//! log reads the old one at them; both I/O records only grow; at every boundary every `Recv` reads a message
//! handed in by then; a fresh node has been handed nothing. What stays trusted is P1 (`timing_ok`) and the
//! network and the host (`cnet_ok`): a message handed to a call was addressed to its node, and a call of some node
//! had handed it out and returned before; and it is *exposed*: recorded in the sender's final log among the
//! entries born no later than that call. Without a restart, exposure is IOMatch's send half. Across a restart
//! it is what the restart's certificate must keep; a protocol proves it from its restart's contract.
//!
//! `theorem_crash_run_ok` proves A18's `run_ok` (C1, C2) for the birth stamps; `theorem_crash_run` adds the
//! schedule.

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, LogProtocol, is_mark, lemma_boundaries_basic};
use crate::protocol::ghost_log_compose::{nsegs, seg_lo, seg_hi, node_cert_from, certs_ok, count, sched_ok, causal, behavior_of};
use crate::protocol::ghost_log_run::{RunProtocol, run_ok, theorem_run};
use crate::protocol::ghost_log_exec::{ExecBridge, NodeRun, ncalls, final_log, grows, shape_ok, recvs_read, timing_ok,
    handed_in, handed_out, first_pos, trig_pos, lemma_first_pos, lemma_first_pos_mono, lemma_trig_le_first, lemma_ts_mono,
    reach_from, lemma_reach, rcv_lens};

verus! {

// ---------------------------------------------------------------
// What a call keeps
// ---------------------------------------------------------------

/// `b` keeps the entries of `a` at the positions `k`, in their order, as its first `k.len()` entries.
pub open spec fn kept_ok<Q: LogProtocol>(a: Seq<Entry<Q>>, b: Seq<Entry<Q>>, k: Seq<int>) -> bool {
    &&& k.len() <= b.len()
    &&& forall|x: int| 0 <= x < k.len() ==> 0 <= #[trigger] k[x] < a.len() && b[x] == a[k[x]]
    &&& forall|x: int, y: int| #![trigger k[x], k[y]] 0 <= x < y < k.len() ==> k[x] < k[y]
}

/// Every position below `n`: what an ordinary call keeps.
pub open spec fn all_pos(n: int) -> Seq<int> {
    Seq::new(n as nat, |x: int| x)
}

/// A log that grows keeps every position.
pub proof fn lemma_kept_all<Q: LogProtocol>(a: Seq<Entry<Q>>, b: Seq<Entry<Q>>)
    requires a.is_prefix_of(b),
    ensures kept_ok::<Q>(a, b, all_pos(a.len() as int)),
{
}

/// One node's run with restarts: its calls, and the positions each call keeps of the log before it.
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(W)]
pub struct CrashRun<Q: LogProtocol, W> {
    pub r: NodeRun<Q, W>,
    pub keep: Seq<Seq<int>>,
}

/// The call that bore position `p` of the log at boundary `c` (-1: it stood in the fresh node's log).
pub open spec fn born<Q: LogProtocol, W>(x: CrashRun<Q, W>, c: int, p: int) -> int
    decreases c,
{
    if c <= 0 { -1 } else if 0 <= p < x.keep[c - 1].len() { born(x, c - 1, x.keep[c - 1][p]) } else { c - 1 }
}

/// The birth call of position `p` of the final log.
pub open spec fn birth<Q: LogProtocol, W>(x: CrashRun<Q, W>, p: int) -> int {
    born(x, ncalls(x.r), p)
}

/// The shape, and what every call keeps.
pub open spec fn keeps_ok<Q: LogProtocol, W>(x: CrashRun<Q, W>) -> bool {
    &&& shape_ok(x.r)
    &&& x.keep.len() == ncalls(x.r)
    &&& forall|c: int| 0 <= c < ncalls(x.r) ==> kept_ok::<Q>(x.r.logs[c], x.r.logs[c + 1], #[trigger] x.keep[c])
}

/// What node `i`'s verified code guarantees over its run.
pub open spec fn cnode_ok<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, i: int, x: CrashRun<Q, B::Wire>) -> bool {
    &&& keeps_ok(x)
    &&& x.r.recvd[0].len() == 0
    &&& forall|c: int| 0 <= c < ncalls(x.r) ==> grows(#[trigger] x.r.sent[c], x.r.sent[c + 1])
    &&& forall|c: int| 0 <= c < ncalls(x.r) ==> grows(#[trigger] x.r.recvd[c], x.r.recvd[c + 1])
    &&& forall|c: int| 0 <= c <= ncalls(x.r) ==> recvs_read::<Q, B>(b, cfg, i, #[trigger] x.r.logs[c], x.r.recvd[c])
}

/// The exposure rule: `w`, handed out by call `c2` of node `j`, is recorded in `j`'s final log among the entries
/// born no later than that call.
pub open spec fn exposed<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, j: int, x: CrashRun<Q, B::Wire>, c2: int, w: B::Wire) -> bool {
    exists|h: int| 0 <= h <= final_log(x.r).len() && (h > 0 ==> birth(x, h - 1) <= c2)
        && #[trigger] b.recorded(cfg, j, final_log(x.r).take(h), w)
}

/// P2, P3 and the exposure rule: every message handed to a call of node `i` is addressed to `i`; a call of some
/// node had handed it out and returned before the receiving call began; and it is exposed.
pub open spec fn cnet_ok<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, xs: Seq<CrashRun<Q, B::Wire>>) -> bool {
    forall|i: int, c: int, t: int| 0 <= i < xs.len() && #[trigger] handed_in(xs[i].r, c, t) ==>
        b.dst(cfg, xs[i].r.recvd[c + 1][t]) == i
        && exists|j: int, c2: int, u: int| 0 <= j < xs.len() && #[trigger] handed_out(xs[j].r, c2, u)
            && xs[j].r.sent[c2 + 1][u] == xs[i].r.recvd[c + 1][t]
            && xs[j].r.te[c2] < xs[i].r.ts[c]
            && exposed::<Q, B>(b, cfg, j, xs[j], c2, xs[i].r.recvd[c + 1][t])
}

pub open spec fn cfinals<Q: LogProtocol, W>(xs: Seq<CrashRun<Q, W>>) -> Seq<Seq<Entry<Q>>> {
    Seq::new(xs.len(), |i: int| final_log(xs[i].r))
}

/// A run of `n` nodes with restarts.
pub open spec fn cexec_ok<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, xs: Seq<CrashRun<Q, B::Wire>>) -> bool {
    &&& xs.len() == Q::n(cfg)
    &&& forall|i: int| 0 <= i < xs.len() ==> cnode_ok::<Q, B>(b, cfg, i, #[trigger] xs[i])
    &&& forall|i: int| 0 <= i < xs.len() ==> timing_ok((#[trigger] xs[i]).r)
    &&& forall|i: int| 0 <= i < xs.len() ==> Q::node_scope(cfg, i, final_log((#[trigger] xs[i]).r))
    &&& cnet_ok::<Q, B>(b, cfg, xs)
}

/// Segment `k`'s stamp: the start of the call that bore its first record (the first call's for a record of the
/// fresh node's log).
pub open spec fn cseg_stamp<Q: LogProtocol, W>(x: CrashRun<Q, W>, k: int) -> int {
    let b = birth(x, first_pos::<Q>(final_log(x.r), k));
    x.r.ts[if b < 0 { 0 } else { b }]
}

pub open spec fn cexec_stamp<Q: LogProtocol, W>(xs: Seq<CrashRun<Q, W>>) -> Seq<Seq<int>> {
    Seq::new(xs.len(), |i: int| Seq::new(nsegs::<Q>(final_log(xs[i].r)) as nat, |k: int| cseg_stamp(xs[i], k)))
}

// ---------------------------------------------------------------
// Births
// ---------------------------------------------------------------

/// A position's birth call ran before the boundary.
pub proof fn lemma_born_bounds<Q: LogProtocol, W>(x: CrashRun<Q, W>, c: int, p: int)
    requires keeps_ok(x), 0 <= c <= ncalls(x.r), 0 <= p < x.r.logs[c].len(),
    ensures -1 <= born(x, c, p) < c,
    decreases c,
{
    if c > 0 && p < x.keep[c - 1].len() {
        assert(kept_ok::<Q>(x.r.logs[c - 1], x.r.logs[c], x.keep[c - 1]));
        lemma_born_bounds(x, c - 1, x.keep[c - 1][p]);
    }
}

/// Births do not decrease along a log.
pub proof fn lemma_born_mono<Q: LogProtocol, W>(x: CrashRun<Q, W>, c: int, p1: int, p2: int)
    requires keeps_ok(x), 0 <= c <= ncalls(x.r), 0 <= p1 <= p2 < x.r.logs[c].len(),
    ensures born(x, c, p1) <= born(x, c, p2),
    decreases c,
{
    if c > 0 {
        let k = x.keep[c - 1];
        assert(kept_ok::<Q>(x.r.logs[c - 1], x.r.logs[c], k));
        if p2 < k.len() {
            if p1 < p2 { assert(k[p1] < k[p2]); }
            lemma_born_mono(x, c - 1, k[p1], k[p2]);
        } else if p1 < k.len() {
            lemma_born_bounds(x, c - 1, k[p1]);
        }
    }
}

/// An entry stood in the log right after its birth call (in the fresh node's log if it has none).
pub proof fn lemma_born_trace<Q: LogProtocol, W>(x: CrashRun<Q, W>, c: int, p: int) -> (p1: int)
    requires keeps_ok(x), 0 <= c <= ncalls(x.r), 0 <= p < x.r.logs[c].len(),
    ensures
        0 <= p1 < x.r.logs[born(x, c, p) + 1].len(),
        x.r.logs[born(x, c, p) + 1][p1] == x.r.logs[c][p],
    decreases c,
{
    if c > 0 && p < x.keep[c - 1].len() {
        assert(kept_ok::<Q>(x.r.logs[c - 1], x.r.logs[c], x.keep[c - 1]));
        lemma_born_trace(x, c - 1, x.keep[c - 1][p])
    } else {
        p
    }
}

/// An ordinary call leaves the births of the old positions as they were.
pub proof fn lemma_born_step<Q: LogProtocol, W>(x: CrashRun<Q, W>, c: int, p: int)
    requires 0 <= c, x.keep[c] == all_pos(x.r.logs[c].len() as int), 0 <= p < x.r.logs[c].len(),
    ensures born(x, c + 1, p) == born(x, c, p),
{
}

/// The handed-in record at a boundary is a prefix of the record at any later one.
pub proof fn lemma_crecvd_grow<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, i: int, x: CrashRun<Q, B::Wire>, c1: int, c2: int)
    requires cnode_ok::<Q, B>(b, cfg, i, x), 0 <= c1 <= c2 <= ncalls(x.r),
    ensures grows(x.r.recvd[c1], x.r.recvd[c2]),
    decreases c2 - c1,
{
    let r = x.r;
    if c1 == c2 {
        assert(r.recvd[c1].take(r.recvd[c1].len() as int) =~= r.recvd[c1]);
    } else {
        lemma_crecvd_grow::<Q, B>(b, cfg, i, x, c1, c2 - 1);
        assert(grows(r.recvd[c2 - 1], r.recvd[c2 - 1 + 1]));
        let a = r.recvd[c1];
        let m = r.recvd[c2 - 1];
        let z = r.recvd[c2];
        assert(z.take(a.len() as int) =~= a) by {
            assert forall|y: int| 0 <= y < a.len() implies #[trigger] z.take(a.len() as int)[y] == a[y] by {
                assert(z.take(m.len() as int)[y] == m[y]);
                assert(m.take(a.len() as int)[y] == a[y]);
            }
        }
    }
}

/// C1 for one node: stamps do not decrease along its final log.
pub proof fn lemma_cstamps_mono<Q: LogProtocol, W>(x: CrashRun<Q, W>, k1: int, k2: int)
    requires keeps_ok(x), timing_ok(x.r), 0 <= k1 <= k2 < nsegs::<Q>(final_log(x.r)),
    ensures cseg_stamp(x, k1) <= cseg_stamp(x, k2),
{
    let l = final_log(x.r);
    lemma_first_pos_mono::<Q>(l, k1, k2);
    lemma_first_pos::<Q>(l, k1);
    lemma_first_pos::<Q>(l, k2);
    let f1 = first_pos::<Q>(l, k1);
    let f2 = first_pos::<Q>(l, k2);
    lemma_born_mono(x, ncalls(x.r), f1, f2);
    lemma_born_bounds(x, ncalls(x.r), f1);
    lemma_born_bounds(x, ncalls(x.r), f2);
    let b1 = birth(x, f1);
    let b2 = birth(x, f2);
    if b2 >= 0 {
        lemma_ts_mono(x.r, if b1 < 0 { 0 } else { b1 }, b2);
    }
}

// ---------------------------------------------------------------
// C2
// ---------------------------------------------------------------

/// The receiving side: segment `k` of node `i` consumes a packet whose trigger reads a message handed to a call no
/// later than the one that bore the segment's first record.
pub proof fn lemma_cconsumer<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, xs: Seq<CrashRun<Q, B::Wire>>, i: int, k: int)
    -> (rt: (int, int))
    requires
        certs_ok::<Q>(cfg, cfinals(xs)),
        cexec_ok::<Q, B>(b, cfg, xs),
        !b.at_close(), // [A20-8] receipts are read at the segment's trigger (the crash model's one instance, OpenRaft)
        0 <= i < xs.len(),
        0 <= k < nsegs::<Q>(final_log(xs[i].r)),
        Q::consumed(cfg, i, final_log(xs[i].r), k) is Some,
    ensures
        handed_in(xs[i].r, rt.0, rt.1),
        b.reads(cfg, i, final_log(xs[i].r)[trig_pos::<Q>(final_log(xs[i].r), k)], xs[i].r.recvd[rt.0 + 1][rt.1]),
        0 <= trig_pos::<Q>(final_log(xs[i].r), k),
        b.rcv_pos(cfg, final_log(xs[i].r), k) == trig_pos::<Q>(final_log(xs[i].r), k), // [A20-8] the receipt is the trigger
        xs[i].r.ts[rt.0] <= cseg_stamp(xs[i], k),
{
    let x = xs[i];
    let r = x.r;
    let li = final_log(r);
    let n = ncalls(r);
    assert(cfinals(xs)[i] == li);
    assert(cnode_ok::<Q, B>(b, cfg, i, x));
    assert(timing_ok(r));
    assert(node_cert_from::<Q>(Q::init_of(cfg, i), li, Q::consts(cfg, i)));
    b.lemma_consumed_pos(cfg, i, li, k);
    assert(b.rcv_pos(cfg, li, k) == trig_pos::<Q>(li, k));
    lemma_trig_le_first::<Q>(li, k);
    lemma_first_pos::<Q>(li, k);
    let q = trig_pos::<Q>(li, k);
    let f = first_pos::<Q>(li, k);
    // The receipt stood in the log right after its birth call, where it reads a message handed in by then.
    let bq = birth(x, q);
    lemma_born_bounds(x, n, q);
    let q1 = lemma_born_trace(x, n, q);
    let lq = r.logs[bq + 1];
    assert(recvs_read::<Q, B>(b, cfg, i, r.logs[bq + 1], r.recvd[bq + 1]));
    assert(b.is_rcv(lq[q1]));
    let t = choose|t: int| 0 <= t < r.recvd[bq + 1].len() && b.reads(cfg, i, lq[q1], #[trigger] r.recvd[bq + 1][t]);
    // A fresh node had been handed nothing, so the receipt has a birth call.
    assert(bq >= 0);
    // The call that was handed it.
    let rl = rcv_lens(r);
    lemma_crecvd_grow::<Q, B>(b, cfg, i, x, bq + 1, n);
    lemma_reach(rl, t, 0);
    assert(rl[rl.len() - 1] == r.recvd[n].len());
    let rc = reach_from(rl, t, 0);
    assert(rl[bq + 1] == r.recvd[bq + 1].len());
    assert(rc <= bq);
    assert(rl[rc + 1] == r.recvd[rc + 1].len());
    assert(r.recvd[rc].len() <= t) by {
        if rc > 0 { assert(rl[rc] == r.recvd[rc].len()); }
    }
    lemma_crecvd_grow::<Q, B>(b, cfg, i, x, rc + 1, bq + 1);
    assert(r.recvd[bq + 1].take(r.recvd[rc + 1].len() as int)[t] == r.recvd[rc + 1][t]);
    assert(handed_in(r, rc, t));
    // Its call is no later than the stamp's.
    lemma_born_mono(x, n, q, f);
    lemma_born_bounds(x, n, f);
    lemma_ts_mono(r, rc, birth(x, f));
    (rc, t)
}

/// C2 at one consuming segment.
pub proof fn lemma_cc2_at<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, xs: Seq<CrashRun<Q, B::Wire>>, i: int, k: int)
    requires
        certs_ok::<Q>(cfg, cfinals(xs)),
        cexec_ok::<Q, B>(b, cfg, xs),
        !b.at_close(), // [A20-8] receipts are read at the segment's trigger (the crash model's one instance, OpenRaft)
        0 <= i < xs.len(),
        0 <= k < nsegs::<Q>(final_log(xs[i].r)),
        Q::consumed(cfg, i, final_log(xs[i].r), k) is Some,
    ensures
        exists|j: int, k1: int| 0 <= j < Q::n(cfg) && 0 <= k1 < nsegs::<Q>(cfinals(xs)[j])
            && #[trigger] Q::emits(cfg, j, cfinals(xs)[j], k1, Q::consumed(cfg, i, cfinals(xs)[i], k)->Some_0)
            && cexec_stamp(xs)[j][k1] < cexec_stamp(xs)[i][k],
{
    let li = final_log(xs[i].r);
    assert(cfinals(xs)[i] == li);
    let (rc, t) = lemma_cconsumer::<Q, B>(b, cfg, xs, i, k);
    let w = xs[i].r.recvd[rc + 1][t];
    // P2, P3 and the exposure rule: who handed it out, when, and where it stands.
    assert(cnet_ok::<Q, B>(b, cfg, xs));
    assert(b.dst(cfg, w) == i);
    let (j, c2, u) = choose|j: int, c2: int, u: int| 0 <= j < xs.len() && #[trigger] handed_out(xs[j].r, c2, u)
        && xs[j].r.sent[c2 + 1][u] == w && xs[j].r.te[c2] < xs[i].r.ts[rc] && exposed::<Q, B>(b, cfg, j, xs[j], c2, w);
    let xj = xs[j];
    let rj = xj.r;
    let lj = final_log(rj);
    let nj = ncalls(rj);
    assert(cfinals(xs)[j] == lj);
    assert(cnode_ok::<Q, B>(b, cfg, j, xj));
    assert(timing_ok(rj));
    assert(node_cert_from::<Q>(Q::init_of(cfg, i), li, Q::consts(cfg, i)));
    assert(node_cert_from::<Q>(Q::init_of(cfg, j), lj, Q::consts(cfg, j)));
    let h = choose|h: int| 0 <= h <= lj.len() && (h > 0 ==> birth(xj, h - 1) <= c2) && #[trigger] b.recorded(cfg, j, lj.take(h), w);
    b.lemma_bridge(cfg, i, li, k, j, lj, h, w);
    let p = Q::consumed(cfg, i, li, k)->Some_0;
    let (k1, t1) = choose|k1: int, t1: int| #![trigger Q::emits(cfg, j, lj, k1, p), lj[t1]]
        0 <= k1 < nsegs::<Q>(lj) && seg_lo::<Q>(lj, k1) <= t1 < seg_hi::<Q>(lj, k1) && t1 < h
        && !is_mark::<Q>(lj[t1]) && Q::emits(cfg, j, lj, k1, p);
    // The emitting segment's first record was born no later than that call.
    lemma_first_pos::<Q>(lj, k1);
    let f1 = first_pos::<Q>(lj, k1);
    assert(f1 <= t1);
    lemma_born_mono(xj, nj, f1, h - 1);
    lemma_born_bounds(xj, nj, f1);
    let b1 = birth(xj, f1);
    lemma_ts_mono(rj, if b1 < 0 { 0 } else { b1 }, c2);
    assert(rj.ts[c2] <= rj.te[c2]);
    assert(cseg_stamp(xj, k1) < cseg_stamp(xs[i], k));
    assert(cexec_stamp(xs)[j][k1] == cseg_stamp(xj, k1));
    assert(cexec_stamp(xs)[i][k] == cseg_stamp(xs[i], k));
}

// ---------------------------------------------------------------
// The theorems
// ---------------------------------------------------------------

/// THE RUN MODEL WITH RESTARTS: a run whose nodes keep their per-call guarantees, under P1-P3 and the exposure
/// rule, meets `run_ok` with the birth stamps of its final logs' segments.
pub proof fn theorem_crash_run_ok<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, xs: Seq<CrashRun<Q, B::Wire>>)
    requires
        certs_ok::<Q>(cfg, cfinals(xs)),
        cexec_ok::<Q, B>(b, cfg, xs),
        !b.at_close(), // [A20-8] receipts are read at the segment's trigger (the crash model's one instance, OpenRaft)
    ensures
        run_ok::<Q>(cfg, cfinals(xs), cexec_stamp(xs)),
{
    let logs = cfinals(xs);
    let stamp = cexec_stamp(xs);
    let n = Q::n(cfg);
    assert forall|i: int| 0 <= i < n implies (#[trigger] stamp[i]).len() == nsegs::<Q>(logs[i]) by {
        lemma_boundaries_basic::<Q>(logs[i]);
        assert(logs[i] == final_log(xs[i].r));
    }
    assert forall|i: int, k1: int, k2: int| #![trigger stamp[i][k1], stamp[i][k2]]
        0 <= i < n && 0 <= k1 <= k2 < nsegs::<Q>(logs[i]) implies stamp[i][k1] <= stamp[i][k2] by {
        assert(logs[i] == final_log(xs[i].r));
        assert(cnode_ok::<Q, B>(b, cfg, i, xs[i]));
        assert(timing_ok(xs[i].r));
        lemma_cstamps_mono(xs[i], k1, k2);
    }
    assert forall|i: int, k: int| 0 <= i < n && 0 <= k < nsegs::<Q>(logs[i]) && (#[trigger] Q::consumed(cfg, i, logs[i], k)) is Some implies
        exists|j: int, k1: int| 0 <= j < n && 0 <= k1 < nsegs::<Q>(logs[j])
            && #[trigger] Q::emits(cfg, j, logs[j], k1, Q::consumed(cfg, i, logs[i], k)->Some_0)
            && stamp[j][k1] < stamp[i][k] by {
        assert(logs[i] == final_log(xs[i].r));
        lemma_cc2_at::<Q, B>(b, cfg, xs, i, k);
    }
    assert forall|i: int| 0 <= i < n implies Q::node_scope(cfg, i, #[trigger] logs[i]) by {
        assert(logs[i] == final_log(xs[i].r));
    }
}

/// The run model with restarts and A18's schedule: such a run is a behavior of the protocol's distributed model.
pub proof fn theorem_crash_run<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, xs: Seq<CrashRun<Q, B::Wire>>) -> (sched: Seq<int>)
    requires
        certs_ok::<Q>(cfg, cfinals(xs)),
        cexec_ok::<Q, B>(b, cfg, xs),
        !b.at_close(), // [A20-8] receipts are read at the segment's trigger (the crash model's one instance, OpenRaft)
    ensures
        sched_ok::<Q>(cfg, cfinals(xs), sched),
        causal::<Q>(cfg, cfinals(xs), sched),
        forall|i: int| 0 <= i < Q::n(cfg) ==> #[trigger] count(sched, i, sched.len() as int) == nsegs::<Q>(cfinals(xs)[i]),
        behavior_of::<Q>(cfg, cfinals(xs), sched)[0] == Q::dinit(cfg),
        forall|k: int| #![trigger behavior_of::<Q>(cfg, cfinals(xs), sched)[k]] 0 <= k < sched.len() ==>
            Q::dnext(cfg, behavior_of::<Q>(cfg, cfinals(xs), sched)[k], behavior_of::<Q>(cfg, cfinals(xs), sched)[k + 1]),
{
    theorem_crash_run_ok::<Q, B>(b, cfg, xs);
    theorem_run::<Q>(cfg, cfinals(xs), cexec_stamp(xs))
}

} // verus!
