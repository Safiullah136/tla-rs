//! [A20-1] The run model, for any protocol: A18's trusted `run_ok` (C1, C2) derived from what the verified
//! code guarantees at its call boundaries and three properties of the physical world
//! (docs/ghost-log/raftrs/roadmap.md §3 A20).
//!
//! A node's run is the sequence of its calls. At each call boundary we know its ghost log and its two I/O
//! records: the messages it has handed out (`sent`) and the messages it has been handed (`recvd`). The
//! verified code guarantees, call by call (`node_ok`): the log and both records only grow; at every boundary
//! every handed-out message is recorded in the log, and every `Recv` reads a message handed in by then; a
//! fresh node has been handed nothing. What stays trusted:
//! - P1, one call at a time (`timing_ok`): call `c` begins at `ts[c]` and returns at `te[c]`, before call
//!   `c + 1` begins;
//! - P2 and P3, the network and the host (`net_ok`): a message handed to a call of node `i` was addressed to
//!   `i`, and a call of some node had handed it out and returned before the receiving call began (the host
//!   sends only what a returned call handed out; the network delivers only what was sent, after it was sent;
//!   a call's input arrived before the call began).
//!
//! A segment's stamp is the start of the call that recorded its first record that is not a mark
//! (`first_pos`). `theorem_exec_run_ok` proves `run_ok` for these stamps; `theorem_exec_run` adds A18's
//! schedule. A protocol supplies the bridge between the wire messages its hosts carry and its model's packets
//! (`ExecBridge`).

use vstd::prelude::*;
use crate::protocol::ghost_log_core::{Entry, LogProtocol, is_mark, is_opener, is_close, is_boundary, group_trigger,
    log_grows, lemma_log_grows_trans, lemma_log_grows_refl, lemma_log_grows_keeps, lemma_boundaries_basic,
    boundaries, fully_closed, sends_between};
use crate::protocol::ghost_log_local::wf;
use crate::protocol::ghost_log_compose::{nsegs, seg_lo, seg_hi, node_cert_from, certs_ok, lemma_boundaries_adjacent,
    count, sched_ok, causal, behavior_of};
use crate::protocol::ghost_log_run::{RunProtocol, run_ok, theorem_run};

verus! {

// ---------------------------------------------------------------
// Positions inside a segment
// ---------------------------------------------------------------

/// The first position of `[lo, hi)` that holds no mark (`hi - 1` if every other one does).
pub open spec fn first_from<P: LogProtocol>(log: Seq<Entry<P>>, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if lo + 1 >= hi || !is_mark::<P>(log[lo]) { lo } else { first_from::<P>(log, lo + 1, hi) }
}

/// Closed segment `k`'s first record that is not a mark: what the segment's first call recorded of it.
pub open spec fn first_pos<P: LogProtocol>(log: Seq<Entry<P>>, k: int) -> int {
    first_from::<P>(log, seg_lo::<P>(log, k), seg_hi::<P>(log, k))
}

pub proof fn lemma_first_from<P: LogProtocol>(log: Seq<Entry<P>>, lo: int, hi: int)
    requires lo < hi,
    ensures
        lo <= first_from::<P>(log, lo, hi) < hi,
        forall|t: int| lo <= t < first_from::<P>(log, lo, hi) ==> is_mark::<P>(#[trigger] log[t]),
        first_from::<P>(log, lo, hi) + 1 < hi ==> !is_mark::<P>(log[first_from::<P>(log, lo, hi)]),
    decreases hi - lo,
{
    if !(lo + 1 >= hi || !is_mark::<P>(log[lo])) {
        lemma_first_from::<P>(log, lo + 1, hi);
    }
}

/// A closed segment's first record lies inside it, after nothing but marks.
pub proof fn lemma_first_pos<P: LogProtocol>(log: Seq<Entry<P>>, k: int)
    requires 0 <= k < nsegs::<P>(log),
    ensures
        0 <= seg_lo::<P>(log, k) <= first_pos::<P>(log, k) < seg_hi::<P>(log, k) <= log.len(),
        forall|t: int| seg_lo::<P>(log, k) <= t < first_pos::<P>(log, k) ==> is_mark::<P>(#[trigger] log[t]),
        forall|t: int| seg_lo::<P>(log, k) <= t < seg_hi::<P>(log, k) && !is_mark::<P>(#[trigger] log[t]) ==> first_pos::<P>(log, k) <= t,
{
    lemma_boundaries_basic::<P>(log);
    lemma_boundaries_adjacent::<P>(log, k);
    lemma_first_from::<P>(log, seg_lo::<P>(log, k), seg_hi::<P>(log, k));
}

/// First records grow along the log.
pub proof fn lemma_first_pos_mono<P: LogProtocol>(log: Seq<Entry<P>>, k1: int, k2: int)
    requires 0 <= k1 <= k2 < nsegs::<P>(log),
    ensures first_pos::<P>(log, k1) <= first_pos::<P>(log, k2),
    decreases k2 - k1,
{
    if k1 < k2 {
        lemma_first_pos_mono::<P>(log, k1 + 1, k2);
        lemma_first_pos::<P>(log, k1);
        lemma_first_pos::<P>(log, k1 + 1);
        assert(seg_hi::<P>(log, k1) == seg_lo::<P>(log, k1 + 1));
    }
}

/// The nearest opener strictly below `upto` (the entry `group_trigger` returns), or -1.
pub open spec fn opener_pos<P: LogProtocol>(log: Seq<Entry<P>>, upto: int) -> int
    decreases upto,
{
    if upto <= 0 { -1 } else if is_opener::<P>(log[upto - 1]) { upto - 1 } else { opener_pos::<P>(log, upto - 1) }
}

pub proof fn lemma_opener_pos<P: LogProtocol>(log: Seq<Entry<P>>, upto: int)
    requires upto <= log.len(),
    ensures
        -1 <= opener_pos::<P>(log, upto) < upto || (upto <= 0 && opener_pos::<P>(log, upto) == -1),
        opener_pos::<P>(log, upto) >= 0 ==> is_opener::<P>(log[opener_pos::<P>(log, upto)])
            && group_trigger::<P>(log, upto) == Option::Some(log[opener_pos::<P>(log, upto)]),
        opener_pos::<P>(log, upto) < 0 ==> group_trigger::<P>(log, upto) is None,
    decreases upto,
{
    if upto > 0 && !is_opener::<P>(log[upto - 1]) {
        lemma_opener_pos::<P>(log, upto - 1);
    }
}

/// The position of closed segment `k`'s trigger: what `group_trigger` reads at its Close (-1 if none).
pub open spec fn trig_pos<P: LogProtocol>(log: Seq<Entry<P>>, k: int) -> int {
    opener_pos::<P>(log, seg_hi::<P>(log, k) - 1)
}

/// Everything from `lo` up to a boundary that no Close separates from `lo` is a mark.
pub proof fn lemma_boundary_marks<P: LogProtocol>(log: Seq<Entry<P>>, lo: int, x: int)
    requires
        0 <= lo <= x <= log.len(),
        is_boundary::<P>(log, x),
        forall|t: int| lo <= t < x ==> !is_close::<P>(#[trigger] log[t]),
    ensures forall|t: int| lo <= t < x ==> is_mark::<P>(#[trigger] log[t]),
    decreases x - lo,
{
    if lo < x {
        assert(!is_close::<P>(log[x - 1]));
        assert(is_mark::<P>(log[x - 1]) && is_boundary::<P>(log, x - 1));
        lemma_boundary_marks::<P>(log, lo, x - 1);
    }
}

/// In a well-formed log a closed segment's trigger is at or before its first record: W1 puts an opener at a
/// boundary, so an opener inside the segment follows only the marks that open it; otherwise the trigger is in
/// an earlier segment.
pub proof fn lemma_trig_le_first<P: crate::protocol::ghost_log_local::LocalInv>(log: Seq<Entry<P>>, k: int)
    requires wf::<P>(log), 0 <= k < nsegs::<P>(log),
    ensures trig_pos::<P>(log, k) <= first_pos::<P>(log, k),
{
    lemma_boundaries_adjacent::<P>(log, k);
    lemma_first_pos::<P>(log, k);
    let lo = seg_lo::<P>(log, k);
    let hi = seg_hi::<P>(log, k);
    let q = trig_pos::<P>(log, k);
    let f = first_pos::<P>(log, k);
    lemma_opener_pos::<P>(log, hi - 1);
    lemma_first_from::<P>(log, lo, hi);
    if q >= lo {
        assert(is_opener::<P>(log[q]));
        assert(is_boundary::<P>(log, q));
        assert forall|t: int| lo <= t < q implies !is_close::<P>(#[trigger] log[t]) by {}
        lemma_boundary_marks::<P>(log, lo, q);
        if f < q {
            assert(is_mark::<P>(log[f]));
            assert(!is_mark::<P>(log[f]));
        }
    }
}

/// [A20-3] The closed segment at or after `k` that holds position `t` (a search over the boundaries).
pub proof fn lemma_seg_from<P: LogProtocol>(log: Seq<Entry<P>>, t: int, k: int) -> (k1: int)
    requires 0 <= k < nsegs::<P>(log), seg_lo::<P>(log, k) <= t < boundaries::<P>(log).last(),
    ensures k <= k1 < nsegs::<P>(log), seg_lo::<P>(log, k1) <= t < seg_hi::<P>(log, k1),
    decreases nsegs::<P>(log) - k,
{
    lemma_boundaries_basic::<P>(log);
    if t < seg_hi::<P>(log, k) {
        k
    } else {
        assert(seg_hi::<P>(log, k) == seg_lo::<P>(log, k + 1));
        assert(k + 1 < nsegs::<P>(log)) by {
            if k + 1 == nsegs::<P>(log) {
                assert(seg_hi::<P>(log, k) == boundaries::<P>(log).last());
            }
        }
        lemma_seg_from::<P>(log, t, k + 1)
    }
}

/// [A20-3] A record (not a mark) of a fully closed log lies in a closed segment.
pub proof fn lemma_seg_containing<P: LogProtocol>(log: Seq<Entry<P>>, t: int) -> (k1: int)
    requires fully_closed::<P>(log), 0 <= t < log.len(), !is_mark::<P>(log[t]),
    ensures 0 <= k1 < nsegs::<P>(log), seg_lo::<P>(log, k1) <= t < seg_hi::<P>(log, k1),
{
    lemma_boundaries_basic::<P>(log);
    // the positions past the last boundary are marks, and the log is closed to its end
    assert(t < boundaries::<P>(log).last()) by {
        if t >= boundaries::<P>(log).last() { assert(is_mark::<P>(log[t])); }
    }
    assert(nsegs::<P>(log) >= 1) by {
        if nsegs::<P>(log) == 0 { assert(boundaries::<P>(log).last() == boundaries::<P>(log)[0]); }
    }
    assert(seg_lo::<P>(log, 0) == 0);
    lemma_seg_from::<P>(log, t, 0)
}

/// [A20-3] A `Send` in `[lo, hi)` is among the messages sent there.
pub proof fn lemma_send_between<P: LogProtocol>(log: Seq<Entry<P>>, lo: int, hi: int, t: int)
    requires lo <= t < hi <= log.len(), log[t] is Send,
    ensures sends_between::<P>(log, lo, hi).contains(log[t]->Send_1),
    decreases hi - lo,
{
    let rest = sends_between::<P>(log, lo, hi - 1);
    if t == hi - 1 {
        assert(sends_between::<P>(log, lo, hi) == rest.push(log[t]->Send_1));
        assert(rest.push(log[t]->Send_1)[rest.len() as int] == log[t]->Send_1);
    } else {
        lemma_send_between::<P>(log, lo, hi - 1, t);
        let x = choose|x: int| 0 <= x < rest.len() && rest[x] == log[t]->Send_1;
        match log[hi - 1] {
            Entry::Send(_, m) => { assert(sends_between::<P>(log, lo, hi) == rest.push(m)); assert(rest.push(m)[x] == rest[x]); }
            _ => { assert(sends_between::<P>(log, lo, hi) == rest); }
        }
    }
}

// ---------------------------------------------------------------
// What a protocol supplies: its wire messages against its packets
// ---------------------------------------------------------------

/// How the messages a protocol's hosts carry are read and recorded, and the bridge to the model's packets.
pub trait ExecBridge<Q: RunProtocol> {
    /// The messages the hosts carry.
    type Wire;

    /// Node `i`'s `Recv` record `e` reads `w`.
    spec fn reads(&self, cfg: Q::Cfg, i: int, e: Entry<Q>, w: Self::Wire) -> bool;
    /// `w`, handed out by node `j`, is recorded in `l` (and claims `j` as its sender).
    spec fn recorded(&self, cfg: Q::Cfg, j: int, l: Seq<Entry<Q>>, w: Self::Wire) -> bool;
    /// The node `w` is addressed to.
    spec fn dst(&self, cfg: Q::Cfg, w: Self::Wire) -> int;

    /// A segment that consumes a packet was triggered by a `Recv`.
    proof fn lemma_consumed_trig(&self, cfg: Q::Cfg, i: int, log: Seq<Entry<Q>>, k: int)
        requires
            0 <= i < Q::n(cfg),
            node_cert_from::<Q>(Q::init_of(cfg, i), log, Q::consts(cfg, i)),
            0 <= k < nsegs::<Q>(log),
            Q::consumed(cfg, i, log, k) is Some,
        ensures
            0 <= trig_pos::<Q>(log, k),
            log[trig_pos::<Q>(log, k)] is Recv;

    /// The bridge: a wire message addressed to node `i`, read by the trigger of a segment of `i` that consumes
    /// a packet, and recorded by node `j` within the first `h` entries of its log, has that packet emitted by
    /// a closed segment of `j` holding a record (not a mark) below `h`.
    proof fn lemma_bridge(&self, cfg: Q::Cfg, i: int, li: Seq<Entry<Q>>, k: int, j: int, lj: Seq<Entry<Q>>, h: int, w: Self::Wire)
        requires
            0 <= i < Q::n(cfg),
            0 <= j < Q::n(cfg),
            node_cert_from::<Q>(Q::init_of(cfg, i), li, Q::consts(cfg, i)),
            node_cert_from::<Q>(Q::init_of(cfg, j), lj, Q::consts(cfg, j)),
            0 <= k < nsegs::<Q>(li),
            Q::consumed(cfg, i, li, k) is Some,
            0 <= trig_pos::<Q>(li, k),
            self.reads(cfg, i, li[trig_pos::<Q>(li, k)], w),
            self.dst(cfg, w) == i,
            0 <= h <= lj.len(),
            self.recorded(cfg, j, lj.take(h), w),
        ensures
            exists|k1: int, t: int| #![trigger Q::emits(cfg, j, lj, k1, Q::consumed(cfg, i, li, k)->Some_0), lj[t]]
                0 <= k1 < nsegs::<Q>(lj) && seg_lo::<Q>(lj, k1) <= t < seg_hi::<Q>(lj, k1) && t < h
                && !is_mark::<Q>(lj[t])
                && Q::emits(cfg, j, lj, k1, Q::consumed(cfg, i, li, k)->Some_0);
}

// ---------------------------------------------------------------
// A run
// ---------------------------------------------------------------

/// One node's run, call by call. Boundary `c` is before call `c`; boundary `c + 1` after it.
#[verifier::reject_recursive_types(Q)]
#[verifier::reject_recursive_types(W)]
pub struct NodeRun<Q: LogProtocol, W> {
    /// The ghost log at each boundary.
    pub logs: Seq<Seq<Entry<Q>>>,
    /// The messages handed out so far, at each boundary.
    pub sent: Seq<Seq<W>>,
    /// The messages handed in so far, at each boundary.
    pub recvd: Seq<Seq<W>>,
    /// The real time at which call `c` began.
    pub ts: Seq<int>,
    /// The real time at which call `c` returned.
    pub te: Seq<int>,
}

pub open spec fn ncalls<Q: LogProtocol, W>(r: NodeRun<Q, W>) -> int {
    r.ts.len() as int
}

/// The log after the last call: the one the composition reads.
pub open spec fn final_log<Q: LogProtocol, W>(r: NodeRun<Q, W>) -> Seq<Entry<Q>> {
    r.logs[ncalls(r)]
}

pub open spec fn finals<Q: LogProtocol, W>(runs: Seq<NodeRun<Q, W>>) -> Seq<Seq<Entry<Q>>> {
    Seq::new(runs.len(), |i: int| final_log(runs[i]))
}

/// `a` is a prefix of `b`.
pub open spec fn grows<T>(a: Seq<T>, b: Seq<T>) -> bool {
    a.len() <= b.len() && b.take(a.len() as int) == a
}

/// [A20-2] A record that does not change grows (the automatic forms the step contracts are proved with).
pub broadcast proof fn lemma_grows_refl<T>(a: Seq<T>)
    ensures #[trigger] grows(a, a),
{
    assert(a.take(a.len() as int) =~= a);
}

pub broadcast proof fn lemma_grows_push<T>(a: Seq<T>, x: T)
    ensures #[trigger] grows(a, a.push(x)),
{
    assert(a.push(x).take(a.len() as int) =~= a);
}

pub broadcast proof fn lemma_grows_concat<T>(a: Seq<T>, b: Seq<T>)
    ensures #[trigger] grows(a, a + b),
{
    assert((a + b).take(a.len() as int) =~= a);
}

pub broadcast proof fn lemma_grows_trans<T>(a: Seq<T>, b: Seq<T>, c: Seq<T>)
    requires grows(a, b), grows(b, c),
    ensures #![trigger grows(a, b), grows(b, c)] grows(a, c),
{
    assert(c.take(a.len() as int) =~= a) by {
        assert forall|x: int| 0 <= x < a.len() implies #[trigger] c.take(a.len() as int)[x] == a[x] by {
            assert(c.take(b.len() as int)[x] == b[x]);
            assert(b.take(a.len() as int)[x] == a[x]);
        }
    }
}

pub broadcast group group_grows {
    lemma_grows_refl,
    lemma_grows_push,
    lemma_grows_concat,
    lemma_grows_trans,
}

pub open spec fn shape_ok<Q: LogProtocol, W>(r: NodeRun<Q, W>) -> bool {
    &&& r.te.len() == r.ts.len()
    &&& r.logs.len() == r.ts.len() + 1
    &&& r.sent.len() == r.logs.len()
    &&& r.recvd.len() == r.logs.len()
}

/// Call `c` only grows the log and both records.
pub open spec fn call_ok<Q: LogProtocol, W>(r: NodeRun<Q, W>, c: int) -> bool {
    &&& log_grows::<Q>(r.logs[c], r.logs[c + 1])
    &&& grows(r.sent[c], r.sent[c + 1])
    &&& grows(r.recvd[c], r.recvd[c + 1])
}

/// IOMatch's send half at a boundary: every handed-out message is recorded in `l`.
pub open spec fn sends_recorded<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, i: int, l: Seq<Entry<Q>>, sent: Seq<B::Wire>) -> bool {
    forall|u: int| 0 <= u < sent.len() ==> b.recorded(cfg, i, l, #[trigger] sent[u])
}

/// IOMatch's receive half at a boundary: every `Recv` of `l` reads a message handed in.
pub open spec fn recvs_read<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, i: int, l: Seq<Entry<Q>>, recvd: Seq<B::Wire>) -> bool {
    forall|q: int| 0 <= q < l.len() && (#[trigger] l[q]) is Recv ==>
        exists|t: int| 0 <= t < recvd.len() && b.reads(cfg, i, l[q], #[trigger] recvd[t])
}

/// Both halves at boundary `c`.
pub open spec fn bound_ok<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, i: int, r: NodeRun<Q, B::Wire>, c: int) -> bool {
    &&& sends_recorded::<Q, B>(b, cfg, i, r.logs[c], r.sent[c])
    &&& recvs_read::<Q, B>(b, cfg, i, r.logs[c], r.recvd[c])
}

/// What node `i`'s verified code guarantees over its run (its step contracts).
pub open spec fn node_ok<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, i: int, r: NodeRun<Q, B::Wire>) -> bool {
    &&& shape_ok(r)
    &&& r.recvd[0].len() == 0
    &&& forall|c: int| 0 <= c < ncalls(r) ==> #[trigger] call_ok(r, c)
    &&& forall|c: int| 0 <= c <= ncalls(r) ==> #[trigger] bound_ok::<Q, B>(b, cfg, i, r, c)
}

/// P1: node's calls do not overlap.
pub open spec fn timing_ok<Q: LogProtocol, W>(r: NodeRun<Q, W>) -> bool {
    forall|c: int| 0 <= c < ncalls(r) ==> #[trigger] r.ts[c] <= r.te[c] && (c + 1 < ncalls(r) ==> r.te[c] <= r.ts[c + 1])
}

/// Message `u` of the handed-out record was handed out by call `c`.
pub open spec fn handed_out<Q: LogProtocol, W>(r: NodeRun<Q, W>, c: int, u: int) -> bool {
    0 <= c < ncalls(r) && r.sent[c].len() <= u < r.sent[c + 1].len()
}

/// Message `t` of the handed-in record was handed to call `c`.
pub open spec fn handed_in<Q: LogProtocol, W>(r: NodeRun<Q, W>, c: int, t: int) -> bool {
    0 <= c < ncalls(r) && r.recvd[c].len() <= t < r.recvd[c + 1].len()
}

/// P2 and P3: every message handed to a call of node `i` is addressed to `i`, and a call of some node had
/// handed it out and returned before the receiving call began.
pub open spec fn net_ok<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, runs: Seq<NodeRun<Q, B::Wire>>) -> bool {
    forall|i: int, c: int, t: int| 0 <= i < runs.len() && #[trigger] handed_in(runs[i], c, t) ==>
        b.dst(cfg, runs[i].recvd[c + 1][t]) == i
        && exists|j: int, c2: int, u: int| 0 <= j < runs.len() && #[trigger] handed_out(runs[j], c2, u)
            && runs[j].sent[c2 + 1][u] == runs[i].recvd[c + 1][t]
            && runs[j].te[c2] < runs[i].ts[c]
}

/// A run of `n` nodes: each node's verified guarantees, P1 and the case's scope, and P2/P3 across them.
pub open spec fn exec_ok<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, runs: Seq<NodeRun<Q, B::Wire>>) -> bool {
    &&& runs.len() == Q::n(cfg)
    &&& forall|i: int| 0 <= i < runs.len() ==> node_ok::<Q, B>(b, cfg, i, #[trigger] runs[i])
    &&& forall|i: int| 0 <= i < runs.len() ==> timing_ok(#[trigger] runs[i])
    &&& forall|i: int| 0 <= i < runs.len() ==> Q::node_scope(cfg, i, #[trigger] final_log(runs[i]))
    &&& net_ok::<Q, B>(b, cfg, runs)
}

// ---------------------------------------------------------------
// Which call recorded a position: a search over boundary lengths
// ---------------------------------------------------------------

/// The first call `c' >= c` whose post-boundary length passes `pos` (the last call if none does).
pub open spec fn reach_from(lens: Seq<int>, pos: int, c: int) -> int
    decreases lens.len() - c,
{
    if c + 2 >= lens.len() || pos < lens[c + 1] { c } else { reach_from(lens, pos, c + 1) }
}

pub proof fn lemma_reach(lens: Seq<int>, pos: int, c: int)
    requires 0 <= c, c + 1 < lens.len(),
    ensures
        c <= reach_from(lens, pos, c),
        reach_from(lens, pos, c) + 1 < lens.len(),
        pos < lens[lens.len() - 1] ==> pos < lens[reach_from(lens, pos, c) + 1],
        reach_from(lens, pos, c) > c ==> lens[reach_from(lens, pos, c)] <= pos,
        forall|c2: int| c <= c2 && c2 + 1 < lens.len() && pos < #[trigger] lens[c2 + 1] ==> reach_from(lens, pos, c) <= c2,
    decreases lens.len() - c,
{
    if !(c + 2 >= lens.len() || pos < lens[c + 1]) {
        lemma_reach(lens, pos, c + 1);
    }
}

pub open spec fn log_lens<Q: LogProtocol, W>(r: NodeRun<Q, W>) -> Seq<int> {
    Seq::new(r.logs.len(), |c: int| r.logs[c].len() as int)
}

pub open spec fn rcv_lens<Q: LogProtocol, W>(r: NodeRun<Q, W>) -> Seq<int> {
    Seq::new(r.recvd.len(), |c: int| r.recvd[c].len() as int)
}

/// The call that recorded log position `pos`.
pub open spec fn call_of<Q: LogProtocol, W>(r: NodeRun<Q, W>, pos: int) -> int {
    reach_from(log_lens(r), pos, 0)
}

/// Segment `k`'s stamp: the start of the call that recorded its first record.
pub open spec fn seg_stamp<Q: LogProtocol, W>(r: NodeRun<Q, W>, k: int) -> int {
    r.ts[call_of(r, first_pos::<Q>(final_log(r), k))]
}

pub open spec fn exec_stamp<Q: LogProtocol, W>(runs: Seq<NodeRun<Q, W>>) -> Seq<Seq<int>> {
    Seq::new(runs.len(), |i: int| Seq::new(nsegs::<Q>(final_log(runs[i])) as nat, |k: int| seg_stamp(runs[i], k)))
}

// ---------------------------------------------------------------
// Facts about one node's run
// ---------------------------------------------------------------

/// The log at a boundary is a prefix of the log at any later one.
pub proof fn lemma_logs_grow<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, i: int, r: NodeRun<Q, B::Wire>, c1: int, c2: int)
    requires node_ok::<Q, B>(b, cfg, i, r), 0 <= c1 <= c2 <= ncalls(r),
    ensures log_grows::<Q>(r.logs[c1], r.logs[c2]),
    decreases c2 - c1,
{
    if c1 == c2 {
        lemma_log_grows_refl::<Q>(r.logs[c1]);
    } else {
        lemma_logs_grow::<Q, B>(b, cfg, i, r, c1, c2 - 1);
        assert(call_ok(r, c2 - 1));
        lemma_log_grows_trans::<Q>(r.logs[c1], r.logs[c2 - 1], r.logs[c2]);
    }
}

/// The handed-in record at a boundary is a prefix of the record at any later one.
pub proof fn lemma_recvd_grow<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, i: int, r: NodeRun<Q, B::Wire>, c1: int, c2: int)
    requires node_ok::<Q, B>(b, cfg, i, r), 0 <= c1 <= c2 <= ncalls(r),
    ensures grows(r.recvd[c1], r.recvd[c2]),
    decreases c2 - c1,
{
    if c1 == c2 {
        assert(r.recvd[c1].take(r.recvd[c1].len() as int) =~= r.recvd[c1]);
    } else {
        lemma_recvd_grow::<Q, B>(b, cfg, i, r, c1, c2 - 1);
        assert(call_ok(r, c2 - 1));
        let a = r.recvd[c1];
        let m = r.recvd[c2 - 1];
        let z = r.recvd[c2];
        assert(z.take(a.len() as int) =~= a) by {
            assert forall|x: int| 0 <= x < a.len() implies #[trigger] z.take(a.len() as int)[x] == a[x] by {
                assert(z.take(m.len() as int)[x] == m[x]);
                assert(m.take(a.len() as int)[x] == a[x]);
            }
        }
    }
}

/// P1 makes the start times of a node's calls non-decreasing.
pub proof fn lemma_ts_mono<Q: LogProtocol, W>(r: NodeRun<Q, W>, c1: int, c2: int)
    requires timing_ok(r), 0 <= c1 <= c2 < ncalls(r),
    ensures r.ts[c1] <= r.ts[c2],
    decreases c2 - c1,
{
    if c1 < c2 {
        lemma_ts_mono(r, c1, c2 - 1);
        assert(r.ts[c2 - 1] <= r.te[c2 - 1]);
    }
}

/// The call that recorded a position of the final log: it ran, and its post-boundary holds the position.
pub proof fn lemma_call_of<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, i: int, r: NodeRun<Q, B::Wire>, pos: int)
    requires node_ok::<Q, B>(b, cfg, i, r), 0 <= pos < final_log(r).len(), ncalls(r) >= 1,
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

/// Call indices grow with positions.
pub proof fn lemma_call_of_mono<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, i: int, r: NodeRun<Q, B::Wire>, p1: int, p2: int)
    requires node_ok::<Q, B>(b, cfg, i, r), 0 <= p1 <= p2 < final_log(r).len(), ncalls(r) >= 1,
    ensures call_of(r, p1) <= call_of(r, p2),
{
    lemma_call_of::<Q, B>(b, cfg, i, r, p1);
    lemma_call_of::<Q, B>(b, cfg, i, r, p2);
    assert(p1 < r.logs[call_of(r, p2) + 1].len());
}

/// C1 for one node: stamps do not decrease along its final log.
pub proof fn lemma_stamps_mono<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, i: int, r: NodeRun<Q, B::Wire>, k1: int, k2: int)
    requires node_ok::<Q, B>(b, cfg, i, r), timing_ok(r), 0 <= k1 <= k2 < nsegs::<Q>(final_log(r)),
    ensures seg_stamp(r, k1) <= seg_stamp(r, k2),
{
    let l = final_log(r);
    lemma_first_pos_mono::<Q>(l, k1, k2);
    lemma_first_pos::<Q>(l, k2);
    if ncalls(r) >= 1 {
        lemma_first_pos::<Q>(l, k1);
        lemma_call_of_mono::<Q, B>(b, cfg, i, r, first_pos::<Q>(l, k1), first_pos::<Q>(l, k2));
        lemma_call_of::<Q, B>(b, cfg, i, r, first_pos::<Q>(l, k1));
        lemma_call_of::<Q, B>(b, cfg, i, r, first_pos::<Q>(l, k2));
        lemma_ts_mono(r, call_of(r, first_pos::<Q>(l, k1)), call_of(r, first_pos::<Q>(l, k2)));
    } else {
        assert(call_of(r, first_pos::<Q>(l, k1)) == 0);
        assert(call_of(r, first_pos::<Q>(l, k2)) == 0);
    }
}

// ---------------------------------------------------------------
// C2
// ---------------------------------------------------------------

/// The receiving side: segment `k` of node `i` consumes a packet whose trigger reads a message handed to a
/// call no later than the one that recorded the segment's first record.
pub proof fn lemma_consumer<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, runs: Seq<NodeRun<Q, B::Wire>>, i: int, k: int)
    -> (rt: (int, int))
    requires
        certs_ok::<Q>(cfg, finals(runs)),
        exec_ok::<Q, B>(b, cfg, runs),
        0 <= i < runs.len(),
        0 <= k < nsegs::<Q>(final_log(runs[i])),
        Q::consumed(cfg, i, final_log(runs[i]), k) is Some,
    ensures
        handed_in(runs[i], rt.0, rt.1),
        b.reads(cfg, i, final_log(runs[i])[trig_pos::<Q>(final_log(runs[i]), k)], runs[i].recvd[rt.0 + 1][rt.1]),
        0 <= trig_pos::<Q>(final_log(runs[i]), k),
        runs[i].ts[rt.0] <= seg_stamp(runs[i], k),
{
    let r = runs[i];
    let li = final_log(r);
    assert(finals(runs)[i] == li);
    assert(node_ok::<Q, B>(b, cfg, i, r));
    assert(timing_ok(r));
    assert(node_cert_from::<Q>(Q::init_of(cfg, i), li, Q::consts(cfg, i)));
    b.lemma_consumed_trig(cfg, i, li, k);
    lemma_trig_le_first::<Q>(li, k);
    lemma_first_pos::<Q>(li, k);
    let q = trig_pos::<Q>(li, k);
    let f = first_pos::<Q>(li, k);
    // The trigger is not in the fresh node's log: nothing had been handed in.
    assert(q >= r.logs[0].len()) by {
        if q < r.logs[0].len() {
            lemma_logs_grow::<Q, B>(b, cfg, i, r, 0, ncalls(r));
            lemma_log_grows_keeps::<Q>(r.logs[0], li, q);
            assert(bound_ok::<Q, B>(b, cfg, i, r, 0));
            assert(r.logs[0][q] is Recv);
        }
    }
    assert(ncalls(r) >= 1) by {
        if ncalls(r) == 0 { assert(li == r.logs[0]); }
    }
    lemma_call_of::<Q, B>(b, cfg, i, r, q);
    let cq = call_of(r, q);
    lemma_logs_grow::<Q, B>(b, cfg, i, r, cq + 1, ncalls(r));
    lemma_log_grows_keeps::<Q>(r.logs[cq + 1], li, q);
    assert(bound_ok::<Q, B>(b, cfg, i, r, cq + 1));
    assert(r.logs[cq + 1][q] is Recv);
    let t = choose|t: int| 0 <= t < r.recvd[cq + 1].len() && b.reads(cfg, i, r.logs[cq + 1][q], #[trigger] r.recvd[cq + 1][t]);
    // The call that was handed it.
    let rl = rcv_lens(r);
    lemma_recvd_grow::<Q, B>(b, cfg, i, r, cq + 1, ncalls(r));
    lemma_reach(rl, t, 0);
    assert(rl[rl.len() - 1] == r.recvd[ncalls(r)].len());
    let rc = reach_from(rl, t, 0);
    assert(rl[cq + 1] == r.recvd[cq + 1].len());
    assert(rc <= cq);
    assert(rl[rc + 1] == r.recvd[rc + 1].len());
    assert(r.recvd[rc].len() <= t) by {
        if rc > 0 { assert(rl[rc] == r.recvd[rc].len()); }
    }
    lemma_recvd_grow::<Q, B>(b, cfg, i, r, rc + 1, cq + 1);
    assert(r.recvd[cq + 1].take(r.recvd[rc + 1].len() as int)[t] == r.recvd[rc + 1][t]);
    assert(handed_in(r, rc, t));
    // Its call is no later than the stamp's.
    lemma_call_of_mono::<Q, B>(b, cfg, i, r, q, f);
    lemma_call_of::<Q, B>(b, cfg, i, r, f);
    lemma_ts_mono(r, rc, call_of(r, f));
    (rc, t)
}

/// C2 at one consuming segment.
pub proof fn lemma_c2_at<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, runs: Seq<NodeRun<Q, B::Wire>>, i: int, k: int)
    requires
        certs_ok::<Q>(cfg, finals(runs)),
        exec_ok::<Q, B>(b, cfg, runs),
        0 <= i < runs.len(),
        0 <= k < nsegs::<Q>(final_log(runs[i])),
        Q::consumed(cfg, i, final_log(runs[i]), k) is Some,
    ensures
        exists|j: int, k1: int| 0 <= j < Q::n(cfg) && 0 <= k1 < nsegs::<Q>(finals(runs)[j])
            && #[trigger] Q::emits(cfg, j, finals(runs)[j], k1, Q::consumed(cfg, i, finals(runs)[i], k)->Some_0)
            && exec_stamp(runs)[j][k1] < exec_stamp(runs)[i][k],
{
    let li = final_log(runs[i]);
    assert(finals(runs)[i] == li);
    let (rc, t) = lemma_consumer::<Q, B>(b, cfg, runs, i, k);
    let w = runs[i].recvd[rc + 1][t];
    // P2 and P3: who handed it out, and when.
    assert(net_ok::<Q, B>(b, cfg, runs));
    assert(b.dst(cfg, w) == i);
    let (j, c2, u) = choose|j: int, c2: int, u: int| 0 <= j < runs.len() && #[trigger] handed_out(runs[j], c2, u)
        && runs[j].sent[c2 + 1][u] == w && runs[j].te[c2] < runs[i].ts[rc];
    let rj = runs[j];
    let lj = final_log(rj);
    assert(finals(runs)[j] == lj);
    assert(node_ok::<Q, B>(b, cfg, j, rj));
    assert(timing_ok(rj));
    assert(node_cert_from::<Q>(Q::init_of(cfg, i), li, Q::consts(cfg, i)));
    assert(node_cert_from::<Q>(Q::init_of(cfg, j), lj, Q::consts(cfg, j)));
    // The send half at the boundary after that call.
    assert(bound_ok::<Q, B>(b, cfg, j, rj, c2 + 1));
    assert(b.recorded(cfg, j, rj.logs[c2 + 1], rj.sent[c2 + 1][u]));
    let h = rj.logs[c2 + 1].len() as int;
    lemma_logs_grow::<Q, B>(b, cfg, j, rj, c2 + 1, ncalls(rj));
    assert(lj.take(h) == rj.logs[c2 + 1]);
    b.lemma_bridge(cfg, i, li, k, j, lj, h, w);
    let p = Q::consumed(cfg, i, li, k)->Some_0;
    let (k1, t1) = choose|k1: int, t1: int| #![trigger Q::emits(cfg, j, lj, k1, p), lj[t1]]
        0 <= k1 < nsegs::<Q>(lj) && seg_lo::<Q>(lj, k1) <= t1 < seg_hi::<Q>(lj, k1) && t1 < h
        && !is_mark::<Q>(lj[t1]) && Q::emits(cfg, j, lj, k1, p);
    // The emitting segment's first record is no later than that call.
    lemma_first_pos::<Q>(lj, k1);
    let f1 = first_pos::<Q>(lj, k1);
    assert(f1 <= t1);
    assert(ncalls(rj) >= 1);
    lemma_call_of::<Q, B>(b, cfg, j, rj, f1);
    assert(f1 < rj.logs[c2 + 1].len());
    assert(call_of(rj, f1) <= c2);
    lemma_ts_mono(rj, call_of(rj, f1), c2);
    assert(rj.ts[c2] <= rj.te[c2]);
    assert(seg_stamp(rj, k1) < seg_stamp(runs[i], k));
    assert(exec_stamp(runs)[j][k1] == seg_stamp(rj, k1));
    assert(exec_stamp(runs)[i][k] == seg_stamp(runs[i], k));
}

// ---------------------------------------------------------------
// The theorems
// ---------------------------------------------------------------

/// THE RUN MODEL: a run whose nodes keep their verified per-call guarantees, under P1–P3, meets `run_ok` with
/// the stamps of its calls. Nothing about the verified code is trusted.
pub proof fn theorem_exec_run_ok<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, runs: Seq<NodeRun<Q, B::Wire>>)
    requires
        certs_ok::<Q>(cfg, finals(runs)),
        exec_ok::<Q, B>(b, cfg, runs),
    ensures
        run_ok::<Q>(cfg, finals(runs), exec_stamp(runs)),
{
    let logs = finals(runs);
    let stamp = exec_stamp(runs);
    let n = Q::n(cfg);
    assert forall|i: int| 0 <= i < n implies (#[trigger] stamp[i]).len() == nsegs::<Q>(logs[i]) by {
        lemma_boundaries_basic::<Q>(logs[i]);
        assert(logs[i] == final_log(runs[i]));
    }
    assert forall|i: int, k1: int, k2: int| #![trigger stamp[i][k1], stamp[i][k2]]
        0 <= i < n && 0 <= k1 <= k2 < nsegs::<Q>(logs[i]) implies stamp[i][k1] <= stamp[i][k2] by {
        assert(logs[i] == final_log(runs[i]));
        assert(node_ok::<Q, B>(b, cfg, i, runs[i]));
        assert(timing_ok(runs[i]));
        lemma_stamps_mono::<Q, B>(b, cfg, i, runs[i], k1, k2);
    }
    assert forall|i: int, k: int| 0 <= i < n && 0 <= k < nsegs::<Q>(logs[i]) && (#[trigger] Q::consumed(cfg, i, logs[i], k)) is Some implies
        exists|j: int, k1: int| 0 <= j < n && 0 <= k1 < nsegs::<Q>(logs[j])
            && #[trigger] Q::emits(cfg, j, logs[j], k1, Q::consumed(cfg, i, logs[i], k)->Some_0)
            && stamp[j][k1] < stamp[i][k] by {
        assert(logs[i] == final_log(runs[i]));
        lemma_c2_at::<Q, B>(b, cfg, runs, i, k);
    }
    assert forall|i: int| 0 <= i < n implies Q::node_scope(cfg, i, #[trigger] logs[i]) by {
        assert(logs[i] == final_log(runs[i]));
    }
}

/// The run model with A18's schedule: a run under P1–P3 is a behavior of the protocol's distributed model.
pub proof fn theorem_exec_run<Q: RunProtocol, B: ExecBridge<Q>>(b: B, cfg: Q::Cfg, runs: Seq<NodeRun<Q, B::Wire>>) -> (sched: Seq<int>)
    requires
        certs_ok::<Q>(cfg, finals(runs)),
        exec_ok::<Q, B>(b, cfg, runs),
    ensures
        sched_ok::<Q>(cfg, finals(runs), sched),
        causal::<Q>(cfg, finals(runs), sched),
        forall|i: int| 0 <= i < Q::n(cfg) ==> #[trigger] count(sched, i, sched.len() as int) == nsegs::<Q>(finals(runs)[i]),
        behavior_of::<Q>(cfg, finals(runs), sched)[0] == Q::dinit(cfg),
        forall|k: int| #![trigger behavior_of::<Q>(cfg, finals(runs), sched)[k]] 0 <= k < sched.len() ==>
            Q::dnext(cfg, behavior_of::<Q>(cfg, finals(runs), sched)[k], behavior_of::<Q>(cfg, finals(runs), sched)[k + 1]),
{
    theorem_exec_run_ok::<Q, B>(b, cfg, runs);
    theorem_run::<Q>(cfg, finals(runs), exec_stamp(runs))
}

} // verus!
