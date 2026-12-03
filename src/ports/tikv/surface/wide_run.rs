//! [DS-W2] The run theorem for every store action, on the hosts' run records
//! (docs/ghost-log/tikv/dist-spec.md §7.16).
//!
//! `msg_stamp::theorem_stamp_msg` (W1) is stated on the nodes' logs, the stamps of their segments and a list of the
//! requests the clients sent. Here its premises are derived from what a run records (`run_model::TRun`: each node's
//! log, what it was handed and what it handed out at every call boundary), with each premise about one party:
//!
//! | Premise | Party | Says |
//! |---|---|---|
//! | `rx_req` | each store | a segment that answers a request was recorded for a command handed in at an earlier call, and the request is one the command asks for (`cmd_asks`) |
//! | `tx_wide` | each store | a reply handed out says only what a segment of the store's log by then tells (`msg_spec::reps_after`) |
//! | `net_req`, `net_rep` | the network | what is handed in was handed out, in a call that began earlier |
//! | `client_all` | the clients | a command is handed out only when every request it asks for may be sent (`may_send`): on the client node's own state and the replies it was handed before |
//! | `env_admitted`, `sp_admitted` | the environment node, the clients | W1's, unchanged |
//!
//! `client_all` asks for every request a command may stand for, whatever the store then does with it. Some commands
//! stand for different requests at different store states (a rollback of a primary under an async lock claims a
//! fence, under a classic one it does not). So the theorem is stated on the weaker joint premise `backed`: for each
//! segment that answers a request, some command handed in earlier asks for it, and the client could send that request
//! when it handed the command out. `lemma_backed` derives it from the three one-party premises.
use vstd::prelude::*;
use crate::protocol::TiKV::ghost_log::*;
use crate::protocol::TiKV::model::Action;
use crate::protocol::TiKV::msg_spec::{Req, Rep, can_send_at, req_of, reps_after, msg_inv};
use crate::protocol::TiKV::msg_stamp::*;
use crate::protocol::TiKV::run::env_admitted;
use crate::protocol::ghost_log_core::boundaries;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::protocol::ghost_log_exec::{ncalls, final_log, finals, handed_in, handed_out, call_of, seg_stamp, exec_stamp,
    first_pos, lemma_first_pos, lemma_ts_mono};
use crate::protocol::ghost_log_run::{nseg_seq, stamp_sched};
use crate::ports::tikv::storage::txn::commands::Command;
use crate::ports::tikv::surface::store::{Out, Reply, seg_tells};
use crate::ports::tikv::surface::asks::cmd_asks;
use crate::ports::tikv::surface::run_model::{TRun, TWire, run_shape, lemma_call_of_basic, lemma_seg_stamps_mono, lemma_exec_stamps_ok,
    lemma_bounds_extends};
use crate::ports::tikv::surface::msg_run::{net_req, net_rep, store_sent};

verus! {

// ---------------------------------------------------------------------------------------------------
// The replies
// ---------------------------------------------------------------------------------------------------

/// What a reply handed out says, in the specification's replies: a commit status, the primary's `Committed`; [DS-W5]
/// the replies its record lists as told (a prewrite's acknowledgements, a fence).
pub open spec fn out_says(o: Out, p: Rep) -> bool {
    match o.rep {
        Some(Reply::Status { txn, cts, .. }) => p == (Rep::Committed { txn, ts: cts }),
        Some(Reply::Told { reps, .. }) => reps.contains(p),
        _ => false,
    }
}

/// THE STORE'S SEND RECORD: a reply handed out says only what a segment of the store's log by then tells.
pub open spec fn tx_wide(r: TRun) -> bool {
    forall|c: int, w: int, p: Rep| 0 <= c <= ncalls(r) && 0 <= w < r.sent[c].len() && r.sent[c][w] is Rep
        && #[trigger] out_says(r.sent[c][w]->Rep_0, p) ==> exists|e: int| #[trigger] seg_tells(r.logs[c], e, p)
}

/// The client node was handed, in a call before `y`, a reply that says `p`.
pub open spec fn got(r: TRun, y: int, y1: int, u: int, p: Rep) -> bool {
    handed_in(r, y1, u) && y1 < y && r.recvd[y1 + 1][u] is Rep && out_says(r.recvd[y1 + 1][u]->Rep_0, p)
}

/// The replies of the specification the client node has been handed before its call `y`.
pub open spec fn has_before(r: TRun, y: int) -> spec_fn(Rep) -> bool {
    |p: Rep| exists|y1: int, u: int| #[trigger] got(r, y, y1, u, p)
}

// ---------------------------------------------------------------------------------------------------
// The client's send guard
// ---------------------------------------------------------------------------------------------------

pub open spec fn has_le(has: spec_fn(Rep) -> bool, t: int, k: int, ts: int) -> bool {
    exists|mn: int| mn <= ts && #[trigger] has(Rep::PrewrittenAsync { txn: t, key: k, min: mn })
}

pub open spec fn has_at(has: spec_fn(Rep) -> bool, t: int, k: int, ts: int) -> bool {
    has(Rep::PrewrittenAsync { txn: t, key: k, min: ts })
}

pub open spec fn has_classic(has: spec_fn(Rep) -> bool, t: int, k: int) -> bool {
    has(Rep::Prewritten { txn: t, key: k }) || exists|p: int| #[trigger] has(Rep::PrewrittenAt { txn: t, key: k, cp: p })
}

/// THE CLIENT'S SEND GUARD, at the client node's own state `e` and with the replies `has` it holds: `msgs::can_send_at`,
/// and the two requests that are sent on the prewrite acknowledgements (`msg_spec::decide_guard`, `sync_guard`): the
/// async decision, every key acknowledged with a minimum no larger and one with exactly the timestamp; the rollback of
/// the primary after a fallback, one key acknowledged classically.
pub open spec fn req_sendable(cfg: TCfg, e: Proj, has: spec_fn(Rep) -> bool, m: Req) -> bool {
    ||| can_send_at(cfg, e, has, m)
    ||| (m matches Req::Decide { txn: t, ts } && e.initial_floor.dom().contains(t) && cfg.c.dom().contains(t)
        && (forall|k: int| #[trigger] cfg.c[t].keys.contains(k) ==> has_le(has, t, k, ts))
        && exists|k: int| #[trigger] cfg.c[t].keys.contains(k) && has_at(has, t, k, ts))
    ||| (m matches Req::RollbackSync { txn: t } && e.initial_floor.dom().contains(t) && exists|k: int| #[trigger] has_classic(has, t, k))
}

/// The client node may send `m` at its call `y`: after some closed segment `e1` of its log by then, its state and the
/// replies it has been handed let `m` be sent; and it never cancels a transaction it asks an async prewrite for.
pub open spec fn may_send(cfg: TCfg, runs: Seq<TRun>, y: int, e1: int, m: Req) -> bool {
    let r = runs[cfg.n];
    &&& 0 <= e1 < gc::nsegs::<TikvP>(r.logs[y])
    &&& req_sendable(cfg, gc::seg_post_from::<TikvP>(proj_init(), r.logs[y], e1), has_before(r, y), m)
    &&& (m matches Req::PrewriteAsync { txn, .. } ==> never_cancelled(cfg, finals(runs), txn))
}

// ---------------------------------------------------------------------------------------------------
// The premises
// ---------------------------------------------------------------------------------------------------

/// Segment `k` of store `i` answers a request that the command handed in as `(x, u)` asks for, which the client node
/// handed out as `(y, w)` and could send then.
pub open spec fn backed_by(cfg: TCfg, runs: Seq<TRun>, i: int, k: int, x: int, u: int, y: int, w: int) -> bool {
    let ri = runs[i];
    let re = runs[cfg.n];
    let m = req_of(gc::seg_label::<TikvP>(final_log(ri), k))->Some_0;
    &&& handed_in(ri, x, u) && x < call_of(ri, first_pos::<TikvP>(final_log(ri), k)) && ri.recvd[x + 1][u] is Req
    &&& cmd_asks(cfg, ri.recvd[x + 1][u]->Req_0, m)
    &&& handed_out(re, y, w) && re.sent[y + 1][w] == ri.recvd[x + 1][u] && re.ts[y] < ri.ts[x]
    &&& exists|e1: int| #[trigger] may_send(cfg, runs, y, e1, m)
}

/// THE JOINT PREMISE of a store's receive record, the network and the client, for one segment that answers a request.
pub open spec fn backed(cfg: TCfg, runs: Seq<TRun>, i: int, k: int) -> bool {
    exists|x: int, u: int, y: int, w: int| #[trigger] backed_by(cfg, runs, i, k, x, u, y, w)
}

/// [DS-W9] Segment `k` of store `i` answers a read, and the environment node's segment `e`, stamped before it, left
/// the read's timestamp among the snapshots issued.
pub open spec fn snap_issued(cfg: TCfg, runs: Seq<TRun>, i: int, k: int, e: int) -> bool {
    let logs = finals(runs);
    let stamp = exec_stamp(runs);
    &&& 0 <= e < nsegs(logs, cfg.n) && stamp[cfg.n][e] < stamp[i][k]
    &&& req_of(lab(logs, i, k)) is Some
    &&& req_of(lab(logs, i, k))->Some_0 matches Req::Read { ts, .. } && post(logs, cfg.n, e).snapshots.contains(ts)
}

/// [DS-W9] THE CLIENT'S PREMISE FOR A READ: a point read is not a command, and a store's receive record holds commands
/// only; what a read's request says is that its timestamp is a snapshot the TSO issued (`msgs::req_facts`), and the
/// premise is that: the snapshot was issued before the store's segment. The request counts as sent then.
pub open spec fn read_ready(cfg: TCfg, runs: Seq<TRun>, i: int, k: int) -> bool {
    exists|e: int| #[trigger] snap_issued(cfg, runs, i, k, e)
}

/// The premises of the run theorem for every store action.
pub open spec fn wide_run_premises(cfg: TCfg, runs: Seq<TRun>) -> bool {
    let logs = finals(runs);
    let sched = stamp_sched(nseg_seq::<TikvP>(cfg, logs), exec_stamp(runs));
    &&& tcfg_ok(cfg)
    &&& runs.len() == cfg.n + 1
    &&& forall|i: int| 0 <= i < runs.len() ==> run_shape(#[trigger] runs[i])
    &&& gc::certs_ok::<TikvP>(cfg, logs)
    &&& runs[cfg.n].logs[0].len() == 0
    // each store's receive record, the network, the client
    // [DS-W9] or the store's own state before the segment lets it send the request to itself
    // [DS-W9] or the request is a read's, at a snapshot issued before the segment
    &&& forall|i: int, k: int| 0 <= i < cfg.n && 0 <= k < nsegs(logs, i) && req_of(lab(logs, i, k)) is Some ==>
        #[trigger] backed(cfg, runs, i, k) || seg_own(cfg, logs, i, k) || read_ready(cfg, runs, i, k)
    // each store's send record, and the network's replies
    &&& forall|j: int| 0 <= j < cfg.n ==> tx_wide(#[trigger] runs[j])
    &&& net_rep(cfg, runs)
    // the environment node, and the clients' promise about the safe point
    &&& env_admitted(cfg, logs, sched)
    &&& sp_admitted(cfg, logs, sched)
}

// ---------------------------------------------------------------------------------------------------
// The clients' sends, read off the run
// ---------------------------------------------------------------------------------------------------

/// The hand-in and the hand-out that back segment `k` of store `i`.
pub open spec fn back_of(cfg: TCfg, runs: Seq<TRun>, i: int, k: int) -> (int, int, int, int) {
    choose|x: int, u: int, y: int, w: int| #[trigger] backed_by(cfg, runs, i, k, x, u, y, w)
}

/// The send of the request segment `k` of store `i` answers: at the start of the client call that handed it out;
/// [DS-W9] a read's that no hand-out backs, when its snapshot was issued.
pub open spec fn send_of(cfg: TCfg, runs: Seq<TRun>, i: int, k: int) -> SendEv {
    let m = req_of(gc::seg_label::<TikvP>(final_log(runs[i]), k))->Some_0;
    if backed(cfg, runs, i, k) {
        SendEv { m, at: runs[cfg.n].ts[back_of(cfg, runs, i, k).2] }
    } else {
        SendEv { m, at: exec_stamp(runs)[cfg.n][choose|e: int| #[trigger] snap_issued(cfg, runs, i, k, e)] }
    }
}

/// The sends for the first `n` segments of store `i`: one for each segment a client's send backs.
pub open spec fn sends_node(cfg: TCfg, runs: Seq<TRun>, i: int, n: int) -> Seq<SendEv>
    decreases n,
{
    if n <= 0 { Seq::empty() } else {
        let s = sends_node(cfg, runs, i, n - 1);
        if req_of(gc::seg_label::<TikvP>(final_log(runs[i]), n - 1)) is Some && (backed(cfg, runs, i, n - 1) || read_ready(cfg, runs, i, n - 1)) {
            s.push(send_of(cfg, runs, i, n - 1))
        } else { s }
    }
}

/// The sends for the segments of the first `j` stores.
pub open spec fn sends_upto(cfg: TCfg, runs: Seq<TRun>, j: int) -> Seq<SendEv>
    decreases j,
{
    if j <= 0 { Seq::empty() } else {
        sends_upto(cfg, runs, j - 1) + sends_node(cfg, runs, j - 1, gc::nsegs::<TikvP>(final_log(runs[j - 1])))
    }
}

/// `s` is the send for segment `k` of store `i`, which answers a request a client's send backs.
pub open spec fn is_send_of(cfg: TCfg, runs: Seq<TRun>, s: SendEv, i: int, k: int) -> bool {
    &&& 0 <= i < cfg.n && 0 <= k < gc::nsegs::<TikvP>(final_log(runs[i]))
    &&& req_of(gc::seg_label::<TikvP>(final_log(runs[i]), k)) is Some
    &&& (backed(cfg, runs, i, k) || read_ready(cfg, runs, i, k))
    &&& s == send_of(cfg, runs, i, k)
}

proof fn lemma_node_src(cfg: TCfg, runs: Seq<TRun>, i: int, n: int, x: int) -> (k: int)
    requires 0 <= i < cfg.n, 0 <= n <= gc::nsegs::<TikvP>(final_log(runs[i])), 0 <= x < sends_node(cfg, runs, i, n).len(),
    ensures 0 <= k < n, is_send_of(cfg, runs, sends_node(cfg, runs, i, n)[x], i, k),
    decreases n,
{
    let s = sends_node(cfg, runs, i, n - 1);
    if x < s.len() { lemma_node_src(cfg, runs, i, n - 1, x) } else { n - 1 }
}

proof fn lemma_node_idx(cfg: TCfg, runs: Seq<TRun>, i: int, n: int, k: int) -> (x: int)
    requires 0 <= k < n, req_of(gc::seg_label::<TikvP>(final_log(runs[i]), k)) is Some, backed(cfg, runs, i, k) || read_ready(cfg, runs, i, k),
    ensures 0 <= x < sends_node(cfg, runs, i, n).len(), sends_node(cfg, runs, i, n)[x] == send_of(cfg, runs, i, k),
    decreases n,
{
    let s = sends_node(cfg, runs, i, n - 1);
    if k < n - 1 { lemma_node_idx(cfg, runs, i, n - 1, k) } else { s.len() as int }
}

/// Every send is the send for a segment that answers a request.
proof fn lemma_send_src(cfg: TCfg, runs: Seq<TRun>, j: int, x: int) -> (ik: (int, int))
    requires 0 <= j <= cfg.n, 0 <= x < sends_upto(cfg, runs, j).len(),
    ensures ik.0 < j, is_send_of(cfg, runs, sends_upto(cfg, runs, j)[x], ik.0, ik.1),
    decreases j,
{
    let s = sends_upto(cfg, runs, j - 1);
    if x < s.len() {
        lemma_send_src(cfg, runs, j - 1, x)
    } else {
        crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(final_log(runs[j - 1]));
        let k = lemma_node_src(cfg, runs, j - 1, gc::nsegs::<TikvP>(final_log(runs[j - 1])), x - s.len());
        (j - 1, k)
    }
}

/// Every segment that answers a request a client's send backs has its send.
proof fn lemma_send_idx(cfg: TCfg, runs: Seq<TRun>, j: int, i: int, k: int) -> (x: int)
    requires
        0 <= i < j, 0 <= k < gc::nsegs::<TikvP>(final_log(runs[i])),
        req_of(gc::seg_label::<TikvP>(final_log(runs[i]), k)) is Some, backed(cfg, runs, i, k) || read_ready(cfg, runs, i, k),
    ensures 0 <= x < sends_upto(cfg, runs, j).len(), sends_upto(cfg, runs, j)[x] == send_of(cfg, runs, i, k),
    decreases j,
{
    let s = sends_upto(cfg, runs, j - 1);
    if i < j - 1 {
        lemma_send_idx(cfg, runs, j - 1, i, k)
    } else {
        s.len() + lemma_node_idx(cfg, runs, i, gc::nsegs::<TikvP>(final_log(runs[i])), k)
    }
}

// ---------------------------------------------------------------------------------------------------
// Segments at a boundary, in the final log
// ---------------------------------------------------------------------------------------------------

/// A closed segment of a node's log at boundary `c` is a segment of its final log, with the same label and the same
/// state after it, stamped no later than the start of call `c - 1`.
proof fn lemma_seg_at_boundary(r: TRun, c: int, e: int)
    requires run_shape(r), 1 <= c <= ncalls(r), 0 <= e < gc::nsegs::<TikvP>(r.logs[c]),
    ensures
        e < gc::nsegs::<TikvP>(final_log(r)),
        gc::seg_label::<TikvP>(final_log(r), e) == gc::seg_label::<TikvP>(r.logs[c], e),
        gc::seg_post_from::<TikvP>(proj_init(), final_log(r), e) == gc::seg_post_from::<TikvP>(proj_init(), r.logs[c], e),
        seg_stamp(r, e) <= r.ts[c - 1],
{
    let l = r.logs[c];
    let fin = final_log(r);
    assert(l.is_prefix_of(fin));
    assert(crate::ports::tikv::surface::segments::extends(l, fin));
    lemma_bounds_extends(l, fin);
    let bl = boundaries::<TikvP>(l);
    let b = boundaries::<TikvP>(fin);
    assert(bl[e + 1] == b[e + 1]);
    lemma_first_pos::<TikvP>(l, e);
    lemma_first_pos::<TikvP>(fin, e);
    let hi = gc::seg_hi::<TikvP>(l, e);
    assert(gc::seg_hi::<TikvP>(fin, e) == hi);
    assert(fin.take(hi) =~= l.take(hi));
    assert(fin[hi - 1] == l[hi - 1]);
    let pos = first_pos::<TikvP>(fin, e);
    lemma_call_of_basic(r, pos);
    assert(pos < r.logs[(c - 1) + 1].len());
    assert(call_of(r, pos) <= c - 1);
    lemma_ts_mono(r, call_of(r, pos), c - 1);
}

/// A segment of the client node's log by its call `y` is an environment segment stamped no later than the call.
proof fn lemma_client_env_seg(cfg: TCfg, runs: Seq<TRun>, y: int, e1: int)
    requires
        runs.len() == cfg.n + 1, cfg.n >= 0, run_shape(runs[cfg.n]), runs[cfg.n].logs[0].len() == 0,
        0 <= y < ncalls(runs[cfg.n]), 0 <= e1 < gc::nsegs::<TikvP>(runs[cfg.n].logs[y]),
    ensures
        env_seg(cfg, finals(runs), exec_stamp(runs), runs[cfg.n].ts[y], e1),
        post(finals(runs), cfg.n, e1) == gc::seg_post_from::<TikvP>(proj_init(), runs[cfg.n].logs[y], e1),
{
    let r = runs[cfg.n];
    if y == 0 {
        crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(r.logs[0]);
        assert(false);
    }
    lemma_seg_at_boundary(r, y, e1);
    lemma_ts_mono(r, y - 1, y);
    assert(finals(runs)[cfg.n] == final_log(r));
    assert(exec_stamp(runs)[cfg.n][e1] == seg_stamp(r, e1));
}

/// A reply the client node holds before its call `y` was told by a store's segment stamped before the call.
proof fn lemma_has_told(cfg: TCfg, runs: Seq<TRun>, y: int, p: Rep)
    requires
        runs.len() == cfg.n + 1, cfg.n >= 0,
        forall|i: int| 0 <= i < runs.len() ==> run_shape(#[trigger] runs[i]),
        forall|j: int| 0 <= j < cfg.n ==> tx_wide(#[trigger] runs[j]),
        net_rep(cfg, runs),
        0 <= y < ncalls(runs[cfg.n]),
        has_before(runs[cfg.n], y)(p),
    ensures told(cfg, finals(runs), exec_stamp(runs), runs[cfg.n].ts[y], p),
{
    let re = runs[cfg.n];
    assert(run_shape(re));
    let (y1, u) = choose|y1: int, u: int| #[trigger] got(re, y, y1, u, p);
    let wire = re.recvd[y1 + 1][u];
    let (j, z, w) = choose|j: int, z: int, w: int| #[trigger] store_sent(cfg, runs, j, z, w, wire, re.ts[y1]);
    let rj = runs[j];
    assert(run_shape(rj) && tx_wide(rj));
    assert(out_says(rj.sent[z + 1][w]->Rep_0, p));
    let e = choose|e: int| #[trigger] seg_tells(rj.logs[z + 1], e, p);
    lemma_seg_at_boundary(rj, z + 1, e);
    lemma_ts_mono(re, y1, y);
    assert(finals(runs)[j] == final_log(rj));
    assert(exec_stamp(runs)[j][e] == seg_stamp(rj, e));
    assert(produces(cfg, finals(runs), j, e, p));
}

/// The environment node's ticket for `t` was issued by one of its segments up to the one whose state shows it.
proof fn lemma_ticket_issued(cfg: TCfg, log: Seq<Entry>, e1: int, t: int, ts: int) -> (e: int)
    requires
        gc::node_cert_from::<TikvP>(proj_init(), log, (cfg, cfg.n)), 0 <= e1 < gc::nsegs::<TikvP>(log),
        gc::seg_post_from::<TikvP>(proj_init(), log, e1).tickets.dom().contains(t),
        gc::seg_post_from::<TikvP>(proj_init(), log, e1).tickets[t] == ts,
    ensures 0 <= e <= e1, gc::seg_label::<TikvP>(log, e).action == (Action::IssueCommit { txn: t, ts }),
    decreases e1,
{
    gc::lemma_seg_facts::<TikvP>(proj_init(), log, (cfg, cfg.n), e1);
    let s = gc::seg_pre_from::<TikvP>(proj_init(), log, e1);
    let s_ = gc::seg_post_from::<TikvP>(proj_init(), log, e1);
    let l = gc::seg_label::<TikvP>(log, e1);
    assert(local_cert(cfg, cfg.n, s, s_, l));
    if l.action == (Action::IssueCommit { txn: t, ts }) {
        e1
    } else {
        assert(s.tickets.dom().contains(t) && s.tickets[t] == ts);
        if e1 == 0 {
            crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(log);
            assert(log.take(0) =~= Seq::<Entry>::empty());
            assert(false);
        }
        assert(gc::seg_post_from::<TikvP>(proj_init(), log, e1 - 1) == s);
        lemma_ticket_issued(cfg, log, e1 - 1, t, ts)
    }
}

// ---------------------------------------------------------------------------------------------------
// W1's premises
// ---------------------------------------------------------------------------------------------------

/// The send for a segment was made before the segment's stamp.
proof fn lemma_send_early(cfg: TCfg, runs: Seq<TRun>, i: int, k: int)
    requires
        wide_run_premises(cfg, runs), 0 <= i < cfg.n, 0 <= k < gc::nsegs::<TikvP>(final_log(runs[i])),
        req_of(gc::seg_label::<TikvP>(final_log(runs[i]), k)) is Some, backed(cfg, runs, i, k) || read_ready(cfg, runs, i, k),
    ensures ({
        let b = back_of(cfg, runs, i, k);
        &&& backed(cfg, runs, i, k) ==> backed_by(cfg, runs, i, k, b.0, b.1, b.2, b.3)
        &&& send_of(cfg, runs, i, k).at < exec_stamp(runs)[i][k]
    }),
{
    let ri = runs[i];
    let fin = final_log(ri);
    assert(finals(runs)[i] == fin);
    assert(lab(finals(runs), i, k) == gc::seg_label::<TikvP>(fin, k));
    if !backed(cfg, runs, i, k) {
        // [DS-W9] a read's: at the stamp of the segment that issued its snapshot
        let e = choose|e: int| #[trigger] snap_issued(cfg, runs, i, k, e);
        assert(snap_issued(cfg, runs, i, k, e));
        return;
    }
    let b = back_of(cfg, runs, i, k);
    assert(backed_by(cfg, runs, i, k, b.0, b.1, b.2, b.3));
    assert(run_shape(ri));
    let z = call_of(ri, first_pos::<TikvP>(fin, k));
    lemma_first_pos::<TikvP>(fin, k);
    lemma_call_of_basic(ri, first_pos::<TikvP>(fin, k));
    lemma_ts_mono(ri, b.0, z);
    assert(exec_stamp(runs)[i][k] == seg_stamp(ri, k));
}

/// A segment that tells an async prewrite acknowledgement of `t` answers an async prewrite request of `t`.
proof fn lemma_async_teller(cfg: TCfg, logs: Seq<Seq<Entry>>, j: int, e: int, t: int, k: int, mn: int)
    requires produces(cfg, logs, j, e, Rep::PrewrittenAsync { txn: t, key: k, min: mn }),
    ensures req_of(lab(logs, j, e)) matches Some(Req::PrewriteAsync { txn, .. }) && txn == t,
{
    reveal(req_of);
}

/// W1's `sends_ok`, for one send.
#[verifier::rlimit(60)]
proof fn lemma_send_ok(cfg: TCfg, runs: Seq<TRun>, x: int)
    requires wide_run_premises(cfg, runs), 0 <= x < sends_upto(cfg, runs, cfg.n).len(),
    ensures send_ok(cfg, finals(runs), exec_stamp(runs), sends_upto(cfg, runs, cfg.n), x),
{
    let logs = finals(runs);
    let stamp = exec_stamp(runs);
    let sends = sends_upto(cfg, runs, cfg.n);
    let re = runs[cfg.n];
    let (i, k) = lemma_send_src(cfg, runs, cfg.n, x);
    lemma_send_early(cfg, runs, i, k);
    assert(logs[i] == final_log(runs[i]));
    if !backed(cfg, runs, i, k) {
        // [DS-W9] a read's request, sent when its snapshot was issued
        let e = choose|e: int| #[trigger] snap_issued(cfg, runs, i, k, e);
        assert(snap_issued(cfg, runs, i, k, e));
        let tau = sends[x].at;
        assert(tau == stamp[cfg.n][e]);
        assert(env_seg(cfg, logs, stamp, tau, e));
        match sends[x].m {
            Req::Read { ts, .. } => { assert(snap_by(cfg, logs, stamp, tau, ts)); },
            _ => {},
        }
        return;
    }
    let b = back_of(cfg, runs, i, k);
    let y = b.2;
    let m = sends[x].m;
    let tau = sends[x].at;
    assert(tau == re.ts[y]);
    let e1 = choose|e1: int| #[trigger] may_send(cfg, runs, y, e1, m);
    assert(run_shape(re));
    lemma_client_env_seg(cfg, runs, y, e1);
    let e = post(logs, cfg.n, e1);
    let has = has_before(re, y);
    assert(req_sendable(cfg, e, has, m));
    assert(logs[cfg.n] == final_log(re));
    match m {
        Req::Prewrite { txn: t, .. } => { assert(begun_by(cfg, logs, stamp, tau, t)); },
        Req::Status { txn: t } => { assert(begun_by(cfg, logs, stamp, tau, t)); },
        Req::Lock { txn: t, .. } => { assert(begun_by(cfg, logs, stamp, tau, t)); },
        Req::PrewriteAsync { txn: t, .. } => { assert(begun_by(cfg, logs, stamp, tau, t)); },
        Req::Commit { txn: t, ts } => {
            assert(begun_by(cfg, logs, stamp, tau, t));
            assert(gc::node_cert_from::<TikvP>(TikvP::init_of(cfg, cfg.n), logs[cfg.n], TikvP::consts(cfg, cfg.n)));
            let e2 = lemma_ticket_issued(cfg, logs[cfg.n], e1, t, ts);
            lemma_seg_stamps_mono(re, e2, e1);
            assert(stamp[cfg.n][e2] == seg_stamp(re, e2) && stamp[cfg.n][e1] == seg_stamp(re, e1));
            assert(env_seg(cfg, logs, stamp, tau, e2));
            assert(issued_by(cfg, logs, stamp, tau, t, ts));
        },
        Req::CommitKey { txn: t, ts, .. } => { lemma_has_told(cfg, runs, y, Rep::Committed { txn: t, ts }); },
        Req::Read { ts, .. } => { assert(snap_by(cfg, logs, stamp, tau, ts)); },
        Req::Rollback { txn: t, .. } => {
            if has(Rep::Aborted { txn: t }) { lemma_has_told(cfg, runs, y, Rep::Aborted { txn: t }); }
            else if has(Rep::Fenced { txn: t }) { lemma_has_told(cfg, runs, y, Rep::Fenced { txn: t }); }
            else { assert(cancelled_by(cfg, logs, stamp, tau, t)); }
        },
        Req::Decide { txn: t, ts } => {
            assert(begun_by(cfg, logs, stamp, tau, t));
            assert forall|k2: int| #[trigger] cfg.c[t].keys.contains(k2) implies told_le(cfg, logs, stamp, tau, t, k2, ts) by {
                assert(has_le(has, t, k2, ts));
                let mn = choose|mn: int| mn <= ts && #[trigger] has(Rep::PrewrittenAsync { txn: t, key: k2, min: mn });
                lemma_has_told(cfg, runs, y, Rep::PrewrittenAsync { txn: t, key: k2, min: mn });
            }
            let k2 = choose|k2: int| #[trigger] cfg.c[t].keys.contains(k2) && has_at(has, t, k2, ts);
            let p = Rep::PrewrittenAsync { txn: t, key: k2, min: ts };
            lemma_has_told(cfg, runs, y, p);
            // the segment that told it answers an async prewrite request, sent before its stamp
            let (j, e3) = choose|j: int, e3: int| #[trigger] produces(cfg, logs, j, e3, p) && stamp[j][e3] < tau;
            lemma_async_teller(cfg, logs, j, e3, t, k2, ts);
            assert(logs[j] == final_log(runs[j]));
            // [DS-W9] an async prewrite request is not one a store sends to itself
            assert(backed(cfg, runs, j, e3) || seg_own(cfg, logs, j, e3) || read_ready(cfg, runs, j, e3));
            assert(!seg_own(cfg, logs, j, e3));
            assert(!read_ready(cfg, runs, j, e3)) by {
                if read_ready(cfg, runs, j, e3) {
                    let e4 = choose|e4: int| #[trigger] snap_issued(cfg, runs, j, e3, e4);
                    assert(snap_issued(cfg, runs, j, e3, e4));
                }
            }
            let x2 = lemma_send_idx(cfg, runs, cfg.n, j, e3);
            lemma_send_early(cfg, runs, j, e3);
            assert(is_async_of(sends[x2], t) && sends[x2].at < tau);
            assert(async_sent_before(sends, t, tau));
        },
        Req::RollbackFenced { txn: t } => { lemma_has_told(cfg, runs, y, Rep::Fenced { txn: t }); },
        Req::RollbackSync { txn: t } => {
            assert(begun_by(cfg, logs, stamp, tau, t));
            let k2 = choose|k2: int| #[trigger] has_classic(has, t, k2);
            if has(Rep::Prewritten { txn: t, key: k2 }) {
                lemma_has_told(cfg, runs, y, Rep::Prewritten { txn: t, key: k2 });
            } else {
                let p = choose|p: int| #[trigger] has(Rep::PrewrittenAt { txn: t, key: k2, cp: p });
                lemma_has_told(cfg, runs, y, Rep::PrewrittenAt { txn: t, key: k2, cp: p });
            }
            assert(told_classic(cfg, logs, stamp, tau, t, k2));
        },
        Req::Gc { sp } => { assert(sp_by(cfg, logs, stamp, tau, sp)); },
    }
}

/// [W2] THE RUN THEOREM FOR EVERY STORE ACTION, ON THE RUN RECORDS: the nodes' final logs, ordered by the stamps of the
/// calls that recorded them, form a composed run of the specification, and the invariant of the specification with
/// messages holds along it, the network holding the requests the stores' segments answer (each from the start of the
/// client call that handed its command out) and the replies the stores' segments tell.
pub proof fn theorem_exec_tikv_wide(cfg: TCfg, runs: Seq<TRun>) -> (sched: Seq<int>)
    requires wide_run_premises(cfg, runs),
    ensures
        sched == stamp_sched(nseg_seq::<TikvP>(cfg, finals(runs)), exec_stamp(runs)),
        gc::sched_ok::<TikvP>(cfg, finals(runs), sched),
        gc::causal::<TikvP>(cfg, finals(runs), sched),
        forall|i: int| 0 <= i < cfg.n + 1 ==> #[trigger] gc::count(sched, i, sched.len() as int) == gc::nsegs::<TikvP>(finals(runs)[i]),
        forall|k: int| 0 <= k <= sched.len() ==>
            msg_inv(cfg, #[trigger] wstate(cfg, finals(runs), exec_stamp(runs), sends_upto(cfg, runs, cfg.n), sched, k)),
{
    let logs = finals(runs);
    let stamp = exec_stamp(runs);
    let sends = sends_upto(cfg, runs, cfg.n);
    lemma_exec_stamps_ok(cfg, runs);
    assert forall|i: int, e: int| 0 <= i < cfg.n && 0 <= e < nsegs(logs, i) && req_of(lab(logs, i, e)) is Some implies
        #[trigger] seg_sent(logs, stamp, sends, i, e) || seg_own(cfg, logs, i, e) by {
        assert(logs[i] == final_log(runs[i]));
        assert(backed(cfg, runs, i, e) || seg_own(cfg, logs, i, e) || read_ready(cfg, runs, i, e));
        if backed(cfg, runs, i, e) || read_ready(cfg, runs, i, e) {
            let x = lemma_send_idx(cfg, runs, cfg.n, i, e);
            lemma_send_early(cfg, runs, i, e);
            assert(sent_before(sends[x], req_of(lab(logs, i, e))->Some_0, stamp[i][e]));
        }
    }
    assert forall|x: int| 0 <= x < sends.len() implies #[trigger] send_ok(cfg, logs, stamp, sends, x) by {
        lemma_send_ok(cfg, runs, x);
    }
    theorem_stamp_msg(cfg, logs, stamp, sends)
}

// ---------------------------------------------------------------------------------------------------
// The joint premise from the three parties' premises
// ---------------------------------------------------------------------------------------------------

/// Segment `k` of the run's final log was recorded for a command handed in at an earlier call that asks for the request
/// the segment answers.
pub open spec fn seg_asked(cfg: TCfg, r: TRun, k: int) -> bool {
    exists|x: int, u: int| #[trigger] handed_in(r, x, u) && x < call_of(r, first_pos::<TikvP>(final_log(r), k))
        && r.recvd[x + 1][u] is Req
        && cmd_asks(cfg, r.recvd[x + 1][u]->Req_0, req_of(gc::seg_label::<TikvP>(final_log(r), k))->Some_0)
}

/// THE STORE'S RECEIVE RECORD, per request: every segment that answers a request was recorded for a command that asks
/// for it. [DS-W9] But a read's: a point read is not a command (`read_ready` is what stands for it).
pub open spec fn rx_req(cfg: TCfg, r: TRun) -> bool {
    forall|k: int| 0 <= k < gc::nsegs::<TikvP>(final_log(r)) && req_of(gc::seg_label::<TikvP>(final_log(r), k)) is Some
        && !(req_of(gc::seg_label::<TikvP>(final_log(r), k))->Some_0 is Read) ==> #[trigger] seg_asked(cfg, r, k)
}

/// [DS-W9] THE CLIENT, for reads: every read a store answered was at a snapshot issued before (`read_ready`).
pub open spec fn client_reads(cfg: TCfg, runs: Seq<TRun>) -> bool {
    forall|i: int, k: int| 0 <= i < cfg.n && 0 <= k < nsegs(finals(runs), i)
        && req_of(lab(finals(runs), i, k)) is Some && req_of(lab(finals(runs), i, k))->Some_0 is Read ==> #[trigger] read_ready(cfg, runs, i, k)
}

pub open spec fn can_send_cmd(cfg: TCfg, runs: Seq<TRun>, y: int, cmd: Command, m: Req) -> bool {
    cmd_asks(cfg, cmd, m) ==> exists|e1: int| #[trigger] may_send(cfg, runs, y, e1, m)
}

/// THE CLIENT, in its strongest form: it hands out a command only when every request the command asks for may be sent.
pub open spec fn client_all(cfg: TCfg, runs: Seq<TRun>) -> bool {
    forall|y: int, w: int, m: Req| #[trigger] handed_out(runs[cfg.n], y, w) && runs[cfg.n].sent[y + 1][w] is Req ==>
        #[trigger] can_send_cmd(cfg, runs, y, runs[cfg.n].sent[y + 1][w]->Req_0, m)
}

/// The joint premise from the store's receive record, the network's premise and the client's strongest one.
pub proof fn lemma_backed(cfg: TCfg, runs: Seq<TRun>, i: int, k: int)
    requires
        runs.len() == cfg.n + 1, 0 <= i < cfg.n,
        rx_req(cfg, runs[i]), net_req(cfg, runs), client_all(cfg, runs),
        0 <= k < gc::nsegs::<TikvP>(final_log(runs[i])),
        req_of(gc::seg_label::<TikvP>(final_log(runs[i]), k)) is Some,
        !(req_of(gc::seg_label::<TikvP>(final_log(runs[i]), k))->Some_0 is Read),
    ensures backed(cfg, runs, i, k),
{
    let ri = runs[i];
    let re = runs[cfg.n];
    let fin = final_log(ri);
    let m = req_of(gc::seg_label::<TikvP>(fin, k))->Some_0;
    assert(seg_asked(cfg, ri, k));
    let (x, u) = choose|x: int, u: int| #[trigger] handed_in(ri, x, u) && x < call_of(ri, first_pos::<TikvP>(fin, k))
        && ri.recvd[x + 1][u] is Req && cmd_asks(cfg, ri.recvd[x + 1][u]->Req_0, m);
    let (y, w) = choose|y: int, w: int| #[trigger] handed_out(re, y, w) && re.sent[y + 1][w] == ri.recvd[x + 1][u] && re.ts[y] < ri.ts[x];
    assert(can_send_cmd(cfg, runs, y, re.sent[y + 1][w]->Req_0, m));
    assert(backed_by(cfg, runs, i, k, x, u, y, w));
}

// ---------------------------------------------------------------------------------------------------
// [W8] The premises of the stores, from their records
// ---------------------------------------------------------------------------------------------------

/// A reply whose record is matched in a log (`store::reply_matched`, what both hosts keep of every reply they hand
/// out: `io_out`) says only what a segment of that log tells: a commit status, the `ObserveStatus` segment that closes
/// where the record says, the commit authorized there; a told record, by definition.
pub proof fn lemma_matched_tells(log: Seq<Entry>, o: Out, p: Rep)
    requires o.rep is Some ==> crate::ports::tikv::surface::store::reply_matched(log, o.rep->Some_0), out_says(o, p),
    ensures exists|e: int| #[trigger] seg_tells(log, e, p),
{
    match o.rep {
        Some(Reply::Status { txn, cts, at }) => {
            let k = crate::ports::tikv::surface::run_model::lemma_close_is_seg_hi(log, at - 1);
            assert(gc::seg_label::<TikvP>(log, k) == crate::ports::tikv::surface::compose_bridge::observe_label(txn));
            assert(gc::seg_post_from::<TikvP>(proj_init(), log, k) == replay(log.take(at)));
            assert(seg_tells(log, k, p));
        },
        Some(Reply::Told { reps, at }) => {
            let e = choose|e: int| #[trigger] seg_tells(log, e, p) && gc::seg_hi::<TikvP>(log, e) <= at;
            assert(seg_tells(log, e, p));
        },
        _ => {},
    }
}

/// Segment `k` of the run's final log may have been recorded for the command handed in at `(x, u)`: handed in before
/// the call that recorded the segment, and asking for the request the segment answers.
pub open spec fn serves(cfg: TCfg, r: TRun, k: int, x: int, u: int) -> bool {
    &&& handed_in(r, x, u) && x < call_of(r, first_pos::<TikvP>(final_log(r), k))
    &&& r.recvd[x + 1][u] is Req
    &&& cmd_asks(cfg, r.recvd[x + 1][u]->Req_0, req_of(gc::seg_label::<TikvP>(final_log(r), k))->Some_0)
}

/// THE CLIENT, per answered request: a request a store's segment answers could be sent when the client handed out a
/// command that asks for it and reached that store before the segment. Weaker than `client_all`, which asks it of
/// every request a command may cause whether a store answered it or not (a classic commit asks for no decision; an
/// async one's command carries it). [DS-W9] Nothing is asked for a request the store's own state before the segment
/// lets the store send to itself (`seg_own`: a one-phase commit's decision and commits, a decided primary's commits).
pub open spec fn client_backs(cfg: TCfg, runs: Seq<TRun>) -> bool {
    forall|i: int, k: int, x: int, u: int, y: int, w: int|
        #![trigger serves(cfg, runs[i], k, x, u), handed_out(runs[cfg.n], y, w)]
        0 <= i < cfg.n && 0 <= k < gc::nsegs::<TikvP>(final_log(runs[i]))
        && req_of(gc::seg_label::<TikvP>(final_log(runs[i]), k)) is Some
        && !seg_own(cfg, finals(runs), i, k)
        && serves(cfg, runs[i], k, x, u) && handed_out(runs[cfg.n], y, w)
        && runs[cfg.n].sent[y + 1][w] == runs[i].recvd[x + 1][u] && runs[cfg.n].ts[y] < runs[i].ts[x]
        ==> exists|e1: int| #[trigger] may_send(cfg, runs, y, e1, req_of(gc::seg_label::<TikvP>(final_log(runs[i]), k))->Some_0)
}

/// The strongest client premise gives the per-request one.
pub proof fn lemma_client_all_backs(cfg: TCfg, runs: Seq<TRun>)
    requires client_all(cfg, runs),
    ensures client_backs(cfg, runs),
{
    assert forall|i: int, k: int, x: int, u: int, y: int, w: int|
        #![trigger serves(cfg, runs[i], k, x, u), handed_out(runs[cfg.n], y, w)]
        0 <= i < cfg.n && 0 <= k < gc::nsegs::<TikvP>(final_log(runs[i]))
        && req_of(gc::seg_label::<TikvP>(final_log(runs[i]), k)) is Some
        && !seg_own(cfg, finals(runs), i, k)
        && serves(cfg, runs[i], k, x, u) && handed_out(runs[cfg.n], y, w)
        && runs[cfg.n].sent[y + 1][w] == runs[i].recvd[x + 1][u] && runs[cfg.n].ts[y] < runs[i].ts[x]
        implies exists|e1: int| #[trigger] may_send(cfg, runs, y, e1, req_of(gc::seg_label::<TikvP>(final_log(runs[i]), k))->Some_0) by {
        let m = req_of(gc::seg_label::<TikvP>(final_log(runs[i]), k))->Some_0;
        assert(can_send_cmd(cfg, runs, y, runs[cfg.n].sent[y + 1][w]->Req_0, m));
    }
}

/// The joint premise from the store's receive record, the network's premise and the client's per-request one.
pub proof fn lemma_backed_req(cfg: TCfg, runs: Seq<TRun>, i: int, k: int)
    requires
        runs.len() == cfg.n + 1, 0 <= i < cfg.n,
        rx_req(cfg, runs[i]), net_req(cfg, runs), client_backs(cfg, runs),
        0 <= k < gc::nsegs::<TikvP>(final_log(runs[i])),
        req_of(gc::seg_label::<TikvP>(final_log(runs[i]), k)) is Some,
        !(req_of(gc::seg_label::<TikvP>(final_log(runs[i]), k))->Some_0 is Read),
    ensures backed(cfg, runs, i, k) || seg_own(cfg, finals(runs), i, k),
{
    if seg_own(cfg, finals(runs), i, k) { return; }
    let ri = runs[i];
    let re = runs[cfg.n];
    let fin = final_log(ri);
    assert(seg_asked(cfg, ri, k));
    let (x, u) = choose|x: int, u: int| #[trigger] handed_in(ri, x, u) && x < call_of(ri, first_pos::<TikvP>(fin, k))
        && ri.recvd[x + 1][u] is Req && cmd_asks(cfg, ri.recvd[x + 1][u]->Req_0, req_of(gc::seg_label::<TikvP>(fin, k))->Some_0);
    let (y, w) = choose|y: int, w: int| #[trigger] handed_out(re, y, w) && re.sent[y + 1][w] == ri.recvd[x + 1][u] && re.ts[y] < ri.ts[x];
    assert(serves(cfg, runs[i], k, x, u));
    assert(handed_out(runs[cfg.n], y, w));
    assert(backed_by(cfg, runs, i, k, x, u, y, w));
}

// ---------------------------------------------------------------------------------------------------
// [W9] What the hosts' hooks hold when a store sends to itself
// ---------------------------------------------------------------------------------------------------

/// [DS-W9] The decision hook's fresh premise (`compose_bridge::decide_fresh`, what `Engine::decide_async` and the
/// one-phase write ask before they record the decision) is the own-state send's condition at the history then: every
/// key of the transaction under its async lock at this store, the timestamp the largest minimum.
pub proof fn lemma_decide_fresh_own(cfg: TCfg, log: Seq<Entry>, env: Seq<Entry>, t: int, ts: int)
    requires crate::ports::tikv::surface::compose_bridge::decide_fresh(cfg, log, env, t, ts), cfg.c.dom().contains(t),
    ensures crate::protocol::TiKV::msg_spec::own_send(cfg, crate::protocol::TiKV::ghost_log::replay(log), Req::Decide { txn: t, ts }),
{
    let s = crate::protocol::TiKV::ghost_log::replay(log);
    let kx = choose|k: int| #[trigger] cfg.c[t].keys.contains(k) && s.mins[k] == ts;
    assert(cfg.c[t].keys.contains(kx) && s.mins[kx] == ts);
}

/// [DS-W9] The store's own commit authority (`compose_bridge::authorized`, what a commit of a key under the store's
/// own decision reads) is the own-state send's condition for the key's commit.
pub proof fn lemma_authorized_own(cfg: TCfg, log: Seq<Entry>, t: int, ts: int, k: int)
    requires crate::ports::tikv::surface::compose_bridge::authorized(log, t, ts),
    ensures crate::protocol::TiKV::msg_spec::own_send(cfg, crate::protocol::TiKV::ghost_log::replay(log), Req::CommitKey { txn: t, ts, key: k }),
{
}

/// [W8] THE RUN THEOREM FOR EVERY STORE ACTION, FROM THE STORES' RECORDS: `theorem_exec_tikv_wide` with the joint
/// premise taken apart. Each store gives its receive record per request (`rx_req`) and its send record (`tx_wide`),
/// both proved of the hosts' runs; the network delivers only what was handed out (`net_req`, `net_rep`); the client
/// could send every request a store answered (`client_backs`) [DS-W9] but those the store's own state lets it send to
/// itself, and read only at snapshots issued before (`client_reads`); the environment node's claims and the safe
/// point's promise hold where they fall.
pub proof fn theorem_exec_tikv_records(cfg: TCfg, runs: Seq<TRun>) -> (sched: Seq<int>)
    requires
        tcfg_ok(cfg), runs.len() == cfg.n + 1,
        forall|i: int| 0 <= i < runs.len() ==> run_shape(#[trigger] runs[i]),
        gc::certs_ok::<TikvP>(cfg, finals(runs)),
        runs[cfg.n].logs[0].len() == 0,
        forall|i: int| 0 <= i < cfg.n ==> rx_req(cfg, #[trigger] runs[i]),
        forall|j: int| 0 <= j < cfg.n ==> tx_wide(#[trigger] runs[j]),
        net_req(cfg, runs), net_rep(cfg, runs), client_backs(cfg, runs), client_reads(cfg, runs),
        env_admitted(cfg, finals(runs), stamp_sched(nseg_seq::<TikvP>(cfg, finals(runs)), exec_stamp(runs))),
        sp_admitted(cfg, finals(runs), stamp_sched(nseg_seq::<TikvP>(cfg, finals(runs)), exec_stamp(runs))),
    ensures
        sched == stamp_sched(nseg_seq::<TikvP>(cfg, finals(runs)), exec_stamp(runs)),
        gc::sched_ok::<TikvP>(cfg, finals(runs), sched),
        gc::causal::<TikvP>(cfg, finals(runs), sched),
        forall|i: int| 0 <= i < cfg.n + 1 ==> #[trigger] gc::count(sched, i, sched.len() as int) == gc::nsegs::<TikvP>(finals(runs)[i]),
        forall|k: int| 0 <= k <= sched.len() ==>
            msg_inv(cfg, #[trigger] wstate(cfg, finals(runs), exec_stamp(runs), sends_upto(cfg, runs, cfg.n), sched, k)),
{
    let logs = finals(runs);
    assert forall|i: int, k: int| 0 <= i < cfg.n && 0 <= k < nsegs(logs, i) && req_of(lab(logs, i, k)) is Some implies
        #[trigger] backed(cfg, runs, i, k) || seg_own(cfg, logs, i, k) || read_ready(cfg, runs, i, k) by {
        assert(logs[i] == final_log(runs[i]));
        if req_of(lab(logs, i, k))->Some_0 is Read { assert(read_ready(cfg, runs, i, k)); } else { lemma_backed_req(cfg, runs, i, k); }
    }
    theorem_exec_tikv_wide(cfg, runs)
}

} // verus!
