//! [DS-W1] The run theorem's core on the specification with messages, for every store action
//! (docs/ghost-log/tikv/dist-spec.md §7.16).
//!
//! `run.rs` orders the nodes' segments by the stamps of the calls that recorded them and proves each store segment's
//! evidence true where it falls, for the first slice: there every claimed fact is one that a single earlier segment made
//! and that stays true. The other store actions claim things about several stores at once (every key locked with a
//! minimum, a fallback, a fence), which no single segment makes. `msg_spec.rs` proves those from the requests and the
//! replies (`msg_inv`). So here the induction along the stamps' schedule carries `msg_inv`:
//!
//! * a store's segment whose label answers a request (`msgs::req_of`) is a `Handle` step; one without evidence a
//!   `Local` step; the environment node's an `Env` step, admitted by the environment contract as before;
//! * before the segment at stamp `sigma` runs, every request a client sent before `sigma` is in the network.
//!
//! What is asked of the run, each premise of one party:
//!
//! | Premise | Party | Says |
//! |---|---|---|
//! | `rx_sent` | the stores and the network | a segment's request was sent before the segment's stamp, or [DS-W9] the store's own state before the segment lets the store send it to itself (`msg_spec::own_send`, `seg_own`) |
//!
//! No premise, since [DS-W4]: the store's own check (`handle_local`) holds before a segment with a request, and a
//! segment without one has no evidence (`seg_wide`). The log's certificate holds it (`ghost_log::own_ok`,
//! `lemma_seg_wide`).
//! | `sends_ok` | the clients | a request is sent only on what the client has by then: the environment node's state after a segment stamped no later, replies that stores' segments stamped earlier produced, its own earlier sends; and a transaction with an async prewrite request is never cancelled |
//! | `sp_admitted` | the clients (P-GC1 / P-GC2) | a timestamp claimed above the safe point is above it where the segment falls |
//! | `env_admitted` | the environment node | its segments' claims hold where they fall |
use vstd::prelude::*;
use super::model::*;
use super::ghost_log::*;
use super::compose::*;
use super::run::env_admitted;
use super::dist_spec::*;
use super::msg_spec::*;
use super::msg_locks::*;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::protocol::ghost_log_run::{nseg_seq, stamp_sched, stamps_ok, lemma_stamp_sched};

verus! {

// ---------------------------------------------------------------------------------------------------
// The clients' sends
// ---------------------------------------------------------------------------------------------------

/// A client sent request `m` at real time `at`.
pub struct SendEv {
    pub m: Req,
    pub at: int,
}

/// The requests among the first `n` sends that were sent before `sigma`.
pub open spec fn sent_set(sends: Seq<SendEv>, sigma: int, n: int) -> Set<Req>
    decreases n,
{
    if n <= 0 {
        Set::empty()
    } else {
        let r = sent_set(sends, sigma, n - 1);
        if sends[n - 1].at < sigma { r.insert(sends[n - 1].m) } else { r }
    }
}

pub open spec fn sent_before(s: SendEv, m: Req, sigma: int) -> bool { s.m == m && s.at < sigma }

pub proof fn lemma_sent_set(sends: Seq<SendEv>, sigma: int, n: int, m: Req)
    requires 0 <= n <= sends.len(),
    ensures sent_set(sends, sigma, n).contains(m) <==> exists|x: int| 0 <= x < n && sent_before(#[trigger] sends[x], m, sigma),
    decreases n,
{
    if n > 0 {
        lemma_sent_set(sends, sigma, n - 1, m);
        if sent_set(sends, sigma, n).contains(m) {
            if sent_set(sends, sigma, n - 1).contains(m) {
                let x = choose|x: int| 0 <= x < n - 1 && sent_before(#[trigger] sends[x], m, sigma);
                assert(0 <= x < n && sent_before(sends[x], m, sigma));
            } else {
                assert(sent_before(sends[n - 1], m, sigma));
            }
        }
        if exists|x: int| 0 <= x < n && sent_before(#[trigger] sends[x], m, sigma) {
            let x = choose|x: int| 0 <= x < n && sent_before(#[trigger] sends[x], m, sigma);
            if x < n - 1 { assert(sent_before(sends[x], m, sigma)); }
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// The logs' segments
// ---------------------------------------------------------------------------------------------------

pub open spec fn lab(logs: Seq<Seq<Entry>>, i: int, e: int) -> TLabel { gc::seg_label::<TikvP>(logs[i], e) }

pub open spec fn pre(logs: Seq<Seq<Entry>>, i: int, e: int) -> Proj { gc::seg_pre_from::<TikvP>(proj_init(), logs[i], e) }

pub open spec fn post(logs: Seq<Seq<Entry>>, i: int, e: int) -> Proj { gc::seg_post_from::<TikvP>(proj_init(), logs[i], e) }

pub open spec fn nsegs(logs: Seq<Seq<Entry>>, i: int) -> int { gc::nsegs::<TikvP>(logs[i]) }

/// Store `j`'s segment `e` sends reply `r` (`msg_spec::reps_after`).
pub open spec fn produces(cfg: TCfg, logs: Seq<Seq<Entry>>, j: int, e: int, r: Rep) -> bool {
    &&& 0 <= j < cfg.n && 0 <= e < nsegs(logs, j)
    &&& reps_after(Set::empty(), lab(logs, j, e).action, post(logs, j, e)).contains(r)
}

/// A store's segment stamped before `tau` sent reply `r`.
pub open spec fn told(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, tau: int, r: Rep) -> bool {
    exists|j: int, e: int| #[trigger] produces(cfg, logs, j, e, r) && stamp[j][e] < tau
}

/// An environment segment stamped no later than `tau`.
pub open spec fn env_seg(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, tau: int, e: int) -> bool {
    0 <= e < nsegs(logs, cfg.n) && stamp[cfg.n][e] <= tau
}

pub open spec fn begun_by(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, tau: int, t: int) -> bool {
    exists|e: int| #[trigger] env_seg(cfg, logs, stamp, tau, e) && post(logs, cfg.n, e).initial_floor.dom().contains(t)
}

pub open spec fn snap_by(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, tau: int, ts: int) -> bool {
    exists|e: int| #[trigger] env_seg(cfg, logs, stamp, tau, e) && post(logs, cfg.n, e).snapshots.contains(ts)
}

pub open spec fn cancelled_by(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, tau: int, t: int) -> bool {
    exists|e: int| #[trigger] env_seg(cfg, logs, stamp, tau, e) && post(logs, cfg.n, e).cancelled.contains(t)
}

pub open spec fn sp_by(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, tau: int, v: int) -> bool {
    exists|e: int| #[trigger] env_seg(cfg, logs, stamp, tau, e) && post(logs, cfg.n, e).safe_point >= v
}

pub open spec fn issued_by(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, tau: int, t: int, ts: int) -> bool {
    exists|e: int| #[trigger] env_seg(cfg, logs, stamp, tau, e) && lab(logs, cfg.n, e).action == (Action::IssueCommit { txn: t, ts })
}

/// No segment of the environment node cancels `t`.
pub open spec fn never_cancelled(cfg: TCfg, logs: Seq<Seq<Entry>>, t: int) -> bool {
    forall|e: int| 0 <= e < nsegs(logs, cfg.n) ==> (#[trigger] lab(logs, cfg.n, e)).action != (Action::Cancel { txn: t })
}

pub open spec fn is_async_of(s: SendEv, t: int) -> bool {
    s.m matches Req::PrewriteAsync { txn, .. } && txn == t
}

/// An async prewrite of `t` was requested before `tau`.
pub open spec fn async_sent_before(sends: Seq<SendEv>, t: int, tau: int) -> bool {
    exists|x: int| 0 <= x < sends.len() && is_async_of(#[trigger] sends[x], t) && sends[x].at < tau
}

pub open spec fn told_classic(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, tau: int, t: int, k: int) -> bool {
    told(cfg, logs, stamp, tau, Rep::Prewritten { txn: t, key: k })
        || exists|p: int| #[trigger] told(cfg, logs, stamp, tau, Rep::PrewrittenAt { txn: t, key: k, cp: p })
}

pub open spec fn told_le(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, tau: int, t: int, k: int, ts: int) -> bool {
    exists|mn: int| mn <= ts && #[trigger] told(cfg, logs, stamp, tau, Rep::PrewrittenAsync { txn: t, key: k, min: mn })
}

/// THE CLIENT'S SEND GUARD ON THE RUN: `msg_spec::can_send`, read at the time of the send: the environment node's state
/// after one of its segments stamped no later, replies that stores' segments stamped earlier sent, the client's own
/// earlier sends.
pub open spec fn send_ok(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, sends: Seq<SendEv>, x: int) -> bool {
    let tau = sends[x].at;
    match sends[x].m {
        Req::Prewrite { txn: t, .. } => begun_by(cfg, logs, stamp, tau, t),
        Req::Status { txn: t } => begun_by(cfg, logs, stamp, tau, t),
        Req::Lock { txn: t, .. } => begun_by(cfg, logs, stamp, tau, t),
        // not for a transaction the client cancels, before or after
        Req::PrewriteAsync { txn: t, .. } => begun_by(cfg, logs, stamp, tau, t) && never_cancelled(cfg, logs, t),
        Req::Commit { txn: t, ts } => begun_by(cfg, logs, stamp, tau, t) && issued_by(cfg, logs, stamp, tau, t, ts),
        Req::CommitKey { txn: t, ts, .. } => told(cfg, logs, stamp, tau, Rep::Committed { txn: t, ts }),
        Req::Read { ts, .. } => snap_by(cfg, logs, stamp, tau, ts),
        Req::Rollback { txn: t, .. } => told(cfg, logs, stamp, tau, Rep::Aborted { txn: t }) || cancelled_by(cfg, logs, stamp, tau, t)
            || told(cfg, logs, stamp, tau, Rep::Fenced { txn: t }),
        Req::Decide { txn: t, ts } => {
            &&& begun_by(cfg, logs, stamp, tau, t)
            &&& async_sent_before(sends, t, tau)
            &&& cfg.c.dom().contains(t)
            &&& forall|k: int| #[trigger] cfg.c[t].keys.contains(k) ==> told_le(cfg, logs, stamp, tau, t, k, ts)
            &&& exists|k: int| #[trigger] cfg.c[t].keys.contains(k) && told(cfg, logs, stamp, tau, Rep::PrewrittenAsync { txn: t, key: k, min: ts })
        },
        Req::RollbackFenced { txn: t } => told(cfg, logs, stamp, tau, Rep::Fenced { txn: t }),
        Req::RollbackSync { txn: t } => begun_by(cfg, logs, stamp, tau, t)
            && exists|k: int| #[trigger] told_classic(cfg, logs, stamp, tau, t, k),
        Req::Gc { sp } => sp_by(cfg, logs, stamp, tau, sp),
    }
}

// ---------------------------------------------------------------------------------------------------
// The premises
// ---------------------------------------------------------------------------------------------------

/// A store's own side of a segment: the check it makes on its own state before it acts on a request
/// (`msg_spec::handle_local`); a segment that answers no request has no evidence.
pub open spec fn seg_wide(cfg: TCfg, logs: Seq<Seq<Entry>>, i: int, e: int) -> bool {
    let l = lab(logs, i, e);
    &&& req_of(l) is Some ==> handle_local(cfg, pre(logs, i, e), l.action, l.ev)
    &&& req_of(l) is None ==> l.ev == no_ev() && !(l.action is PrewritePessimistic) && !(l.action is PrewritePessimisticAsync)
}

/// [DS-W4] `seg_wide` is the certificate's: a store's certified segment holds the store's own check (`own_ok`).
pub proof fn lemma_seg_wide(cfg: TCfg, logs: Seq<Seq<Entry>>, i: int, e: int)
    requires gc::certs_ok::<TikvP>(cfg, logs), 0 <= i < cfg.n, 0 <= e < nsegs(logs, i),
    ensures seg_wide(cfg, logs, i, e),
{
    assert(gc::node_cert_from::<TikvP>(TikvP::init_of(cfg, i), logs[i], TikvP::consts(cfg, i)));
    gc::lemma_seg_facts::<TikvP>(proj_init(), logs[i], (cfg, i), e);
    lemma_own_ok(cfg, i, pre(logs, i, e), post(logs, i, e), lab(logs, i, e));
}

/// The request of a store's segment was sent before the segment's stamp.
pub open spec fn seg_sent(logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, sends: Seq<SendEv>, i: int, e: int) -> bool {
    exists|x: int| 0 <= x < sends.len() && sent_before(#[trigger] sends[x], req_of(lab(logs, i, e))->Some_0, stamp[i][e])
}

/// [DS-W9] The store's own state before the segment lets it send the segment's request to itself
/// (`msg_spec::own_send`): the decision of a transaction whose keys it all holds under async locks, the commit of a key
/// of a transaction whose commit authority it holds.
pub open spec fn seg_own(cfg: TCfg, logs: Seq<Seq<Entry>>, i: int, e: int) -> bool {
    own_send(cfg, pre(logs, i, e), req_of(lab(logs, i, e))->Some_0)
}

/// [DS-W9] The requests a store may send to itself.
pub open spec fn own_req(m: Req) -> bool { m is Decide || m is CommitKey }

/// The label of the `k`-th schedule entry's segment, and its stamp.
pub open spec fn step_label(logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> TLabel {
    lab(logs, sched[k], gc::count(sched, sched[k], k))
}

pub open spec fn sigma(stamp: Seq<Seq<int>>, sched: Seq<int>, k: int) -> int {
    stamp[sched[k]][gc::count(sched, sched[k], k)]
}

/// The clients' promise P-GC1 / P-GC2 on the run: a store segment's timestamp claimed above the safe point is above
/// it where the segment falls.
pub open spec fn sp_admitted(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() && sched[k] < cfg.n ==>
        sp_promise(global(cfg, gc::ds_at::<TikvP>(cfg, logs, sched, k)), #[trigger] step_label(logs, sched, k))
}

pub open spec fn wide_premises(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, sends: Seq<SendEv>) -> bool {
    let sched = stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp);
    &&& tcfg_ok(cfg)
    &&& gc::certs_ok::<TikvP>(cfg, logs)
    &&& stamps_ok(nseg_seq::<TikvP>(cfg, logs), stamp)
    &&& env_admitted(cfg, logs, sched)
    &&& sp_admitted(cfg, logs, sched)
    // rx_sent
    &&& forall|i: int, e: int| 0 <= i < cfg.n && 0 <= e < nsegs(logs, i) && req_of(lab(logs, i, e)) is Some ==>
        #[trigger] seg_sent(logs, stamp, sends, i, e) || seg_own(cfg, logs, i, e)
    // sends_ok
    &&& forall|x: int| 0 <= x < sends.len() ==> #[trigger] send_ok(cfg, logs, stamp, sends, x)
}

// ---------------------------------------------------------------------------------------------------
// The state along the schedule
// ---------------------------------------------------------------------------------------------------

/// The replies sent by the first `k` schedule entries.
pub open spec fn reps_at(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> Set<Rep>
    decreases k,
{
    if k <= 0 {
        Set::empty()
    } else {
        let i = sched[k - 1];
        let r = reps_at(cfg, logs, sched, k - 1);
        if i < cfg.n {
            reps_after(r, step_label(logs, sched, k - 1).action, node_at(gc::ds_at::<TikvP>(cfg, logs, sched, k), i))
        } else { r }
    }
}

/// The commit timestamps issued by the first `k` schedule entries.
pub open spec fn issued_at(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> Set<(int, int)>
    decreases k,
{
    if k <= 0 {
        Set::empty()
    } else {
        let r = issued_at(cfg, logs, sched, k - 1);
        if sched[k - 1] == cfg.n { issued_after(r, step_label(logs, sched, k - 1).action) } else { r }
    }
}

/// [DS-W9] The request the `k`-th schedule entry's store may have sent to itself: its segment's, when of that kind.
pub open spec fn step_reqs(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> Set<Req> {
    let m = req_of(step_label(logs, sched, k));
    if sched[k] < cfg.n && m is Some && own_req(m->Some_0) { Set::empty().insert(m->Some_0) } else { Set::empty() }
}

/// The requests sent before the stamp of one of the first `k` schedule entries, [DS-W9] and those the stores of these
/// entries may have sent to themselves.
pub open spec fn reqs_upto(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, sends: Seq<SendEv>, sched: Seq<int>, k: int) -> Set<Req>
    decreases k,
{
    if k <= 0 {
        Set::empty()
    } else {
        reqs_upto(cfg, logs, stamp, sends, sched, k - 1).union(sent_set(sends, sigma(stamp, sched, k - 1), sends.len() as int))
            .union(step_reqs(cfg, logs, sched, k - 1))
    }
}

/// The state of the specification with messages after the first `k` schedule entries.
pub open spec fn wstate(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, sends: Seq<SendEv>, sched: Seq<int>, k: int) -> MsgState {
    MsgState {
        ds: gc::ds_at::<TikvP>(cfg, logs, sched, k),
        reqs: reqs_upto(cfg, logs, stamp, sends, sched, k),
        reps: reps_at(cfg, logs, sched, k),
        issued: issued_at(cfg, logs, sched, k),
    }
}

/// A request in the network was sent by a client, [DS-W9] or is of the kind a store sends to itself.
proof fn lemma_reqs_origin(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, sends: Seq<SendEv>, sched: Seq<int>, k: int, m: Req)
    requires reqs_upto(cfg, logs, stamp, sends, sched, k).contains(m),
    ensures own_req(m) || exists|x: int| 0 <= x < sends.len() && (#[trigger] sends[x]).m == m,
    decreases k,
{
    if k > 0 {
        if reqs_upto(cfg, logs, stamp, sends, sched, k - 1).contains(m) {
            lemma_reqs_origin(cfg, logs, stamp, sends, sched, k - 1, m);
        } else if step_reqs(cfg, logs, sched, k - 1).contains(m) {
        } else {
            let sg = sigma(stamp, sched, k - 1);
            lemma_sent_set(sends, sg, sends.len() as int, m);
            let x = choose|x: int| 0 <= x < sends.len() && sent_before(#[trigger] sends[x], m, sg);
            assert(sends[x].m == m);
        }
    }
}

pub open spec fn is_issue(l: TLabel, t: int, ts: int) -> bool { l.action == (Action::IssueCommit { txn: t, ts }) }

/// The environment node's state only grows in what a send guard reads.
pub open spec fn env_le(q: Proj, e: Proj) -> bool {
    &&& q.initial_floor.dom().subset_of(e.initial_floor.dom())
    &&& q.snapshots.subset_of(e.snapshots)
    &&& q.cancelled.subset_of(e.cancelled)
    &&& q.safe_point <= e.safe_point
}

proof fn lemma_env_mono(cfg: TCfg, s: Proj, s_: Proj, l: TLabel)
    requires local_cert(cfg, cfg.n, s, s_, l),
    ensures
        env_le(s, s_),
        forall|t: int| #[trigger] s_.cancelled.contains(t) ==> s.cancelled.contains(t) || l.action == (Action::Cancel { txn: t }),
{
}

/// A reply is among the replies after a store's action exactly when it was there or the action sends it.
proof fn lemma_reps_after(reps: Set<Rep>, a: Action, p: Proj, r: Rep)
    ensures reps_after(reps, a, p).contains(r) <==> reps.contains(r) || reps_after(Set::empty(), a, p).contains(r),
{
}

/// What the induction carries after the first `k` entries of the stamps' schedule.
pub open spec fn winv(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, sends: Seq<SendEv>, k: int) -> bool {
    let sched = stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp);
    let ds = gc::ds_at::<TikvP>(cfg, logs, sched, k);
    let ms = wstate(cfg, logs, stamp, sends, sched, k);
    &&& gc::ds_props::<TikvP>(cfg, logs, sched, k, ds)
    &&& msg_inv(cfg, ms)
    // the environment node's segments that ran
    &&& forall|e: int| 0 <= e < gc::count(sched, cfg.n, k) ==> env_le(#[trigger] post(logs, cfg.n, e), ds.env)
    &&& forall|e: int, t: int, ts: int| 0 <= e < gc::count(sched, cfg.n, k)
        && #[trigger] is_issue(lab(logs, cfg.n, e), t, ts) ==> ms.issued.contains((t, ts))
    &&& forall|t: int| #[trigger] ds.env.cancelled.contains(t) ==>
        exists|e: int| 0 <= e < nsegs(logs, cfg.n) && (#[trigger] lab(logs, cfg.n, e)).action == (Action::Cancel { txn: t })
    // the replies of the stores' segments that ran
    &&& forall|j: int, e: int, r: Rep| e < gc::count(sched, j, k) && #[trigger] produces(cfg, logs, j, e, r) ==> ms.reps.contains(r)
    // every entry so far was admitted
    &&& forall|p: int| 0 <= p < k ==> #[trigger] TikvP::admits(cfg, gc::ds_at::<TikvP>(cfg, logs, sched, p), sched[p],
        logs[sched[p]], gc::count(sched, sched[p], p))
}

// ---------------------------------------------------------------------------------------------------
// Sending in bulk
// ---------------------------------------------------------------------------------------------------

/// A request of the set `rs` may be sent at `ms`, the others of `rs` sent with it (a decision's async prewrite request
/// may be among them).
pub open spec fn sendable(cfg: TCfg, ms: MsgState, rs: Set<Req>, m: Req) -> bool {
    match m {
        Req::Decide { txn: t, ts } => ms.ds.env.initial_floor.dom().contains(t) && async_req(ms.reqs.union(rs), t)
            && decide_ready(cfg.c, ms.reps, t, ts),
        _ => can_send(cfg, ms, m),
    }
}

/// Sending a set of requests, each of which may be sent, keeps the invariant.
proof fn lemma_bulk(cfg: TCfg, ms: MsgState, rs: Set<Req>)
    requires tcfg_ok(cfg), msg_inv(cfg, ms), forall|m: Req| rs.contains(m) ==> #[trigger] sendable(cfg, ms, rs, m),
    ensures msg_inv(cfg, MsgState { reqs: ms.reqs.union(rs), ..ms }),
{
    let ms2 = MsgState { reqs: ms.reqs.union(rs), ..ms };
    let g = global(cfg, ms.ds);
    lemma_global_chars(cfg, ms.ds);
    assert forall|m: Req, f: MFact| ms2.reqs.contains(m) && #[trigger] req_facts(cfg, m, f) implies good(cfg.c, abs(cfg, ms2.ds), f) by {
        if !ms.reqs.contains(m) {
            assert(sendable(cfg, ms, rs, m));
            match m {
                Req::Decide { txn: t, ts } => {
                    assert(g.lower.dom().contains(t));
                    assert(acks_kept(g, ms.reps, t));
                    lemma_decide_ready(cfg.c, g, ms.reps, t, ts);
                },
                _ => { lemma_send_good(cfg, ms, m, f); },
            }
        }
    }
    assert forall|t: int| async_req(ms.reqs, t) implies async_req(ms2.reqs, t) by {
        let k = choose|k: int| #[trigger] ms.reqs.contains(Req::PrewriteAsync { txn: t, key: k });
        assert(ms2.reqs.contains(Req::PrewriteAsync { txn: t, key: k }));
    }
    assert forall|t: int| #[trigger] async_ok(cfg, abs(cfg, ms2.ds), ms2.reqs, t) by {
        assert(async_ok(cfg, abs(cfg, ms.ds), ms.reqs, t));
    }
    assert forall|t: int| #[trigger] abs(cfg, ms2.ds).cancelled.contains(t) implies !async_req(ms2.reqs, t) by {
        if async_req(ms2.reqs, t) {
            let k = choose|k: int| #[trigger] ms2.reqs.contains(Req::PrewriteAsync { txn: t, key: k });
            let m = Req::PrewriteAsync { txn: t, key: k };
            if ms.reqs.contains(m) {
                assert(async_req(ms.reqs, t));
            } else {
                assert(sendable(cfg, ms, rs, m));
                assert(can_send_at(cfg, ms.ds.env, |r: Rep| ms.reps.contains(r), m));
            }
            assert(false);
        }
    }
    assert forall|t: int, ts: int| #[trigger] ms2.reqs.contains(Req::Decide { txn: t, ts }) implies async_req(ms2.reqs, t) by {
        let m = Req::Decide { txn: t, ts };
        if ms.reqs.contains(m) { assert(async_req(ms.reqs, t)); } else { assert(sendable(cfg, ms, rs, m)); }
    }
}

// ---------------------------------------------------------------------------------------------------
// The induction
// ---------------------------------------------------------------------------------------------------

/// The `k`-th entry: its node and segment, the segment's certificate, the nodes before and after it.
proof fn lemma_entry(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, sends: Seq<SendEv>, k: int)
    requires
        wide_premises(cfg, logs, stamp, sends),
        winv(cfg, logs, stamp, sends, k),
        0 <= k < stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp).len(),
    ensures ({
        let sched = stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp);
        let i = sched[k];
        let seg = gc::count(sched, i, k);
        let ds = gc::ds_at::<TikvP>(cfg, logs, sched, k);
        let ds_ = gc::ds_at::<TikvP>(cfg, logs, sched, k + 1);
        &&& gc::sched_ok::<TikvP>(cfg, logs, sched)
        &&& 0 <= i < cfg.n + 1 && 0 <= seg < nsegs(logs, i)
        &&& local_cert(cfg, i, pre(logs, i, seg), post(logs, i, seg), lab(logs, i, seg))
        &&& node_at(ds, i) == pre(logs, i, seg)
        &&& ds_ == update_node(ds, i, post(logs, i, seg))
        &&& node_at(ds_, i) == post(logs, i, seg)
        &&& ds.stores.len() == cfg.n
        &&& gc::count(sched, i, k + 1) == seg + 1
        &&& forall|j: int| j != i ==> gc::count(sched, j, k + 1) == gc::count(sched, j, k)
    }),
{
    let ns = nseg_seq::<TikvP>(cfg, logs);
    let sched = stamp_sched(ns, stamp);
    lemma_stamp_sched(ns, stamp);
    let i = sched[k];
    let seg = gc::count(sched, i, k);
    gc::lemma_count_nonneg(sched, i, k);
    assert(0 <= i < cfg.n + 1 && seg < ns[i]);
    assert forall|t: int| 0 <= t < sched.len() implies
        0 <= #[trigger] sched[t] < TikvP::n(cfg) && gc::count(sched, sched[t], t) < gc::nsegs::<TikvP>(logs[sched[t]]) by {
        assert(ns[sched[t]] == gc::nsegs::<TikvP>(logs[sched[t]]));
    }
    let log = logs[i];
    let ds = gc::ds_at::<TikvP>(cfg, logs, sched, k);
    let ds_ = gc::ds_at::<TikvP>(cfg, logs, sched, k + 1);
    assert(ds_ == TikvP::dstep(cfg, ds, i, log, seg));
    assert(gc::node_cert_from::<TikvP>(TikvP::init_of(cfg, i), log, TikvP::consts(cfg, i)));
    gc::lemma_seg_facts::<TikvP>(proj_init(), log, (cfg, i), seg);
    assert(gc::ds_props::<TikvP>(cfg, logs, sched, k, ds));
    assert(TikvP::node_of(ds, i) == crate::protocol::ghost_log_core::replay_from::<TikvP>(TikvP::init_of(cfg, i), log.take(gc::seg_lo::<TikvP>(log, seg))));
    assert(node_at(ds, i) == pre(logs, i, seg));
    assert(partition_ok(cfg, ds));
    assert(ds.stores.len() == cfg.n);
}

/// A reply a store's segment stamped before `tau` sent is among the replies, when `tau` is before the `k`-th entry's stamp.
proof fn lemma_told_ran(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, sends: Seq<SendEv>, k: int, tau: int, r: Rep)
    requires
        wide_premises(cfg, logs, stamp, sends),
        winv(cfg, logs, stamp, sends, k),
        0 <= k < stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp).len(),
        told(cfg, logs, stamp, tau, r),
        tau < sigma(stamp, stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp), k),
    ensures
        wstate(cfg, logs, stamp, sends, stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp), k).reps.contains(r),
{
    let ns = nseg_seq::<TikvP>(cfg, logs);
    let sched = stamp_sched(ns, stamp);
    lemma_stamp_sched(ns, stamp);
    let (j, e) = choose|j: int, e: int| #[trigger] produces(cfg, logs, j, e, r) && stamp[j][e] < tau;
    assert(ns[j] == nsegs(logs, j));
    assert(stamp[j][e] < stamp[sched[k]][gc::count(sched, sched[k], k)]);
    assert(gc::count(sched, j, k) > e);
}

/// An environment segment stamped no later than `tau` has run, when `tau` is before the `k`-th entry's stamp.
proof fn lemma_env_ran(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, sends: Seq<SendEv>, k: int, tau: int, e: int)
    requires
        wide_premises(cfg, logs, stamp, sends),
        winv(cfg, logs, stamp, sends, k),
        0 <= k < stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp).len(),
        env_seg(cfg, logs, stamp, tau, e),
        tau < sigma(stamp, stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp), k),
    ensures ({
        let sched = stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp);
        &&& e < gc::count(sched, cfg.n, k)
        &&& env_le(post(logs, cfg.n, e), gc::ds_at::<TikvP>(cfg, logs, sched, k).env)
    }),
{
    let ns = nseg_seq::<TikvP>(cfg, logs);
    let sched = stamp_sched(ns, stamp);
    lemma_stamp_sched(ns, stamp);
    assert(ns[cfg.n] == nsegs(logs, cfg.n));
    assert(stamp[cfg.n][e] < stamp[sched[k]][gc::count(sched, sched[k], k)]);
    assert(gc::count(sched, cfg.n, k) > e);
}

/// A request sent before the `k`-th entry's stamp may be sent at the state before the entry.
#[verifier::rlimit(40)]
proof fn lemma_sendable(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, sends: Seq<SendEv>, k: int, x: int)
    requires
        wide_premises(cfg, logs, stamp, sends),
        winv(cfg, logs, stamp, sends, k),
        0 <= k < stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp).len(),
        0 <= x < sends.len(),
        sends[x].at < sigma(stamp, stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp), k),
    ensures ({
        let sched = stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp);
        sendable(cfg, wstate(cfg, logs, stamp, sends, sched, k), sent_set(sends, sigma(stamp, sched, k), sends.len() as int), sends[x].m)
    }),
{
    let sched = stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp);
    let ms = wstate(cfg, logs, stamp, sends, sched, k);
    let sg = sigma(stamp, sched, k);
    let rs = sent_set(sends, sg, sends.len() as int);
    let tau = sends[x].at;
    let m = sends[x].m;
    let env = ms.ds.env;
    assert(send_ok(cfg, logs, stamp, sends, x));
    let has = |r: Rep| ms.reps.contains(r);
    match m {
        Req::Prewrite { txn: t, .. } => {
            let e = choose|e: int| #[trigger] env_seg(cfg, logs, stamp, tau, e) && post(logs, cfg.n, e).initial_floor.dom().contains(t);
            lemma_env_ran(cfg, logs, stamp, sends, k, tau, e);
            assert(can_send_at(cfg, env, has, m));
        },
        Req::Status { txn: t } => {
            let e = choose|e: int| #[trigger] env_seg(cfg, logs, stamp, tau, e) && post(logs, cfg.n, e).initial_floor.dom().contains(t);
            lemma_env_ran(cfg, logs, stamp, sends, k, tau, e);
            assert(can_send_at(cfg, env, has, m));
        },
        Req::Lock { txn: t, .. } => {
            let e = choose|e: int| #[trigger] env_seg(cfg, logs, stamp, tau, e) && post(logs, cfg.n, e).initial_floor.dom().contains(t);
            lemma_env_ran(cfg, logs, stamp, sends, k, tau, e);
            assert(can_send_at(cfg, env, has, m));
        },
        Req::PrewriteAsync { txn: t, .. } => {
            let e = choose|e: int| #[trigger] env_seg(cfg, logs, stamp, tau, e) && post(logs, cfg.n, e).initial_floor.dom().contains(t);
            lemma_env_ran(cfg, logs, stamp, sends, k, tau, e);
            if env.cancelled.contains(t) {
                let e2 = choose|e2: int| 0 <= e2 < nsegs(logs, cfg.n) && (#[trigger] lab(logs, cfg.n, e2)).action == (Action::Cancel { txn: t });
                assert(never_cancelled(cfg, logs, t));
                assert(false);
            }
            assert(can_send_at(cfg, env, has, m));
        },
        Req::Commit { txn: t, ts } => {
            let e = choose|e: int| #[trigger] env_seg(cfg, logs, stamp, tau, e) && post(logs, cfg.n, e).initial_floor.dom().contains(t);
            lemma_env_ran(cfg, logs, stamp, sends, k, tau, e);
            let e2 = choose|e2: int| #[trigger] env_seg(cfg, logs, stamp, tau, e2) && lab(logs, cfg.n, e2).action == (Action::IssueCommit { txn: t, ts });
            lemma_env_ran(cfg, logs, stamp, sends, k, tau, e2);
            assert(is_issue(lab(logs, cfg.n, e2), t, ts));
            assert(ms.issued.contains((t, ts)));
        },
        Req::CommitKey { txn: t, ts, .. } => {
            lemma_told_ran(cfg, logs, stamp, sends, k, tau, Rep::Committed { txn: t, ts });
            assert(has(Rep::Committed { txn: t, ts }));
            assert(can_send_at(cfg, env, has, m));
        },
        Req::Read { ts, .. } => {
            let e = choose|e: int| #[trigger] env_seg(cfg, logs, stamp, tau, e) && post(logs, cfg.n, e).snapshots.contains(ts);
            lemma_env_ran(cfg, logs, stamp, sends, k, tau, e);
            assert(can_send_at(cfg, env, has, m));
        },
        Req::Rollback { txn: t, .. } => {
            if told(cfg, logs, stamp, tau, Rep::Aborted { txn: t }) {
                lemma_told_ran(cfg, logs, stamp, sends, k, tau, Rep::Aborted { txn: t });
                assert(has(Rep::Aborted { txn: t }));
            } else if told(cfg, logs, stamp, tau, Rep::Fenced { txn: t }) {
                lemma_told_ran(cfg, logs, stamp, sends, k, tau, Rep::Fenced { txn: t });
                assert(has(Rep::Fenced { txn: t }));
            } else {
                let e = choose|e: int| #[trigger] env_seg(cfg, logs, stamp, tau, e) && post(logs, cfg.n, e).cancelled.contains(t);
                lemma_env_ran(cfg, logs, stamp, sends, k, tau, e);
            }
            assert(can_send_at(cfg, env, has, m));
        },
        Req::RollbackFenced { txn: t } => {
            lemma_told_ran(cfg, logs, stamp, sends, k, tau, Rep::Fenced { txn: t });
            assert(has(Rep::Fenced { txn: t }));
            assert(can_send_at(cfg, env, has, m));
        },
        Req::Gc { sp } => {
            let e = choose|e: int| #[trigger] env_seg(cfg, logs, stamp, tau, e) && post(logs, cfg.n, e).safe_point >= sp;
            lemma_env_ran(cfg, logs, stamp, sends, k, tau, e);
            assert(can_send_at(cfg, env, has, m));
        },
        Req::RollbackSync { txn: t } => {
            let e = choose|e: int| #[trigger] env_seg(cfg, logs, stamp, tau, e) && post(logs, cfg.n, e).initial_floor.dom().contains(t);
            lemma_env_ran(cfg, logs, stamp, sends, k, tau, e);
            let key = choose|key: int| #[trigger] told_classic(cfg, logs, stamp, tau, t, key);
            if told(cfg, logs, stamp, tau, Rep::Prewritten { txn: t, key }) {
                lemma_told_ran(cfg, logs, stamp, sends, k, tau, Rep::Prewritten { txn: t, key });
            } else {
                let p = choose|p: int| #[trigger] told(cfg, logs, stamp, tau, Rep::PrewrittenAt { txn: t, key, cp: p });
                lemma_told_ran(cfg, logs, stamp, sends, k, tau, Rep::PrewrittenAt { txn: t, key, cp: p });
                assert(acked_at(ms.reps, t, key));
            }
            assert(acked_classic(ms.reps, t, key));
            assert(sync_guard(cfg, ms, t));
        },
        Req::Decide { txn: t, ts } => {
            let e = choose|e: int| #[trigger] env_seg(cfg, logs, stamp, tau, e) && post(logs, cfg.n, e).initial_floor.dom().contains(t);
            lemma_env_ran(cfg, logs, stamp, sends, k, tau, e);
            // the async prewrite request is sent with it, or was before
            let x2 = choose|x2: int| 0 <= x2 < sends.len() && is_async_of(#[trigger] sends[x2], t) && sends[x2].at < tau;
            let m2 = sends[x2].m;
            assert(sent_before(sends[x2], m2, sg));
            lemma_sent_set(sends, sg, sends.len() as int, m2);
            assert(rs.contains(m2));
            match m2 {
                Req::PrewriteAsync { txn, key } => { assert(ms.reqs.union(rs).contains(Req::PrewriteAsync { txn: t, key })); },
                _ => { assert(false); },
            }
            assert(async_req(ms.reqs.union(rs), t));
            assert forall|key: int| #[trigger] cfg.c[t].keys.contains(key) implies acked_le(ms.reps, t, key, ts) by {
                assert(told_le(cfg, logs, stamp, tau, t, key, ts));
                let mn = choose|mn: int| mn <= ts && #[trigger] told(cfg, logs, stamp, tau, Rep::PrewrittenAsync { txn: t, key, min: mn });
                lemma_told_ran(cfg, logs, stamp, sends, k, tau, Rep::PrewrittenAsync { txn: t, key, min: mn });
            }
            let key = choose|key: int| #[trigger] cfg.c[t].keys.contains(key) && told(cfg, logs, stamp, tau, Rep::PrewrittenAsync { txn: t, key, min: ts });
            lemma_told_ran(cfg, logs, stamp, sends, k, tau, Rep::PrewrittenAsync { txn: t, key, min: ts });
            assert(decide_ready(cfg.c, ms.reps, t, ts));
        },
    }
}

/// The message step of the `k`-th entry, after the requests sent before its stamp are in the network: the entry is
/// admitted, and the invariant of the specification with messages is kept.
#[verifier::rlimit(60)]
proof fn lemma_msg_entry(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, sends: Seq<SendEv>, k: int)
    requires
        wide_premises(cfg, logs, stamp, sends),
        winv(cfg, logs, stamp, sends, k),
        0 <= k < stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp).len(),
    ensures ({
        let sched = stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp);
        &&& msg_inv(cfg, wstate(cfg, logs, stamp, sends, sched, k + 1))
        &&& TikvP::admits(cfg, gc::ds_at::<TikvP>(cfg, logs, sched, k), sched[k], logs[sched[k]], gc::count(sched, sched[k], k))
    }),
{
    let sched = stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp);
    lemma_entry(cfg, logs, stamp, sends, k);
    let i = sched[k];
    let seg = gc::count(sched, i, k);
    let ds = gc::ds_at::<TikvP>(cfg, logs, sched, k);
    let ds_ = gc::ds_at::<TikvP>(cfg, logs, sched, k + 1);
    let l = lab(logs, i, seg);
    let a = l.action;
    let ms = wstate(cfg, logs, stamp, sends, sched, k);
    let sg = sigma(stamp, sched, k);
    let rs = sent_set(sends, sg, sends.len() as int);
    let mid = MsgState { reqs: ms.reqs.union(rs), ..ms };
    // [DS-W9] and the segment's own request, when the store sends it to itself
    let mid2 = MsgState { reqs: mid.reqs.union(step_reqs(cfg, logs, sched, k)), ..mid };
    let end = wstate(cfg, logs, stamp, sends, sched, k + 1);
    // the requests sent before the entry's stamp
    assert forall|m: Req| rs.contains(m) implies #[trigger] sendable(cfg, ms, rs, m) by {
        lemma_sent_set(sends, sg, sends.len() as int, m);
        let x = choose|x: int| 0 <= x < sends.len() && sent_before(#[trigger] sends[x], m, sg);
        lemma_sendable(cfg, logs, stamp, sends, k, x);
    }
    lemma_bulk(cfg, ms, rs);
    assert(end.reqs =~= mid2.reqs);
    assert(step_label(logs, sched, k) == l);
    assert(TLabel { action: a, ev: l.ev } == l);
    let ml = if i == cfg.n {
        MsgLabel::Env { action: a, ev: l.ev }
    } else if req_of(l) is Some {
        MsgLabel::Handle { node: i, req: req_of(l)->Some_0, action: a, ev: l.ev }
    } else {
        MsgLabel::Local { node: i, action: a }
    };
    if i == cfg.n {
        // the environment node: admitted by its contract; a cancelled transaction has no async prewrite request
        assert(TikvP::admits(cfg, ds, cfg.n, logs[cfg.n], gc::count(sched, cfg.n, k)));
        assert(ev_ok(cfg, global(cfg, ds), l));
        match a {
            Action::Cancel { txn } => {
                if async_req(mid.reqs, txn) {
                    let key = choose|key: int| #[trigger] mid.reqs.contains(Req::PrewriteAsync { txn, key });
                    let m = Req::PrewriteAsync { txn, key };
                    lemma_reqs_origin(cfg, logs, stamp, sends, sched, k + 1, m);
                    let x = choose|x: int| 0 <= x < sends.len() && (#[trigger] sends[x]).m == m;
                    assert(send_ok(cfg, logs, stamp, sends, x));
                    assert(never_cancelled(cfg, logs, txn));
                    assert(lab(logs, cfg.n, seg).action != (Action::Cancel { txn }));
                    assert(false);
                }
            },
            _ => {},
        }
        assert(dist_step(cfg, mid.ds, ds_, DistLabel { node: cfg.n, action: a, ev: l.ev }));
        assert(end.reps == mid.reps);
        assert(end.issued == issued_after(mid.issued, a));
        assert(mid2.reqs =~= mid.reqs);
        assert(mid2 == mid);
        assert(msg_step(cfg, mid, end, ml));
    } else {
        lemma_seg_wide(cfg, logs, i, seg); // [DS-W4]
        assert(sp_promise(global(cfg, ds), l));
        assert(end.issued == mid.issued);
        assert(end.reps == reps_after(mid.reps, a, node_at(ds_, i)));
        assert(node_action(cfg, i, node_at(mid.ds, i), node_at(end.ds, i), a, l.ev));
        if req_of(l) is Some {
            let m = req_of(l)->Some_0;
            assert(seg_sent(logs, stamp, sends, i, seg) || seg_own(cfg, logs, i, seg));
            if seg_sent(logs, stamp, sends, i, seg) {
                lemma_sent_set(sends, sg, sends.len() as int, m);
                assert(mid.reqs.contains(m));
                assert(mid2.reqs =~= mid.reqs);
                assert(mid2 == mid);
            } else {
                // [DS-W9] the store sends the request to itself, on its own state before the segment
                assert(own_send(cfg, node_at(mid.ds, i), m));
                assert(own_req(m));
                assert(is_store(cfg, i));
                assert(can_send(cfg, mid, m));
                assert(mid2.reqs =~= mid.reqs.insert(m));
                assert(mid2 == (MsgState { reqs: mid.reqs.insert(m), ..mid }));
                assert(msg_step(cfg, mid, mid2, MsgLabel::Send(m)));
                theorem_msg_step(cfg, mid, mid2, MsgLabel::Send(m));
            }
            assert(mid2.reqs.contains(m));
            lemma_req_of(cfg, l);
            assert(msg_step(cfg, mid2, end, ml));
        } else {
            assert(l.ev == no_ev());
            assert(reps_after(mid.reps, a, node_at(ds_, i)) == mid.reps) by { reveal(req_of); }
            assert(mid2.reqs =~= mid.reqs);
            assert(mid2 == mid);
            assert(msg_step(cfg, mid2, end, ml));
        }
    }
    theorem_msg_step(cfg, mid2, end, ml);
    assert(dist_step(cfg, ds, ds_, DistLabel { node: msg_node(cfg, ml), action: model_action(ml), ev: msg_ev(ml) }));
    assert(model_action(ml) == a);
    assert(msg_ev(ml) == l.ev);
    assert(ev_ok(cfg, global(cfg, ds), l));
}

/// One step of the induction.
#[verifier::rlimit(40)]
proof fn lemma_wide_step(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, sends: Seq<SendEv>, k: int)
    requires
        wide_premises(cfg, logs, stamp, sends),
        winv(cfg, logs, stamp, sends, k),
        0 <= k < stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp).len(),
    ensures winv(cfg, logs, stamp, sends, k + 1),
{
    let sched = stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp);
    lemma_entry(cfg, logs, stamp, sends, k);
    lemma_msg_entry(cfg, logs, stamp, sends, k);
    gc::lemma_ds_step_at::<TikvP>(cfg, logs, sched, k);
    let i = sched[k];
    let seg = gc::count(sched, i, k);
    let ds = gc::ds_at::<TikvP>(cfg, logs, sched, k);
    let ds_ = gc::ds_at::<TikvP>(cfg, logs, sched, k + 1);
    let l = lab(logs, i, seg);
    let ms = wstate(cfg, logs, stamp, sends, sched, k);
    let end = wstate(cfg, logs, stamp, sends, sched, k + 1);
    assert(step_label(logs, sched, k) == l);
    if i == cfg.n {
        lemma_env_mono(cfg, ds.env, ds_.env, l);
        assert(end.reps == ms.reps);
        assert(end.issued == issued_after(ms.issued, l.action));
    } else {
        assert(ds_.env == ds.env);
        assert(end.issued == ms.issued);
        assert(end.reps == reps_after(ms.reps, l.action, post(logs, i, seg)));
    }
    assert forall|e: int| 0 <= e < gc::count(sched, cfg.n, k + 1) implies env_le(#[trigger] post(logs, cfg.n, e), ds_.env) by {
        if e < gc::count(sched, cfg.n, k) { assert(env_le(post(logs, cfg.n, e), ds.env)); }
    }
    assert forall|e: int, t: int, ts: int| 0 <= e < gc::count(sched, cfg.n, k + 1)
        && #[trigger] is_issue(lab(logs, cfg.n, e), t, ts) implies end.issued.contains((t, ts)) by {
        if e < gc::count(sched, cfg.n, k) { assert(ms.issued.contains((t, ts))); }
    }
    assert forall|t: int| #[trigger] ds_.env.cancelled.contains(t) implies
        exists|e: int| 0 <= e < nsegs(logs, cfg.n) && (#[trigger] lab(logs, cfg.n, e)).action == (Action::Cancel { txn: t }) by {
        if !ds.env.cancelled.contains(t) {
            assert(lab(logs, cfg.n, seg).action == (Action::Cancel { txn: t }));
        }
    }
    assert forall|j: int, e: int, r: Rep| e < gc::count(sched, j, k + 1) && #[trigger] produces(cfg, logs, j, e, r) implies end.reps.contains(r) by {
        if e < gc::count(sched, j, k) {
            assert(ms.reps.contains(r));
            if i < cfg.n { lemma_reps_after(ms.reps, l.action, post(logs, i, seg), r); }
        } else {
            assert(j == i && e == seg);
            lemma_reps_after(ms.reps, l.action, post(logs, i, seg), r);
        }
    }
    assert forall|p: int| 0 <= p < k + 1 implies #[trigger] TikvP::admits(cfg, gc::ds_at::<TikvP>(cfg, logs, sched, p), sched[p],
        logs[sched[p]], gc::count(sched, sched[p], p)) by {}
}

proof fn lemma_wide(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, sends: Seq<SendEv>, k: int)
    requires wide_premises(cfg, logs, stamp, sends), 0 <= k <= stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp).len(),
    ensures winv(cfg, logs, stamp, sends, k),
    decreases k,
{
    let sched = stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp);
    if k == 0 {
        gc::lemma_ds_init_props::<TikvP>(cfg, logs, sched);
        lemma_msg_init(cfg);
        lemma_global_init(cfg);
        let ms = wstate(cfg, logs, stamp, sends, sched, 0);
        assert(ms.reqs =~= msg_init(cfg).reqs && ms.reps =~= msg_init(cfg).reps && ms.issued =~= msg_init(cfg).issued);
        assert(ms == msg_init(cfg));
        assert(gc::count(sched, cfg.n, 0) == 0);
        assert forall|j: int| gc::count(sched, j, 0) == 0 by {}
    } else {
        lemma_wide(cfg, logs, stamp, sends, k - 1);
        lemma_wide_step(cfg, logs, stamp, sends, k - 1);
    }
}

/// [W1] THE RUN THEOREM'S CORE ON THE SPECIFICATION WITH MESSAGES, FOR EVERY STORE ACTION: the nodes' logs, ordered by
/// the stamps of the calls that recorded them, form a composed run of the specification (the conclusion of
/// `run::theorem_stamp_causal`), and the invariant of the specification with messages holds along it, with the
/// requests sent before each segment's stamp in the network and the replies the stores' segments sent.
pub proof fn theorem_stamp_msg(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, sends: Seq<SendEv>) -> (sched: Seq<int>)
    requires wide_premises(cfg, logs, stamp, sends),
    ensures
        sched == stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp),
        gc::sched_ok::<TikvP>(cfg, logs, sched),
        gc::causal::<TikvP>(cfg, logs, sched),
        forall|i: int| 0 <= i < cfg.n + 1 ==> #[trigger] gc::count(sched, i, sched.len() as int) == gc::nsegs::<TikvP>(logs[i]),
        forall|k: int| 0 <= k <= sched.len() ==> msg_inv(cfg, #[trigger] wstate(cfg, logs, stamp, sends, sched, k)),
{
    let ns = nseg_seq::<TikvP>(cfg, logs);
    let sched = stamp_sched(ns, stamp);
    lemma_stamp_sched(ns, stamp);
    lemma_wide(cfg, logs, stamp, sends, sched.len() as int);
    assert forall|t: int| 0 <= t < sched.len() implies
        0 <= #[trigger] sched[t] < TikvP::n(cfg) && gc::count(sched, sched[t], t) < gc::nsegs::<TikvP>(logs[sched[t]]) by {
        assert(ns[sched[t]] == gc::nsegs::<TikvP>(logs[sched[t]]));
    }
    assert forall|i: int| 0 <= i < cfg.n + 1 implies #[trigger] gc::count(sched, i, sched.len() as int) == gc::nsegs::<TikvP>(logs[i]) by {
        assert(ns[i] == gc::nsegs::<TikvP>(logs[i]));
    }
    assert forall|k: int| 0 <= k <= sched.len() implies msg_inv(cfg, #[trigger] wstate(cfg, logs, stamp, sends, sched, k)) by {
        lemma_wide(cfg, logs, stamp, sends, k);
    }
    sched
}

} // verus!
