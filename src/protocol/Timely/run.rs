//! [A18-6] Timely's progress channels on the run theorem (docs/ghost-log/raftrs/roadmap.md §3 A18).
//!
//! `causal_t` asks every scheduled event to be admitted by the state it runs from. One part of that is the
//! transport: a receive of a progress update takes the head of its FIFO queue (G2). This module derives that
//! part from a run. The schedule is the run's real-time order of events (the library's `stamp_sched`), and the
//! trusted contract is about one channel and one update (`fifo_ok`): the `r`-th update a worker receives from
//! `from` is the `r`-th update `from` sent (every worker broadcasts its updates to all), and the sending event
//! began earlier. The queues of the fold are then always the updates sent and not yet received
//! (`queues_ok`), so every receive finds its update at the head.
//!
//! What stays a premise over the run's schedule is the rest of `causal_t` (`iface_t`): a `PerformOp` has a
//! legal decomposition (G5, the operator contract), an accepted frontier and a delivered record meet the
//! parent's premises (G16), a consumed capability is in the pool. These are the interface contracts of the
//! operators and of the parent scope. The capability pool would need the log to record which data messages a
//! `PerformOp` minted, which it does not.

use vstd::prelude::*;
use crate::protocol::Timely::worker::LAction;
use crate::protocol::Timely::ghost_log::{TimelyP, Entry};
use crate::protocol::Timely::ghost_log_compose::{TCfg, admits_t, action_admits_t, causal_t, apply_action,
    theorem_compose_timely_t, theorem_compose_safety_t};
use crate::protocol::Timely::combined_ext::{c_behavior_ext, safe_combined_ext};
use crate::protocol::Timely::zmset::ZMset;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::{ComposeProtocolEnv, count, lemma_count_nonneg};
use crate::protocol::ghost_log_run::{stamp_sched, stamps_ok, lemma_stamp_sched};

verus! {

// -------------------------------------------------------------------------------------------
// The progress updates of a worker's log
// -------------------------------------------------------------------------------------------

/// The action event `e` of a worker's log closes, if it is a Close.
pub open spec fn ev_action<T, S>(log: Seq<Entry<T, S>>, e: int) -> Option<LAction<T>> {
    if gc::ev_is_close::<TimelyP<T, S>>(log, e) {
        Some(gc::seg_label::<TimelyP<T, S>>(log, gc::segno::<TimelyP<T, S>>(log, e)))
    } else {
        None
    }
}

/// The progress updates a worker sent in its first `c` events, in order.
pub open spec fn sent_upds<T, S>(log: Seq<Entry<T, S>>, c: int) -> Seq<ZMset<(int, T)>>
    decreases c,
{
    if c <= 0 {
        Seq::empty()
    } else {
        match ev_action(log, c - 1) {
            Some(LAction::SendUpd { msg }) => sent_upds(log, c - 1).push(msg),
            _ => sent_upds(log, c - 1),
        }
    }
}

/// How many progress updates from worker `j` a worker received in its first `c` events.
pub open spec fn recvd_from<T, S>(log: Seq<Entry<T, S>>, j: int, c: int) -> int
    decreases c,
{
    if c <= 0 {
        0
    } else {
        match ev_action(log, c - 1) {
            Some(LAction::RecvUpd { from, seq, msg }) => recvd_from(log, j, c - 1) + if from == j { 1int } else { 0int },
            _ => recvd_from(log, j, c - 1),
        }
    }
}

pub proof fn lemma_recvd_nonneg<T, S>(log: Seq<Entry<T, S>>, j: int, c: int)
    ensures recvd_from(log, j, c) >= 0,
    decreases c,
{
    if c > 0 { lemma_recvd_nonneg(log, j, c - 1); }
}

/// The updates sent by an earlier point are a prefix of those sent by a later one.
pub proof fn lemma_sent_prefix<T, S>(log: Seq<Entry<T, S>>, c1: int, c2: int)
    requires 0 <= c1 <= c2,
    ensures
        sent_upds(log, c1).len() <= sent_upds(log, c2).len(),
        forall|x: int| 0 <= x < sent_upds(log, c1).len() ==> #[trigger] sent_upds(log, c2)[x] == sent_upds(log, c1)[x],
    decreases c2 - c1,
{
    if c1 < c2 {
        lemma_sent_prefix(log, c1, c2 - 1);
    }
}

/// An update sent at event `e1` is in place `sent_upds(log, e1).len()` of every later prefix.
pub proof fn lemma_sent_at<T, S>(log: Seq<Entry<T, S>>, e1: int, c: int, msg: ZMset<(int, T)>)
    requires 0 <= e1 < c, ev_action(log, e1) == Some(LAction::<T>::SendUpd { msg }),
    ensures
        sent_upds(log, e1).len() < sent_upds(log, c).len(),
        sent_upds(log, c)[sent_upds(log, e1).len() as int] == msg,
{
    assert(sent_upds(log, e1 + 1) == sent_upds(log, e1).push(msg));
    lemma_sent_prefix(log, e1 + 1, c);
    assert(sent_upds(log, e1 + 1)[sent_upds(log, e1).len() as int] == msg);
}

// -------------------------------------------------------------------------------------------
// The run
// -------------------------------------------------------------------------------------------

/// The number of events of each worker's log.
pub open spec fn nev_seq<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>) -> Seq<int> {
    Seq::new(cfg.n as nat, |i: int| gc::nevents::<TimelyP<T, S>>(logs[i]))
}

/// The run's schedule: its events in the order they began (`stamp[i][e]`, the real time at which the call
/// that recorded event `e` of worker `i` began).
pub open spec fn run_sched_t<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, stamp: Seq<Seq<int>>) -> Seq<int> {
    stamp_sched(nev_seq(cfg, logs), stamp)
}

/// C2 for the progress channels: the `r`-th update worker `i` receives from `from` is the `r`-th update
/// `from` sent, and the sending event began earlier.
pub open spec fn fifo_ok<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, stamp: Seq<Seq<int>>) -> bool {
    forall|i: int, e: int| 0 <= i < cfg.n && 0 <= e < gc::nevents::<TimelyP<T, S>>(logs[i]) ==>
        ((#[trigger] ev_action(logs[i], e)) matches Some(LAction::RecvUpd { from, seq, msg }) ==> {
            &&& 0 <= from < cfg.n
            &&& exists|e1: int| 0 <= e1 < gc::nevents::<TimelyP<T, S>>(logs[from])
                    && #[trigger] ev_action(logs[from], e1) == Some(LAction::<T>::SendUpd { msg })
                    && sent_upds(logs[from], e1).len() == recvd_from(logs[i], from, e)
                    && stamp[from][e1] < stamp[i][e]
        })
}

/// The rest of `causal_t`, over a schedule: every event that is not the receive of a progress update is
/// admitted (G5, G16, the capability pool: the operators' and the parent's contracts).
pub open spec fn iface_t<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() ==>
        !(ev_action(logs[sched[k]], count(sched, sched[k], k)) matches Some(LAction::RecvUpd { .. })) ==>
        admits_t(cfg, gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k), #[trigger] sched[k], logs[sched[k]], count(sched, sched[k], k))
}

// -------------------------------------------------------------------------------------------
// The queues of the fold
// -------------------------------------------------------------------------------------------

/// After `k` steps the progress queue `j -> q` holds the updates `j` sent and `q` has not received yet.
pub open spec fn chan_ok<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, sched: Seq<int>, k: int, j: int, q: int) -> bool {
    let ds = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k);
    let sent = sent_upds(logs[j], count(sched, j, k));
    let r = recvd_from(logs[q], j, count(sched, q, k));
    &&& 0 <= r <= sent.len()
    &&& ds.exch.msg[j][q] == sent.subrange(r, sent.len() as int)
}

/// Every progress queue, after `k` steps.
pub open spec fn queues_ok<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, sched: Seq<int>, k: int) -> bool {
    let ds = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, k);
    &&& ds.exch.msg.len() == cfg.n
    &&& forall|j: int| 0 <= j < cfg.n ==> (#[trigger] ds.exch.msg[j]).len() == cfg.n
    &&& forall|j: int, q: int| 0 <= j < cfg.n && 0 <= q < cfg.n ==> #[trigger] chan_ok(cfg, logs, sched, k, j, q)
}

/// The facts about the run's schedule the queues need: its steps name workers with events left, and a
/// receive's sending event (from `fifo_ok`) ran before it.
pub open spec fn sched_facts<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, stamp: Seq<Seq<int>>, sched: Seq<int>) -> bool {
    &&& logs.len() == cfg.n
    &&& cfg.n >= 0
    &&& gc::sched_ok_env::<TimelyP<T, S>>(cfg, logs, sched)
    &&& fifo_ok(cfg, logs, stamp)
    &&& forall|t: int, j: int, e1: int| #![trigger sched[t], stamp[j][e1]]
            0 <= t < sched.len() && 0 <= j < cfg.n && 0 <= e1 < gc::nevents::<TimelyP<T, S>>(logs[j])
            && stamp[j][e1] < stamp[sched[t]][count(sched, sched[t], t)]
            ==> count(sched, j, t) > e1
}

/// A receive the run's schedule runs at step `m` finds its update at the head of its queue.
pub proof fn lemma_recv_head<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, stamp: Seq<Seq<int>>, sched: Seq<int>, m: int)
    requires
        sched_facts(cfg, logs, stamp, sched),
        0 <= m < sched.len(),
        queues_ok(cfg, logs, sched, m),
    ensures
        ev_action(logs[sched[m]], count(sched, sched[m], m)) matches Some(LAction::RecvUpd { from, seq, msg }) ==> {
            let ds = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m);
            &&& 0 <= from < cfg.n
            &&& ds.exch.msg[from][sched[m]].len() > 0
            &&& ds.exch.msg[from][sched[m]][0] == msg
        },
{
    let i = sched[m];
    assert(0 <= sched[m] < cfg.n && count(sched, sched[m], m) < gc::nevents::<TimelyP<T, S>>(logs[sched[m]]));
    let e = count(sched, i, m);
    lemma_count_nonneg(sched, i, m);
    if let Some(LAction::RecvUpd { from, seq, msg }) = ev_action(logs[i], e) {
        let ds = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m);
        assert(0 <= from < cfg.n);
        let e1 = choose|e1: int| 0 <= e1 < gc::nevents::<TimelyP<T, S>>(logs[from])
            && #[trigger] ev_action(logs[from], e1) == Some(LAction::<T>::SendUpd { msg })
            && sent_upds(logs[from], e1).len() == recvd_from(logs[i], from, e)
            && stamp[from][e1] < stamp[i][e];
        // the sending event ran before step m
        assert(count(sched, from, m) > e1);
        let r = recvd_from(logs[i], from, e);
        let sent = sent_upds(logs[from], count(sched, from, m));
        lemma_sent_at(logs[from], e1, count(sched, from, m), msg);
        assert(chan_ok(cfg, logs, sched, m, from, i));
        assert(ds.exch.msg[from][i] == sent.subrange(r, sent.len() as int));
    }
}

/// The step's counters: only the stepping worker's moves.
pub proof fn lemma_step_counts(sched: Seq<int>, m: int)
    requires 0 <= m < sched.len(),
    ensures
        count(sched, sched[m], m + 1) == count(sched, sched[m], m) + 1,
        forall|j: int| j != sched[m] ==> #[trigger] count(sched, j, m + 1) == count(sched, j, m),
{
}

/// An event that neither sends nor receives an update leaves the counts.
pub proof fn lemma_quiet_counts<T, S>(log: Seq<Entry<T, S>>, e: int)
    requires
        0 <= e,
        !(ev_action(log, e) matches Some(LAction::SendUpd { .. })),
        !(ev_action(log, e) matches Some(LAction::RecvUpd { .. })),
    ensures
        sent_upds(log, e + 1) == sent_upds(log, e),
        forall|j: int| #[trigger] recvd_from(log, j, e + 1) == recvd_from(log, j, e),
{
    assert forall|j: int| #[trigger] recvd_from(log, j, e + 1) == recvd_from(log, j, e) by {}
}

/// The queue `j -> q` after a step, from its state before, when the step left its counts and its
/// contents as they were.
pub proof fn lemma_chan_same<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, sched: Seq<int>, m: int, j: int, q: int)
    requires
        chan_ok(cfg, logs, sched, m, j, q),
        sent_upds(logs[j], count(sched, j, m + 1)) == sent_upds(logs[j], count(sched, j, m)),
        recvd_from(logs[q], j, count(sched, q, m + 1)) == recvd_from(logs[q], j, count(sched, q, m)),
        gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m + 1).exch.msg[j][q] == gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m).exch.msg[j][q],
    ensures chan_ok(cfg, logs, sched, m + 1, j, q),
{
}

/// A step that moves no progress queue and neither sends nor receives an update keeps the queues.
pub proof fn lemma_queues_quiet<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, sched: Seq<int>, m: int)
    requires
        logs.len() == cfg.n,
        0 <= m < sched.len(), 0 <= sched[m] < cfg.n,
        queues_ok(cfg, logs, sched, m),
        !(ev_action(logs[sched[m]], count(sched, sched[m], m)) matches Some(LAction::SendUpd { .. })),
        !(ev_action(logs[sched[m]], count(sched, sched[m], m)) matches Some(LAction::RecvUpd { .. })),
        gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m + 1).exch.msg == gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m).exch.msg,
    ensures queues_ok(cfg, logs, sched, m + 1),
{
    let p = sched[m];
    let e = count(sched, p, m);
    lemma_count_nonneg(sched, p, m);
    lemma_step_counts(sched, m);
    lemma_quiet_counts(logs[p], e);
    let ds = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m);
    let ds2 = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m + 1);
    assert forall|j: int| 0 <= j < cfg.n implies (#[trigger] ds2.exch.msg[j]).len() == cfg.n by {
        assert(ds.exch.msg[j] == ds2.exch.msg[j]);
    }
    assert forall|j: int, q: int| 0 <= j < cfg.n && 0 <= q < cfg.n implies #[trigger] chan_ok(cfg, logs, sched, m + 1, j, q) by {
        assert(chan_ok(cfg, logs, sched, m, j, q));
        if j == p { assert(count(sched, j, m + 1) == e + 1); }
        if q == p { assert(count(sched, q, m + 1) == e + 1); assert(recvd_from(logs[p], j, e + 1) == recvd_from(logs[p], j, e)); }
        lemma_chan_same(cfg, logs, sched, m, j, q);
    }
}

/// A send of an update appends it to every queue out of the sender.
pub proof fn lemma_queues_send<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, sched: Seq<int>, m: int, msg: ZMset<(int, T)>)
    requires
        logs.len() == cfg.n,
        0 <= m < sched.len(), 0 <= sched[m] < cfg.n,
        queues_ok(cfg, logs, sched, m),
        ev_action(logs[sched[m]], count(sched, sched[m], m)) == Some(LAction::<T>::SendUpd { msg }),
        gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m + 1).exch.msg ==
            gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m).exch.msg.update(sched[m],
                Seq::new(cfg.n as nat, |q: int| gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m).exch.msg[sched[m]][q].push(msg))),
    ensures queues_ok(cfg, logs, sched, m + 1),
{
    let p = sched[m];
    let e = count(sched, p, m);
    let n = cfg.n;
    lemma_count_nonneg(sched, p, m);
    lemma_step_counts(sched, m);
    let ds = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m);
    let ds2 = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m + 1);
    assert(sent_upds(logs[p], e + 1) == sent_upds(logs[p], e).push(msg));
    assert forall|j: int| #[trigger] recvd_from(logs[p], j, e + 1) == recvd_from(logs[p], j, e) by {}
    assert forall|j: int| 0 <= j < n implies (#[trigger] ds2.exch.msg[j]).len() == n by {}
    assert forall|j: int, q: int| 0 <= j < n && 0 <= q < n implies #[trigger] chan_ok(cfg, logs, sched, m + 1, j, q) by {
        assert(chan_ok(cfg, logs, sched, m, j, q));
        let r = recvd_from(logs[q], j, count(sched, q, m));
        assert(recvd_from(logs[q], j, count(sched, q, m + 1)) == r) by {
            if q == p { assert(count(sched, q, m + 1) == e + 1); }
        }
        if j == p {
            let s0 = sent_upds(logs[p], e);
            assert(count(sched, j, m + 1) == e + 1);
            assert(ds2.exch.msg[j][q] == ds.exch.msg[p][q].push(msg));
            assert(s0.push(msg).subrange(r, s0.len() + 1int) =~= s0.subrange(r, s0.len() as int).push(msg));
        } else {
            assert(count(sched, j, m + 1) == count(sched, j, m));
            lemma_chan_same(cfg, logs, sched, m, j, q);
        }
    }
}

/// A receive of an update from `from` pops the head of the queue `from -> p`.
pub proof fn lemma_queues_recv<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, sched: Seq<int>, m: int, from: int, seq: int, msg: ZMset<(int, T)>)
    requires
        logs.len() == cfg.n,
        0 <= m < sched.len(), 0 <= sched[m] < cfg.n, 0 <= from < cfg.n,
        queues_ok(cfg, logs, sched, m),
        ev_action(logs[sched[m]], count(sched, sched[m], m)) == Some(LAction::<T>::RecvUpd { from, seq, msg }),
        gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m).exch.msg[from][sched[m]].len() > 0,
        gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m + 1).exch.msg ==
            gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m).exch.msg.update(from,
                gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m).exch.msg[from].update(sched[m],
                    gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m).exch.msg[from][sched[m]].drop_first())),
    ensures queues_ok(cfg, logs, sched, m + 1),
{
    let p = sched[m];
    let e = count(sched, p, m);
    let n = cfg.n;
    lemma_count_nonneg(sched, p, m);
    lemma_step_counts(sched, m);
    let ds = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m);
    let ds2 = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m + 1);
    assert(sent_upds(logs[p], e + 1) == sent_upds(logs[p], e));
    assert(recvd_from(logs[p], from, e + 1) == recvd_from(logs[p], from, e) + 1);
    assert forall|j: int| j != from implies #[trigger] recvd_from(logs[p], j, e + 1) == recvd_from(logs[p], j, e) by {}
    assert forall|j: int| 0 <= j < n implies (#[trigger] ds2.exch.msg[j]).len() == n by {}
    assert forall|j: int, q: int| 0 <= j < n && 0 <= q < n implies #[trigger] chan_ok(cfg, logs, sched, m + 1, j, q) by {
        assert(chan_ok(cfg, logs, sched, m, j, q));
        assert(sent_upds(logs[j], count(sched, j, m + 1)) == sent_upds(logs[j], count(sched, j, m))) by {
            if j == p { assert(count(sched, j, m + 1) == e + 1); }
        }
        let sent = sent_upds(logs[j], count(sched, j, m));
        let r = recvd_from(logs[q], j, count(sched, q, m));
        if j == from && q == p {
            assert(count(sched, q, m + 1) == e + 1);
            assert(ds2.exch.msg[j][q] == ds.exch.msg[from][p].drop_first());
            assert(sent.subrange(r, sent.len() as int).drop_first() =~= sent.subrange(r + 1, sent.len() as int));
        } else if q == p {
            assert(count(sched, q, m + 1) == e + 1);
            assert(recvd_from(logs[p], j, e + 1) == recvd_from(logs[p], j, e));
            assert(ds2.exch.msg[j][q] == ds.exch.msg[j][q]);
            lemma_chan_same(cfg, logs, sched, m, j, q);
        } else {
            assert(count(sched, q, m + 1) == count(sched, q, m));
            assert(ds2.exch.msg[j][q] == ds.exch.msg[j][q]);
            lemma_chan_same(cfg, logs, sched, m, j, q);
        }
    }
}

/// One step of the run's schedule keeps the queues (and the receive it runs pops its update).
pub proof fn lemma_queues_step<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, stamp: Seq<Seq<int>>, sched: Seq<int>, m: int)
    requires
        sched_facts(cfg, logs, stamp, sched),
        0 <= m < sched.len(),
        queues_ok(cfg, logs, sched, m),
    ensures queues_ok(cfg, logs, sched, m + 1),
{
    let p = sched[m];
    assert(0 <= sched[m] < cfg.n && count(sched, sched[m], m) < gc::nevents::<TimelyP<T, S>>(logs[sched[m]]));
    let e = count(sched, p, m);
    lemma_count_nonneg(sched, p, m);
    let log = logs[p];
    let ds = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m);
    let ds2 = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, m + 1);
    lemma_recv_head(cfg, logs, stamp, sched, m);
    assert(ds2 == gc::dstep_env::<TimelyP<T, S>>(cfg, ds, p, log, e));
    if gc::ev_is_close::<TimelyP<T, S>>(log, e) {
        let a = gc::seg_label::<TimelyP<T, S>>(log, gc::segno::<TimelyP<T, S>>(log, e));
        assert(ev_action(log, e) == Some(a));
        let v1 = gc::seg_post_from::<TimelyP<T, S>>(crate::protocol::Timely::ghost_log_compose::init_c(cfg), log, gc::segno::<TimelyP<T, S>>(log, e));
        assert(ds2 == apply_action(cfg, ds, p, a, v1));
        match a {
            LAction::SendUpd { msg } => {
                lemma_queues_send(cfg, logs, sched, m, msg);
            }
            LAction::RecvUpd { from, seq, msg } => {
                lemma_queues_recv(cfg, logs, sched, m, from, seq, msg);
            }
            _ => {
                assert(ds2.exch.msg == ds.exch.msg);
                lemma_queues_quiet(cfg, logs, sched, m);
            }
        }
    } else {
        // an environment mark: no progress queue moves
        let mk = gc::ev_mark::<TimelyP<T, S>>(log, e);
        assert(ds2 == <TimelyP<T, S> as ComposeProtocolEnv>::estep(cfg, ds, p, mk));
        assert(ds2.exch.msg == ds.exch.msg);
        assert(ev_action(log, e) is None);
        lemma_queues_quiet(cfg, logs, sched, m);
    }
}

/// The queues hold at every point of the run's schedule.
pub proof fn lemma_queues<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, stamp: Seq<Seq<int>>, sched: Seq<int>, k: int)
    requires sched_facts(cfg, logs, stamp, sched), 0 <= k <= sched.len(),
    ensures queues_ok(cfg, logs, sched, k),
    decreases k,
{
    if k == 0 {
        let ds = gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, sched, 0);
        assert(ds == crate::protocol::Timely::ghost_log_compose::dinit_c(cfg));
        assert forall|j: int, q: int| 0 <= j < cfg.n && 0 <= q < cfg.n implies #[trigger] chan_ok(cfg, logs, sched, 0, j, q) by {
            assert(count(sched, j, 0) == 0 && count(sched, q, 0) == 0);
            assert(sent_upds(logs[j], 0).subrange(0, 0) =~= Seq::<ZMset<(int, T)>>::empty());
        }
    } else {
        lemma_queues(cfg, logs, stamp, sched, k - 1);
        lemma_queues_step(cfg, logs, stamp, sched, k - 1);
    }
}

// -------------------------------------------------------------------------------------------
// The theorem
// -------------------------------------------------------------------------------------------

/// THE RUN THEOREM AT TIMELY: certified worker logs of a run whose events are stamped (C1) and whose progress
/// channels meet `fifo_ok` (C2), run in the order their events began, meet `causal_t` as soon as the operators'
/// and the parent's contracts hold along that order (`iface_t`); the run is then a behavior of the Combined model,
/// frontier safety holds after every event, and every event of every worker runs once.
pub proof fn theorem_run_timely<T, S>(cfg: TCfg<T, S>, logs: Seq<Seq<Entry<T, S>>>, stamp: Seq<Seq<int>>)
    requires
        gc::certs_ok_env::<TimelyP<T, S>>(cfg, logs),
        forall|i: int| 0 <= i < cfg.n ==> gc::nsegs::<TimelyP<T, S>>(#[trigger] logs[i]) >= 1 && gc::seg_label::<TimelyP<T, S>>(logs[i], 0) == LAction::<T>::Propagate,
        stamps_ok(nev_seq(cfg, logs), stamp),
        fifo_ok(cfg, logs, stamp),
        iface_t(cfg, logs, run_sched_t(cfg, logs, stamp)),
    ensures
        gc::sched_ok_env::<TimelyP<T, S>>(cfg, logs, run_sched_t(cfg, logs, stamp)),
        causal_t(cfg, logs, run_sched_t(cfg, logs, stamp)),
        forall|i: int| 0 <= i < cfg.n ==> #[trigger] count(run_sched_t(cfg, logs, stamp), i, run_sched_t(cfg, logs, stamp).len() as int)
            == gc::nevents::<TimelyP<T, S>>(logs[i]),
        c_behavior_ext(cfg.g, cfg.e, gc::behavior_of_env::<TimelyP<T, S>>(cfg, logs, run_sched_t(cfg, logs, stamp))),
        forall|k: int| 0 <= k <= run_sched_t(cfg, logs, stamp).len() ==>
            safe_combined_ext(cfg.g, cfg.e, #[trigger] gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, run_sched_t(cfg, logs, stamp), k)),
{
    let ns = nev_seq(cfg, logs);
    let s = run_sched_t(cfg, logs, stamp);
    lemma_stamp_sched(ns, stamp);
    assert(logs.len() == cfg.n);
    assert forall|t: int| 0 <= t < s.len() implies
        0 <= #[trigger] s[t] < cfg.n && count(s, s[t], t) < gc::nevents::<TimelyP<T, S>>(logs[s[t]]) by {
        assert(0 <= s[t] < ns.len() && count(s, s[t], t) < ns[s[t]]);
    }
    assert(gc::sched_ok_env::<TimelyP<T, S>>(cfg, logs, s));
    assert forall|t: int, j: int, e1: int| #![trigger s[t], stamp[j][e1]]
        0 <= t < s.len() && 0 <= j < cfg.n && 0 <= e1 < gc::nevents::<TimelyP<T, S>>(logs[j])
        && stamp[j][e1] < stamp[s[t]][count(s, s[t], t)]
        implies count(s, j, t) > e1 by {
        assert(ns[j] == gc::nevents::<TimelyP<T, S>>(logs[j]));
    }
    assert(sched_facts(cfg, logs, stamp, s));
    assert forall|k: int| 0 <= k < s.len() implies
        admits_t(cfg, gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, s, k), #[trigger] s[k], logs[s[k]], count(s, s[k], k)) by {
        let i = s[k];
        let e = count(s, i, k);
        if let Some(LAction::RecvUpd { from, seq, msg }) = ev_action(logs[i], e) {
            lemma_queues(cfg, logs, stamp, s, k);
            lemma_recv_head(cfg, logs, stamp, s, k);
            assert(gc::ev_is_close::<TimelyP<T, S>>(logs[i], e));
            assert(gc::seg_label::<TimelyP<T, S>>(logs[i], gc::segno::<TimelyP<T, S>>(logs[i], e)) == LAction::<T>::RecvUpd { from, seq, msg });
            assert(action_admits_t(cfg, gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, s, k), i, LAction::<T>::RecvUpd { from, seq, msg }));
        }
    }
    assert(causal_t(cfg, logs, s));
    assert forall|i: int| 0 <= i < cfg.n implies #[trigger] count(s, i, s.len() as int) == gc::nevents::<TimelyP<T, S>>(logs[i]) by {
        assert(count(s, i, s.len() as int) == ns[i]);
    }
    theorem_compose_timely_t(cfg, logs, s);
    assert forall|k: int| 0 <= k <= s.len() implies safe_combined_ext(cfg.g, cfg.e, #[trigger] gc::ds_at_env::<TimelyP<T, S>>(cfg, logs, s, k)) by {
        theorem_compose_safety_t(cfg, logs, s, k);
    }
}

} // verus!
