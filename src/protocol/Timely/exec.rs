//! [A20-9] Timely's progress channels on the run model (docs/ghost-log/raftrs/roadmap.md §3 A20).
//!
//! `run.rs` (A18-6) derives the FIFO-head part of `causal_t` from a stamp per event and two trusted contracts:
//! C1 (`stamps_ok`: a worker's stamps do not decrease) and C2 (`fifo_ok`: the `r`-th update a worker receives
//! from `from` is the `r`-th update `from` sent, in an event with a smaller stamp). Here the stamps are the
//! start times of the worker's calls, as in `ghost_log_exec.rs`: a worker's run is the sequence of its calls,
//! its log is known at each call boundary and only grows, and an event's stamp is the start of the call that
//! recorded it. Then:
//! - C1 is a consequence of P1 (one call at a time), not a premise;
//! - C2 is stated over the calls (`net_fifo`): the sending call had returned before the receiving call began.
//!   That is P2 and P3 for a FIFO channel (the channel delivers `from`'s updates in the order they were handed
//!   out, each after the call that handed it out returned), and `fifo_ok` follows.
//!
//! Timely's network is not grow-only (an update is taken once, from the head), so `ghost_log_exec`'s
//! `theorem_exec_run_ok` does not apply; this module is its FIFO counterpart and reuses its search over the
//! boundary lengths (`reach_from`). The worker keeps no record of the updates it hands out or is handed, so
//! both are read off the log, as `run.rs` does (`sent_upds`, `recvd_from`).
//!
//! What a step of the port ensures is `wf` and `old(self).log_of().is_prefix_of(self.log_of())`
//! (`ports/timely/progress/subgraph.rs`), which is `wrun_ok`'s growth clause. `iface_t` (the operators' and
//! the parent's contracts along the schedule) stays a premise, as in `run.rs`.

use vstd::prelude::*;
use crate::protocol::Timely::worker::LAction;
use crate::protocol::Timely::ghost_log::{TimelyP, Entry};
use crate::protocol::Timely::ghost_log_compose::{TCfg, causal_t};
use crate::protocol::Timely::combined_ext::{c_behavior_ext, safe_combined_ext};
use crate::protocol::Timely::run::{ev_action, sent_upds, recvd_from, nev_seq, run_sched_t, fifo_ok, iface_t, theorem_run_timely};
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::count;
use crate::protocol::ghost_log_run::stamps_ok;
use crate::protocol::ghost_log_exec::{reach_from, lemma_reach};

verus! {

/// One worker's run, call by call. Boundary `c` is before call `c`; boundary `c + 1` after it.
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(S)]
pub struct WRun<T, S> {
    /// The ghost log at each boundary.
    pub logs: Seq<Seq<Entry<T, S>>>,
    /// The real time at which call `c` began.
    pub ts: Seq<int>,
    /// The real time at which call `c` returned.
    pub te: Seq<int>,
}

pub open spec fn wcalls<T, S>(r: WRun<T, S>) -> int { r.ts.len() as int }

/// The log after the last call.
pub open spec fn wfinal<T, S>(r: WRun<T, S>) -> Seq<Entry<T, S>> { r.logs[wcalls(r)] }

pub open spec fn wfinals<T, S>(runs: Seq<WRun<T, S>>) -> Seq<Seq<Entry<T, S>>> {
    Seq::new(runs.len(), |i: int| wfinal(runs[i]))
}

/// What a worker's verified code guarantees over its run (every call only extends the log) and P1 (its calls do
/// not overlap).
pub open spec fn wrun_ok<T, S>(r: WRun<T, S>) -> bool {
    &&& r.te.len() == r.ts.len()
    &&& r.logs.len() == r.ts.len() + 1
    &&& forall|c: int| 0 <= c < wcalls(r) ==> (#[trigger] r.logs[c]).is_prefix_of(r.logs[c + 1])
    &&& forall|c: int| 0 <= c < wcalls(r) ==> #[trigger] r.ts[c] <= r.te[c] && (c + 1 < wcalls(r) ==> r.te[c] <= r.ts[c + 1])
}

pub open spec fn wlens<T, S>(r: WRun<T, S>) -> Seq<int> {
    Seq::new(r.logs.len(), |c: int| r.logs[c].len() as int)
}

/// The call that recorded event `e` of the final log.
pub open spec fn ev_call<T, S>(r: WRun<T, S>, e: int) -> int {
    reach_from(wlens(r), gc::ev_pos::<TimelyP<T, S>>(wfinal(r), e), 0)
}

/// Event `e`'s stamp: the start of the call that recorded it.
pub open spec fn wstamp<T, S>(r: WRun<T, S>) -> Seq<int> {
    Seq::new(gc::nevents::<TimelyP<T, S>>(wfinal(r)) as nat, |e: int| r.ts[ev_call(r, e)])
}

pub open spec fn wstamps<T, S>(runs: Seq<WRun<T, S>>) -> Seq<Seq<int>> {
    Seq::new(runs.len(), |i: int| wstamp(runs[i]))
}

/// P2 and P3 for the progress channels: the `r`-th update worker `i` receives from `from` is the `r`-th update
/// `from` sent, and the call of `from` that recorded the sending had returned before the receiving call began.
pub open spec fn net_fifo<T, S>(cfg: TCfg<T, S>, runs: Seq<WRun<T, S>>) -> bool {
    forall|i: int, e: int| 0 <= i < cfg.n && 0 <= e < gc::nevents::<TimelyP<T, S>>(wfinal(runs[i])) ==>
        ((#[trigger] ev_action(wfinal(runs[i]), e)) matches Some(LAction::RecvUpd { from, seq, msg }) ==> {
            &&& 0 <= from < cfg.n
            &&& exists|e1: int| 0 <= e1 < gc::nevents::<TimelyP<T, S>>(wfinal(runs[from]))
                    && #[trigger] ev_action(wfinal(runs[from]), e1) == Some(LAction::<T>::SendUpd { msg })
                    && sent_upds(wfinal(runs[from]), e1).len() == recvd_from(wfinal(runs[i]), from, e)
                    && wcalls(runs[from]) >= 1
                    && runs[from].te[ev_call(runs[from], e1)] < runs[i].ts[ev_call(runs[i], e)]
        })
}

/// P1 makes the start times of a worker's calls non-decreasing.
pub proof fn lemma_wts_mono<T, S>(r: WRun<T, S>, c1: int, c2: int)
    requires wrun_ok(r), 0 <= c1 <= c2 < wcalls(r),
    ensures r.ts[c1] <= r.ts[c2],
    decreases c2 - c1,
{
    if c1 < c2 {
        lemma_wts_mono(r, c1, c2 - 1);
        assert(r.ts[c2 - 1] <= r.te[c2 - 1]);
    }
}

/// The call that recorded an event ran, and calls follow the events' order.
pub proof fn lemma_ev_call<T, S>(r: WRun<T, S>, e1: int, e2: int)
    requires wrun_ok(r), wcalls(r) >= 1, 0 <= e1 <= e2 < gc::nevents::<TimelyP<T, S>>(wfinal(r)),
    ensures 0 <= ev_call(r, e1) <= ev_call(r, e2) < wcalls(r),
{
    let l = wfinal(r);
    let lens = wlens(r);
    let p1 = gc::ev_pos::<TimelyP<T, S>>(l, e1);
    let p2 = gc::ev_pos::<TimelyP<T, S>>(l, e2);
    gc::lemma_ev_bounds::<TimelyP<T, S>>(l, e1);
    gc::lemma_ev_bounds::<TimelyP<T, S>>(l, e2);
    if e1 < e2 { gc::lemma_events_increasing::<TimelyP<T, S>>(l, e1, e2); }
    lemma_reach(lens, p1, 0);
    lemma_reach(lens, p2, 0);
    assert(lens[lens.len() - 1] == l.len());
    let c2 = reach_from(lens, p2, 0);
    assert(p1 < lens[c2 + 1]);
}

/// C1: the calls' start times stamp a worker's events in order.
pub proof fn lemma_wstamp_mono<T, S>(r: WRun<T, S>, e1: int, e2: int)
    requires wrun_ok(r), 0 <= e1 <= e2 < gc::nevents::<TimelyP<T, S>>(wfinal(r)),
    ensures wstamp(r)[e1] <= wstamp(r)[e2],
{
    if wcalls(r) >= 1 {
        lemma_ev_call(r, e1, e2);
        lemma_wts_mono(r, ev_call(r, e1), ev_call(r, e2));
    } else {
        assert(ev_call(r, e1) == 0 && ev_call(r, e2) == 0);
    }
}

/// [A20-9] THE RUN MODEL AT TIMELY: certified worker logs of a run in which every worker's calls only extend its
/// log and do not overlap (P1), and whose progress channels deliver in order what returned calls handed out
/// (`net_fifo`), run in the order their calls began, meet `causal_t` as soon as the operators' and the parent's
/// contracts hold along that order (`iface_t`); the run is then a behavior of the Combined model and frontier
/// safety holds after every event. Neither `stamps_ok` nor `fifo_ok` is a premise.
pub proof fn theorem_exec_timely<T, S>(cfg: TCfg<T, S>, runs: Seq<WRun<T, S>>)
    requires
        runs.len() == cfg.n,
        forall|i: int| 0 <= i < cfg.n ==> wrun_ok(#[trigger] runs[i]),
        gc::certs_ok_env::<TimelyP<T, S>>(cfg, wfinals(runs)),
        forall|i: int| 0 <= i < cfg.n ==> gc::nsegs::<TimelyP<T, S>>(#[trigger] wfinals(runs)[i]) >= 1
            && gc::seg_label::<TimelyP<T, S>>(wfinals(runs)[i], 0) == LAction::<T>::Propagate,
        net_fifo(cfg, runs),
        iface_t(cfg, wfinals(runs), run_sched_t(cfg, wfinals(runs), wstamps(runs))),
    ensures
        gc::sched_ok_env::<TimelyP<T, S>>(cfg, wfinals(runs), run_sched_t(cfg, wfinals(runs), wstamps(runs))),
        causal_t(cfg, wfinals(runs), run_sched_t(cfg, wfinals(runs), wstamps(runs))),
        forall|i: int| 0 <= i < cfg.n ==> #[trigger] count(run_sched_t(cfg, wfinals(runs), wstamps(runs)), i,
            run_sched_t(cfg, wfinals(runs), wstamps(runs)).len() as int) == gc::nevents::<TimelyP<T, S>>(wfinals(runs)[i]),
        c_behavior_ext(cfg.g, cfg.e, gc::behavior_of_env::<TimelyP<T, S>>(cfg, wfinals(runs), run_sched_t(cfg, wfinals(runs), wstamps(runs)))),
        forall|k: int| 0 <= k <= run_sched_t(cfg, wfinals(runs), wstamps(runs)).len() ==>
            safe_combined_ext(cfg.g, cfg.e, #[trigger] gc::ds_at_env::<TimelyP<T, S>>(cfg, wfinals(runs), run_sched_t(cfg, wfinals(runs), wstamps(runs)), k)),
{
    let logs = wfinals(runs);
    let stamp = wstamps(runs);
    let ns = nev_seq(cfg, logs);
    // C1
    assert forall|i: int| 0 <= i < ns.len() implies 0 <= #[trigger] ns[i] && stamp[i].len() == ns[i] by {
        assert(logs[i] == wfinal(runs[i]));
    }
    assert forall|i: int, k1: int, k2: int| #![trigger stamp[i][k1], stamp[i][k2]]
        0 <= i < ns.len() && 0 <= k1 <= k2 < ns[i] implies stamp[i][k1] <= stamp[i][k2] by {
        assert(logs[i] == wfinal(runs[i]));
        assert(wrun_ok(runs[i]));
        lemma_wstamp_mono(runs[i], k1, k2);
    }
    assert(stamps_ok(ns, stamp));
    // C2
    assert forall|i: int, e: int| 0 <= i < cfg.n && 0 <= e < gc::nevents::<TimelyP<T, S>>(logs[i]) implies
        ((#[trigger] ev_action(logs[i], e)) matches Some(LAction::RecvUpd { from, seq, msg }) ==> {
            &&& 0 <= from < cfg.n
            &&& exists|e1: int| 0 <= e1 < gc::nevents::<TimelyP<T, S>>(logs[from])
                    && #[trigger] ev_action(logs[from], e1) == Some(LAction::<T>::SendUpd { msg })
                    && sent_upds(logs[from], e1).len() == recvd_from(logs[i], from, e)
                    && stamp[from][e1] < stamp[i][e]
        }) by {
        assert(logs[i] == wfinal(runs[i]));
        if let Some(LAction::RecvUpd { from, seq, msg }) = ev_action(logs[i], e) {
            assert(ev_action(wfinal(runs[i]), e) == Some(LAction::<T>::RecvUpd { from, seq, msg }));
            let rf = runs[from];
            assert(logs[from] == wfinal(rf));
            let e1 = choose|e1: int| 0 <= e1 < gc::nevents::<TimelyP<T, S>>(wfinal(rf))
                && #[trigger] ev_action(wfinal(rf), e1) == Some(LAction::<T>::SendUpd { msg })
                && sent_upds(wfinal(rf), e1).len() == recvd_from(wfinal(runs[i]), from, e)
                && wcalls(rf) >= 1
                && rf.te[ev_call(rf, e1)] < runs[i].ts[ev_call(runs[i], e)];
            assert(wrun_ok(rf));
            lemma_ev_call(rf, e1, e1);
            assert(rf.ts[ev_call(rf, e1)] <= rf.te[ev_call(rf, e1)]);
            assert(stamp[from][e1] == rf.ts[ev_call(rf, e1)]);
            assert(stamp[i][e] == runs[i].ts[ev_call(runs[i], e)]);
        }
    }
    assert(fifo_ok(cfg, logs, stamp));
    theorem_run_timely(cfg, logs, stamp);
}

} // verus!
