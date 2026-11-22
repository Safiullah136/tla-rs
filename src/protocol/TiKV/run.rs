//! [TIO-5] The run theorem's spec-level core (docs/ghost-log/tikv/coupling.md §4.43). A store action's evidence names
//! facts of the world outside the store (`Ev`); the composition admits the action when those facts hold in the composed
//! state (`compose::ev_ok`). For the facts of the first slice (the classic commit path) the run theorem's argument is
//! one shape: each fact was made by an earlier segment and nothing in the run undoes it. This module states the facts,
//! what the slice's labels claim of them, and that the spec's steps keep them.
use vstd::prelude::*;
use super::model::*;
use super::safety::step_monotone;
use super::ghost_log::*;
use super::compose::*;
use crate::protocol::ghost_log_core::replay_from;
use crate::protocol::ghost_log_compose as gc;
use crate::protocol::ghost_log_compose::ComposeProtocol;
use crate::protocol::ghost_log_run::{nseg_seq, stamp_sched, stamps_ok, lemma_stamp_sched};

verus! {

/// [TIO-5] A fact outside the acting store that a label's evidence claims, of the kinds the first slice reads: the
/// transaction began, a snapshot timestamp was taken, a commit timestamp was issued for the transaction, the primary
/// authorized the transaction's commit at a timestamp, a timestamp is above the safe point.
pub enum Fact {
    Begun(int),
    Snap(int),
    Ticket(int, int),
    Commit(int, int),
    AboveSp(int),
}

/// [TIO-5] The fact holds in the spec's state.
pub open spec fn holds(s: State, f: Fact) -> bool {
    match f {
        Fact::Begun(t) => s.lower.dom().contains(t),
        Fact::Snap(ts) => s.snapshots.contains(ts),
        Fact::Ticket(t, ts) => s.tickets.dom().contains(t) && s.tickets[t] == ts,
        Fact::Commit(t, c) => s.commit_auth.dom().contains(t) && s.commit_auth[t] == c,
        Fact::AboveSp(t) => t > s.safe_point,
    }
}

/// [TIO-5] The only steps that can undo a fact of the slice: another ticket or an async decision for the transaction
/// (a ticket), an advance of the safe point (above it). The run theorem's run conditions exclude them where it matters.
pub open spec fn undoes(a: Action, f: Fact) -> bool {
    match f {
        Fact::Ticket(t, _) => (a matches Action::IssueCommit { txn, .. } && txn == t)
            || (a matches Action::DecideAsync { txn, .. } && txn == t),
        Fact::AboveSp(_) => a is AdvanceSafePoint,
        _ => false,
    }
}

/// [TIO-5] A spec step keeps every fact it does not undo: the transactions begun and the snapshots only grow, a commit
/// authority is the transaction's commit (`authority_sound`), which never changes (`step_monotone`).
pub proof fn lemma_step_keeps_fact(c: Config, s: State, a: Action, f: Fact)
    requires config_ok(c), inv(c, s), enabled(c, s, a), holds(s, f), !undoes(a, f),
    ensures holds(apply(c, s, a), f),
{
    step_monotone(c, s, a);
    let n = apply(c, s, a);
    match f {
        Fact::Commit(t, v) => {
            assert(s.commits.dom().contains(t) && s.commits[t] == v);
            assert(n.commits.dom().contains(t) && n.commits[t] == v);
        },
        _ => {},
    }
}

/// [TIO-5] The labels of the first slice: the classic commit path's store actions, with no evidence of the other kinds.
pub open spec fn slice_label(l: TLabel) -> bool {
    match l.action {
        Action::Prewrite { .. } => !l.ev.decided_against,
        Action::CommitPrimary { .. } => true,
        Action::ResolveCommit { .. } => true,
        Action::ObserveStatus { .. } => true,
        Action::ReadKey { .. } => true,
        _ => false,
    }
}

/// [TIO-5] The facts a slice label's evidence claims.
pub open spec fn claimed(l: TLabel, f: Fact) -> bool {
    match l.action {
        Action::Prewrite { txn: t, .. } => (l.ev.begun && f == Fact::Begun(t)) || (l.ev.above_sp && f == Fact::AboveSp(t)),
        Action::CommitPrimary { txn: t } => (l.ev.begun && f == Fact::Begun(t))
            || (l.ev.ticket is Some && f == Fact::Ticket(t, l.ev.ticket->Some_0)),
        Action::ResolveCommit { txn: t, .. } => l.ev.commit is Some && f == Fact::Commit(t, l.ev.commit->Some_0),
        Action::ObserveStatus { txn: t } => l.ev.begun && f == Fact::Begun(t),
        Action::ReadKey { read: r } => (l.ev.snapshot && f == Fact::Snap(r.ts)) || (l.ev.above_sp && f == Fact::AboveSp(r.ts)),
        _ => false,
    }
}

/// [TIO-5] A slice label is admitted wherever the facts it claims hold.
pub proof fn lemma_ev_ok_of_claims(cfg: TCfg, g: State, l: TLabel)
    requires slice_label(l), forall|f: Fact| #[trigger] claimed(l, f) ==> holds(g, f),
    ensures ev_ok(cfg, g, l),
{
    match l.action {
        Action::Prewrite { txn: t, .. } => {
            assert(claimed(l, Fact::Begun(t)) ==> holds(g, Fact::Begun(t)));
            assert(claimed(l, Fact::AboveSp(t)) ==> holds(g, Fact::AboveSp(t)));
        },
        Action::CommitPrimary { txn: t } => {
            assert(claimed(l, Fact::Begun(t)) ==> holds(g, Fact::Begun(t)));
            if l.ev.ticket is Some {
                assert(claimed(l, Fact::Ticket(t, l.ev.ticket->Some_0)));
            }
        },
        Action::ResolveCommit { txn: t, .. } => {
            if l.ev.commit is Some {
                assert(claimed(l, Fact::Commit(t, l.ev.commit->Some_0)));
            }
        },
        Action::ObserveStatus { txn: t } => {
            assert(claimed(l, Fact::Begun(t)) ==> holds(g, Fact::Begun(t)));
        },
        Action::ReadKey { read: r } => {
            assert(claimed(l, Fact::Snap(r.ts)) ==> holds(g, Fact::Snap(r.ts)));
            assert(claimed(l, Fact::AboveSp(r.ts)) ==> holds(g, Fact::AboveSp(r.ts)));
        },
        _ => {},
    }
}

// ---------------------------------------------------------------------------------------------------
// Who holds a fact, and from the holder to the composed state
// ---------------------------------------------------------------------------------------------------

/// [TIO-5] The node whose projection holds the fact: the environment for the timestamps (begun, snapshots, tickets,
/// the safe point), the transaction's primary store for its commit authority.
pub open spec fn holder(cfg: TCfg, f: Fact) -> int {
    match f {
        Fact::Commit(t, _) => primary_home(cfg, t),
        _ => cfg.n,
    }
}

/// [TIO-5] The fact, in its holder's projection.
pub open spec fn node_holds(p: Proj, f: Fact) -> bool {
    match f {
        Fact::Begun(t) => p.initial_floor.dom().contains(t),
        Fact::Snap(ts) => p.snapshots.contains(ts),
        Fact::Ticket(t, ts) => p.tickets.dom().contains(t) && p.tickets[t] == ts,
        Fact::Commit(t, c) => p.commit_auth.dom().contains(t) && p.commit_auth[t] == c,
        Fact::AboveSp(t) => t > p.safe_point,
    }
}

/// [TIO-5] A fact its holder holds is a fact of the composed state (with no async decision standing, the tickets are
/// the environment's).
pub proof fn lemma_holds_of_node(cfg: TCfg, ds: DState, f: Fact)
    requires
        stores_ok(cfg, ds), 0 <= holder(cfg, f) <= cfg.n, f is Commit ==> holder(cfg, f) < cfg.n,
        node_holds(node_at(ds, holder(cfg, f)), f),
        global(cfg, ds).async_decided == Set::<int>::empty(),
    ensures holds(global(cfg, ds), f),
{
    lemma_global_chars(cfg, ds);
    let g = global(cfg, ds);
    match f {
        Fact::Begun(t) => {
            assert(node_at(ds, cfg.n) == ds.env);
            assert(g.lower.dom() == ds.env.initial_floor.dom());
        },
        Fact::Snap(ts) => { assert(node_at(ds, cfg.n) == ds.env); },
        Fact::Ticket(t, ts) => {
            assert(node_at(ds, cfg.n) == ds.env);
            assert(!g.async_decided.contains(t));
            assert(!gdecided(cfg, ds).dom().contains(t));
            assert(g.tickets.dom().contains(t));
        },
        Fact::Commit(t, c) => {
            assert(node_at(ds, primary_home(cfg, t)) == ds.stores[primary_home(cfg, t)]);
            assert(g.commit_auth.dom().contains(t));
        },
        Fact::AboveSp(t) => { assert(node_at(ds, cfg.n) == ds.env); },
    }
}

// ---------------------------------------------------------------------------------------------------
// The run: the slice's conditions, the evidence made earlier, the environment's admission
// ---------------------------------------------------------------------------------------------------

/// [TIO-5] An environment segment of the slice: no safe-point advance, no async decision, and a commit timestamp
/// issued for a transaction that has none yet (the environment contract `env_grows`: a ticket is set once).
pub open spec fn env_slice(log: Seq<Entry>, k: int) -> bool {
    let a = gc::seg_label::<TikvP>(log, k).action;
    &&& !(a is AdvanceSafePoint)
    &&& !(a is DecideAsync)
    &&& (a matches Action::IssueCommit { txn, .. } ==> !gc::seg_pre_from::<TikvP>(proj_init(), log, k).tickets.dom().contains(txn))
}

/// [TIO-5] The first slice's runs: every store segment a slice label, every environment segment of the slice.
pub open spec fn slice_run(cfg: TCfg, logs: Seq<Seq<Entry>>) -> bool {
    &&& forall|i: int, k: int| 0 <= i < cfg.n && 0 <= k < gc::nsegs::<TikvP>(logs[i]) ==>
        slice_label(#[trigger] gc::seg_label::<TikvP>(logs[i], k))
    &&& forall|k: int| 0 <= k < gc::nsegs::<TikvP>(logs[cfg.n]) ==> #[trigger] env_slice(logs[cfg.n], k)
}

/// [TIO-5] Node `j`'s segment `e1` made the fact: `j` holds it, and its projection after the segment has it.
pub open spec fn made(cfg: TCfg, logs: Seq<Seq<Entry>>, j: int, e1: int, f: Fact) -> bool {
    &&& j == holder(cfg, f)
    &&& 0 <= j <= cfg.n
    &&& (f is Commit ==> j < cfg.n)
    &&& 0 <= e1 < gc::nsegs::<TikvP>(logs[j])
    &&& node_holds(gc::seg_post_from::<TikvP>(proj_init(), logs[j], e1), f)
}

/// [TIO-5] THE PREMISE the run model discharges: every fact a store segment's evidence claims was made by a segment
/// stamped before it (or is a timestamp above the initial safe point, which the slice never advances).
pub open spec fn evidence_earlier(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>) -> bool {
    forall|i: int, k: int, f: Fact| 0 <= i < cfg.n && 0 <= k < gc::nsegs::<TikvP>(logs[i])
        && #[trigger] claimed(gc::seg_label::<TikvP>(logs[i], k), f) ==>
        (f matches Fact::AboveSp(t) && t > 0)
        || exists|j: int, e1: int| #[trigger] made(cfg, logs, j, e1, f) && stamp[j][e1] < stamp[i][k]
}

/// [TIO-5] The environment contract on the run: every environment segment is admitted where the stamps place it (its
/// claims at its own moment: `issue_premises` and the like, host-contract.md §4).
pub open spec fn env_admitted(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>) -> bool {
    forall|k: int| 0 <= k < sched.len() && #[trigger] sched[k] == cfg.n ==>
        TikvP::admits(cfg, gc::ds_at::<TikvP>(cfg, logs, sched, k), cfg.n, logs[cfg.n], gc::count(sched, cfg.n, k))
}

// ---------------------------------------------------------------------------------------------------
// The induction along the stamps' schedule
// ---------------------------------------------------------------------------------------------------

/// [TIO-5] What holds after the first `k` steps of the schedule: the fold's invariant, no async decision, the safe point
/// at its start, every fact made by a segment already run, and every step so far admitted.
pub open spec fn prefix_ok(cfg: TCfg, logs: Seq<Seq<Entry>>, sched: Seq<int>, k: int) -> bool {
    let ds = gc::ds_at::<TikvP>(cfg, logs, sched, k);
    &&& gc::ds_props::<TikvP>(cfg, logs, sched, k, ds)
    &&& global(cfg, ds).async_decided == Set::<int>::empty()
    &&& global(cfg, ds).safe_point == 0
    &&& forall|j: int, e1: int, f: Fact| 0 <= j <= cfg.n && e1 < gc::count(sched, j, k) && #[trigger] made(cfg, logs, j, e1, f)
        ==> holds(global(cfg, ds), f)
    &&& forall|p: int| 0 <= p < k ==> #[trigger] TikvP::admits(cfg, gc::ds_at::<TikvP>(cfg, logs, sched, p), sched[p],
        logs[sched[p]], gc::count(sched, sched[p], p))
}

/// [TIO-5] The run theorem's premises, at the stamps' schedule.
pub open spec fn run_premises(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>) -> bool {
    &&& tcfg_ok(cfg)
    &&& gc::certs_ok::<TikvP>(cfg, logs)
    &&& stamps_ok(nseg_seq::<TikvP>(cfg, logs), stamp)
    &&& slice_run(cfg, logs)
    &&& evidence_earlier(cfg, logs, stamp)
    &&& env_admitted(cfg, logs, stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp))
}

/// [TIO-5] The step at `k` is admitted: an environment segment by its contract; a store segment because every fact it
/// claims was made by a segment stamped before it, which has run, so the fact holds (`prefix_ok`).
#[verifier::spinoff_prover]
pub proof fn lemma_admits_at(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, k: int)
    requires
        run_premises(cfg, logs, stamp),
        prefix_ok(cfg, logs, stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp), k),
        0 <= k < stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp).len(),
    ensures ({
        let sched = stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp);
        TikvP::admits(cfg, gc::ds_at::<TikvP>(cfg, logs, sched, k), sched[k], logs[sched[k]], gc::count(sched, sched[k], k))
    }),
{
    let ns = nseg_seq::<TikvP>(cfg, logs);
    let sched = stamp_sched(ns, stamp);
    lemma_stamp_sched(ns, stamp);
    let i = sched[k];
    let seg = gc::count(sched, i, k);
    gc::lemma_count_nonneg(sched, i, k);
    assert(0 <= i < cfg.n + 1 && seg < ns[i]);
    let ds = gc::ds_at::<TikvP>(cfg, logs, sched, k);
    let g = global(cfg, ds);
    let label = gc::seg_label::<TikvP>(logs[i], seg);
    if i < cfg.n {
        assert(slice_label(label));
        assert forall|f: Fact| #[trigger] claimed(label, f) implies holds(g, f) by {
            if !(f matches Fact::AboveSp(t) && t > 0) {
                let (j, e1) = choose|j: int, e1: int| #[trigger] made(cfg, logs, j, e1, f) && stamp[j][e1] < stamp[i][seg];
                assert(stamp[j][e1] < stamp[sched[k]][gc::count(sched, sched[k], k)]);
                assert(gc::count(sched, j, k) > e1);
            }
        }
        lemma_ev_ok_of_claims(cfg, g, label);
    }
}

/// [TIO-5] The step at `k` is its segment's action on the composed state, an action of the slice.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)] // [TIO-5] the composition lemma's context (the partition, the spec invariant, the local certificate)
pub proof fn lemma_step_action(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, k: int)
    requires
        run_premises(cfg, logs, stamp),
        prefix_ok(cfg, logs, stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp), k),
        0 <= k < stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp).len(),
    ensures ({
        let sched = stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp);
        let i = sched[k];
        let seg = gc::count(sched, i, k);
        let ds = gc::ds_at::<TikvP>(cfg, logs, sched, k);
        let ds_ = gc::ds_at::<TikvP>(cfg, logs, sched, k + 1);
        let a = gc::seg_label::<TikvP>(logs[i], seg).action;
        &&& 0 <= i < cfg.n + 1 && 0 <= seg < gc::nsegs::<TikvP>(logs[i])
        &&& gc::ds_props::<TikvP>(cfg, logs, sched, k + 1, ds_)
        &&& enabled(cfg.c, global(cfg, ds), a)
        &&& global(cfg, ds_) == apply(cfg.c, global(cfg, ds), a)
        &&& node_at(ds_, i) == gc::seg_post_from::<TikvP>(proj_init(), logs[i], seg)
        &&& !(a is AdvanceSafePoint) && !(a is DecideAsync)
        &&& (a matches Action::IssueCommit { txn, .. } ==> i == cfg.n && !ds.env.tickets.dom().contains(txn))
    }),
{
    let ns = nseg_seq::<TikvP>(cfg, logs);
    let sched = stamp_sched(ns, stamp);
    lemma_stamp_sched(ns, stamp);
    let i = sched[k];
    let seg = gc::count(sched, i, k);
    gc::lemma_count_nonneg(sched, i, k);
    assert(0 <= i < cfg.n + 1 && seg < ns[i]);
    let log = logs[i];
    let ds = gc::ds_at::<TikvP>(cfg, logs, sched, k);
    let label = gc::seg_label::<TikvP>(log, seg);
    assert(gc::sched_ok::<TikvP>(cfg, logs, sched));
    lemma_admits_at(cfg, logs, stamp, k);
    gc::lemma_ds_step_at::<TikvP>(cfg, logs, sched, k);
    let ds_ = gc::ds_at::<TikvP>(cfg, logs, sched, k + 1);
    assert(ds_ == TikvP::dstep(cfg, ds, i, log, seg));
    gc::lemma_seg_facts::<TikvP>(proj_init(), log, (cfg, i), seg);
    let pre = gc::seg_pre_from::<TikvP>(proj_init(), log, seg);
    let post = gc::seg_post_from::<TikvP>(proj_init(), log, seg);
    assert(gc::ds_props::<TikvP>(cfg, logs, sched, k, ds));
    assert(TikvP::node_of(ds, i) == replay_from::<TikvP>(TikvP::init_of(cfg, i), log.take(gc::seg_lo::<TikvP>(log, seg))));
    assert(node_at(ds, i) == pre);
    assert(local_cert(cfg, i, pre, post, label));
    lemma_compose_action(cfg, ds, i, label, post);
    if i == cfg.n {
        assert(env_slice(logs[cfg.n], seg));
        assert(node_at(ds, cfg.n) == ds.env);
    } else {
        assert(slice_label(label));
    }
}

/// [TIO-5] One step of the induction.
pub proof fn lemma_prefix_step(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, k: int)
    requires
        run_premises(cfg, logs, stamp),
        prefix_ok(cfg, logs, stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp), k),
        0 <= k < stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp).len(),
    ensures prefix_ok(cfg, logs, stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp), k + 1),
{
    let ns = nseg_seq::<TikvP>(cfg, logs);
    let sched = stamp_sched(ns, stamp);
    let i = sched[k];
    let seg = gc::count(sched, i, k);
    let ds = gc::ds_at::<TikvP>(cfg, logs, sched, k);
    let ds_ = gc::ds_at::<TikvP>(cfg, logs, sched, k + 1);
    let g = global(cfg, ds);
    let g_ = global(cfg, ds_);
    let a = gc::seg_label::<TikvP>(logs[i], seg).action;
    lemma_admits_at(cfg, logs, stamp, k);
    lemma_step_action(cfg, logs, stamp, k);
    assert(g_.async_decided == g.async_decided);
    assert(g_.safe_point == g.safe_point);
    lemma_global_chars(cfg, ds);
    assert(gc::ds_props::<TikvP>(cfg, logs, sched, k, ds));
    assert forall|j: int, e1: int, f: Fact| 0 <= j <= cfg.n && e1 < gc::count(sched, j, k + 1) && #[trigger] made(cfg, logs, j, e1, f)
        implies holds(g_, f) by {
        if e1 < gc::count(sched, j, k) {
            assert(holds(g, f));
            assert(!undoes(a, f)) by {
                if let Fact::Ticket(t, ts) = f {
                    if let Action::IssueCommit { txn, .. } = a {
                        if txn == t {
                            assert(!g.async_decided.contains(t));
                            assert(ds.env.tickets.dom().contains(t));
                        }
                    }
                }
            }
            lemma_step_keeps_fact(cfg.c, g, a, f);
        } else {
            assert(j == i && e1 == seg);
            lemma_holds_of_node(cfg, ds_, f);
        }
    }
    assert forall|p: int| 0 <= p < k + 1 implies #[trigger] TikvP::admits(cfg, gc::ds_at::<TikvP>(cfg, logs, sched, p), sched[p],
        logs[sched[p]], gc::count(sched, sched[p], p)) by {}
}

/// [TIO-5] The induction: every prefix of the stamps' schedule.
pub proof fn lemma_prefix(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>, k: int)
    requires run_premises(cfg, logs, stamp), 0 <= k <= stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp).len(),
    ensures prefix_ok(cfg, logs, stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp), k),
    decreases k,
{
    let sched = stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp);
    if k == 0 {
        gc::lemma_ds_init_props::<TikvP>(cfg, logs, sched);
        lemma_global_init(cfg);
        assert(global(cfg, gc::ds_at::<TikvP>(cfg, logs, sched, 0)) == initial());
    } else {
        lemma_prefix(cfg, logs, stamp, k - 1);
        lemma_prefix_step(cfg, logs, stamp, k - 1);
    }
}

/// [TIO-5] THE RUN THEOREM'S CORE (first slice): the nodes' real logs, ordered by the stamps of the calls that recorded
/// them, form a composed run of the spec, provided every store segment's evidence was made by a segment stamped before
/// it and the environment's segments are admitted where they fall. The ensures are `composed`'s parts.
pub proof fn theorem_stamp_causal(cfg: TCfg, logs: Seq<Seq<Entry>>, stamp: Seq<Seq<int>>) -> (sched: Seq<int>)
    requires run_premises(cfg, logs, stamp),
    ensures
        sched == stamp_sched(nseg_seq::<TikvP>(cfg, logs), stamp),
        gc::sched_ok::<TikvP>(cfg, logs, sched),
        gc::causal::<TikvP>(cfg, logs, sched),
        forall|i: int| 0 <= i < cfg.n + 1 ==> #[trigger] gc::count(sched, i, sched.len() as int) == gc::nsegs::<TikvP>(logs[i]),
{
    let ns = nseg_seq::<TikvP>(cfg, logs);
    let sched = stamp_sched(ns, stamp);
    lemma_stamp_sched(ns, stamp);
    lemma_prefix(cfg, logs, stamp, sched.len() as int);
    assert forall|i: int| 0 <= i < cfg.n + 1 implies #[trigger] gc::count(sched, i, sched.len() as int) == gc::nsegs::<TikvP>(logs[i]) by {
        assert(ns[i] == gc::nsegs::<TikvP>(logs[i]));
    }
    sched
}

} // verus!
