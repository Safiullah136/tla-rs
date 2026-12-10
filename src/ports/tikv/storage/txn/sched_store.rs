//! [T2-4c] The store in the fine invariant (roadmap §5 T2-4 (c); coupling.md §4.14): the engine's specification
//! state as a ghost value the atomic invariant holds beside the scheduler's, what the live commands and the pending
//! arrivals rest on at it — the stable part of their readiness (`cmd_stable`: the kind's static premises and its
//! evidence; the freshness is read off the view at the effect, `ready.rs`) — and how each step keeps it. The
//! premise of the sequential host's `arrive` is the arrival event's here, minted as a token under the engine's lock
//! and consumed when the command is slotted. [T2-4e] No disjointness of the live commands' transactions is asked:
//! the stable part survives every effect (`log_frame` keeps the evidence fields), so two commands of one
//! transaction may be in flight together, as TiKV allows.

use vstd::prelude::*;
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::resource::Loc;
use crate::protocol::TiKV::ghost_log::{TCfg, Entry, replay, TikvP};
use crate::protocol::ghost_log_handle::GLog; // [TG-1]
use crate::ports::tikv::surface::views::MvccView;
use crate::ports::tikv::surface::store::{Engine, store_inv};
use crate::ports::tikv::surface::compose_bridge::{store_composed, lemma_run_wf};
use crate::ports::tikv::surface::ready::{cmd_stable, log_frame, lite_static, resolve_static, async_prewrite, txns_disjoint, cmd_has_txn}; // [T3b-6c-2]
use crate::ports::tikv::surface::couple::decided_at; // [T3b-4 step 2b]
use crate::ports::tikv::surface::compose_bridge::commit_evidence_at; // [T3b-4 step 2b]
use crate::ports::tikv::surface::compose_bridge::{fenced_at, async_own_proj, resolver_abort_evidence_keys}; // [T3b-4 step 2b-3]
use crate::ports::tikv::surface::codec::kid; // [T3b-4 step 2b-3]
use crate::ports::tikv::storage::txn::commands::Command;
use super::sched_view::{SchedView, CmdState};
use super::scheduler::{TASKS_SLOTS_NUM, id_index_spec, lemma_slots_num};
use crate::ports::tikv::surface::compose_bridge::{begun, ticketed, authorized, resolve_evidence_at, abort_evidence_keys};
use crate::ports::tikv::surface::drivers::{commit_evidence, abort_evidence};
use crate::ports::tikv::surface::abort::{rl_key, rl_txn, rl_cts};

verus! {

broadcast use vstd::iset::group_iset_lemmas, vstd::imap::group_imap_lemmas, crate::ports::tikv::surface::state_match::lemma_couple_format;

/// The engine's specification state (`Engine`'s spec accessors), as one value.
pub ghost struct StoreSt {
    pub cfg: TCfg,
    pub id: int,
    pub log: Seq<Entry>,
    pub view: MvccView,
    pub env: Seq<Entry>,
    pub others: Seq<Seq<Entry>>, // [MS-1]
    pub sched: Seq<int>,
    pub toks_id: Loc,
}

/// The engine's state as a `StoreSt`.
pub open spec fn st_of<E: Engine>(e: &E) -> StoreSt {
    StoreSt { cfg: e.cfg(), id: e.id(), log: e.log(), view: e.view(), env: e.env(), others: e.others(), sched: e.sched(), toks_id: e.toks_id() }
}

/// [TG-1] The library's log handle holds the store's history: the same records, from the initial projection, with the
/// store's constants, no segment open.
pub open spec fn glog_is(glog: GLog<TikvP>, st: StoreSt) -> bool {
    &&& glog@ == st.log
    &&& glog.start() == crate::protocol::TiKV::ghost_log::proj_init()
    &&& glog.consts() == (st.cfg, st.id)
    &&& glog.perm() is None
}

/// [TG-1] The record operation of a host step that grew the store's history from `st0` to `st1` (the same store, both
/// histories legal and closed): the new segments are recorded through the handle (`GLog::extend_closed`: whole closed
/// segments shown legal together). The hosts add to the history through this alone.
pub proof fn glog_record(tracked glog: &mut GLog<TikvP>, st0: StoreSt, st1: StoreSt)
    requires
        glog_is(*old(glog), st0),
        crate::ports::tikv::surface::store::log_refines(st0.cfg, st0.id, st0.log),
        crate::ports::tikv::surface::store::log_refines(st1.cfg, st1.id, st1.log),
        crate::ports::tikv::surface::segments::extends(st0.log, st1.log),
        st1.cfg == st0.cfg, st1.id == st0.id,
    ensures glog_is(*glog, st1),
{
    broadcast use GLog::<TikvP>::lemma_spec_of_from;
    let es = st1.log.subrange(st0.log.len() as int, st1.log.len() as int);
    assert(st0.log + es =~= st1.log);
    // [experiment] recorded event by event: each segment's permission first, then its writes
    crate::protocol::ghost_log_stepwise::record_closed::<TikvP>(glog, es);
}

/// [TG-1] A store's history so far, taken behind the handle (a host's start).
pub proof fn glog_start(st: StoreSt) -> (tracked glog: GLog<TikvP>)
    requires crate::ports::tikv::surface::store::log_refines(st.cfg, st.id, st.log),
    ensures glog_is(glog, st),
{
    broadcast use GLog::<TikvP>::lemma_spec_of;
    crate::protocol::ghost_log_local::lemma_fully_closed_props::<TikvP>(st.log);
    GLog::<TikvP>::from_log(st.log, (st.cfg, st.id))
}

/// `run_ok` of the value (drivers.rs): the single store of the configuration, its invariant, its run composed.
pub open spec fn st_run_ok(st: StoreSt) -> bool {
    &&& store_inv(st.cfg, st.id, st.log, st.view) // [MS-2] the store at its index
    &&& store_composed(st.cfg, st.id, st.log, st.env, st.others, st.sched)
    &&& crate::ports::tikv::surface::onepc::onepc_prims_ok(st.cfg, replay(st.log)) // [1PC-4c]
}

/// A state whose command is the context's task's (acquiring, parked or woken: the task is in the context).
pub open spec fn ctx_state(st: CmdState) -> bool {
    st is Acquiring || st is Parked || st is Woken
}

/// The command a live token acts for: the context's task's while it is in the context, the token's once taken.
/// A command about to be finished (`Finishing`) or being released acts for nothing any more.
pub open spec fn live_cmd(v: SchedView, c: u64) -> Option<Command> {
    if v.cmd.dom().contains(c) {
        if ctx_state(v.cmd[c]) {
            if v.slotted(c) && v.ctx_of(c).task is Some && v.ctx_of(c).task.unwrap().has_cmd() {
                Some(v.ctx_of(c).task.unwrap().spec_cmd())
            } else { None }
        } else if v.cmd[c] is Taken {
            if v.cmd[c]->Taken_0.has_cmd() { Some(v.cmd[c]->Taken_0.spec_cmd()) } else { None }
        } else { None }
    } else { None }
}

/// The store's side of the invariant: the store's value and the pending arrivals (the requests the environment
/// delivered, not yet slotted), by arrival number.
pub ghost struct StoreView {
    pub st: StoreSt,
    pub arr: IMap<nat, Command>,
    /// [TIO-4] the receive record's messages: every request the environment delivered, in order
    pub ins: Seq<Command>,
}

/// [T4c-H3j] What the concurrent host (`CHost`) admits: the stable part of a command's readiness. [PL-3] The acquire too:
/// until PL-2 it was excluded, its P-1 (`acquire_pending`) reading the history, which the concurrent host cannot keep
/// across another command of the same transaction; P-1 is withdrawn (the client's give-up, pessimistic.md §5.9), and the
/// acquire's readiness is its static part.
pub open spec fn fine_stable(cfg: TCfg, si: int, log: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, cmd: Command) -> bool {
    cmd_stable(cfg, si, log, env, others, cmd)
}

/// The store layer of the fine invariant: the run is a behaviour of the spec; the latches' tokens are the store's;
/// every live command and every pending arrival has the stable part of its readiness at the store.
pub open spec fn store_ok(tok_id: Loc, v: SchedView, sv: StoreView) -> bool {
    &&& st_run_ok(sv.st) && sv.st.toks_id == tok_id
    &&& forall|c: u64| (#[trigger] live_cmd(v, c)) is Some ==> fine_stable(sv.st.cfg, sv.st.id, sv.st.log, sv.st.env, sv.st.others, live_cmd(v, c).unwrap())
    &&& forall|a: nat| #[trigger] sv.arr.dom().contains(a) ==> fine_stable(sv.st.cfg, sv.st.id, sv.st.log, sv.st.env, sv.st.others, sv.arr[a])
    // [TIO-4] IOMatch's input half: every live command and every pending arrival was handed in (the receive record)
    &&& forall|c: u64| (#[trigger] live_cmd(v, c)) is Some ==> sv.ins.contains(live_cmd(v, c).unwrap())
    &&& forall|a: nat| #[trigger] sv.arr.dom().contains(a) ==> sv.ins.contains(sv.arr[a])
}

// ---------------------------------------------------------------------------------------------------
// Keeping it
// ---------------------------------------------------------------------------------------------------

/// A scheduler step that adds no live command: every command live afterwards was live before, with the same command.
pub proof fn lemma_store_ok_shrink(tok_id: Loc, v0: SchedView, v1: SchedView, sv: StoreView)
    requires
        store_ok(tok_id, v0, sv),
        forall|c: u64| (#[trigger] live_cmd(v1, c)) is Some ==> live_cmd(v1, c) == live_cmd(v0, c),
    ensures store_ok(tok_id, v1, sv),
{
}

/// A pending arrival becomes the live command `c` (the context inserted, `Acquiring`): the others as they were.
pub proof fn lemma_store_ok_insert(tok_id: Loc, v0: SchedView, v1: SchedView, sv0: StoreView, sv1: StoreView, c: u64, a: nat)
    requires
        store_ok(tok_id, v0, sv0),
        live_cmd(v0, c) is None,
        sv0.arr.dom().contains(a),
        live_cmd(v1, c) == Some(sv0.arr[a]),
        forall|c2: u64| c2 != c && (#[trigger] live_cmd(v1, c2)) is Some ==> live_cmd(v1, c2) == live_cmd(v0, c2),
        sv1 == (StoreView { arr: sv0.arr.remove(a), ..sv0 }),
    ensures store_ok(tok_id, v1, sv1),
{
}

/// The environment delivers a request (the arrival event, under the engine's lock): the stable part of its readiness
/// holds at the store.
pub proof fn lemma_store_ok_arrive(tok_id: Loc, v: SchedView, sv0: StoreView, sv1: StoreView, a: nat, cmd: Command)
    requires
        store_ok(tok_id, v, sv0),
        !sv0.arr.dom().contains(a),
        fine_stable(sv0.st.cfg, sv0.st.id, sv0.st.log, sv0.st.env, sv0.st.others, cmd), // [T4c-H3j]
        sv1 == (StoreView { arr: sv0.arr.insert(a, cmd), ins: sv0.ins.push(cmd), st: sv0.st }), // [TIO-4] the request crossed
    ensures store_ok(tok_id, v, sv1),
{
    // [TIO-4] what was handed in stays; the new arrival is the record's last message
    assert(sv1.ins[sv0.ins.len() as int] == cmd);
    assert forall|c: u64| (#[trigger] live_cmd(v, c)) is Some implies sv1.ins.contains(live_cmd(v, c).unwrap()) by {
        let k = choose|k: int| 0 <= k < sv0.ins.len() && sv0.ins[k] == live_cmd(v, c).unwrap();
        assert(sv1.ins[k] == sv0.ins[k]);
    }
    assert forall|a2: nat| #[trigger] sv1.arr.dom().contains(a2) implies sv1.ins.contains(sv1.arr[a2]) by {
        if a2 == a {
            assert(sv1.ins[sv0.ins.len() as int] == cmd);
        } else {
            let k = choose|k: int| 0 <= k < sv0.ins.len() && sv0.ins[k] == sv0.arr[a2];
            assert(sv1.ins[k] == sv0.ins[k]);
        }
    }
}

/// The effect of the live command `c` (its token `Taken`, owned): the history extended by its segments
/// (`log_frame`: the evidence fields untouched), the environment untouched, the command gone; every other live
/// command and every pending arrival keeps the stable part of its readiness (`lemma_stable_kept`) — whatever
/// transactions they act for.
/// [C-2] No premise on the effect: the resolvers' arrival evidence at a primary is the store's abort authority or a
/// fence (`resolver_abort_evidence_keys`, `resolve_evidence_at`), which no effect — the transaction's own late async
/// prewrite included — takes away (the 6c-2 premise `effect_disjoint` withdrawn; host-contract.md §3.u).
pub proof fn lemma_store_ok_effect(tok_id: Loc, v0: SchedView, v1: SchedView, sv0: StoreView, sv1: StoreView, c: u64)
    requires
        store_ok(tok_id, v0, sv0),
        live_cmd(v0, c) is Some,
        st_run_ok(sv1.st), sv1.st.cfg == sv0.st.cfg, sv1.st.env == sv0.st.env, sv1.st.toks_id == sv0.st.toks_id,
        sv1.st.others == sv0.st.others, sv1.st.id == sv0.st.id, // [MS-1c] [MS-2]
        log_frame(replay(sv0.st.log), replay(sv1.st.log), live_cmd(v0, c).unwrap()),
        live_cmd(v1, c) is None,
        forall|c2: u64| c2 != c && (#[trigger] live_cmd(v1, c2)) is Some ==> live_cmd(v1, c2) == live_cmd(v0, c2),
        sv1.arr == sv0.arr, sv1.ins == sv0.ins, // [TIO-4]
    ensures store_ok(tok_id, v1, sv1),
{
    let e = live_cmd(v0, c).unwrap();
    assert forall|c2: u64| (#[trigger] live_cmd(v1, c2)) is Some implies
        cmd_stable(sv1.st.cfg, sv1.st.id, sv1.st.log, sv1.st.env, sv1.st.others, live_cmd(v1, c2).unwrap()) by {
        assert(c2 != c);
        lemma_stable_kept(sv0.st.cfg, sv0.st.id, sv0.st.log, sv1.st.log, sv0.st.env, sv0.st.others, live_cmd(v0, c2).unwrap(), e);
    }
    assert forall|a: nat| #[trigger] sv1.arr.dom().contains(a) implies cmd_stable(sv1.st.cfg, sv1.st.id, sv1.st.log, sv1.st.env, sv1.st.others, sv1.arr[a]) by {
        lemma_stable_kept(sv0.st.cfg, sv0.st.id, sv0.st.log, sv1.st.log, sv0.st.env, sv0.st.others, sv0.arr[a], e);
    }
}

/// [DS-W7] A request crosses ahead of its arrival (handed in, not yet admitted): the receive record grows, nothing else.
pub proof fn lemma_store_ok_cross(tok_id: Loc, v: SchedView, sv0: StoreView, sv1: StoreView, cmd: Command)
    requires
        store_ok(tok_id, v, sv0),
        sv1 == (StoreView { ins: sv0.ins.push(cmd), ..sv0 }),
    ensures store_ok(tok_id, v, sv1),
{
    assert forall|c: u64| (#[trigger] live_cmd(v, c)) is Some implies sv1.ins.contains(live_cmd(v, c).unwrap()) by {
        let k = choose|k: int| 0 <= k < sv0.ins.len() && sv0.ins[k] == live_cmd(v, c).unwrap();
        assert(sv1.ins[k] == sv0.ins[k]);
    }
    assert forall|a2: nat| #[trigger] sv1.arr.dom().contains(a2) implies sv1.ins.contains(sv1.arr[a2]) by {
        let k = choose|k: int| 0 <= k < sv0.ins.len() && sv0.ins[k] == sv0.arr[a2];
        assert(sv1.ins[k] == sv0.ins[k]);
    }
}

/// [DS-W7] A request that crossed is admitted: its arrival token, the stable part of its readiness at the store now.
pub proof fn lemma_store_ok_admit(tok_id: Loc, v: SchedView, sv0: StoreView, sv1: StoreView, a: nat, cmd: Command)
    requires
        store_ok(tok_id, v, sv0),
        !sv0.arr.dom().contains(a),
        fine_stable(sv0.st.cfg, sv0.st.id, sv0.st.log, sv0.st.env, sv0.st.others, cmd),
        sv0.ins.contains(cmd),
        sv1 == (StoreView { arr: sv0.arr.insert(a, cmd), ..sv0 }),
    ensures store_ok(tok_id, v, sv1),
{
}

/// [T2-4e] The stable part of a command's readiness survives any effect: its static premises read no history, its
/// evidence fields (`commit_auth`, `abort_auth`) are untouched (`log_frame`), the environment's are the same.
pub proof fn lemma_stable_kept(cfg: TCfg, si: int, log0: Seq<Entry>, log1: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, x: Command, e: Command)
    requires
        cmd_stable(cfg, si, log0, env, others, x), log_frame(replay(log0), replay(log1), e),
    ensures cmd_stable(cfg, si, log1, env, others, x),
{
    match x {
        Command::Commit(c) => { crate::ports::tikv::surface::ready::lemma_evidence_kept_frame(cfg, si, log0, log1, env, others, c.lock_ts.0 as int, c.commit_ts.0 as int); assert(commit_evidence(cfg, si, log1, env, others, c)); } // [MS-1c]
        Command::Cleanup(c) => { crate::ports::tikv::surface::ready::lemma_evidence_kept_frame(cfg, si, log0, log1, env, others, c.start_ts.0 as int, 0); assert(abort_evidence(cfg, si, log1, env, others, c)); }
        Command::CheckSecondaryLocks(c) => {} // [T3b-3] the evidence is the environment's alone
        Command::Rollback(c) => { crate::ports::tikv::surface::ready::lemma_evidence_kept_frame(cfg, si, log0, log1, env, others, c.start_ts.0 as int, 0); assert(abort_evidence_keys(cfg, si, log1, env, others, c.keys@, c.start_ts.0 as int)); }
        Command::CheckTxnStatus(c) => {}
        Command::ResolveLockLite(c) => {
            let t = c.start_ts.0 as int;
            if c.commit_ts.0 == 0 {
                // [T3b-4 step 2b-3] [C-2] the resolver's evidence is kept: the authority is untouched (`log_frame`), a fence stays
                crate::ports::tikv::surface::ready::lemma_evidence_kept_frame(cfg, si, log0, log1, env, others, t, 0); // [MS-1c]
                assert(resolver_abort_evidence_keys(cfg, si, log1, env, others, c.resolve_keys@, t));
            }
            assert(lite_static(cfg, si, log1, env, others, c));
        }
        Command::ResolveLock(c) => {
            let n = c.key_locks@.len() as int;
            assert forall|j: int| 0 <= j < n implies #[trigger] resolve_evidence_at(cfg, si, log1, env, others, c.key_locks@, c.txn_status@, j) by {
                assert(resolve_evidence_at(cfg, si, log0, env, others, c.key_locks@, c.txn_status@, j));
                let t = rl_txn(c.key_locks@, j).0 as int;
                let cts = rl_cts(c.txn_status@, c.key_locks@, j).0 as int;
                crate::ports::tikv::surface::ready::lemma_evidence_kept_frame(cfg, si, log0, log1, env, others, t, cts); // [MS-1c]
            }
            assert(resolve_static(cfg, si, log1, env, others, c));
        }
        _ => {}
    }
}

/// An environment event (the TSO's or a client's: `begin`, `issue_commit`, `snapshot_ts`, `cancel`): the
/// environment's log grows by one action, the history and the view untouched. Readiness reads the environment's
/// log for evidence alone (`begun`, `ticketed`, `cancelled`: fields that only grow), so it is kept.
pub proof fn lemma_store_ok_env(tok_id: Loc, v: SchedView, sv0: StoreView, sv1: StoreView)
    requires
        store_ok(tok_id, v, sv0),
        st_run_ok(sv1.st), sv1.st.cfg == sv0.st.cfg, sv1.st.log == sv0.st.log, sv1.st.toks_id == sv0.st.toks_id,
        sv1.st.others == sv0.st.others, sv1.st.id == sv0.st.id, // [MS-1c] [MS-2]
        env_grows(sv0.st.env, sv1.st.env),
        sv1.arr == sv0.arr, sv1.ins == sv0.ins, // [TIO-4]
    ensures store_ok(tok_id, v, sv1),
{
    assert forall|c: u64| (#[trigger] live_cmd(v, c)) is Some implies
        cmd_stable(sv1.st.cfg, sv1.st.id, sv1.st.log, sv1.st.env, sv1.st.others, live_cmd(v, c).unwrap()) by {
        lemma_stable_env_grows(sv0.st.cfg, sv0.st.id, sv0.st.log, sv0.st.env, sv1.st.env, sv0.st.others, live_cmd(v, c).unwrap());
    }
    assert forall|a: nat| #[trigger] sv1.arr.dom().contains(a) implies cmd_stable(sv1.st.cfg, sv1.st.id, sv1.st.log, sv1.st.env, sv1.st.others, sv1.arr[a]) by {
        lemma_stable_env_grows(sv0.st.cfg, sv0.st.id, sv0.st.log, sv0.st.env, sv1.st.env, sv0.st.others, sv1.arr[a]);
    }
}

/// [T3b-4 step 2] A history step under which the evidence only grows — the async decision (and its status: the
/// decisions and the commit authority gain `t`, the abort authority is as it was) — keeps the stable part of
/// readiness: it reads the evidence fields alone, and each is monotone ([step 2b] the commit evidence is a
/// disjunction, so a ticketed command's stays).
pub proof fn lemma_stable_decide(cfg: TCfg, si: int, log0: Seq<Entry>, log1: Seq<Entry>, env: Seq<Entry>, others: Seq<Seq<Entry>>, x: Command)
    requires
        cmd_stable(cfg, si, log0, env, others, x),
        forall|u: int| #[trigger] replay(log0).abort_auth.contains(u) ==> replay(log1).abort_auth.contains(u), // [DS-W6] only grows
        forall|t: int, c: int| #[trigger] authorized(log0, t, c) ==> authorized(log1, t, c),
        forall|t: int, c: int| #[trigger] decided_at(replay(log0), t, c) ==> decided_at(replay(log1), t, c),
        replay(log1).fence == replay(log0).fence, replay(log1).mins == replay(log0).mins, replay(log1).locks == replay(log0).locks, // [T3b-4 step 2b-3]
    ensures cmd_stable(cfg, si, log1, env, others, x),
{
    match x {
        Command::Commit(c) => {
            let t = c.lock_ts.0 as int;
            let cts = c.commit_ts.0 as int;
            crate::ports::tikv::surface::compose_bridge::lemma_prim_evidence_kept(cfg, si, log0, log1, env, others, t, cts); // [MS-1c]
            assert(commit_evidence_at(cfg, si, log1, env, others, t, cts));
            assert(commit_evidence(cfg, si, log1, env, others, c));
        }
        Command::Cleanup(c) => { crate::ports::tikv::surface::compose_bridge::lemma_prim_evidence_kept(cfg, si, log0, log1, env, others, c.start_ts.0 as int, 0); assert(abort_evidence(cfg, si, log1, env, others, c)); }
        Command::CheckSecondaryLocks(c) => {}
        Command::Rollback(c) => { crate::ports::tikv::surface::compose_bridge::lemma_prim_evidence_kept(cfg, si, log0, log1, env, others, c.start_ts.0 as int, 0); assert(abort_evidence_keys(cfg, si, log1, env, others, c.keys@, c.start_ts.0 as int)); }
        Command::CheckTxnStatus(c) => {}
        Command::ResolveLockLite(c) => {
            if c.commit_ts.0 != 0 { crate::ports::tikv::surface::compose_bridge::lemma_prim_evidence_kept(cfg, si, log0, log1, env, others, c.start_ts.0 as int, c.commit_ts.0 as int); assert(commit_evidence_at(cfg, si, log1, env, others, c.start_ts.0 as int, c.commit_ts.0 as int)); }
            else {
                let t = c.start_ts.0 as int;
                crate::ports::tikv::surface::compose_bridge::lemma_prim_evidence_kept(cfg, si, log0, log1, env, others, t, 0); // [MS-1c]
                crate::ports::tikv::surface::compose_bridge::lemma_fenced_any_grows(cfg, si, log0, log1, env, others, t);
                assert(resolver_abort_evidence_keys(cfg, si, log1, env, others, c.resolve_keys@, t));
            }
            assert(lite_static(cfg, si, log1, env, others, c));
        }
        Command::ResolveLock(c) => {
            let n = c.key_locks@.len() as int;
            assert forall|j: int| 0 <= j < n implies #[trigger] resolve_evidence_at(cfg, si, log1, env, others, c.key_locks@, c.txn_status@, j) by {
                assert(resolve_evidence_at(cfg, si, log0, env, others, c.key_locks@, c.txn_status@, j));
                let t = rl_txn(c.key_locks@, j).0 as int;
                let cts = rl_cts(c.txn_status@, c.key_locks@, j).0 as int;
                crate::ports::tikv::surface::compose_bridge::lemma_prim_evidence_kept(cfg, si, log0, log1, env, others, t, cts); // [MS-1c]
                crate::ports::tikv::surface::compose_bridge::lemma_fenced_any_grows(cfg, si, log0, log1, env, others, t);
            }
            assert(resolve_static(cfg, si, log1, env, others, c));
        }
        _ => {}
    }
}

/// [T3b-4 step 2] The async decision (`Engine::decide_async`): the store's history gains the decision at the primary,
/// the environment and the view untouched; the live commands' stable readiness is kept (`lemma_stable_decide`).
pub proof fn lemma_store_ok_decide(tok_id: Loc, v: SchedView, sv0: StoreView, sv1: StoreView)
    requires
        store_ok(tok_id, v, sv0),
        st_run_ok(sv1.st), sv1.st.cfg == sv0.st.cfg, sv1.st.env == sv0.st.env, sv1.st.toks_id == sv0.st.toks_id,
        sv1.st.others == sv0.st.others, sv1.st.id == sv0.st.id, // [MS-1c] [MS-2]
        forall|u: int| #[trigger] replay(sv0.st.log).abort_auth.contains(u) ==> replay(sv1.st.log).abort_auth.contains(u), // [DS-W6] only grows
        forall|t: int, c: int| #[trigger] authorized(sv0.st.log, t, c) ==> authorized(sv1.st.log, t, c),
        forall|t: int, c: int| #[trigger] decided_at(replay(sv0.st.log), t, c) ==> decided_at(replay(sv1.st.log), t, c),
        replay(sv1.st.log).fence == replay(sv0.st.log).fence, replay(sv1.st.log).mins == replay(sv0.st.log).mins, replay(sv1.st.log).locks == replay(sv0.st.log).locks, // [T3b-4 step 2b-3]
        sv1.arr == sv0.arr, sv1.ins == sv0.ins, // [TIO-4]
    ensures store_ok(tok_id, v, sv1),
{
    assert forall|c: u64| (#[trigger] live_cmd(v, c)) is Some implies
        cmd_stable(sv1.st.cfg, sv1.st.id, sv1.st.log, sv1.st.env, sv1.st.others, live_cmd(v, c).unwrap()) by {
        lemma_stable_decide(sv0.st.cfg, sv0.st.id, sv0.st.log, sv1.st.log, sv0.st.env, sv0.st.others, live_cmd(v, c).unwrap());
    }
    assert forall|a: nat| #[trigger] sv1.arr.dom().contains(a) implies cmd_stable(sv1.st.cfg, sv1.st.id, sv1.st.log, sv1.st.env, sv1.st.others, sv1.arr[a]) by {
        lemma_stable_decide(sv0.st.cfg, sv0.st.id, sv0.st.log, sv1.st.log, sv0.st.env, sv0.st.others, sv1.arr[a]);
    }
}

/// [MS-3] Another store's step (`Engine::other_step`): the other stores' logs grow, their evidence with them
/// (`others_grow`); this store's history, view and environment untouched. The live commands' stable readiness reads
/// the other stores' evidence alone, so it is kept (`lemma_stable_others`).
pub proof fn lemma_store_ok_other(tok_id: Loc, v: SchedView, sv0: StoreView, sv1: StoreView)
    requires
        store_ok(tok_id, v, sv0),
        st_run_ok(sv1.st), sv1.st.cfg == sv0.st.cfg, sv1.st.log == sv0.st.log, sv1.st.env == sv0.st.env, sv1.st.toks_id == sv0.st.toks_id,
        sv1.st.id == sv0.st.id,
        crate::ports::tikv::surface::compose_bridge::others_grow(sv0.st.cfg, sv0.st.id, sv0.st.others, sv1.st.others),
        sv1.arr == sv0.arr, sv1.ins == sv0.ins, // [TIO-4]
    ensures store_ok(tok_id, v, sv1),
{
    assert forall|c: u64| (#[trigger] live_cmd(v, c)) is Some implies
        cmd_stable(sv1.st.cfg, sv1.st.id, sv1.st.log, sv1.st.env, sv1.st.others, live_cmd(v, c).unwrap()) by {
        crate::ports::tikv::surface::ready::lemma_stable_others(sv0.st.cfg, sv0.st.id, sv0.st.log, sv0.st.env, sv0.st.others, sv1.st.others, live_cmd(v, c).unwrap());
    }
    assert forall|a: nat| #[trigger] sv1.arr.dom().contains(a) implies cmd_stable(sv1.st.cfg, sv1.st.id, sv1.st.log, sv1.st.env, sv1.st.others, sv1.arr[a]) by {
        crate::ports::tikv::surface::ready::lemma_stable_others(sv0.st.cfg, sv0.st.id, sv0.st.log, sv0.st.env, sv0.st.others, sv1.st.others, sv1.arr[a]);
    }
}

/// The environment's replayed evidence grows: what the environment's events leave of the evidence fields.
pub open spec fn env_grows(env0: Seq<Entry>, env1: Seq<Entry>) -> bool {
    &&& forall|t: int| #[trigger] replay(env0).initial_floor.dom().contains(t) ==> replay(env1).initial_floor.dom().contains(t)
    &&& forall|t: int| #[trigger] replay(env0).tickets.dom().contains(t) ==> replay(env1).tickets.dom().contains(t) && replay(env1).tickets[t] == replay(env0).tickets[t]
    // [1PC-4c] no host event cancels (a one-phase request's readiness reads `!cancelled`; a client's cancellation of a
    // one-phase transaction whose request may be in flight is what the client contract excludes, findings.md T-2)
    &&& replay(env1).cancelled == replay(env0).cancelled
    &&& replay(env1).safe_point == replay(env0).safe_point // [GC] the host's events leave the safe point (an advance is GC-6's event, with its premise)
}

/// The stable part of readiness is monotone in the environment's evidence.
pub proof fn lemma_stable_env_grows(cfg: TCfg, si: int, log: Seq<Entry>, env0: Seq<Entry>, env1: Seq<Entry>, others: Seq<Seq<Entry>>, cmd: Command)
    requires cmd_stable(cfg, si, log, env0, others, cmd), env_grows(env0, env1),
    ensures cmd_stable(cfg, si, log, env1, others, cmd),
{
    match cmd {
        Command::Commit(c) => {
            let t = c.lock_ts.0 as int;
            assert(begun(env1, t));
            if ticketed(env0, t, c.commit_ts.0 as int) { assert(ticketed(env1, t, c.commit_ts.0 as int)); } // [T3b-4 step 2b] or the decision's
        }
        Command::Cleanup(c) => {
            let t = c.start_ts.0 as int;
            if begun(env0, t) { assert(begun(env1, t)); }
            if replay(env0).cancelled.contains(t) { assert(replay(env1).cancelled.contains(t)); }
        }
        Command::CheckSecondaryLocks(c) => { assert(begun(env1, c.start_ts.0 as int)); } // [T3b-3]
        Command::AcquirePessimisticLock(c) => { assert(begun(env1, c.start_ts.0 as int)); } // [T4c-H3j]
        Command::AcquirePessimisticLockResumed(c) => { // [PL-6c]
            assert forall|j: int| 0 <= j < c.items@.len() implies begun(env1, (#[trigger] c.items@[j]).params.start_ts.0 as int) by {
                assert(begun(env0, c.items@[j].params.start_ts.0 as int));
            }
        }
        Command::PrewritePessimistic(c) => { assert(begun(env1, c.start_ts.0 as int)); } // [T4c-H3k]
        Command::Rollback(c) => {
            let t = c.start_ts.0 as int;
            if begun(env0, t) { assert(begun(env1, t)); }
            if replay(env0).cancelled.contains(t) { assert(replay(env1).cancelled.contains(t)); }
            assert(abort_evidence_keys(cfg, si, log, env1, others, c.keys@, t));
        }
        Command::CheckTxnStatus(c) => {
            assert(begun(env1, c.lock_ts.0 as int));
        }
        Command::Prewrite(c) => {
            assert(begun(env1, c.start_ts.0 as int)); // [T2-4g]
        }
        Command::ResolveLockLite(c) => {
            let t = c.start_ts.0 as int;
            if c.commit_ts.0 != 0 { assert(begun(env1, t)); if ticketed(env0, t, c.commit_ts.0 as int) { assert(ticketed(env1, t, c.commit_ts.0 as int)); } }
            else {
                if begun(env0, t) { assert(begun(env1, t)); }
                if replay(env0).cancelled.contains(t) { assert(replay(env1).cancelled.contains(t)); }
            }
        }
        Command::ResolveLock(c) => {
            let n = c.key_locks@.len() as int;
            assert forall|j: int| 0 <= j < n implies #[trigger] resolve_evidence_at(cfg, si, log, env1, others, c.key_locks@, c.txn_status@, j) by {
                assert(resolve_evidence_at(cfg, si, log, env0, others, c.key_locks@, c.txn_status@, j));
                let t = rl_txn(c.key_locks@, j).0 as int;
                let cts = rl_cts(c.txn_status@, c.key_locks@, j).0 as int;
                if cts != 0 { assert(begun(env1, t)); if ticketed(env0, t, cts) { assert(ticketed(env1, t, cts)); } }
                else {
                    if begun(env0, t) { assert(begun(env1, t)); }
                    if replay(env0).cancelled.contains(t) { assert(replay(env1).cancelled.contains(t)); }
                }
            }
        }
        _ => {}
    }
}

// ---------------------------------------------------------------------------------------------------
// Framing the live commands through a scheduler step
// ---------------------------------------------------------------------------------------------------

/// The live commands outside `ex` are as they were when the states, the slotting and the contexts' tasks outside
/// `ex` are.
pub proof fn lemma_live_cmd_frame(v0: SchedView, v1: SchedView, ex: Set<u64>)
    requires
        forall|c: u64| !ex.contains(c) ==> #[trigger] v1.cmd.dom().contains(c) == v0.cmd.dom().contains(c),
        forall|c: u64| !ex.contains(c) && v0.cmd.dom().contains(c) ==> #[trigger] v1.cmd[c] == v0.cmd[c],
        forall|c: u64| !ex.contains(c) ==> #[trigger] v1.slotted(c) == v0.slotted(c),
        forall|c: u64| !ex.contains(c) && #[trigger] v0.slotted(c) ==> v1.ctx_of(c).task == v0.ctx_of(c).task,
    ensures forall|c: u64| !ex.contains(c) ==> #[trigger] live_cmd(v1, c) == live_cmd(v0, c),
{
    assert forall|c: u64| !ex.contains(c) implies #[trigger] live_cmd(v1, c) == live_cmd(v0, c) by {
        if v0.cmd.dom().contains(c) {
            assert(v1.cmd[c] == v0.cmd[c]);
            assert(v1.slotted(c) == v0.slotted(c));
        }
    }
}

/// One task slot's map replaced by `m1`, which agrees with it outside `cid`: the slotting and the contexts outside
/// `cid` are as they were.
pub proof fn lemma_slot_update_frame(v0: SchedView, v1: SchedView, cid: u64, m1: Map<u64, super::sched_view::CtxView>)
    requires
        v0.slots.len() == TASKS_SLOTS_NUM,
        v1.slots == v0.slots.update(id_index_spec(cid), m1),
        forall|c: u64| c != cid ==> #[trigger] m1.contains_key(c) == v0.slots[id_index_spec(cid)].contains_key(c),
        forall|c: u64| c != cid && #[trigger] m1.contains_key(c) ==> m1[c] == v0.slots[id_index_spec(cid)][c],
    ensures
        forall|c: u64| c != cid ==> #[trigger] v1.slotted(c) == v0.slotted(c),
        forall|c: u64| c != cid && #[trigger] v0.slotted(c) ==> v1.ctx_of(c) == v0.ctx_of(c),
{
    lemma_slots_num();
    let idx = id_index_spec(cid);
    assert forall|c: u64| c != cid implies #[trigger] v1.slotted(c) == v0.slotted(c) by {
        if id_index_spec(c) != idx { assert(v1.slots[id_index_spec(c)] == v0.slots[id_index_spec(c)]); }
    }
    assert forall|c: u64| c != cid && #[trigger] v0.slotted(c) implies v1.ctx_of(c) == v0.ctx_of(c) by {
        if id_index_spec(c) != idx { assert(v1.slots[id_index_spec(c)] == v0.slots[id_index_spec(c)]); }
        else { assert(m1.contains_key(c)); }
    }
}

/// A scheduler step with the store untouched: the live commands outside `ex` framed, those in `ex` live afterwards
/// only as they were (shown by the caller) — the store layer holds again.
pub proof fn lemma_store_ok_step(tok_id: Loc, v0: SchedView, v1: SchedView, sv: StoreView, ex: Set<u64>)
    requires
        store_ok(tok_id, v0, sv),
        forall|c: u64| !ex.contains(c) ==> #[trigger] v1.cmd.dom().contains(c) == v0.cmd.dom().contains(c),
        forall|c: u64| !ex.contains(c) && v0.cmd.dom().contains(c) ==> #[trigger] v1.cmd[c] == v0.cmd[c],
        forall|c: u64| !ex.contains(c) ==> #[trigger] v1.slotted(c) == v0.slotted(c),
        forall|c: u64| !ex.contains(c) && #[trigger] v0.slotted(c) ==> v1.ctx_of(c).task == v0.ctx_of(c).task,
        forall|c: u64| ex.contains(c) && (#[trigger] live_cmd(v1, c)) is Some ==> live_cmd(v1, c) == live_cmd(v0, c),
    ensures store_ok(tok_id, v1, sv),
{
    lemma_live_cmd_frame(v0, v1, ex);
    lemma_store_ok_shrink(tok_id, v0, v1, sv);
}

// ---------------------------------------------------------------------------------------------------
// [TIO-6] The concurrent host's run, as ghost state (docs/ghost-log/tikv/coupling.md §4.44): the lengths of the history
// and of the two records at every atomic step that changed one of them
// ---------------------------------------------------------------------------------------------------

/// [TIO-6] A boundary of the run: how long the history, the receive record and the send record were after the step;
/// and, for a step that updated the history, the request it served (its index in the receive record), if it names one,
/// and whether that request was a first-slice effect at the step (`run_model::slice_eff` at the environment then).
/// [CIO-1] And the environment's log as the store saw it at the step (what `sl` was read at).
pub ghost struct Bound {
    pub log: nat,
    pub ins: nat,
    pub outs: nat,
    pub served: Option<nat>,
    pub sl: bool,
    pub env: Seq<Entry>,
}

pub open spec fn bound_le(a: Bound, b: Bound) -> bool {
    a.log <= b.log && a.ins <= b.ins && a.outs <= b.outs
}

/// [TIO-6] Step `c` of the run only grows the three.
pub open spec fn hist_step(hist: Seq<Bound>, c: int) -> bool {
    bound_le(hist[c], hist[c + 1])
}

/// [TIO-6] At boundary `c`: the history then was closed, and every reply handed out by then had its record in it
/// (IOMatch's output half, at the boundary).
pub open spec fn bound_ok(log: Seq<Entry>, ins: Seq<Command>, outs: Seq<crate::ports::tikv::surface::store::Out>, hist: Seq<Bound>, c: int) -> bool {
    let b = hist[c];
    &&& b.log <= log.len() && b.ins <= ins.len() && b.outs <= outs.len()
    &&& crate::protocol::TiKV::ghost_log::fully_closed(log.take(b.log as int))
    &&& crate::ports::tikv::surface::store::io_out(log.take(b.log as int), outs.take(b.outs as int))
}

/// [TIO-6] The receive half at step `c`: the request the step served had been handed in before it, and, a first-slice
/// effect, the segments the step added claim only the facts that request carries.
pub open spec fn recv_ok(cfg: TCfg, log: Seq<Entry>, ins: Seq<Command>, hist: Seq<Bound>, c: int) -> bool {
    let b0 = hist[c];
    let b1 = hist[c + 1];
    // [DS-W9] an update that names no command adds no segment that answers a request but a read's
    &&& (b1.served is None ==> crate::ports::tikv::surface::asks::segs_read(log.take(b0.log as int), log.take(b1.log as int)))
    &&& b1.served is Some ==> {
        &&& b1.served->Some_0 < b0.ins
        // [CIO-1] `sl` is what it is called: the request is a first-slice effect at the environment of the step
        &&& (b1.sl ==> crate::ports::tikv::surface::run_model::slice_eff(b1.env, ins[b1.served->Some_0 as int]))
        &&& (b1.sl ==> crate::ports::tikv::surface::run_model::segs_claim(cfg, log.take(b0.log as int), log.take(b1.log as int),
                ins[b1.served->Some_0 as int]))
        // [DS-W3] per request, whatever the command: the segments the step added answer requests it asks for
        &&& crate::ports::tikv::surface::asks::segs_ask(cfg, log.take(b0.log as int), log.take(b1.log as int), ins[b1.served->Some_0 as int])
    }
}

/// [TIO-6] The run's invariant: it starts with nothing handed in or out, ends at the current lengths, only grows, every
/// boundary is `bound_ok` and every step `recv_ok`. Opaque: only the events that extend the run open it.
#[verifier::opaque]
pub open spec fn run_inv(cfg: TCfg, log: Seq<Entry>, ins: Seq<Command>, outs: Seq<crate::ports::tikv::surface::store::Out>, hist: Seq<Bound>) -> bool {
    &&& hist.len() >= 1 && hist[0].ins == 0 && hist[0].outs == 0
    &&& hist[hist.len() - 1].log == log.len() && hist[hist.len() - 1].ins == ins.len() && hist[hist.len() - 1].outs == outs.len()
    &&& forall|c: int| 0 <= c < hist.len() - 1 ==> #[trigger] hist_step(hist, c)
    &&& forall|c: int| 0 <= c < hist.len() ==> #[trigger] bound_ok(log, ins, outs, hist, c)
    &&& forall|c: int| 0 <= c < hist.len() - 1 ==> #[trigger] recv_ok(cfg, log, ins, hist, c)
}

/// [TIO-6] The run of a host just made: one boundary, the store's history so far, nothing handed in or out.
pub proof fn lemma_run_start(cfg: TCfg, log: Seq<Entry>, env: Seq<Entry>)
    requires crate::protocol::TiKV::ghost_log::fully_closed(log),
    ensures run_inv(cfg, log, Seq::<Command>::empty(), Seq::<crate::ports::tikv::surface::store::Out>::empty(),
        seq![Bound { log: log.len(), ins: 0, outs: 0, served: None, sl: false, env }]),
{
    reveal(run_inv);
    let hist = seq![Bound { log: log.len(), ins: 0, outs: 0, served: None, sl: false, env }];
    let outs = Seq::<crate::ports::tikv::surface::store::Out>::empty();
    assert(log.take(log.len() as int) =~= log);
    assert(bound_ok(log, Seq::<Command>::empty(), outs, hist, 0));
}

/// [TIO-6] An atomic step that grew the history or a record extends the run by its boundary: the history closed and
/// the replies matched after it; the request it names handed in before it, its new segments claiming that request's
/// facts when it is a first-slice effect.
pub proof fn lemma_run_push(cfg: TCfg, log0: Seq<Entry>, ins0: Seq<Command>, outs0: Seq<crate::ports::tikv::surface::store::Out>, hist: Seq<Bound>,
    log1: Seq<Entry>, ins1: Seq<Command>, outs1: Seq<crate::ports::tikv::surface::store::Out>, served: Option<nat>, sl: bool, env: Seq<Entry>)
    requires
        run_inv(cfg, log0, ins0, outs0, hist),
        crate::ports::tikv::surface::segments::extends(log0, log1),
        ins0.len() <= ins1.len(), ins1.take(ins0.len() as int) == ins0,
        outs0.len() <= outs1.len(), outs1.take(outs0.len() as int) == outs0,
        crate::protocol::TiKV::ghost_log::fully_closed(log1),
        crate::ports::tikv::surface::store::io_out(log1, outs1),
        served is Some ==> served->Some_0 < ins0.len()
            && (sl ==> crate::ports::tikv::surface::run_model::slice_eff(env, ins0[served->Some_0 as int]) // [CIO-1]
                && crate::ports::tikv::surface::run_model::segs_claim(cfg, log0, log1, ins0[served->Some_0 as int]))
            && crate::ports::tikv::surface::asks::segs_ask(cfg, log0, log1, ins0[served->Some_0 as int]), // [DS-W3]
        served is None ==> crate::ports::tikv::surface::asks::segs_read(log0, log1), // [DS-W9]
    ensures run_inv(cfg, log1, ins1, outs1, hist.push(Bound { log: log1.len(), ins: ins1.len(), outs: outs1.len(), served, sl, env })),
{
    reveal(run_inv);
    let h1 = hist.push(Bound { log: log1.len(), ins: ins1.len(), outs: outs1.len(), served, sl, env });
    let n = hist.len() as int;
    assert forall|c: int| 0 <= c < h1.len() - 1 implies #[trigger] hist_step(h1, c) by {
        if c < n - 1 { assert(hist_step(hist, c)); }
    }
    assert forall|c: int| 0 <= c < h1.len() implies #[trigger] bound_ok(log1, ins1, outs1, h1, c) by {
        if c < n {
            assert(bound_ok(log0, ins0, outs0, hist, c));
            let b = hist[c];
            assert(log1.take(b.log as int) =~= log0.take(b.log as int));
            assert(outs1.take(b.outs as int) =~= outs0.take(b.outs as int)) by {
                assert forall|j: int| 0 <= j < b.outs implies outs1[j] == outs0[j] by {
                    assert(outs1.take(outs0.len() as int)[j] == outs0[j]);
                }
            }
        } else {
            assert(log1.take(log1.len() as int) =~= log1);
            assert(outs1.take(outs1.len() as int) =~= outs1);
        }
    }
    assert forall|c: int| 0 <= c < h1.len() - 1 implies #[trigger] recv_ok(cfg, log1, ins1, h1, c) by {
        let b0 = h1[c];
        let b1 = h1[c + 1];
        assert(bound_ok(log0, ins0, outs0, hist, c));
        if b1.served is Some {
            let u = b1.served->Some_0 as int;
            if c < n - 1 {
                assert(recv_ok(cfg, log0, ins0, hist, c));
                assert(bound_ok(log0, ins0, outs0, hist, c + 1));
                assert(log1.take(b0.log as int) =~= log0.take(b0.log as int));
                assert(log1.take(b1.log as int) =~= log0.take(b1.log as int));
            } else {
                assert(log1.take(b0.log as int) =~= log0);
                assert(log1.take(b1.log as int) =~= log1);
            }
            assert(ins1.take(ins0.len() as int)[u] == ins0[u]);
        } else {
            // [DS-W9]
            if c < n - 1 {
                assert(recv_ok(cfg, log0, ins0, hist, c));
                assert(bound_ok(log0, ins0, outs0, hist, c + 1));
                assert(log1.take(b0.log as int) =~= log0.take(b0.log as int));
                assert(log1.take(b1.log as int) =~= log0.take(b1.log as int));
            } else {
                assert(log1.take(b0.log as int) =~= log0);
                assert(log1.take(b1.log as int) =~= log1);
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// [TIO-6.3] The concurrent host's run, as the run model reads it
// ---------------------------------------------------------------------------------------------------

/// [TIO-6.3] A concurrent store's run: its value, its two records, its run so far (what the atomic invariant holds),
/// and the instants of its atomic steps.
pub ghost struct CStore {
    pub st: StoreSt,
    pub ins: Seq<Command>,
    pub outs: Seq<crate::ports::tikv::surface::store::Out>,
    pub hist: Seq<Bound>,
    pub ts: Seq<int>,
}

/// [TIO-6.3] The run as a `NodeRun`: a call is an atomic step (it begins and returns at its instant); boundary `c` holds
/// the history and the records as long as they were then.
pub open spec fn chost_trun(x: CStore) -> crate::ports::tikv::surface::run_model::TRun {
    crate::protocol::ghost_log_exec::NodeRun {
        logs: Seq::new(x.hist.len(), |c: int| x.st.log.take(x.hist[c].log as int)),
        sent: Seq::new(x.hist.len(), |c: int| Seq::new(x.hist[c].outs, |w: int| crate::ports::tikv::surface::run_model::TWire::Rep(x.outs[w]))),
        recvd: Seq::new(x.hist.len(), |c: int| Seq::new(x.hist[c].ins, |u: int| crate::ports::tikv::surface::run_model::TWire::Req(x.ins[u]))),
        ts: x.ts,
        te: x.ts,
    }
}

/// [TIO-6.3] The scope premise, on the run: every step that updated the history served a first-slice request (no read's
/// segment, no async decision).
pub open spec fn slice_updates(hist: Seq<Bound>) -> bool {
    forall|c: int| 0 <= c < hist.len() - 1 && hist[c].log < (#[trigger] hist[c + 1]).log ==> hist[c + 1].served is Some && hist[c + 1].sl
}

/// [TIO-6.3] Store `i`'s concurrent run: what the atomic invariant gives (`st_run_ok`, `run_inv`); from an empty history;
/// of the first slice; the instants of its atomic steps in the run's order (atomicity: the trusted physical fact, in
/// place of P1).
pub open spec fn cstore_ok(cfg: TCfg, i: int, x: CStore) -> bool {
    &&& st_run_ok(x.st) && x.st.cfg == cfg && x.st.id == i
    &&& crun_ok(cfg, x)
}

/// [TIO-6.3] `cstore_ok` but the store's certificate: the run's own facts (what the run lemmas read).
pub open spec fn crun_ok(cfg: TCfg, x: CStore) -> bool {
    &&& crun_base(cfg, x)
    &&& slice_updates(x.hist)
}

/// [DS-W3] The run's facts but its scope: what the invariant holds, an empty start, the steps' instants.
pub open spec fn crun_base(cfg: TCfg, x: CStore) -> bool {
    &&& run_inv(cfg, x.st.log, x.ins, x.outs, x.hist)
    &&& x.hist.len() >= 2 && x.hist[0].log == 0
    &&& x.ts.len() + 1 == x.hist.len()
    &&& crate::protocol::ghost_log_exec::timing_ok(chost_trun(x))
}

pub proof fn lemma_chost_shape(cfg: TCfg, x: CStore)
    requires crun_base(cfg, x),
    ensures crate::ports::tikv::surface::run_model::run_shape(chost_trun(x)), crate::protocol::ghost_log_exec::final_log(chost_trun(x)) == x.st.log,
{
    reveal(run_inv);
    let r = chost_trun(x);
    let n = x.hist.len() - 1;
    assert(crate::protocol::ghost_log_exec::ncalls(r) == n);
    assert(bound_ok(x.st.log, x.ins, x.outs, x.hist, n));
    assert(x.st.log.take(x.st.log.len() as int) =~= x.st.log);
    assert(crate::protocol::ghost_log_exec::final_log(r) == x.st.log);
    assert forall|c: int| 0 <= c <= crate::protocol::ghost_log_exec::ncalls(r) implies (#[trigger] r.logs[c]).is_prefix_of(crate::protocol::ghost_log_exec::final_log(r)) by {
        assert(bound_ok(x.st.log, x.ins, x.outs, x.hist, c));
        assert(x.st.log.take(x.hist[c].log as int) =~= x.st.log.subrange(0, x.hist[c].log as int));
    }
}

/// [TIO-6.3] The step that recorded segment `k`'s first record updated the history, and the segment is one of those it
/// added, with its label: the history after the step is closed, so it holds the whole segment; the history before it
/// ends before the segment's first record.
pub proof fn lemma_chost_seg_step(cfg: TCfg, x: CStore, k: int) -> (z: int)
    requires crun_base(cfg, x), 0 <= k < crate::protocol::ghost_log_compose::nsegs::<TikvP>(x.st.log),
    ensures
        z == crate::protocol::ghost_log_exec::call_of(chost_trun(x), crate::protocol::ghost_log_exec::first_pos::<TikvP>(x.st.log, k)),
        0 <= z < x.hist.len() - 1,
        x.hist[z].log < x.hist[z + 1].log <= x.st.log.len(),
        crate::protocol::ghost_log_compose::nsegs::<TikvP>(x.st.log.take(x.hist[z].log as int)) <= k < crate::protocol::ghost_log_compose::nsegs::<TikvP>(x.st.log.take(x.hist[z + 1].log as int)),
        crate::protocol::ghost_log_compose::seg_label::<TikvP>(x.st.log.take(x.hist[z + 1].log as int), k) == crate::protocol::ghost_log_compose::seg_label::<TikvP>(x.st.log, k),
{
    lemma_chost_shape(cfg, x);
    reveal(run_inv);
    let r = chost_trun(x);
    let fin = x.st.log;
    let hist = x.hist;
    let lo = crate::protocol::ghost_log_compose::seg_lo::<TikvP>(fin, k);
    let hi = crate::protocol::ghost_log_compose::seg_hi::<TikvP>(fin, k);
    let p = crate::protocol::ghost_log_exec::first_pos::<TikvP>(fin, k);
    crate::protocol::ghost_log_exec::lemma_first_pos::<TikvP>(fin, k);
    crate::protocol::ghost_log_compose::lemma_boundaries_adjacent::<TikvP>(fin, k);
    crate::protocol::ghost_log_exec::lemma_first_from::<TikvP>(fin, lo, hi);
    crate::ports::tikv::surface::run_model::lemma_call_of_basic(r, p);
    let z = crate::protocol::ghost_log_exec::call_of(r, p);
    assert(bound_ok(fin, x.ins, x.outs, hist, z));
    assert(bound_ok(fin, x.ins, x.outs, hist, z + 1));
    let l0 = fin.take(hist[z].log as int);
    let l1 = fin.take(hist[z + 1].log as int);
    assert(r.logs[z + 1] == l1);
    if z > 0 && p < l0.len() {
        assert(r.logs[(z - 1) + 1] == l0);
        assert(p < r.logs[(z - 1) + 1].len());
    }
    assert(l0.len() <= p);
    assert(fin.take(l1.len() as int) =~= l1);
    assert(!crate::protocol::ghost_log_core::is_mark::<TikvP>(fin[p])) by {
        if p + 1 >= hi { assert(p == hi - 1); assert(crate::protocol::ghost_log_core::is_close::<TikvP>(fin[hi - 1])); }
    }
    crate::protocol::ghost_log_exec::lemma_closed_cut::<TikvP>(fin, l1.len() as int, p, hi);
    crate::ports::tikv::surface::run_model::lemma_seg_in_prefix(fin, l1, k);
    crate::ports::tikv::surface::run_model::lemma_seg_past_prefix(fin, l0, k);
    z
}

/// [TIO-6.3] A request in the receive record before step `z` was handed in at an earlier step (the store started with
/// nothing handed in).
pub proof fn lemma_chost_handed(cfg: TCfg, x: CStore, z: int, u: int) -> (y: int)
    requires crun_base(cfg, x), 0 <= z < x.hist.len() - 1, 0 <= u < x.hist[z].ins,
    ensures
        crate::protocol::ghost_log_exec::handed_in(chost_trun(x), y, u), y < z,
        chost_trun(x).recvd[y + 1][u] == crate::ports::tikv::surface::run_model::TWire::Req(x.ins[u]),
{
    reveal(run_inv);
    let r = chost_trun(x);
    let n = x.hist.len() - 1;
    let hist = x.hist;
    assert(bound_ok(x.st.log, x.ins, x.outs, hist, z));
    let lens = crate::protocol::ghost_log_exec::rcv_lens(r);
    crate::protocol::ghost_log_exec::lemma_reach(lens, u, 0);
    let y = crate::protocol::ghost_log_exec::reach_from(lens, u, 0);
    assert(z >= 1) by { if z == 0 { assert(hist[0].ins == 0); } }
    assert(lens[(z - 1) + 1] == hist[z].ins);
    assert(y <= z - 1);
    assert(lens[lens.len() - 1] == hist[n].ins);
    assert(u < lens[y + 1]);
    assert(lens[y] <= u) by { if y == 0 { assert(lens[0] == hist[0].ins); } }
    assert(lens[y] == r.recvd[y].len() && lens[y + 1] == r.recvd[y + 1].len());
    y
}

/// [TIO-6.3] Segment `k` of the store's history serves a request handed in at an earlier step: the step that recorded
/// it names a request handed in before it (`recv_ok`) whose facts its segments claim.
pub proof fn lemma_chost_seg_served(cfg: TCfg, x: CStore, k: int)
    requires crun_ok(cfg, x), 0 <= k < crate::protocol::ghost_log_compose::nsegs::<TikvP>(x.st.log),
    ensures crate::ports::tikv::surface::run_model::seg_served(cfg, chost_trun(x), k),
{
    lemma_chost_shape(cfg, x);
    let r = chost_trun(x);
    let z = lemma_chost_seg_step(cfg, x, k);
    assert(x.hist[z + 1].served is Some && x.hist[z + 1].sl);
    let u = x.hist[z + 1].served->Some_0 as int;
    assert(recv_ok(cfg, x.st.log, x.ins, x.hist, z)) by { reveal(run_inv); }
    let y = lemma_chost_handed(cfg, x, z, u);
    let l1 = x.st.log.take(x.hist[z + 1].log as int);
    assert forall|f: crate::protocol::TiKV::run::Fact| #[trigger] crate::protocol::TiKV::run::claimed(crate::protocol::ghost_log_compose::seg_label::<TikvP>(crate::protocol::ghost_log_exec::final_log(r), k), f) implies
        crate::ports::tikv::surface::run_model::cmd_facts(cfg, r.recvd[y + 1][u]->Req_0, f) by {
        assert(crate::protocol::TiKV::run::claimed(crate::protocol::ghost_log_compose::seg_label::<TikvP>(l1, k), f));
    }
}

/// [DS-W3] Segment `k`, per request: the hand-in the step that recorded it names asks for the request the segment
/// answers (`recv_ok`), whatever the command. [DS-W9] A step that names none records only reads' segments, so a
/// segment that answers another request was recorded by a step that names one.
pub proof fn lemma_chost_seg_asked(cfg: TCfg, x: CStore, k: int)
    requires
        crun_base(cfg, x), 0 <= k < crate::protocol::ghost_log_compose::nsegs::<TikvP>(x.st.log),
        crate::protocol::TiKV::msg_spec::req_of(crate::protocol::ghost_log_compose::seg_label::<TikvP>(x.st.log, k)) is Some,
        !(crate::protocol::TiKV::msg_spec::req_of(crate::protocol::ghost_log_compose::seg_label::<TikvP>(x.st.log, k))->Some_0 is Read),
    ensures crate::ports::tikv::surface::wide_run::seg_asked(cfg, chost_trun(x), k),
{
    lemma_chost_shape(cfg, x);
    let r = chost_trun(x);
    let z = lemma_chost_seg_step(cfg, x, k);
    assert(recv_ok(cfg, x.st.log, x.ins, x.hist, z)) by { reveal(run_inv); }
    if x.hist[z + 1].served is None {
        let l1 = x.st.log.take(x.hist[z + 1].log as int);
        assert(crate::ports::tikv::surface::asks::label_read(crate::protocol::ghost_log_compose::seg_label::<TikvP>(l1, k)));
        assert(false);
    }
    let u = x.hist[z + 1].served->Some_0 as int;
    let y = lemma_chost_handed(cfg, x, z, u);
    let l1 = x.st.log.take(x.hist[z + 1].log as int);
    assert(crate::ports::tikv::surface::asks::label_asked(cfg, crate::protocol::ghost_log_compose::seg_label::<TikvP>(l1, k), x.ins[u]));
    assert(crate::protocol::ghost_log_exec::handed_in(r, y, u));
}

/// [DS-W3] THE CONCURRENT HOST'S RECEIVE RECORD PER REQUEST (`wide_run::rx_req`), handed any commands, [DS-W9] reads
/// among its steps.
pub proof fn lemma_chost_rx_req(cfg: TCfg, x: CStore)
    requires crun_base(cfg, x),
    ensures
        crate::protocol::ghost_log_exec::final_log(chost_trun(x)) == x.st.log,
        crate::ports::tikv::surface::wide_run::rx_req(cfg, chost_trun(x)),
{
    lemma_chost_shape(cfg, x);
    let r = chost_trun(x);
    assert forall|k: int| 0 <= k < crate::protocol::ghost_log_compose::nsegs::<TikvP>(crate::protocol::ghost_log_exec::final_log(r))
        && crate::protocol::TiKV::msg_spec::req_of(crate::protocol::ghost_log_compose::seg_label::<TikvP>(crate::protocol::ghost_log_exec::final_log(r), k)) is Some
        && !(crate::protocol::TiKV::msg_spec::req_of(crate::protocol::ghost_log_compose::seg_label::<TikvP>(crate::protocol::ghost_log_exec::final_log(r), k))->Some_0 is Read) implies
        #[trigger] crate::ports::tikv::surface::wide_run::seg_asked(cfg, r, k) by {
        lemma_chost_seg_asked(cfg, x, k);
    }
}

/// [TIO-6.3] THE CONCURRENT HOST'S RUN: the run the atomic invariant holds (`run_inv`, kept by every atomic step of
/// `CHost`), from an empty history, of the first slice, its steps' instants in order, records what the run model asks
/// of a store (its shape, `rx_seg`, `tx_ok`), and its history is certified.
pub proof fn theorem_chost_run(cfg: TCfg, i: int, x: CStore)
    requires cstore_ok(cfg, i, x),
    ensures
        crate::ports::tikv::surface::run_model::run_shape(chost_trun(x)),
        crate::protocol::ghost_log_exec::final_log(chost_trun(x)) == x.st.log,
        crate::ports::tikv::surface::run_model::rx_seg(cfg, chost_trun(x)),
        crate::ports::tikv::surface::run_model::tx_ok(cfg, i, chost_trun(x)),
        crate::protocol::ghost_log_compose::node_cert_from::<TikvP>(crate::protocol::TiKV::ghost_log::proj_init(), crate::protocol::ghost_log_exec::final_log(chost_trun(x)), (cfg, i)),
{
    lemma_chost_shape(cfg, x);
    let r = chost_trun(x);
    assert forall|k: int| 0 <= k < crate::protocol::ghost_log_compose::nsegs::<TikvP>(crate::protocol::ghost_log_exec::final_log(r)) implies #[trigger] crate::ports::tikv::surface::run_model::seg_served(cfg, r, k) by {
        lemma_chost_seg_served(cfg, x, k);
    }
    assert(crate::ports::tikv::surface::store::log_refines(cfg, i, x.st.log));
    assert forall|c: int, w: int| 0 <= c <= crate::protocol::ghost_log_exec::ncalls(r) && 0 <= w < r.sent[c].len() && (#[trigger] r.sent[c][w]) is Rep
        && crate::ports::tikv::surface::run_model::is_status(r.sent[c][w]->Rep_0) implies
        crate::ports::tikv::surface::store::reply_matched(r.logs[c], r.sent[c][w]->Rep_0.rep->Some_0)
        && crate::protocol::TiKV::ghost_log::primary_home(cfg, r.sent[c][w]->Rep_0.rep->Some_0->Status_txn) == i by {
        reveal(run_inv);
        assert(bound_ok(x.st.log, x.ins, x.outs, x.hist, c));
        let b = x.hist[c];
        let rep = x.outs[w].rep->Some_0;
        assert(r.sent[c][w] == crate::ports::tikv::surface::run_model::TWire::Rep(x.outs[w]));
        assert(x.outs.take(b.outs as int)[w] == x.outs[w]);
        assert(crate::ports::tikv::surface::store::reply_matched(x.st.log.take(b.log as int), rep));
        assert(crate::ports::tikv::surface::segments::extends(x.st.log.take(b.log as int), x.st.log));
        crate::ports::tikv::surface::store::lemma_reply_matched_extends(x.st.log.take(b.log as int), x.st.log, rep);
        crate::ports::tikv::surface::run_model::lemma_status_primary(cfg, i, x.st.log, rep);
    }
}

/// [TIO-6.3] The concurrent stores' runs and the environment's, as the run model's node runs.
pub open spec fn chost_runs(cfg: TCfg, xs: Seq<CStore>, env: crate::ports::tikv::surface::run_model::TRun) -> Seq<crate::ports::tikv::surface::run_model::TRun> {
    Seq::new((cfg.n + 1) as nat, |i: int| if i < cfg.n { chost_trun(xs[i]) } else { env })
}

pub proof fn lemma_chosts_runs(cfg: TCfg, xs: Seq<CStore>, env: crate::ports::tikv::surface::run_model::TRun)
    requires
        crate::protocol::TiKV::ghost_log::tcfg_ok(cfg), xs.len() == cfg.n,
        forall|i: int| 0 <= i < cfg.n ==> cstore_ok(cfg, i, #[trigger] xs[i]),
        crate::ports::tikv::surface::run_model::run_shape(env),
        crate::protocol::ghost_log_compose::node_cert_from::<TikvP>(crate::protocol::TiKV::ghost_log::proj_init(), crate::protocol::ghost_log_exec::final_log(env), (cfg, cfg.n)),
    ensures
        chost_runs(cfg, xs, env).len() == cfg.n + 1,
        forall|i: int| 0 <= i < cfg.n + 1 ==> crate::ports::tikv::surface::run_model::run_shape(#[trigger] chost_runs(cfg, xs, env)[i]),
        forall|i: int| 0 <= i < cfg.n ==> crate::ports::tikv::surface::run_model::rx_seg(cfg, #[trigger] chost_runs(cfg, xs, env)[i]),
        forall|i: int| 0 <= i < cfg.n ==> crate::ports::tikv::surface::run_model::tx_ok(cfg, i, #[trigger] chost_runs(cfg, xs, env)[i]),
        crate::protocol::ghost_log_compose::certs_ok::<TikvP>(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env))),
{
    let runs = chost_runs(cfg, xs, env);
    let logs = crate::protocol::ghost_log_exec::finals(runs);
    assert forall|i: int| 0 <= i < cfg.n + 1 implies
        crate::ports::tikv::surface::run_model::run_shape(#[trigger] runs[i]) && (i < cfg.n ==> crate::ports::tikv::surface::run_model::rx_seg(cfg, runs[i]) && crate::ports::tikv::surface::run_model::tx_ok(cfg, i, runs[i]))
        && crate::protocol::ghost_log_compose::node_cert_from::<TikvP>(crate::protocol::TiKV::ghost_log::proj_init(), crate::protocol::ghost_log_exec::final_log(runs[i]), (cfg, i)) by {
        if i < cfg.n {
            assert(cstore_ok(cfg, i, xs[i]));
            theorem_chost_run(cfg, i, xs[i]);
        }
    }
    assert forall|i: int| 0 <= i < cfg.n + 1 implies
        crate::protocol::ghost_log_compose::node_cert_from::<TikvP>(crate::protocol::TiKV::ghost_log::proj_init(), #[trigger] logs[i], (cfg, i)) by {
        assert(logs[i] == crate::protocol::ghost_log_exec::final_log(runs[i]));
        assert(crate::ports::tikv::surface::run_model::run_shape(runs[i]));
    }
}

/// [TIO-6.3] THE RUN THEOREM FOR THE CONCURRENT HOSTS (first slice): `n` concurrent stores, each with the run its atomic
/// invariant holds (`cstore_ok`), and the environment's run; requests carrying only facts that existed before they
/// arrived (`req_ok`): the stores' histories and the environment's, ordered by the instants of the atomic steps that
/// recorded them, form a composed run of the spec.
pub proof fn theorem_chosts_tikv(cfg: TCfg, xs: Seq<CStore>, env: crate::ports::tikv::surface::run_model::TRun) -> (sched: Seq<int>)
    requires
        crate::protocol::TiKV::ghost_log::tcfg_ok(cfg), xs.len() == cfg.n,
        forall|i: int| 0 <= i < cfg.n ==> cstore_ok(cfg, i, #[trigger] xs[i]),
        crate::ports::tikv::surface::run_model::run_shape(env),
        crate::protocol::ghost_log_compose::node_cert_from::<TikvP>(crate::protocol::TiKV::ghost_log::proj_init(), crate::protocol::ghost_log_exec::final_log(env), (cfg, cfg.n)),
        crate::ports::tikv::surface::run_model::req_ok(cfg, chost_runs(cfg, xs, env)),
        crate::protocol::TiKV::run::slice_run(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env))),
        crate::protocol::TiKV::run::env_admitted(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env)),
            crate::protocol::ghost_log_run::stamp_sched(crate::protocol::ghost_log_run::nseg_seq::<TikvP>(cfg,
                crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env))), crate::protocol::ghost_log_exec::exec_stamp(chost_runs(cfg, xs, env)))),
    ensures
        crate::protocol::ghost_log_compose::sched_ok::<TikvP>(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env)), sched),
        crate::protocol::ghost_log_compose::causal::<TikvP>(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env)), sched),
        forall|i: int| 0 <= i < cfg.n + 1 ==> #[trigger] crate::protocol::ghost_log_compose::count(sched, i, sched.len() as int)
            == crate::protocol::ghost_log_compose::nsegs::<TikvP>(crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env))[i]),
{
    lemma_chosts_runs(cfg, xs, env);
    crate::ports::tikv::surface::run_model::theorem_exec_tikv(cfg, chost_runs(cfg, xs, env))
}

// ---------------------------------------------------------------------------------------------------
// [DS-W8] The run theorem for every store action, for the concurrent hosts
// ---------------------------------------------------------------------------------------------------

/// [DS-W8] The send record of the concurrent host's run, for every reply: what a reply handed out says, a segment of
/// the history at that boundary tells (`bound_ok`: the replies handed out by then are matched in the history by then).
pub proof fn lemma_chost_tx_wide(cfg: TCfg, x: CStore)
    requires crun_base(cfg, x),
    ensures crate::ports::tikv::surface::wide_run::tx_wide(chost_trun(x)),
{
    lemma_chost_shape(cfg, x);
    let r = chost_trun(x);
    assert forall|c: int, w: int, p: crate::protocol::TiKV::msg_spec::Rep| 0 <= c <= crate::protocol::ghost_log_exec::ncalls(r) && 0 <= w < r.sent[c].len() && r.sent[c][w] is Rep
        && #[trigger] crate::ports::tikv::surface::wide_run::out_says(r.sent[c][w]->Rep_0, p) implies
        exists|e: int| #[trigger] crate::ports::tikv::surface::store::seg_tells(r.logs[c], e, p) by {
        reveal(run_inv);
        assert(bound_ok(x.st.log, x.ins, x.outs, x.hist, c));
        let b = x.hist[c];
        assert(r.sent[c][w] == crate::ports::tikv::surface::run_model::TWire::Rep(x.outs[w]));
        assert(x.outs.take(b.outs as int)[w] == x.outs[w]);
        let l = x.st.log.take(b.log as int);
        assert(r.logs[c] == l);
        assert(crate::ports::tikv::surface::store::io_out(l, x.outs.take(b.outs as int)));
        assert(x.outs[w].rep is Some ==> crate::ports::tikv::surface::store::reply_matched(l, x.outs[w].rep->Some_0));
        crate::ports::tikv::surface::wide_run::lemma_matched_tells(l, x.outs[w], p);
        let e = choose|e: int| #[trigger] crate::ports::tikv::surface::store::seg_tells(l, e, p);
        assert(crate::ports::tikv::surface::store::seg_tells(r.logs[c], e, p));
    }
}

/// [DS-W8] A concurrent store's run past the first slice: certified, the run the atomic invariant holds from an empty
/// history ([DS-W9] reads among its steps: an update that names no hand-in records reads' segments alone, `recv_ok`).
pub open spec fn cstore_wide_ok(cfg: TCfg, i: int, x: CStore) -> bool {
    &&& st_run_ok(x.st) && x.st.cfg == cfg && x.st.id == i
    &&& crun_base(cfg, x)
}

/// [DS-W8] What such a run records: its shape, the receive record per request, the send record, its certificate.
pub proof fn theorem_chost_run_wide(cfg: TCfg, i: int, x: CStore)
    requires cstore_wide_ok(cfg, i, x),
    ensures
        crate::ports::tikv::surface::run_model::run_shape(chost_trun(x)),
        crate::protocol::ghost_log_exec::final_log(chost_trun(x)) == x.st.log,
        crate::ports::tikv::surface::wide_run::rx_req(cfg, chost_trun(x)),
        crate::ports::tikv::surface::wide_run::tx_wide(chost_trun(x)),
        crate::protocol::ghost_log_compose::node_cert_from::<TikvP>(crate::protocol::TiKV::ghost_log::proj_init(), crate::protocol::ghost_log_exec::final_log(chost_trun(x)), (cfg, i)),
{
    lemma_chost_shape(cfg, x);
    lemma_chost_rx_req(cfg, x);
    lemma_chost_tx_wide(cfg, x);
    assert(crate::ports::tikv::surface::store::log_refines(cfg, i, x.st.log));
}

/// [DS-W8] THE RUN THEOREM FOR THE CONCURRENT HOSTS, EVERY STORE ACTION: `n` concurrent stores, each with the run its
/// atomic invariant holds (`cstore_wide_ok`), and the environment node's run. The premises left are not the stores':
/// the network delivers only what was handed out (`net_req`, `net_rep`), the client could send every request a store
/// answered (`client_backs`), the environment node's claims and the safe point's promise hold where they fall. Then
/// the histories, ordered by the instants of the atomic steps that recorded them, form a composed run of the
/// specification, and the invariant of the specification with messages holds along it.
pub proof fn theorem_chosts_tikv_wide(cfg: TCfg, xs: Seq<CStore>, env: crate::ports::tikv::surface::run_model::TRun) -> (sched: Seq<int>)
    requires
        crate::protocol::TiKV::ghost_log::tcfg_ok(cfg), xs.len() == cfg.n,
        forall|i: int| 0 <= i < cfg.n ==> cstore_wide_ok(cfg, i, #[trigger] xs[i]),
        crate::ports::tikv::surface::run_model::run_shape(env), env.logs[0].len() == 0,
        crate::protocol::ghost_log_compose::node_cert_from::<TikvP>(crate::protocol::TiKV::ghost_log::proj_init(), crate::protocol::ghost_log_exec::final_log(env), (cfg, cfg.n)),
        crate::ports::tikv::surface::msg_run::net_req(cfg, chost_runs(cfg, xs, env)),
        crate::ports::tikv::surface::msg_run::net_rep(cfg, chost_runs(cfg, xs, env)),
        crate::ports::tikv::surface::wide_run::client_backs(cfg, chost_runs(cfg, xs, env)),
        crate::ports::tikv::surface::wide_run::client_reads(cfg, chost_runs(cfg, xs, env)), // [DS-W9]
        crate::protocol::TiKV::run::env_admitted(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env)),
            crate::protocol::ghost_log_run::stamp_sched(crate::protocol::ghost_log_run::nseg_seq::<TikvP>(cfg,
                crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env))), crate::protocol::ghost_log_exec::exec_stamp(chost_runs(cfg, xs, env)))),
        crate::protocol::TiKV::msg_stamp::sp_admitted(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env)),
            crate::protocol::ghost_log_run::stamp_sched(crate::protocol::ghost_log_run::nseg_seq::<TikvP>(cfg,
                crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env))), crate::protocol::ghost_log_exec::exec_stamp(chost_runs(cfg, xs, env)))),
    ensures
        crate::protocol::ghost_log_compose::sched_ok::<TikvP>(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env)), sched),
        crate::protocol::ghost_log_compose::causal::<TikvP>(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env)), sched),
        forall|i: int| 0 <= i < cfg.n + 1 ==> #[trigger] crate::protocol::ghost_log_compose::count(sched, i, sched.len() as int)
            == crate::protocol::ghost_log_compose::nsegs::<TikvP>(crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env))[i]),
        forall|k: int| 0 <= k <= sched.len() ==> crate::protocol::TiKV::msg_spec::msg_inv(cfg,
            #[trigger] crate::protocol::TiKV::msg_stamp::wstate(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env)), crate::protocol::ghost_log_exec::exec_stamp(chost_runs(cfg, xs, env)),
                crate::ports::tikv::surface::wide_run::sends_upto(cfg, chost_runs(cfg, xs, env), cfg.n), sched, k)),
{
    let runs = chost_runs(cfg, xs, env);
    let logs = crate::protocol::ghost_log_exec::finals(runs);
    assert forall|i: int| 0 <= i < cfg.n + 1 implies
        crate::ports::tikv::surface::run_model::run_shape(#[trigger] runs[i]) && (i < cfg.n ==> crate::ports::tikv::surface::wide_run::rx_req(cfg, runs[i]) && crate::ports::tikv::surface::wide_run::tx_wide(runs[i]))
        && crate::protocol::ghost_log_compose::node_cert_from::<TikvP>(crate::protocol::TiKV::ghost_log::proj_init(), crate::protocol::ghost_log_exec::final_log(runs[i]), (cfg, i)) by {
        if i < cfg.n {
            assert(cstore_wide_ok(cfg, i, xs[i]));
            theorem_chost_run_wide(cfg, i, xs[i]);
        }
    }
    assert forall|i: int| 0 <= i < cfg.n + 1 implies
        crate::protocol::ghost_log_compose::node_cert_from::<TikvP>(crate::protocol::TiKV::ghost_log::proj_init(), #[trigger] logs[i], (cfg, i)) by {
        assert(logs[i] == crate::protocol::ghost_log_exec::final_log(runs[i]));
        assert(crate::ports::tikv::surface::run_model::run_shape(runs[i]));
    }
    assert(runs[cfg.n] == env);
    crate::ports::tikv::surface::wide_run::theorem_exec_tikv_records(cfg, runs)
}

// ---------------------------------------------------------------------------------------------------
// [CIO-1] IOMatch at a step of the concurrent host's run, in the library's words (docs/ghost-log/tikv/coupling.md §4.51;
// theory/contract-framework.md §8.6). The sequential host states it as the postcondition of a call (`host_call`); a
// concurrent host cannot (the shared state moves under other threads once the call's atomic step is over), so the step
// here is an atomic step: two neighbouring boundaries of the run the atomic invariant holds.
// ---------------------------------------------------------------------------------------------------

/// [CIO-1] The send half at step `c`: every reply the send record gained at the step is recorded in the history after
/// it (the library's `sent_among`, with the sequential host's reading `out_rec`).
pub open spec fn cstep_sent(x: CStore, c: int) -> bool {
    let b0 = x.hist[c];
    let b1 = x.hist[c + 1];
    crate::protocol::ghost_log_io::sent_among(x.outs.take(b0.outs as int), x.outs.take(b1.outs as int),
        crate::ports::tikv::surface::store::out_rec(x.st.log.take(b1.log as int)))
}

/// [CIO-1] The receive half at step `c`: every segment the history gained at the step reads a request of the receive
/// record (the library's `recvd_within`, with the sequential host's reading `seg_reads`, at the environment the step saw).
pub open spec fn cstep_recvd(cfg: TCfg, x: CStore, c: int) -> bool {
    let b0 = x.hist[c];
    let b1 = x.hist[c + 1];
    crate::protocol::ghost_log_io::recvd_within(x.ins.take(b0.ins as int), x.ins.take(b1.ins as int), b0.log as int,
        x.st.log.take(b1.log as int), crate::ports::tikv::surface::run_model::seg_reads(cfg, b1.env))
}

/// [CIO-1] More than `recvd_within` says: the segments of one step all serve one request, handed in before the step.
pub open spec fn cstep_serves(cfg: TCfg, x: CStore, c: int) -> bool {
    let b0 = x.hist[c];
    let b1 = x.hist[c + 1];
    b1.log == b0.log || (b1.served is Some && b1.served->Some_0 < b0.ins
        && crate::ports::tikv::surface::ready::cmd_ticketed(b1.env, x.ins[b1.served->Some_0 as int])
        && crate::ports::tikv::surface::run_model::slice_eff(b1.env, x.ins[b1.served->Some_0 as int])
        && crate::ports::tikv::surface::run_model::segs_claim(cfg, x.st.log.take(b0.log as int), x.st.log.take(b1.log as int), x.ins[b1.served->Some_0 as int]))
}

/// [CIO-1] A first-slice effect is TSO-ticketed (the sequential host asks it of every live command; the concurrent host
/// admits commands on the stable part of their readiness, and has it for the first slice from the slice itself).
pub proof fn lemma_slice_ticketed(env: Seq<Entry>, cmd: Command)
    requires crate::ports::tikv::surface::run_model::slice_eff(env, cmd),
    ensures crate::ports::tikv::surface::ready::cmd_ticketed(env, cmd),
{
}

/// [CIO-1] THE SEND HALF AT EVERY ATOMIC STEP, with no premise of scope: whatever the step (an arrival, an effect, a
/// decision, a hand-over), of whatever command.
pub proof fn theorem_chost_step_sent(cfg: TCfg, x: CStore, c: int)
    requires run_inv(cfg, x.st.log, x.ins, x.outs, x.hist), 0 <= c < x.hist.len() - 1,
    ensures cstep_sent(x, c),
{
    reveal(run_inv);
    let b0 = x.hist[c];
    let b1 = x.hist[c + 1];
    assert(hist_step(x.hist, c));
    assert(bound_ok(x.st.log, x.ins, x.outs, x.hist, c));
    assert(bound_ok(x.st.log, x.ins, x.outs, x.hist, c + 1));
    let o0 = x.outs.take(b0.outs as int);
    let o1 = x.outs.take(b1.outs as int);
    assert(o0.is_prefix_of(o1));
    crate::ports::tikv::surface::store::lemma_sent_among_io_out(x.st.log.take(b1.log as int), o0, o1);
}

/// [CIO-1] THE RECEIVE HALF AT EVERY ATOMIC STEP of a first-slice run (`crun_ok`: every step that updated the history
/// served a first-slice request): the form the sequential host's `host_call` states, with the same reading.
pub proof fn theorem_chost_step(cfg: TCfg, x: CStore, c: int)
    requires crun_ok(cfg, x), 0 <= c < x.hist.len() - 1,
    ensures cstep_sent(x, c), cstep_recvd(cfg, x, c), cstep_serves(cfg, x, c),
{
    theorem_chost_step_sent(cfg, x, c);
    reveal(run_inv);
    let b0 = x.hist[c];
    let b1 = x.hist[c + 1];
    assert(hist_step(x.hist, c));
    assert(bound_ok(x.st.log, x.ins, x.outs, x.hist, c));
    assert(bound_ok(x.st.log, x.ins, x.outs, x.hist, c + 1));
    assert(recv_ok(cfg, x.st.log, x.ins, x.hist, c));
    let l0 = x.st.log.take(b0.log as int);
    let l1 = x.st.log.take(b1.log as int);
    let i0 = x.ins.take(b0.ins as int);
    let i1 = x.ins.take(b1.ins as int);
    let reads = crate::ports::tikv::surface::run_model::seg_reads(cfg, b1.env);
    assert(i0.is_prefix_of(i1));
    if b1.log == b0.log {
        assert(l1.len() == b0.log);
        crate::protocol::ghost_log_io::lemma_recvd_within_none(i0, i1, l1, reads);
    } else {
        assert(x.hist[c].log < x.hist[c + 1].log);
        assert(b1.served is Some && b1.sl);
        let u = b1.served->Some_0 as int;
        let cmd = x.ins[u];
        assert(i0[u] == cmd);
        assert(i0.contains(cmd));
        lemma_slice_ticketed(b1.env, cmd);
        assert(crate::ports::tikv::surface::segments::extends(l0, l1));
        crate::ports::tikv::surface::run_model::lemma_segs_read(cfg, b1.env, l0, l1, i0, i1, cmd);
        assert(l0.len() == b0.log);
    }
}

// ---------------------------------------------------------------------------------------------------
// [CIO-2] The concurrent hosts on the specification's messages (docs/ghost-log/tikv/dist-spec.md §7.7): the two
// theorems of `surface/msg_run.rs`, stated for the runs the atomic invariants hold
// ---------------------------------------------------------------------------------------------------

/// [CIO-2] THE RUN THEOREM FOR THE CONCURRENT HOSTS ON THE SPECIFICATION'S MESSAGES (first slice): as
/// `theorem_chosts_tikv`, with the network's premise (`net_req`, `net_rep`) and the client's send guard (`client_ok`,
/// the message specification's `can_send_at`) in place of `req_ok`.
pub proof fn theorem_chosts_tikv_msg(cfg: TCfg, xs: Seq<CStore>, env: crate::ports::tikv::surface::run_model::TRun) -> (sched: Seq<int>)
    requires
        crate::protocol::TiKV::ghost_log::tcfg_ok(cfg), xs.len() == cfg.n,
        forall|i: int| 0 <= i < cfg.n ==> cstore_ok(cfg, i, #[trigger] xs[i]),
        crate::ports::tikv::surface::run_model::run_shape(env),
        crate::protocol::ghost_log_compose::node_cert_from::<TikvP>(crate::protocol::TiKV::ghost_log::proj_init(), crate::protocol::ghost_log_exec::final_log(env), (cfg, cfg.n)),
        crate::ports::tikv::surface::msg_run::net_req(cfg, chost_runs(cfg, xs, env)),
        crate::ports::tikv::surface::msg_run::net_rep(cfg, chost_runs(cfg, xs, env)),
        crate::ports::tikv::surface::msg_run::client_ok(cfg, env),
        crate::protocol::TiKV::run::slice_run(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env))),
        crate::protocol::TiKV::run::env_admitted(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env)),
            crate::protocol::ghost_log_run::stamp_sched(crate::protocol::ghost_log_run::nseg_seq::<TikvP>(cfg,
                crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env))), crate::protocol::ghost_log_exec::exec_stamp(chost_runs(cfg, xs, env)))),
    ensures
        crate::protocol::ghost_log_compose::sched_ok::<TikvP>(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env)), sched),
        crate::protocol::ghost_log_compose::causal::<TikvP>(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env)), sched),
        forall|i: int| 0 <= i < cfg.n + 1 ==> #[trigger] crate::protocol::ghost_log_compose::count(sched, i, sched.len() as int)
            == crate::protocol::ghost_log_compose::nsegs::<TikvP>(crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env))[i]),
{
    lemma_chosts_runs(cfg, xs, env);
    assert(chost_runs(cfg, xs, env)[cfg.n as int] == env);
    crate::ports::tikv::surface::msg_run::theorem_exec_tikv_msg(cfg, chost_runs(cfg, xs, env))
}

/// [M6c] THE CONCURRENT HOSTS' RUN IS A BEHAVIOUR OF THE SPECIFICATION WITH MESSAGES (first slice):
/// `msg_run::theorem_exec_tikv_msg_behavior` for the run the atomic invariant holds.
pub proof fn theorem_chosts_tikv_msg_behavior(cfg: TCfg, xs: Seq<CStore>, env: crate::ports::tikv::surface::run_model::TRun) -> (sched: Seq<int>)
    requires
        crate::protocol::TiKV::ghost_log::tcfg_ok(cfg), xs.len() == cfg.n,
        forall|i: int| 0 <= i < cfg.n ==> cstore_ok(cfg, i, #[trigger] xs[i]),
        crate::ports::tikv::surface::run_model::run_shape(env),
        crate::protocol::ghost_log_compose::node_cert_from::<TikvP>(crate::protocol::TiKV::ghost_log::proj_init(), crate::protocol::ghost_log_exec::final_log(env), (cfg, cfg.n)),
        crate::ports::tikv::surface::msg_run::net_req(cfg, chost_runs(cfg, xs, env)),
        crate::ports::tikv::surface::msg_run::net_rep(cfg, chost_runs(cfg, xs, env)),
        crate::ports::tikv::surface::msg_run::client_ok(cfg, env),
        crate::protocol::TiKV::run::slice_run(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env))),
        crate::protocol::TiKV::run::env_admitted(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env)),
            crate::protocol::ghost_log_run::stamp_sched(crate::protocol::ghost_log_run::nseg_seq::<TikvP>(cfg,
                crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env))), crate::protocol::ghost_log_exec::exec_stamp(chost_runs(cfg, xs, env)))),
    ensures ({
        let logs = crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env));
        let r = crate::protocol::TiKV::msg_logs::mrun(cfg, logs, sched, sched.len() as int);
        &&& crate::protocol::TiKV::msg_spec::msg_behavior(cfg, r.0, r.1)
        &&& forall|j: int| 0 <= j <= sched.len() ==> 0 <= #[trigger] crate::protocol::TiKV::msg_logs::mpos(cfg, logs, sched, j) < r.0.len()
            && r.0[crate::protocol::TiKV::msg_logs::mpos(cfg, logs, sched, j)].ds
                == crate::protocol::ghost_log_compose::ds_at::<TikvP>(cfg, logs, sched, j)
    }),
{
    lemma_chosts_runs(cfg, xs, env);
    assert(chost_runs(cfg, xs, env)[cfg.n as int] == env);
    crate::ports::tikv::surface::msg_run::theorem_exec_tikv_msg_behavior(cfg, chost_runs(cfg, xs, env))
}

/// [CIO-2] EVERY `Recv` OF A CONCURRENT STORE'S LOG IS A REQUEST THE CLIENT NODE SENT: `msg_run::theorem_recv_sent` for
/// the run the atomic invariant holds. The stamp is the instant of the atomic step that recorded the segment.
#[verifier::rlimit(40)] // [DS-W9] the module's context grew by the read record; the proof is two lemma calls
pub proof fn theorem_chost_recv_sent(cfg: TCfg, xs: Seq<CStore>, env: crate::ports::tikv::surface::run_model::TRun, i: int, k: int)
    requires
        crate::protocol::TiKV::ghost_log::tcfg_ok(cfg), xs.len() == cfg.n,
        forall|j: int| 0 <= j < cfg.n ==> cstore_ok(cfg, j, #[trigger] xs[j]),
        crate::ports::tikv::surface::run_model::run_shape(env),
        crate::protocol::ghost_log_compose::node_cert_from::<TikvP>(crate::protocol::TiKV::ghost_log::proj_init(), crate::protocol::ghost_log_exec::final_log(env), (cfg, cfg.n)),
        crate::protocol::TiKV::run::slice_run(cfg, crate::protocol::ghost_log_exec::finals(chost_runs(cfg, xs, env))),
        crate::ports::tikv::surface::msg_run::net_req(cfg, chost_runs(cfg, xs, env)),
        0 <= i < cfg.n,
        0 <= k < crate::protocol::ghost_log_compose::nsegs::<TikvP>(xs[i].st.log),
        crate::protocol::TiKV::msg_spec::req_of(crate::protocol::ghost_log_compose::seg_label::<TikvP>(xs[i].st.log, k)) is Some,
        !(crate::protocol::ghost_log_compose::seg_label::<TikvP>(xs[i].st.log, k).action is ReadKey),
    ensures ({
        let fin = xs[i].st.log;
        let m = crate::protocol::TiKV::msg_spec::req_of(crate::protocol::ghost_log_compose::seg_label::<TikvP>(fin, k))->Some_0;
        &&& crate::protocol::ghost_log_compose::seg_trig::<TikvP>(fin, k) matches Some(crate::protocol::ghost_log_core::Entry::Recv(_, m2)) && m2 == m
        &&& exists|y: int, w: int| #[trigger] crate::ports::tikv::surface::msg_run::client_sent(cfg, chost_runs(cfg, xs, env), y, w, m,
                crate::protocol::ghost_log_exec::seg_stamp(chost_runs(cfg, xs, env)[i], k))
    }),
{
    lemma_chosts_runs(cfg, xs, env);
    let runs = chost_runs(cfg, xs, env);
    assert(runs[i] == chost_trun(xs[i]));
    assert(cstore_ok(cfg, i, xs[i]));
    lemma_chost_shape(cfg, xs[i]);
    crate::ports::tikv::surface::msg_run::theorem_recv_sent(cfg, runs, i, k);
}

} // verus!
