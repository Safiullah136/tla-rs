//! [T2-4c] The store in the fine invariant (roadmap §5 T2-4 (c); coupling.md §4.14): the engine's specification
//! state as a ghost value the atomic invariant holds beside the scheduler's, what the live commands and the pending
//! arrivals rest on at it — their readiness (`cmd_ready`), their transactions in use and pairwise disjoint — and how
//! each step keeps it. The premises of the sequential host's steps (`Host::arrive`'s readiness and disjointness)
//! are the arrival event's here, minted as a token under the engine's lock and consumed when the command is slotted.

use vstd::prelude::*;
use vstd::imap::IMap;
use vstd::iset::ISet;
use vstd::resource::Loc;
use crate::protocol::TiKV::ghost_log::{TCfg, Entry, replay};
use crate::ports::tikv::surface::views::MvccView;
use crate::ports::tikv::surface::store::{Engine, store_inv};
use crate::ports::tikv::surface::compose_bridge::{store_composed, lemma_run_wf};
use crate::ports::tikv::surface::ready::{cmd_ready, cmd_has_txn, txns_disjoint, log_frame, lemma_ready_kept};
use crate::ports::tikv::storage::txn::commands::Command;
use super::sched_view::{SchedView, CmdState};
use super::scheduler::{TASKS_SLOTS_NUM, id_index_spec, lemma_slots_num};
use crate::ports::tikv::surface::compose_bridge::{begun, ticketed, authorized, resolve_evidence_at, abort_evidence_keys};
use crate::ports::tikv::surface::drivers::{commit_evidence, abort_evidence, check_ready_log, lite_ready, resolve_ready};
use crate::ports::tikv::surface::abort::{rl_key, rl_txn, rl_cts};

verus! {

broadcast use vstd::iset::group_iset_lemmas, vstd::imap::group_imap_lemmas;

/// The engine's specification state (`Engine`'s spec accessors), as one value.
pub ghost struct StoreSt {
    pub cfg: TCfg,
    pub id: int,
    pub log: Seq<Entry>,
    pub view: MvccView,
    pub env: Seq<Entry>,
    pub sched: Seq<int>,
    pub toks_id: Loc,
}

/// The engine's state as a `StoreSt`.
pub open spec fn st_of<E: Engine>(e: &E) -> StoreSt {
    StoreSt { cfg: e.cfg(), id: e.id(), log: e.log(), view: e.view(), env: e.env(), sched: e.sched(), toks_id: e.toks_id() }
}

/// `run_ok` of the value (drivers.rs): the single store of the configuration, its invariant, its run composed.
pub open spec fn st_run_ok(st: StoreSt) -> bool {
    &&& st.id == 0
    &&& store_inv(st.cfg, 0, st.log, st.view)
    &&& store_composed(st.cfg, st.log, st.env, st.sched)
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

/// The command's transactions are in the set.
pub open spec fn txns_in(cmd: Command, s: ISet<int>) -> bool {
    forall|t: int| #[trigger] cmd_has_txn(cmd, t) ==> s.contains(t)
}

/// The command's transactions.
pub open spec fn txns_of(cmd: Command) -> ISet<int> {
    ISet::new(|t: int| cmd_has_txn(cmd, t))
}

/// The store's side of the invariant: the store's value, the transactions in use (an over-approximation of the
/// live and pending commands' transactions, refreshed under the engine's lock), and the pending arrivals (the
/// requests the environment delivered, not yet slotted), by arrival number.
pub ghost struct StoreView {
    pub st: StoreSt,
    pub in_use: ISet<int>,
    pub arr: IMap<nat, Command>,
}

/// The transactions the live commands and the pending arrivals act for.
pub open spec fn used_txns(v: SchedView, arr: IMap<nat, Command>) -> ISet<int> {
    ISet::new(|t: int|
        (exists|c: u64| (#[trigger] live_cmd(v, c)) is Some && cmd_has_txn(live_cmd(v, c).unwrap(), t))
        || (exists|a: nat| #[trigger] arr.dom().contains(a) && cmd_has_txn(arr[a], t)))
}

/// The store layer of the fine invariant: the run is a behaviour of the spec; the latches' tokens are the store's;
/// every live command and every pending arrival is ready at the store with its transactions in use; the live
/// commands and the pending arrivals act for pairwise distinct transactions.
pub open spec fn store_ok(tok_id: Loc, v: SchedView, sv: StoreView) -> bool {
    &&& st_run_ok(sv.st) && sv.st.toks_id == tok_id
    &&& forall|c: u64| (#[trigger] live_cmd(v, c)) is Some ==>
        cmd_ready(sv.st.cfg, sv.st.log, sv.st.env, live_cmd(v, c).unwrap()) && txns_in(live_cmd(v, c).unwrap(), sv.in_use)
    &&& forall|a: nat| #[trigger] sv.arr.dom().contains(a) ==>
        cmd_ready(sv.st.cfg, sv.st.log, sv.st.env, sv.arr[a]) && txns_in(sv.arr[a], sv.in_use)
    &&& forall|c1: u64, c2: u64| c1 != c2 && (#[trigger] live_cmd(v, c1)) is Some && (#[trigger] live_cmd(v, c2)) is Some ==>
        txns_disjoint(live_cmd(v, c1).unwrap(), live_cmd(v, c2).unwrap())
    &&& forall|a1: nat, a2: nat| a1 != a2 && #[trigger] sv.arr.dom().contains(a1) && #[trigger] sv.arr.dom().contains(a2) ==>
        txns_disjoint(sv.arr[a1], sv.arr[a2])
    &&& forall|c: u64, a: nat| (#[trigger] live_cmd(v, c)) is Some && #[trigger] sv.arr.dom().contains(a) ==>
        txns_disjoint(live_cmd(v, c).unwrap(), sv.arr[a])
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
    assert forall|c1: u64, c2: u64| c1 != c2 && (#[trigger] live_cmd(v1, c1)) is Some && (#[trigger] live_cmd(v1, c2)) is Some implies
        txns_disjoint(live_cmd(v1, c1).unwrap(), live_cmd(v1, c2).unwrap()) by {
        if c1 == c {
            assert(txns_disjoint(live_cmd(v0, c2).unwrap(), sv0.arr[a]));
            assert forall|t: int| !((#[trigger] cmd_has_txn(live_cmd(v1, c1).unwrap(), t)) && cmd_has_txn(live_cmd(v1, c2).unwrap(), t)) by {
                assert(!(cmd_has_txn(live_cmd(v0, c2).unwrap(), t) && cmd_has_txn(sv0.arr[a], t)));
            }
        } else if c2 == c {
            assert(txns_disjoint(live_cmd(v0, c1).unwrap(), sv0.arr[a]));
        }
    }
    assert forall|c1: u64, a2: nat| (#[trigger] live_cmd(v1, c1)) is Some && #[trigger] sv1.arr.dom().contains(a2) implies
        txns_disjoint(live_cmd(v1, c1).unwrap(), sv1.arr[a2]) by {
        if c1 == c { assert(txns_disjoint(sv0.arr[a], sv0.arr[a2])); }
    }
}

/// The environment delivers a request (the arrival event, under the engine's lock): ready at the store, acting for
/// transactions not in use. Its transactions are in use from now on.
pub proof fn lemma_store_ok_arrive(tok_id: Loc, v: SchedView, sv0: StoreView, sv1: StoreView, a: nat, cmd: Command)
    requires
        store_ok(tok_id, v, sv0),
        !sv0.arr.dom().contains(a),
        cmd_ready(sv0.st.cfg, sv0.st.log, sv0.st.env, cmd),
        forall|t: int| #[trigger] cmd_has_txn(cmd, t) ==> !sv0.in_use.contains(t),
        sv1 == (StoreView { in_use: sv0.in_use.union(txns_of(cmd)), arr: sv0.arr.insert(a, cmd), st: sv0.st }),
    ensures store_ok(tok_id, v, sv1),
{
    assert forall|c: u64| (#[trigger] live_cmd(v, c)) is Some implies txns_in(live_cmd(v, c).unwrap(), sv1.in_use) by {
        assert forall|t: int| #[trigger] cmd_has_txn(live_cmd(v, c).unwrap(), t) implies sv1.in_use.contains(t) by {
            assert(sv0.in_use.contains(t));
        }
    }
    assert forall|a2: nat| #[trigger] sv1.arr.dom().contains(a2) implies
        cmd_ready(sv1.st.cfg, sv1.st.log, sv1.st.env, sv1.arr[a2]) && txns_in(sv1.arr[a2], sv1.in_use) by {
        if a2 == a {
            assert forall|t: int| #[trigger] cmd_has_txn(cmd, t) implies sv1.in_use.contains(t) by { assert(txns_of(cmd).contains(t)); }
        } else {
            assert(sv0.arr.dom().contains(a2));
            assert forall|t: int| #[trigger] cmd_has_txn(sv0.arr[a2], t) implies sv1.in_use.contains(t) by { assert(sv0.in_use.contains(t)); }
        }
    }
    assert forall|a1: nat, a2: nat| a1 != a2 && #[trigger] sv1.arr.dom().contains(a1) && #[trigger] sv1.arr.dom().contains(a2) implies
        txns_disjoint(sv1.arr[a1], sv1.arr[a2]) by {
        if a1 == a {
            assert forall|t: int| !((#[trigger] cmd_has_txn(cmd, t)) && cmd_has_txn(sv0.arr[a2], t)) by {
                if cmd_has_txn(sv0.arr[a2], t) { assert(sv0.in_use.contains(t)); }
            }
        } else if a2 == a {
            assert forall|t: int| !((#[trigger] cmd_has_txn(sv0.arr[a1], t)) && cmd_has_txn(cmd, t)) by {
                if cmd_has_txn(sv0.arr[a1], t) { assert(sv0.in_use.contains(t)); }
            }
        }
    }
    assert forall|c: u64, a2: nat| (#[trigger] live_cmd(v, c)) is Some && #[trigger] sv1.arr.dom().contains(a2) implies
        txns_disjoint(live_cmd(v, c).unwrap(), sv1.arr[a2]) by {
        if a2 == a {
            assert forall|t: int| !((#[trigger] cmd_has_txn(live_cmd(v, c).unwrap(), t)) && cmd_has_txn(cmd, t)) by {
                if cmd_has_txn(live_cmd(v, c).unwrap(), t) { assert(sv0.in_use.contains(t)); }
            }
        }
    }
}

/// The transactions in use refreshed to those the live commands and the pending arrivals act for.
pub proof fn lemma_store_ok_gc(tok_id: Loc, v: SchedView, sv0: StoreView, sv1: StoreView)
    requires store_ok(tok_id, v, sv0), sv1 == (StoreView { in_use: used_txns(v, sv0.arr), ..sv0 }),
    ensures store_ok(tok_id, v, sv1),
{
    assert forall|c: u64| (#[trigger] live_cmd(v, c)) is Some implies txns_in(live_cmd(v, c).unwrap(), sv1.in_use) by {
        assert forall|t: int| #[trigger] cmd_has_txn(live_cmd(v, c).unwrap(), t) implies sv1.in_use.contains(t) by {}
    }
    assert forall|a: nat| #[trigger] sv1.arr.dom().contains(a) implies txns_in(sv1.arr[a], sv1.in_use) by {
        assert forall|t: int| #[trigger] cmd_has_txn(sv1.arr[a], t) implies sv1.in_use.contains(t) by {}
    }
}

/// The effect of the live command `c` (its token `Taken`, owned): the history extended by its segments
/// (`log_frame`: it writes at its own transactions' timestamps alone), the environment untouched, the command gone;
/// every other live command and every pending arrival stays ready (`lemma_ready_kept`).
pub proof fn lemma_store_ok_effect(tok_id: Loc, v0: SchedView, v1: SchedView, sv0: StoreView, sv1: StoreView, c: u64)
    requires
        store_ok(tok_id, v0, sv0),
        live_cmd(v0, c) is Some,
        st_run_ok(sv1.st), sv1.st.cfg == sv0.st.cfg, sv1.st.env == sv0.st.env, sv1.st.toks_id == sv0.st.toks_id,
        log_frame(replay(sv0.st.log), replay(sv1.st.log), live_cmd(v0, c).unwrap()),
        live_cmd(v1, c) is None,
        forall|c2: u64| c2 != c && (#[trigger] live_cmd(v1, c2)) is Some ==> live_cmd(v1, c2) == live_cmd(v0, c2),
        sv1.in_use == sv0.in_use, sv1.arr == sv0.arr,
    ensures store_ok(tok_id, v1, sv1),
{
    let e = live_cmd(v0, c).unwrap();
    let cfg = sv0.st.cfg;
    let env = sv0.st.env;
    lemma_run_wf(cfg, sv0.st.log, env, sv0.st.sched);
    assert forall|c2: u64| (#[trigger] live_cmd(v1, c2)) is Some implies
        cmd_ready(sv1.st.cfg, sv1.st.log, sv1.st.env, live_cmd(v1, c2).unwrap()) && txns_in(live_cmd(v1, c2).unwrap(), sv1.in_use) by {
        assert(c2 != c);
        assert(live_cmd(v0, c2) is Some);
        lemma_ready_kept(cfg, sv0.st.log, sv1.st.log, env, live_cmd(v0, c2).unwrap(), e);
    }
    assert forall|a: nat| #[trigger] sv1.arr.dom().contains(a) implies
        cmd_ready(sv1.st.cfg, sv1.st.log, sv1.st.env, sv1.arr[a]) && txns_in(sv1.arr[a], sv1.in_use) by {
        assert(txns_disjoint(e, sv0.arr[a]));
        assert forall|t: int| !((#[trigger] cmd_has_txn(sv0.arr[a], t)) && cmd_has_txn(e, t)) by {
            assert(!(cmd_has_txn(e, t) && cmd_has_txn(sv0.arr[a], t)));
        }
        lemma_ready_kept(cfg, sv0.st.log, sv1.st.log, env, sv0.arr[a], e);
    }
}

/// An environment event (the TSO's or a client's: `begin`, `issue_commit`, `snapshot_ts`, `cancel`): the
/// environment's log grows by one action, the history and the view untouched. Readiness reads the environment's
/// log for evidence alone (`begun`, `ticketed`, `cancelled`: fields that only grow), so it is kept.
pub proof fn lemma_store_ok_env(tok_id: Loc, v: SchedView, sv0: StoreView, sv1: StoreView)
    requires
        store_ok(tok_id, v, sv0),
        st_run_ok(sv1.st), sv1.st.cfg == sv0.st.cfg, sv1.st.log == sv0.st.log, sv1.st.toks_id == sv0.st.toks_id,
        env_grows(sv0.st.env, sv1.st.env),
        sv1.in_use == sv0.in_use, sv1.arr == sv0.arr,
    ensures store_ok(tok_id, v, sv1),
{
    assert forall|c: u64| (#[trigger] live_cmd(v, c)) is Some implies
        cmd_ready(sv1.st.cfg, sv1.st.log, sv1.st.env, live_cmd(v, c).unwrap()) by {
        lemma_ready_env_grows(sv0.st.cfg, sv0.st.log, sv0.st.env, sv1.st.env, live_cmd(v, c).unwrap());
    }
    assert forall|a: nat| #[trigger] sv1.arr.dom().contains(a) implies cmd_ready(sv1.st.cfg, sv1.st.log, sv1.st.env, sv1.arr[a]) by {
        lemma_ready_env_grows(sv0.st.cfg, sv0.st.log, sv0.st.env, sv1.st.env, sv1.arr[a]);
    }
}

/// The environment's replayed evidence grows: what the environment's events leave of the evidence fields.
pub open spec fn env_grows(env0: Seq<Entry>, env1: Seq<Entry>) -> bool {
    &&& forall|t: int| #[trigger] replay(env0).initial_floor.dom().contains(t) ==> replay(env1).initial_floor.dom().contains(t)
    &&& forall|t: int| #[trigger] replay(env0).tickets.dom().contains(t) ==> replay(env1).tickets.dom().contains(t) && replay(env1).tickets[t] == replay(env0).tickets[t]
    &&& forall|t: int| #[trigger] replay(env0).cancelled.contains(t) ==> replay(env1).cancelled.contains(t)
}

/// Readiness is monotone in the environment's evidence.
pub proof fn lemma_ready_env_grows(cfg: TCfg, log: Seq<Entry>, env0: Seq<Entry>, env1: Seq<Entry>, cmd: Command)
    requires cmd_ready(cfg, log, env0, cmd), env_grows(env0, env1),
    ensures cmd_ready(cfg, log, env1, cmd),
{
    match cmd {
        Command::Commit(c) => {
            let t = c.lock_ts.0 as int;
            assert(begun(env1, t));
            assert(ticketed(env1, t, c.commit_ts.0 as int));
        }
        Command::Cleanup(c) => {
            let t = c.start_ts.0 as int;
            if begun(env0, t) { assert(begun(env1, t)); }
            if replay(env0).cancelled.contains(t) { assert(replay(env1).cancelled.contains(t)); }
        }
        Command::Rollback(c) => {
            let t = c.start_ts.0 as int;
            if begun(env0, t) { assert(begun(env1, t)); }
            if replay(env0).cancelled.contains(t) { assert(replay(env1).cancelled.contains(t)); }
            assert(abort_evidence_keys(cfg, log, env1, c.keys@, t));
        }
        Command::CheckTxnStatus(c) => {
            assert(begun(env1, c.lock_ts.0 as int));
        }
        Command::ResolveLockLite(c) => {
            let t = c.start_ts.0 as int;
            if c.commit_ts.0 != 0 { assert(begun(env1, t)); assert(ticketed(env1, t, c.commit_ts.0 as int)); }
            else {
                if begun(env0, t) { assert(begun(env1, t)); }
                if replay(env0).cancelled.contains(t) { assert(replay(env1).cancelled.contains(t)); }
            }
        }
        Command::ResolveLock(c) => {
            let n = c.key_locks@.len() as int;
            assert forall|j: int| 0 <= j < n implies #[trigger] resolve_evidence_at(cfg, log, env1, c.key_locks@, c.txn_status@, j) by {
                assert(resolve_evidence_at(cfg, log, env0, c.key_locks@, c.txn_status@, j));
                let t = rl_txn(c.key_locks@, j).0 as int;
                let cts = rl_cts(c.txn_status@, c.key_locks@, j).0 as int;
                if cts != 0 { assert(begun(env1, t)); assert(ticketed(env1, t, cts)); }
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

} // verus!
