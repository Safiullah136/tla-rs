//! [DS-W3] The requests a command asks for, and the receive record per request
//! (docs/ghost-log/tikv/dist-spec.md §7.16).
//!
//! `cmd_asks` maps a command to the requests of the specification that the segments a store records for it answer.
//! `segs_ask` is the receive record at an effect: every segment the effect adds that answers a request
//! (`msgs::req_of`) answers one the command asks for. One lemma per log builder proves it: each builder appends
//! segments of a fixed set of labels for the command's transaction.
use vstd::prelude::*;
use crate::protocol::TiKV::ghost_log::*;
use crate::protocol::TiKV::msg_spec::{Req, req_of};
use crate::protocol::ghost_log_core::boundaries;
use crate::protocol::ghost_log_compose as gc;
use crate::ports::tikv::storage::txn::commands::Command;
use crate::ports::tikv::storage::txn::commands::acquire_pessimistic_lock_resumed::ResumedPessimisticLockItem;
use crate::ports::tikv::storage::mvcc::Result as MvccResult;
use crate::ports::tikv::storage::mvcc::{MvccTxn, ReleasedLock};
use crate::ports::tikv::storage::kv::Modify;
use crate::ports::tikv::storage::TxnStatus;
use crate::ports::tikv::txn_types::{Key, Lock, Mutation, OldValue, TimeStamp};
use crate::ports::tikv::surface::views::MvccView;
use crate::ports::tikv::surface::couple::{commit_label, prewrite_label, prewrite_async_label, acquire_label, pess_rollback_label,
    prewrite_pess_label, prewrite_pess_async_label};
use crate::ports::tikv::surface::abort::{rl_txn, rl_cts, abort_label, collapse_label, fence_label, push_label,
    fence_log, csl_log, rb_log, cleanup_log, ck_log, rollback_log, resolve_log};
use crate::ports::tikv::surface::compose_bridge::{observe_label, decide_label};
use crate::ports::tikv::surface::segments::{commit_log, pr_log, acq_log, pp_log, prewrite_log, prewrite_log_async, prewrite_log_async_base};
use crate::ports::tikv::surface::pess_async::{pa_rec_log, pa_async_log, pa_log, pa_log_base};
use crate::ports::tikv::surface::resumed::res_log;
use crate::ports::tikv::surface::onepc::{onepc_plog, onepc_dlog, onepc_clog, onepc_log};
use crate::ports::tikv::surface::onepc_fb::{fb_log, onepc_fb_log};
use crate::ports::tikv::surface::onepc_pess::{onepc_p_plog, onepc_p_dlog, onepc_p_log};
use crate::ports::tikv::surface::onepc_pfb::{pfb_prim_log, pfb_rec_log, pfb_log, onepc_pfb_log};

verus! {

// ---------------------------------------------------------------------------------------------------
// A command as the specification's requests
// ---------------------------------------------------------------------------------------------------

/// The requests of a commit of `t` at `cts`: of the primary (`Commit`), of a key (`CommitKey`), and the status the
/// primary's store tells after it. [DS-W7] And the decision: an async commit's client decides the maximum of the
/// minima it was told and sends the commit at it; that command is what carries the decision to the primary's store.
pub open spec fn asks_commit(t: int, cts: int, m: Req) -> bool {
    ||| m == (Req::Commit { txn: t, ts: cts })
    ||| m == (Req::Decide { txn: t, ts: cts })
    ||| (m matches Req::CommitKey { txn, ts, .. } && txn == t && ts == cts)
    ||| m == (Req::Status { txn: t })
}

/// The requests of a rollback of `t`: at the primary a status request (`AbortPrimary`, a fence, a push), the rollback
/// under a fence; at a key the rollback of a decided-against transaction.
pub open spec fn asks_rollback(t: int, m: Req) -> bool {
    ||| m == (Req::Status { txn: t })
    ||| m == (Req::RollbackFenced { txn: t })
    ||| (m matches Req::Rollback { txn, .. } && txn == t)
}

/// The requests of a prewrite of `t`: the classic prewrite of a key and the push of the primary's floor; the async
/// prewrite when the command allows an async commit; the pessimistic lock a pessimistic prewrite takes on a key the
/// transaction had not locked; and, one-phase, the decision and the commits.
pub open spec fn asks_prewrite(t: int, may_async: bool, one_pc: bool, pess: bool, m: Req) -> bool {
    ||| (m matches Req::Prewrite { txn, .. } && txn == t)
    ||| m == (Req::Status { txn: t })
    ||| (may_async && (m matches Req::PrewriteAsync { txn, .. } && txn == t))
    ||| (pess && (m matches Req::Lock { txn, .. } && txn == t))
    ||| (one_pc && (m matches Req::Decide { txn, .. } && txn == t))
    ||| (one_pc && (m matches Req::CommitKey { txn, .. } && txn == t))
    ||| (one_pc && (m matches Req::Commit { txn, .. } && txn == t))
}

/// The requests of the `j`-th lock a `ResolveLock` resolves: its commit at the status' timestamp, or its rollback.
pub open spec fn asks_resolve(statuses: Map<TimeStamp, TimeStamp>, key_locks: Seq<(Key, Lock)>, j: int, m: Req) -> bool {
    if rl_cts(statuses, key_locks, j).0 != 0 { asks_commit(rl_txn(key_locks, j).0 as int, rl_cts(statuses, key_locks, j).0 as int, m) }
    else { asks_rollback(rl_txn(key_locks, j).0 as int, m) }
}

pub open spec fn asks_item(items: Seq<ResumedPessimisticLockItem>, j: int, m: Req) -> bool {
    m matches Req::Lock { txn, .. } && txn == items[j].params.start_ts.0 as int
}

/// THE REQUESTS A COMMAND ASKS FOR: the requests of the specification that the segments a store records for the
/// command answer.
pub open spec fn cmd_asks(cfg: TCfg, cmd: Command, m: Req) -> bool {
    match cmd {
        Command::Prewrite(p) => asks_prewrite(p.start_ts.0 as int, p.secondary_keys is Some || p.try_one_pc, p.try_one_pc, false, m),
        Command::PrewritePessimistic(p) => asks_prewrite(p.start_ts.0 as int, p.secondary_keys is Some || p.try_one_pc, p.try_one_pc, true, m),
        Command::Commit(c) => asks_commit(c.lock_ts.0 as int, c.commit_ts.0 as int, m),
        Command::Cleanup(c) => asks_rollback(c.start_ts.0 as int, m),
        Command::Rollback(c) => asks_rollback(c.start_ts.0 as int, m),
        Command::CheckTxnStatus(c) => asks_rollback(c.lock_ts.0 as int, m),
        Command::CheckSecondaryLocks(c) => asks_rollback(c.start_ts.0 as int, m),
        Command::ResolveLockLite(c) =>
            if c.commit_ts.0 != 0 { asks_commit(c.start_ts.0 as int, c.commit_ts.0 as int, m) }
            else { asks_rollback(c.start_ts.0 as int, m) },
        Command::ResolveLock(c) => exists|j: int| 0 <= j < c.key_locks@.len() && #[trigger] asks_resolve(c.txn_status@, c.key_locks@, j, m),
        Command::AcquirePessimisticLock(c) => m matches Req::Lock { txn, .. } && txn == c.start_ts.0 as int,
        Command::AcquirePessimisticLockResumed(c) => exists|j: int| 0 <= j < c.items@.len() && #[trigger] asks_item(c.items@, j, m),
        _ => false,
    }
}

// ---------------------------------------------------------------------------------------------------
// What a command covers
// ---------------------------------------------------------------------------------------------------

pub open spec fn covers_status(cfg: TCfg, cmd: Command, t: int) -> bool { cmd_asks(cfg, cmd, Req::Status { txn: t }) }

pub open spec fn covers_commit(cfg: TCfg, cmd: Command, t: int, cts: int) -> bool {
    &&& cmd_asks(cfg, cmd, Req::Commit { txn: t, ts: cts })
    &&& forall|k: int| #[trigger] cmd_asks(cfg, cmd, Req::CommitKey { txn: t, ts: cts, key: k })
    &&& covers_status(cfg, cmd, t)
}

pub open spec fn covers_rollback(cfg: TCfg, cmd: Command, t: int) -> bool {
    &&& covers_status(cfg, cmd, t)
    &&& cmd_asks(cfg, cmd, Req::RollbackFenced { txn: t })
    &&& forall|k: int| #[trigger] cmd_asks(cfg, cmd, Req::Rollback { txn: t, key: k })
}

pub open spec fn covers_prewrite(cfg: TCfg, cmd: Command, t: int) -> bool {
    &&& covers_status(cfg, cmd, t)
    &&& forall|k: int| #[trigger] cmd_asks(cfg, cmd, Req::Prewrite { txn: t, key: k })
}

pub open spec fn covers_async(cfg: TCfg, cmd: Command, t: int) -> bool {
    forall|k: int| #[trigger] cmd_asks(cfg, cmd, Req::PrewriteAsync { txn: t, key: k })
}

pub open spec fn covers_lock(cfg: TCfg, cmd: Command, t: int) -> bool {
    forall|k: int| #[trigger] cmd_asks(cfg, cmd, Req::Lock { txn: t, key: k })
}

pub open spec fn covers_decide(cfg: TCfg, cmd: Command, t: int, c: int) -> bool {
    cmd_asks(cfg, cmd, Req::Decide { txn: t, ts: c }) && covers_commit(cfg, cmd, t, c)
}

/// The `j`-th lock of a resolve is covered: its commit at its status, or its rollback.
pub open spec fn covers_resolve(cfg: TCfg, cmd: Command, statuses: Map<TimeStamp, TimeStamp>, key_locks: Seq<(Key, Lock)>, j: int) -> bool {
    if rl_cts(statuses, key_locks, j).0 != 0 { covers_commit(cfg, cmd, rl_txn(key_locks, j).0 as int, rl_cts(statuses, key_locks, j).0 as int) }
    else { covers_rollback(cfg, cmd, rl_txn(key_locks, j).0 as int) }
}

/// What each command covers.
pub proof fn lemma_cmd_covers(cfg: TCfg, cmd: Command)
    ensures
        match cmd {
            Command::Prewrite(p) => covers_prewrite(cfg, cmd, p.start_ts.0 as int)
                && (p.secondary_keys is Some || p.try_one_pc ==> covers_async(cfg, cmd, p.start_ts.0 as int))
                && (p.try_one_pc ==> forall|c: int| #[trigger] covers_decide(cfg, cmd, p.start_ts.0 as int, c)),
            Command::PrewritePessimistic(p) => covers_prewrite(cfg, cmd, p.start_ts.0 as int) && covers_lock(cfg, cmd, p.start_ts.0 as int)
                && (p.secondary_keys is Some || p.try_one_pc ==> covers_async(cfg, cmd, p.start_ts.0 as int))
                && (p.try_one_pc ==> forall|c: int| #[trigger] covers_decide(cfg, cmd, p.start_ts.0 as int, c)),
            Command::Commit(c) => covers_commit(cfg, cmd, c.lock_ts.0 as int, c.commit_ts.0 as int),
            Command::Cleanup(c) => covers_rollback(cfg, cmd, c.start_ts.0 as int),
            Command::Rollback(c) => covers_rollback(cfg, cmd, c.start_ts.0 as int),
            Command::CheckTxnStatus(c) => covers_rollback(cfg, cmd, c.lock_ts.0 as int),
            Command::CheckSecondaryLocks(c) => covers_rollback(cfg, cmd, c.start_ts.0 as int),
            Command::ResolveLockLite(c) =>
                if c.commit_ts.0 != 0 { covers_commit(cfg, cmd, c.start_ts.0 as int, c.commit_ts.0 as int) }
                else { covers_rollback(cfg, cmd, c.start_ts.0 as int) },
            Command::ResolveLock(c) => forall|j: int| 0 <= j < c.key_locks@.len() ==> #[trigger] covers_resolve(cfg, cmd, c.txn_status@, c.key_locks@, j),
            Command::AcquirePessimisticLock(c) => covers_lock(cfg, cmd, c.start_ts.0 as int),
            Command::AcquirePessimisticLockResumed(c) => forall|j: int| 0 <= j < c.items@.len() ==>
                covers_lock(cfg, cmd, (#[trigger] c.items@[j]).params.start_ts.0 as int),
            _ => true,
        },
{
    match cmd {
        Command::ResolveLock(c) => {
            let st = c.txn_status@;
            let kl = c.key_locks@;
            assert forall|j: int| 0 <= j < kl.len() implies #[trigger] covers_resolve(cfg, cmd, st, kl, j) by {
                let t = rl_txn(kl, j).0 as int;
                let cts = rl_cts(st, kl, j).0 as int;
                if rl_cts(st, kl, j).0 != 0 {
                    assert(asks_resolve(st, kl, j, Req::Commit { txn: t, ts: cts }));
                    assert(asks_resolve(st, kl, j, Req::Status { txn: t }));
                    assert forall|k: int| #[trigger] cmd_asks(cfg, cmd, Req::CommitKey { txn: t, ts: cts, key: k }) by {
                        assert(asks_resolve(st, kl, j, Req::CommitKey { txn: t, ts: cts, key: k }));
                    }
                } else {
                    assert(asks_resolve(st, kl, j, Req::Status { txn: t }));
                    assert(asks_resolve(st, kl, j, Req::RollbackFenced { txn: t }));
                    assert forall|k: int| #[trigger] cmd_asks(cfg, cmd, Req::Rollback { txn: t, key: k }) by {
                        assert(asks_resolve(st, kl, j, Req::Rollback { txn: t, key: k }));
                    }
                }
            }
        },
        Command::AcquirePessimisticLockResumed(c) => {
            assert forall|j: int| 0 <= j < c.items@.len() implies covers_lock(cfg, cmd, (#[trigger] c.items@[j]).params.start_ts.0 as int) by {
                let t = c.items@[j].params.start_ts.0 as int;
                assert forall|k: int| #[trigger] cmd_asks(cfg, cmd, Req::Lock { txn: t, key: k }) by {
                    assert(asks_item(c.items@, j, Req::Lock { txn: t, key: k }));
                }
            }
        },
        _ => {},
    }
}

// ---------------------------------------------------------------------------------------------------
// The receive record per request, at an effect
// ---------------------------------------------------------------------------------------------------

/// The label answers no request, or one the command asks for.
pub open spec fn label_asked(cfg: TCfg, label: TLabel, cmd: Command) -> bool {
    req_of(label) is Some ==> cmd_asks(cfg, cmd, req_of(label)->Some_0)
}

/// THE RECEIVE RECORD PER REQUEST: every segment of `l1` past those of `l0` that answers a request answers one the
/// command asks for.
pub open spec fn segs_ask(cfg: TCfg, l0: Seq<Entry>, l1: Seq<Entry>, cmd: Command) -> bool {
    &&& gc::nsegs::<TikvP>(l0) <= gc::nsegs::<TikvP>(l1)
    &&& forall|k: int| gc::nsegs::<TikvP>(l0) <= k < gc::nsegs::<TikvP>(l1) ==> #[trigger] label_asked(cfg, gc::seg_label::<TikvP>(l1, k), cmd)
}

pub proof fn lemma_segs_ask_refl(cfg: TCfg, l: Seq<Entry>, cmd: Command)
    ensures segs_ask(cfg, l, l, cmd),
{
}

// ---------------------------------------------------------------------------------------------------
// [DS-W9] A read's record
// ---------------------------------------------------------------------------------------------------

/// [DS-W9] The label answers no request but a read's.
pub open spec fn label_read(label: TLabel) -> bool {
    req_of(label) is Some ==> req_of(label)->Some_0 is Read
}

/// [DS-W9] THE RECORD OF AN UPDATE THAT NAMES NO COMMAND: every segment of `l1` past those of `l0` that answers a
/// request answers a read (a point read is not a `Command`; its segment is the one a store records for none).
pub open spec fn segs_read(l0: Seq<Entry>, l1: Seq<Entry>) -> bool {
    &&& gc::nsegs::<TikvP>(l0) <= gc::nsegs::<TikvP>(l1)
    &&& forall|k: int| gc::nsegs::<TikvP>(l0) <= k < gc::nsegs::<TikvP>(l1) ==> #[trigger] label_read(gc::seg_label::<TikvP>(l1, k))
}

/// [DS-W9] A `ReadKey` label answers a read.
pub proof fn lemma_label_read(label: TLabel)
    requires label.action is ReadKey,
    ensures label_read(label),
{
    reveal(req_of);
}

/// [DS-W9] A read's segment appended (`action_seg`) keeps the record.
pub proof fn lemma_segs_read_push(cfg: TCfg, l0: Seq<Entry>, l: Seq<Entry>, label: TLabel)
    requires segs_read(l0, l), label_read(label),
    ensures segs_read(l0, action_seg(cfg, l, label)),
{
    let l2 = action_seg(cfg, l, label);
    crate::protocol::TiKV::t0_instance::lemma_action_seg_boundaries(cfg, l, label);
    crate::protocol::TiKV::t0_instance::lemma_action_seg_prefix(cfg, l, label);
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(l);
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(l0);
    assert forall|k: int| gc::nsegs::<TikvP>(l0) <= k < gc::nsegs::<TikvP>(l2) implies
        #[trigger] label_read(gc::seg_label::<TikvP>(l2, k)) by {
        if k < gc::nsegs::<TikvP>(l) {
            gc::lemma_boundaries_adjacent::<TikvP>(l, k);
            assert(boundaries::<TikvP>(l2)[k + 1] == boundaries::<TikvP>(l)[k + 1]);
            assert(0 < gc::seg_hi::<TikvP>(l, k) <= l.len());
            assert(l2[gc::seg_hi::<TikvP>(l, k) - 1] == l[gc::seg_hi::<TikvP>(l, k) - 1]);
            assert(gc::seg_label::<TikvP>(l2, k) == gc::seg_label::<TikvP>(l, k));
            assert(label_read(gc::seg_label::<TikvP>(l, k)));
        } else {
            assert(gc::seg_hi::<TikvP>(l2, k) == l2.len());
            assert(gc::seg_label::<TikvP>(l2, k) == label);
        }
    }
}

/// A segment appended (`action_seg`) whose label is asked keeps the record: the segments before it keep their labels,
/// the new one is the label's.
pub broadcast proof fn lemma_segs_ask_push(cfg: TCfg, l0: Seq<Entry>, l: Seq<Entry>, label: TLabel, cmd: Command)
    requires segs_ask(cfg, l0, l, cmd), label_asked(cfg, label, cmd),
    ensures #[trigger] segs_ask(cfg, l0, action_seg(cfg, l, label), cmd),
{
    let l2 = action_seg(cfg, l, label);
    crate::protocol::TiKV::t0_instance::lemma_action_seg_boundaries(cfg, l, label);
    crate::protocol::TiKV::t0_instance::lemma_action_seg_prefix(cfg, l, label);
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(l);
    crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(l0);
    assert forall|k: int| gc::nsegs::<TikvP>(l0) <= k < gc::nsegs::<TikvP>(l2) implies
        #[trigger] label_asked(cfg, gc::seg_label::<TikvP>(l2, k), cmd) by {
        if k < gc::nsegs::<TikvP>(l) {
            gc::lemma_boundaries_adjacent::<TikvP>(l, k);
            assert(boundaries::<TikvP>(l2)[k + 1] == boundaries::<TikvP>(l)[k + 1]);
            assert(0 < gc::seg_hi::<TikvP>(l, k) <= l.len());
            assert(l2[gc::seg_hi::<TikvP>(l, k) - 1] == l[gc::seg_hi::<TikvP>(l, k) - 1]);
            assert(gc::seg_label::<TikvP>(l2, k) == gc::seg_label::<TikvP>(l, k));
            assert(label_asked(cfg, gc::seg_label::<TikvP>(l, k), cmd));
        } else {
            assert(gc::seg_hi::<TikvP>(l2, k) == l2.len());
            assert(gc::seg_label::<TikvP>(l2, k) == label);
        }
    }
}

/// The record composes: the segments an effect adds, then those a second step adds.
pub proof fn lemma_segs_ask_trans(cfg: TCfg, l0: Seq<Entry>, l1: Seq<Entry>, l2: Seq<Entry>, cmd: Command)
    requires
        segs_ask(cfg, l0, l1, cmd), segs_ask(cfg, l1, l2, cmd),
        crate::ports::tikv::surface::segments::extends(l1, l2),
    ensures segs_ask(cfg, l0, l2, cmd),
{
    assert forall|k: int| gc::nsegs::<TikvP>(l0) <= k < gc::nsegs::<TikvP>(l2) implies
        #[trigger] label_asked(cfg, gc::seg_label::<TikvP>(l2, k), cmd) by {
        crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(l0);
        if k < gc::nsegs::<TikvP>(l1) {
            crate::ports::tikv::surface::run_model::lemma_bounds_extends(l1, l2);
            crate::protocol::ghost_log_core::lemma_boundaries_basic::<TikvP>(l1);
            gc::lemma_boundaries_adjacent::<TikvP>(l1, k);
            assert(boundaries::<TikvP>(l2)[k + 1] == boundaries::<TikvP>(l1)[k + 1]);
            assert(l2[gc::seg_hi::<TikvP>(l1, k) - 1] == l1[gc::seg_hi::<TikvP>(l1, k) - 1]);
            assert(gc::seg_label::<TikvP>(l2, k) == gc::seg_label::<TikvP>(l1, k));
            assert(label_asked(cfg, gc::seg_label::<TikvP>(l1, k), cmd));
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// The labels the hosts record, and the requests they answer
// ---------------------------------------------------------------------------------------------------

/// Each label a host records answers no request or one of its transaction's, of the kind the label is.
pub proof fn lemma_labels_asked()
    ensures
        forall|cfg: TCfg, cmd: Command, k: int, t: int| covers_prewrite(cfg, cmd, t) ==> #[trigger] label_asked(cfg, prewrite_label(k, t), cmd),
        forall|cfg: TCfg, cmd: Command, k: int, t: int| covers_prewrite(cfg, cmd, t) ==> #[trigger] label_asked(cfg, prewrite_pess_label(k, t), cmd),
        forall|cfg: TCfg, cmd: Command, k: int, t: int, mn: int, fb: bool| covers_async(cfg, cmd, t) ==>
            #[trigger] label_asked(cfg, prewrite_async_label(k, t, mn, fb), cmd),
        forall|cfg: TCfg, cmd: Command, k: int, t: int, mn: int, fb: bool| covers_async(cfg, cmd, t) ==>
            #[trigger] label_asked(cfg, prewrite_pess_async_label(k, t, mn, fb), cmd),
        forall|cfg: TCfg, cmd: Command, k: int, t: int, f: int| covers_lock(cfg, cmd, t) ==> #[trigger] label_asked(cfg, acquire_label(k, t, f), cmd),
        forall|cfg: TCfg, cmd: Command, t: int, lower: int| covers_status(cfg, cmd, t) ==> #[trigger] label_asked(cfg, push_label(t, lower), cmd),
        forall|cfg: TCfg, cmd: Command, k: int, t: int| covers_status(cfg, cmd, t) ==> #[trigger] label_asked(cfg, fence_label(k, t), cmd),
        forall|cfg: TCfg, cmd: Command, t: int| covers_status(cfg, cmd, t) ==> #[trigger] label_asked(cfg, observe_label(t), cmd),
        forall|cfg: TCfg, cmd: Command, t: int, c: int| cmd_asks(cfg, cmd, Req::Decide { txn: t, ts: c }) ==>
            #[trigger] label_asked(cfg, decide_label(t, c), cmd),
        forall|cfg: TCfg, cmd: Command, s: Proj, k: int, t: int, cts: int| covers_commit(cfg, cmd, t, cts) ==>
            #[trigger] label_asked(cfg, commit_label(cfg, s, k, t, cts), cmd),
        forall|cfg: TCfg, cmd: Command, k: int, t: int, ev: Ev| covers_rollback(cfg, cmd, t) && !ev.not_all_mins ==>
            #[trigger] label_asked(cfg, abort_label(cfg, k, t, ev), cmd),
        forall|cfg: TCfg, cmd: Command, k: int, t: int| #[trigger] label_asked(cfg, pess_rollback_label(k, t), cmd),
        forall|cfg: TCfg, cmd: Command, k: int, c: int| #[trigger] label_asked(cfg, collapse_label(k, c), cmd),
{
    reveal(req_of);
}

// ---------------------------------------------------------------------------------------------------
// The log builders
// ---------------------------------------------------------------------------------------------------

pub proof fn lemma_commit_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, keys: Seq<Key>, t: int, cts: int, outs: Seq<Option<ReleasedLock>>, j: int,
    cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_commit(cfg, cmd, t, cts),
    ensures segs_ask(cfg, h0, commit_log(cfg, log, keys, t, cts, outs, j), cmd),
    decreases j,
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    if j > 0 { lemma_commit_log_asks(cfg, h0, log, keys, t, cts, outs, j - 1, cmd); }
}

pub proof fn lemma_pr_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, fut: TimeStamp, j: int, cmd: Command)
    requires segs_ask(cfg, h0, log, cmd),
    ensures segs_ask(cfg, h0, pr_log(cfg, log, v, keys, start_ts, fut, j), cmd),
    decreases j,
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    if j > 0 { lemma_pr_log_asks(cfg, h0, log, v, keys, start_ts, fut, j - 1, cmd); }
}

pub proof fn lemma_acq_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, keys: Seq<(Key, bool, bool)>, t: int, states: Seq<Seq<Modify>>, j: int, cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_lock(cfg, cmd, t),
    ensures segs_ask(cfg, h0, acq_log(cfg, log, keys, t, states, j), cmd),
    decreases j,
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    if j > 0 { lemma_acq_log_asks(cfg, h0, log, keys, t, states, j - 1, cmd); }
}

pub proof fn lemma_res_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, items: Seq<ResumedPessimisticLockItem>, states: Seq<Seq<Modify>>, j: int, cmd: Command)
    requires
        segs_ask(cfg, h0, log, cmd), j <= items.len(),
        forall|j2: int| 0 <= j2 < items.len() ==> covers_lock(cfg, cmd, (#[trigger] items[j2]).params.start_ts.0 as int),
    ensures segs_ask(cfg, h0, res_log(cfg, log, items, states, j), cmd),
    decreases j,
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    if j > 0 {
        lemma_res_log_asks(cfg, h0, log, items, states, j - 1, cmd);
        assert(covers_lock(cfg, cmd, items[j - 1].params.start_ts.0 as int));
    }
}

/// The two-phase record of a pessimistic transaction: the conversion (and a push), or the amend.
pub proof fn lemma_pa_rec_log_asks(cfg: TCfg, h0: Seq<Entry>, l: Seq<Entry>, v: MvccView, kb: Seq<u8>, t: int, b: Seq<u8>, cmd: Command)
    requires segs_ask(cfg, h0, l, cmd), covers_prewrite(cfg, cmd, t), covers_lock(cfg, cmd, t),
    ensures segs_ask(cfg, h0, pa_rec_log(cfg, l, v, kb, t, b), cmd),
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
}

pub proof fn lemma_pa_async_log_asks(cfg: TCfg, h0: Seq<Entry>, l: Seq<Entry>, v: MvccView, kb: Seq<u8>, t: int, mn: int, fb: bool, cmd: Command)
    requires segs_ask(cfg, h0, l, cmd), covers_async(cfg, cmd, t), covers_lock(cfg, cmd, t),
    ensures segs_ask(cfg, h0, pa_async_log(cfg, l, v, kb, t, mn, fb), cmd),
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
}

pub proof fn lemma_pp_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, t: int, states: Seq<Seq<Modify>>, j: int, cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_prewrite(cfg, cmd, t), covers_lock(cfg, cmd, t),
    ensures segs_ask(cfg, h0, pp_log(cfg, log, v, ms, t, states, j), cmd),
    decreases j,
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    if j > 0 { lemma_pp_log_asks(cfg, h0, log, v, ms, t, states, j - 1, cmd); }
}

pub proof fn lemma_prewrite_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp,
    outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int, cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_prewrite(cfg, cmd, start_ts.0 as int),
    ensures segs_ask(cfg, h0, prewrite_log(cfg, log, v, ms, start_ts, outs, j), cmd),
    decreases j,
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    if j > 0 { lemma_prewrite_log_asks(cfg, h0, log, v, ms, start_ts, outs, j - 1, cmd); }
}

pub proof fn lemma_prewrite_log_async_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int, cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_prewrite(cfg, cmd, start_ts.0 as int), covers_async(cfg, cmd, start_ts.0 as int),
    ensures segs_ask(cfg, h0, prewrite_log_async(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j), cmd),
    decreases j,
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    if j > 0 { lemma_prewrite_log_async_asks(cfg, h0, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1, cmd); }
    else { assert(segs_ask(cfg, h0, prewrite_log_async_base(cfg, log, ms, start_ts, fb, states, outs), cmd)); }
}

pub proof fn lemma_pa_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, v: MvccView, ms: Seq<Mutation>, start_ts: TimeStamp, primary: Seq<u8>,
    sk: Option<Vec<Vec<u8>>>, fb: int, states: Seq<Seq<Modify>>, outs: Seq<MvccResult<(TimeStamp, OldValue)>>, j: int, cmd: Command)
    requires
        segs_ask(cfg, h0, log, cmd), covers_prewrite(cfg, cmd, start_ts.0 as int), covers_async(cfg, cmd, start_ts.0 as int),
        covers_lock(cfg, cmd, start_ts.0 as int),
    ensures segs_ask(cfg, h0, pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j), cmd),
    decreases j,
{
    let t = start_ts.0 as int;
    if j > 0 {
        lemma_pa_log_asks(cfg, h0, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1, cmd);
        let l = pa_log(cfg, log, v, ms, start_ts, primary, sk, fb, states, outs, j - 1);
        let kb = ms[j - 1].spec_key().0@;
        lemma_pa_async_log_asks(cfg, h0, l, v, kb, t, outs[j - 1].unwrap().0.0 as int, fb < ms.len(), cmd);
        lemma_pa_rec_log_asks(cfg, h0, l, v, kb, t, crate::ports::tikv::surface::pess_async::pa_bytes(states, j - 1), cmd);
    } else {
        lemma_pa_rec_log_asks(cfg, h0, log, v, ms[fb].spec_key().0@, t, crate::ports::tikv::surface::pess_async::pa_bytes(states, fb), cmd);
        assert(segs_ask(cfg, h0, pa_log_base(cfg, log, v, ms, start_ts, fb, states, outs), cmd));
    }
}

pub proof fn lemma_fence_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, old: MvccTxn, new: MvccTxn, j: int,
    cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_status(cfg, cmd, start_ts.0 as int),
    ensures segs_ask(cfg, h0, fence_log(cfg, log, v, kb, start_ts, old, new, j), cmd),
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
}

pub proof fn lemma_csl_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, states: Seq<MvccTxn>, j: int,
    cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_status(cfg, cmd, start_ts.0 as int),
    ensures segs_ask(cfg, h0, csl_log(cfg, log, v, keys, start_ts, states, j), cmd),
    decreases j,
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    if j > 0 {
        lemma_csl_log_asks(cfg, h0, log, v, keys, start_ts, states, j - 1, cmd);
        let l = csl_log(cfg, log, v, keys, start_ts, states, j - 1);
        let vv = crate::ports::tikv::surface::abort::rb_run_view(v, states, j - 1);
        let kb = keys[j - 1].0@;
        let stg = crate::ports::tikv::surface::abort::csl_stages(vv, kb, start_ts, states[j - 1], states[j]);
        let lp = action_seg(cfg, l, pess_rollback_label(kid_of(kb), start_ts.0 as int));
        assert(segs_ask(cfg, h0, lp, cmd));
        lemma_fence_log_asks(cfg, h0, lp, crate::ports::tikv::surface::couple::pess_rollback_view(vv, kb), kb, start_ts,
            crate::ports::tikv::surface::abort::csl_mid(vv, kb, start_ts, states[j - 1], states[j]), states[j], stg - 1, cmd);
        lemma_fence_log_asks(cfg, h0, l, vv, kb, start_ts, states[j - 1], states[j], stg, cmd);
    }
}

pub open spec fn kid_of(kb: Seq<u8>) -> int { crate::ports::tikv::surface::codec::kid(kb) }

pub proof fn lemma_rb_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, collapse_own: bool, collapse_missing: bool,
    old: MvccTxn, new: MvccTxn, j: int, cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_rollback(cfg, cmd, start_ts.0 as int),
    ensures segs_ask(cfg, h0, rb_log(cfg, log, v, kb, start_ts, collapse_own, collapse_missing, old, new, j), cmd),
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
}

pub proof fn lemma_cleanup_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, protect: bool,
    old: MvccTxn, new: MvccTxn, j: int, cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_rollback(cfg, cmd, start_ts.0 as int),
    ensures segs_ask(cfg, h0, cleanup_log(cfg, log, v, kb, start_ts, protect, old, new, j), cmd),
{
    lemma_rb_log_asks(cfg, h0, log, v, kb, start_ts, !protect, !protect, old, new, j, cmd);
}

pub proof fn lemma_ck_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, v: MvccView, kb: Seq<u8>, lock_ts: TimeStamp, caller_start_ts: TimeStamp,
    old: MvccTxn, new: MvccTxn, r: (TxnStatus, Option<ReleasedLock>), j: int, cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_rollback(cfg, cmd, lock_ts.0 as int),
    ensures segs_ask(cfg, h0, ck_log(cfg, log, v, kb, lock_ts, caller_start_ts, old, new, r, j), cmd),
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    lemma_rb_log_asks(cfg, h0, log, v, kb, lock_ts, true, false, old, new, j, cmd);
}

pub proof fn lemma_rollback_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, states: Seq<MvccTxn>, j: int,
    cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_rollback(cfg, cmd, start_ts.0 as int),
    ensures segs_ask(cfg, h0, rollback_log(cfg, log, v, keys, start_ts, states, j), cmd),
    decreases j,
{
    if j > 0 {
        lemma_rollback_log_asks(cfg, h0, log, v, keys, start_ts, states, j - 1, cmd);
        let l = rollback_log(cfg, log, v, keys, start_ts, states, j - 1);
        let vv = crate::ports::tikv::surface::abort::rb_run_view(v, states, j - 1);
        let kb = keys[j - 1].0@;
        lemma_cleanup_log_asks(cfg, h0, l, vv, kb, start_ts, false, states[j - 1], states[j],
            crate::ports::tikv::surface::abort::cu_stages(vv, kb, start_ts, false, states[j - 1], states[j]), cmd);
    }
}

pub proof fn lemma_resolve_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, v: MvccView, key_locks: Seq<(Key, Lock)>, statuses: Map<TimeStamp, TimeStamp>,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>, j: int, cmd: Command)
    requires
        segs_ask(cfg, h0, log, cmd), j <= key_locks.len(),
        forall|j2: int| 0 <= j2 < key_locks.len() ==> #[trigger] covers_resolve(cfg, cmd, statuses, key_locks, j2),
    ensures segs_ask(cfg, h0, resolve_log(cfg, log, v, key_locks, statuses, states, outs, j), cmd),
    decreases j,
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    if j > 0 {
        lemma_resolve_log_asks(cfg, h0, log, v, key_locks, statuses, states, outs, j - 1, cmd);
        let l = resolve_log(cfg, log, v, key_locks, statuses, states, outs, j - 1);
        let vv = crate::ports::tikv::surface::abort::rb_run_view(v, states, j - 1);
        let kb = crate::ports::tikv::surface::abort::rl_key(key_locks, j - 1);
        let t = rl_txn(key_locks, j - 1);
        let cts = rl_cts(statuses, key_locks, j - 1);
        assert(covers_resolve(cfg, cmd, statuses, key_locks, j - 1));
        if cts.0 == 0 {
            let old = crate::ports::tikv::surface::abort::rl_old(key_locks, states, j - 1);
            lemma_cleanup_log_asks(cfg, h0, l, vv, kb, t, false, old, states[j],
                crate::ports::tikv::surface::abort::cu_stages(vv, kb, t, false, old, states[j]), cmd);
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// The one-phase builders
// ---------------------------------------------------------------------------------------------------

pub proof fn lemma_onepc_plog_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, pend: Seq<(Key, Lock, bool)>, t: int, n: int, cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_async(cfg, cmd, t),
    ensures segs_ask(cfg, h0, onepc_plog(cfg, log, pend, t, n), cmd),
    decreases n,
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    if n > 0 { lemma_onepc_plog_asks(cfg, h0, log, pend, t, n - 1, cmd); }
}

pub proof fn lemma_onepc_clog_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, pend: Seq<(Key, Lock, bool)>, t: int, c: int, n: int, cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_commit(cfg, cmd, t, c),
    ensures segs_ask(cfg, h0, onepc_clog(cfg, log, pend, t, c, n), cmd),
    decreases n,
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    if n > 0 { lemma_onepc_clog_asks(cfg, h0, log, pend, t, c, n - 1, cmd); }
}

pub proof fn lemma_onepc_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, pend: Seq<(Key, Lock, bool)>, t: int, c: int, cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_async(cfg, cmd, t), covers_decide(cfg, cmd, t, c),
    ensures segs_ask(cfg, h0, onepc_log(cfg, log, pend, t, c), cmd),
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    lemma_onepc_plog_asks(cfg, h0, log, pend, t, pend.len() as int, cmd);
    assert(segs_ask(cfg, h0, onepc_dlog(cfg, log, pend, t, c), cmd));
    lemma_onepc_clog_asks(cfg, h0, onepc_dlog(cfg, log, pend, t, c), pend, t, c, pend.len() as int, cmd);
}

pub proof fn lemma_fb_log_asks(cfg: TCfg, h0: Seq<Entry>, l0: Seq<Entry>, b: Seq<Modify>, t: int, n: int, cmd: Command)
    requires segs_ask(cfg, h0, l0, cmd), covers_prewrite(cfg, cmd, t), covers_async(cfg, cmd, t),
    ensures segs_ask(cfg, h0, fb_log(cfg, l0, b, t, n), cmd),
    decreases n,
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    if n > 0 { lemma_fb_log_asks(cfg, h0, l0, b, t, n - 1, cmd); }
}

pub proof fn lemma_onepc_fb_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, b: Seq<Modify>, t: int, cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_prewrite(cfg, cmd, t), covers_async(cfg, cmd, t),
    ensures segs_ask(cfg, h0, onepc_fb_log(cfg, log, b, t), cmd),
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    let lp = crate::ports::tikv::surface::onepc_fb::prim_log(cfg, log, b, t);
    assert(segs_ask(cfg, h0, lp, cmd));
    lemma_fb_log_asks(cfg, h0, lp, b, t, b.len() as int, cmd);
}

pub proof fn lemma_onepc_p_plog_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, t: int, n: int, cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_async(cfg, cmd, t), covers_lock(cfg, cmd, t),
    ensures segs_ask(cfg, h0, onepc_p_plog(cfg, log, v, pend, t, n), cmd),
    decreases n,
{
    if n > 0 {
        lemma_onepc_p_plog_asks(cfg, h0, log, v, pend, t, n - 1, cmd);
        lemma_pa_async_log_asks(cfg, h0, onepc_p_plog(cfg, log, v, pend, t, n - 1), v, pend[n - 1].0.0@, t,
            crate::ports::tikv::surface::couple::lock_floor(pend[n - 1].1), false, cmd);
    }
}

pub proof fn lemma_onepc_p_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, v: MvccView, pend: Seq<(Key, Lock, bool)>, t: int, c: int, cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_async(cfg, cmd, t), covers_lock(cfg, cmd, t), covers_decide(cfg, cmd, t, c),
    ensures segs_ask(cfg, h0, onepc_p_log(cfg, log, v, pend, t, c), cmd),
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    lemma_onepc_p_plog_asks(cfg, h0, log, v, pend, t, pend.len() as int, cmd);
    assert(segs_ask(cfg, h0, onepc_p_dlog(cfg, log, v, pend, t, c), cmd));
    lemma_onepc_clog_asks(cfg, h0, onepc_p_dlog(cfg, log, v, pend, t, c), pend, t, c, pend.len() as int, cmd);
}

pub proof fn lemma_pfb_rec_log_asks(cfg: TCfg, h0: Seq<Entry>, l: Seq<Entry>, v: MvccView, t: int, m: Modify, cmd: Command)
    requires segs_ask(cfg, h0, l, cmd), covers_prewrite(cfg, cmd, t), covers_async(cfg, cmd, t), covers_lock(cfg, cmd, t),
    ensures segs_ask(cfg, h0, pfb_rec_log(cfg, l, v, t, m), cmd),
{
    let kb = m->Put_1.0@;
    lemma_pa_async_log_asks(cfg, h0, l, v, kb, t, crate::ports::tikv::surface::couple::lock_floor(crate::ports::tikv::surface::onepc_fb::put_lock(m)), true, cmd);
    lemma_pa_rec_log_asks(cfg, h0, l, v, kb, t, m->Put_2@, cmd);
}

pub proof fn lemma_pfb_log_asks(cfg: TCfg, h0: Seq<Entry>, l0: Seq<Entry>, v: MvccView, b: Seq<Modify>, t: int, n: int, cmd: Command)
    requires segs_ask(cfg, h0, l0, cmd), covers_prewrite(cfg, cmd, t), covers_async(cfg, cmd, t), covers_lock(cfg, cmd, t),
    ensures segs_ask(cfg, h0, pfb_log(cfg, l0, v, b, t, n), cmd),
    decreases n,
{
    if n > 0 {
        lemma_pfb_log_asks(cfg, h0, l0, v, b, t, n - 1, cmd);
        lemma_pfb_rec_log_asks(cfg, h0, pfb_log(cfg, l0, v, b, t, n - 1), v, t, b[n - 1], cmd);
    }
}

pub proof fn lemma_onepc_pfb_log_asks(cfg: TCfg, h0: Seq<Entry>, log: Seq<Entry>, v: MvccView, b: Seq<Modify>, t: int, cmd: Command)
    requires segs_ask(cfg, h0, log, cmd), covers_prewrite(cfg, cmd, t), covers_async(cfg, cmd, t), covers_lock(cfg, cmd, t),
    ensures segs_ask(cfg, h0, onepc_pfb_log(cfg, log, v, b, t), cmd),
{
    broadcast use lemma_segs_ask_push;
    lemma_labels_asked();
    let m = b[crate::ports::tikv::surface::onepc_fb::prim_x(cfg, b, t)];
    lemma_pa_rec_log_asks(cfg, h0, log, v, m->Put_1.0@, t, m->Put_2@, cmd);
    let lp = pfb_prim_log(cfg, log, v, b, t);
    assert(segs_ask(cfg, h0, lp, cmd));
    lemma_pfb_log_asks(cfg, h0, lp, v, b, t, b.len() as int, cmd);
}

} // verus!
