//! [T-slice] The Couple (`coupling.md` §2): a store's applied MVCC state, as a `Snapshot` reads it
//! (`MvccView`), represents the store's node projection of the spec state (`protocol::TiKV::ghost_log::Proj`).
//! Stated as a relation on the fields the storage represents (the locks and their minima, the installed records,
//! the rollbacks; the primary-store fields are read off the primary key's records). Also: the write buffer's
//! effect on a view (`view_after`, the candidate change `Δ` of roadmap §3.2), and the certificate of a commit on
//! one key (`lemma_commit_cert`): the action's local guard holds of the projection, the batch's two entries carry
//! the projection to the action's effect, and the view stays well formed.

use crate::ports::tikv::surface::state_match::coupled;
use vstd::prelude::*;
use crate::protocol::TiKV::model::Action;
use crate::protocol::TiKV::ghost_log::{Proj, TCfg, Ev, TLabel, no_ev, home_of, primary_home, local_guard, local_apply, local_cert};
use crate::protocol::TiKV::compose::{hosted, tx_known, DState, partition_ok, stores_ok, store_ok, global, global_chars, lemma_global_chars};
use crate::protocol::TiKV::model::{State, inv, wf, fenced};
use crate::ports::tikv::surface::codec::{kid, kof, with_ts, ts_of, user_of, is_encoded, write_of, lock_of, short_len, axiom_kid, axiom_kof, axiom_with_ts,
    WRITE_BYTES_OVERHEAD, key_hash};
use vstd::iset::ISet;
use crate::ports::tikv::surface::views::{MvccView, lock_at, write_at, has_version, view_ok, write_matches, is_newest_data, is_data, no_data_below, newest_writer, TTL_BOUND, fence_target, key_same, lock_marks_ok, rb_marked, lemma_lock_marks_of_key_same, lemma_lock_marks_fresh};
use crate::ports::tikv::surface::codec::{pess_lock_bytes, pess_record, axiom_pess_lock_bytes}; // [T4b]
use crate::ports::tikv::txn_types::PessimisticLock; // [T4b]
use crate::protocol::TiKV::ghost_log::acquired_fut_local; // [T4b]
pub use crate::ports::tikv::surface::views::{rolls_back, plain_rollback}; // [T3b-5] moved into the views (the lock marks read them)
use crate::protocol::TiKV::model::Read;
use crate::protocol::TiKV::ghost_log::{readable_local, latest_local};
use crate::ports::tikv::txn_types::{TsSet, ts_set_has, lock_lets_through};
use crate::ports::tikv::txn_types::{Lock, LockType, Write, WriteType, TimeStamp, LastChange, protected_write};
use crate::ports::tikv::storage::kv::{Modify, cf_size};
use crate::ports::tikv::storage::mvcc::{MvccTxn, ReleasedLock, pending_lock};
use crate::ports::tikv::txn_types::Key;
use crate::ports::tikv::shims::engine_traits::{CF_LOCK, CF_WRITE, CF_DEFAULT};

verus! {

broadcast use axiom_kid, axiom_kof, axiom_with_ts;

// ---------------------------------------------------------------------------------------------------
// The Couple
// ---------------------------------------------------------------------------------------------------

/// Key `k` of the spec is hosted by store `i`.
pub open spec fn mine(cfg: TCfg, i: int, k: int) -> bool { hosted(cfg, k) && home_of(cfg, k) == i }

/// The transaction a lock record belongs to.
pub open spec fn lock_txn(l: Lock) -> int { l.ts.0 as int }

/// The minimum a lock record puts on its transaction's commit timestamp (`coupling.md` §2: `max(min_commit_ts,
/// ts + 1)`).
pub open spec fn lock_floor(l: Lock) -> int {
    if l.min_commit_ts.0 as int > l.ts.0 as int + 1 { l.min_commit_ts.0 as int } else { l.ts.0 as int + 1 }
}

/// [1PC-3] A classic lock record at a secondary of its transaction whose minimum exceeds the transaction's initial floor:
/// what a one-phase prewrite's fallback leaves (`fallback_1pc_locks` writes the pending locks as classic records that
/// keep their computed minima). Its spec counterpart is a fallen-back transaction's per-key minimum (`PrewriteAsync`
/// with `fallen_back`): a read fence and a commit floor at the key. (A primary's raised minimum is the transaction's
/// floor, `PushMin`; no other classic record at a secondary has a minimum above the floor: the client contract.)
pub open spec fn raised_classic(cfg: TCfg, k: int, l: Lock) -> bool {
    &&& !l.use_async_commit
    &&& l.lock_type != LockType::Pessimistic // [T4b] a pessimistic record's minimum is not coupled (pessimistic.md §4)
    &&& tx_known(cfg, lock_txn(l))
    &&& cfg.one_pc.contains(lock_txn(l)) // a one-phase transaction's (the client contract `TCfg::one_pc`)
    &&& k != cfg.c[lock_txn(l)].primary
    &&& lock_floor(l) > cfg.c[lock_txn(l)].initial_floor
}

/// [1PC-3] The record carries a per-key minimum in the projection: an async-commit record, or a raised classic one.
pub open spec fn has_min(cfg: TCfg, k: int, l: Lock) -> bool { l.use_async_commit || raised_classic(cfg, k, l) }

/// [T4b] A pessimistic lock record (`acquire_pessimistic_lock`'s).
pub open spec fn is_pess_lock(l: Lock) -> bool { l.lock_type == LockType::Pessimistic }

/// A data lock: the transaction writes the key (`Put` / `Delete`); a `Lock` lock only reads it.
pub open spec fn is_data_lock(l: Lock) -> bool { l.lock_type == LockType::Put || l.lock_type == LockType::Delete }

/// A data record (`Put` / `Delete`).
pub open spec fn is_data_write(w: Write) -> bool { w.write_type == WriteType::Put || w.write_type == WriteType::Delete }

/// The record at `(kb, c)` installs transaction `t`'s write of `kb`: a non-rollback record whose start timestamp
/// is `t`.
pub open spec fn installs(v: MvccView, kb: Seq<u8>, t: int, c: int) -> bool {
    &&& has_version(v, kb, c)
    &&& write_at(v, kb, c).unwrap().start_ts.0 as int == t
    &&& write_at(v, kb, c).unwrap().write_type != WriteType::Rollback
}


/// The Couple: the view `v` of store `i` represents projection `s` (`coupling.md` §2, row by row).
pub open spec fn couple(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool {
    // the lock on a hosted key: present iff a lock record is; of the record's transaction, with the record's minimum
    &&& forall|k: int| mine(cfg, i, k) ==> (#[trigger] s.locks.dom().contains(k) <==> lock_at(v, kof(k)) is Some)
    &&& forall|k: int| mine(cfg, i, k) && #[trigger] s.locks.dom().contains(k) ==>
        s.locks[k] == lock_txn(lock_at(v, kof(k)).unwrap())
        && s.lock_min.dom().contains(k)
        // [T4b] a prewrite record's minimum (a pessimistic one's is not coupled: pessimistic.md §4)
        && (!is_pess_lock(lock_at(v, kof(k)).unwrap()) ==> s.lock_min[k] == lock_floor(lock_at(v, kof(k)).unwrap()))
    // [T4b] the pessimistic mark on a hosted key: present iff the record is a pessimistic one, with its `for_update_ts`,
    // which is its transaction's conflict point on the key
    &&& forall|k: int| mine(cfg, i, k) ==> (#[trigger] s.pess.dom().contains(k) <==>
        (lock_at(v, kof(k)) is Some && is_pess_lock(lock_at(v, kof(k)).unwrap())))
    &&& forall|k: int| mine(cfg, i, k) && #[trigger] s.pess.dom().contains(k) ==>
        s.pess[k] == lock_at(v, kof(k)).unwrap().for_update_ts.0
        && s.cp.dom().contains((s.locks[k], k)) && s.cp[(s.locks[k], k)] == s.pess[k]
        // a pessimistic lock's minimum: the start's floor
        && tx_known(cfg, s.locks[k]) && s.lock_min[k] == cfg.c[s.locks[k]].initial_floor
    // [T4c-H3l] a pessimistic lock record at a secondary carries a floor at most its transaction's (the acquire's request
    // contract: its minimum at most the transaction's floor; a primary's record may be pushed above it). What a
    // conversion reads: TiKV keeps the larger of the record's and the request's minimum
    &&& forall|k: int| mine(cfg, i, k) && #[trigger] s.pess.dom().contains(k) && k != cfg.c[s.locks[k]].primary ==>
        lock_floor(lock_at(v, kof(k)).unwrap()) <= cfg.c[s.locks[k]].initial_floor
    // [T4c] a pessimistic lock's transaction has no rollback on the key (the acquire refuses after one; a rollback of the
    // locker takes the lock with it): what `check_secondary_locks` over the lock reads
    &&& forall|k: int| mine(cfg, i, k) && #[trigger] s.pess.dom().contains(k) ==> !rolls_back(v, kof(k), s.locks[k])
    // [T3b] the async minimum on a hosted key: present iff the lock record is an async-commit one (`use_async_commit`),
    // [1PC-3] or a raised classic one (a one-phase fallback's), and then the record's minimum
    &&& forall|k: int| mine(cfg, i, k) ==> (#[trigger] s.mins.dom().contains(k) <==>
        (lock_at(v, kof(k)) is Some && has_min(cfg, k, lock_at(v, kof(k)).unwrap())))
    &&& forall|k: int| mine(cfg, i, k) && #[trigger] s.mins.dom().contains(k) ==> s.mins[k] == lock_floor(lock_at(v, kof(k)).unwrap())
    // the installed records of a hosted key, with their commit timestamps
    &&& forall|t: int, k: int| mine(cfg, i, k) ==>
        (#[trigger] s.installed.dom().contains((t, k)) <==> exists|c: int| #[trigger] installs(v, kof(k), t, c))
    &&& forall|t: int, k: int, c: int| mine(cfg, i, k) && #[trigger] installs(v, kof(k), t, c) ==>
        s.installed.dom().contains((t, k)) && s.installed[(t, k)] == c
    // the rollbacks of a hosted key: a spec rollback or [T3b-3] a fence (`check_secondary_locks`'s protected record at a
    // secondary) is a rollback record; a rollback record is one of the two; a fence's record is protected
    &&& forall|t: int, k: int| mine(cfg, i, k) ==> (#[trigger] s.rollback.contains((t, k)) ==> rolls_back(v, kof(k), t))
    &&& forall|t: int, k: int| mine(cfg, i, k) ==> (#[trigger] s.fence.contains((t, k)) ==>
        rolls_back(v, kof(k), t) && !plain_rollback(v, kof(k), t)) // [T3b-5] a fence is never collapsed
    &&& forall|t: int, k: int| mine(cfg, i, k) && #[trigger] rolls_back(v, kof(k), t) ==> s.rollback.contains((t, k)) || s.fence.contains((t, k))
    // the primary-store fields: a transaction's commit is its primary's installed record, its abort its primary's
    // rollback
    // [T3b-4 step 2] or the decision (`DecideAsync`): committed before the record lands on the primary
    &&& forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i ==>
        (#[trigger] s.commits.dom().contains(t) <==> s.installed.dom().contains((t, cfg.c[t].primary)) || s.decided.dom().contains(t))
    &&& forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] s.commits.dom().contains(t) && s.installed.dom().contains((t, cfg.c[t].primary)) ==>
        s.commits[t] == s.installed[(t, cfg.c[t].primary)]
    // [T1c] the abort: a rollback record of `t` on its primary says `t` aborted; an aborted `t` has that record, or
    // (the record collapsed, `Collapse`) a later version on its primary (the collapsing rollback's, or a commit's)
    &&& forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && rolls_back(v, kof(cfg.c[t].primary), t) ==>
        #[trigger] s.aborted.contains(t)
    &&& forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] s.aborted.contains(t) ==>
        rolls_back(v, kof(cfg.c[t].primary), t) || exists|c: int| #[trigger] has_version(v, kof(cfg.c[t].primary), c) && c > t
    // [T1c] [PL-2] the lock on a transaction's primary is an aborted transaction's only if its client gave it up
    // (`giveup_lock`), with the two clauses that keep it (`giveup_plain`, `giveup_gone`)
    &&& giveup_lock(cfg, i, s)
    &&& giveup_plain(cfg, i, v, s)
    &&& giveup_gone(cfg, i, v, s)
    // [PL-2] a pushed transaction keeps its primary, or its commit, or a protected record there (`push_held`)
    &&& push_held(cfg, i, v, s)
    // the client contract: a lock's / a record's kind says whether the key is one the transaction writes
    &&& forall|k: int| mine(cfg, i, k) && #[trigger] s.locks.dom().contains(k) && tx_known(cfg, s.locks[k])
        && !is_pess_lock(lock_at(v, kof(k)).unwrap()) ==> // [T4b] a prewrite record's kind
        (is_data_lock(lock_at(v, kof(k)).unwrap()) <==> cfg.c[s.locks[k]].data_keys.contains(k))
    &&& forall|t: int, k: int, c: int| mine(cfg, i, k) && tx_known(cfg, t) && #[trigger] installs(v, kof(k), t, c) ==>
        (is_data_write(write_at(v, kof(k), c).unwrap()) <==> cfg.c[t].data_keys.contains(k))
    // [T3b-5 step 3c (C)] the client contract through the prewrite: the lock on a transaction's primary names the key as
    // the transaction's primary (`Lock::primary`), so `rollback_lock` protects its record there
    // (`key.is_encoded_from(lock.primary)`); the lock at a secondary may name it or not
    &&& forall|k: int| mine(cfg, i, k) && #[trigger] s.locks.dom().contains(k) && tx_known(cfg, s.locks[k]) && k == cfg.c[s.locks[k]].primary ==>
        crate::ports::tikv::surface::codec::enc_key(lock_at(v, kof(k)).unwrap().primary@) == kof(k)
}

/// [T1c] [PL-2] The lock on a transaction's primary is an aborted transaction's only if its client gave it up. TiKV refuses
/// a prewrite after the rollback (by the record, or by the newer version that collapsed it) and an acquire while the
/// record stands; only the client's own rollback leaves a record that can be collapsed (pessimistic.md §5.9).
/// `CommitPrimary`'s `!aborted` is read from this and the client contract (no commit after the client's own rollback).
/// The spec does not state it.
pub open spec fn giveup_lock(cfg: TCfg, i: int, s: Proj) -> bool {
    forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] s.locks.dom().contains(cfg.c[t].primary)
        && s.locks[cfg.c[t].primary] == t && s.aborted.contains(t) ==> s.gave_up.contains(t)
}

/// [PL-2] An unprotected rollback record of a transaction on its primary is its client's: `BatchRollback` with the lock
/// missing (with the lock the record is protected; the resolvers roll a primary back only after its abort).
pub open spec fn giveup_plain(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool {
    forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] plain_rollback(v, kof(cfg.c[t].primary), t)
        ==> s.gave_up.contains(t)
}

/// [PL-2] An aborted transaction whose record on its primary is gone (collapsed: only an unprotected record is) was given
/// up by its client.
pub open spec fn giveup_gone(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool {
    forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] s.aborted.contains(t)
        && !rolls_back(v, kof(cfg.c[t].primary), t) ==> s.gave_up.contains(t)
}

/// [PL-2] A pushed transaction holds its primary with a prewrite lock (`PushMin` pushes the transaction's own lock there), or
/// committed, or was rolled back over that lock: a protected record (the lock names its primary), which nothing collapses.
/// What makes a fresh acquire on a primary one of an unpushed transaction (the acquire refuses after any rollback record).
pub open spec fn push_held(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool {
    forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] s.pushed.dom().contains(t) ==>
        (s.locks.dom().contains(cfg.c[t].primary) && s.locks[cfg.c[t].primary] == t && !s.pess.dom().contains(cfg.c[t].primary))
        || s.commits.dom().contains(t)
        || (rolls_back(v, kof(cfg.c[t].primary), t) && !plain_rollback(v, kof(cfg.c[t].primary), t))
}

/// [PL-2] `push_held` across a step that leaves `pushed` as it was, commits nothing away, keeps every protected record, and
/// keeps each pushed transaction's prewrite lock on its primary (or commits the transaction).
pub proof fn lemma_push_keep(cfg: TCfg, i: int, v: MvccView, s: Proj, v_: MvccView, s_: Proj)
    requires
        push_held(cfg, i, v, s),
        // `pushed` as it was, or a push of a transaction holding its primary with a prewrite lock (an async prewrite's)
        forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] s_.pushed.dom().contains(t) ==> s.pushed.dom().contains(t)
            || (s_.locks.dom().contains(cfg.c[t].primary) && s_.locks[cfg.c[t].primary] == t && !s_.pess.dom().contains(cfg.c[t].primary)),
        s.commits.dom().subset_of(s_.commits.dom()),
        forall|kb: Seq<u8>, t: int| #[trigger] rolls_back(v, kb, t) && !plain_rollback(v, kb, t) ==> rolls_back(v_, kb, t) && !plain_rollback(v_, kb, t),
        forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] s.pushed.dom().contains(t)
            && s.locks.dom().contains(cfg.c[t].primary) && s.locks[cfg.c[t].primary] == t && !s.pess.dom().contains(cfg.c[t].primary) ==>
            (s_.locks.dom().contains(cfg.c[t].primary) && s_.locks[cfg.c[t].primary] == t && !s_.pess.dom().contains(cfg.c[t].primary))
            || s_.commits.dom().contains(t)
            || (rolls_back(v_, kof(cfg.c[t].primary), t) && !plain_rollback(v_, kof(cfg.c[t].primary), t)),
    ensures push_held(cfg, i, v_, s_),
{
    assert forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] s_.pushed.dom().contains(t) implies
        (s_.locks.dom().contains(cfg.c[t].primary) && s_.locks[cfg.c[t].primary] == t && !s_.pess.dom().contains(cfg.c[t].primary))
        || s_.commits.dom().contains(t)
        || (rolls_back(v_, kof(cfg.c[t].primary), t) && !plain_rollback(v_, kof(cfg.c[t].primary), t)) by {
        if s.pushed.dom().contains(t) && rolls_back(v, kof(cfg.c[t].primary), t) && !plain_rollback(v, kof(cfg.c[t].primary), t) {
            assert(rolls_back(v_, kof(cfg.c[t].primary), t) && !plain_rollback(v_, kof(cfg.c[t].primary), t));
        }
    }
}

/// [PL-2] `push_held` across a lock-only step (the write column as it was) that leaves `pushed` as it was and keeps each pushed
/// transaction's prewrite lock on its primary.
pub proof fn lemma_push_keep_writes(cfg: TCfg, i: int, v: MvccView, s: Proj, v_: MvccView, s_: Proj)
    requires
        push_held(cfg, i, v, s),
        forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] s_.pushed.dom().contains(t) ==> s.pushed.dom().contains(t)
            || (s_.locks.dom().contains(cfg.c[t].primary) && s_.locks[cfg.c[t].primary] == t && !s_.pess.dom().contains(cfg.c[t].primary)),
        s.commits.dom().subset_of(s_.commits.dom()),
        v_.write == v.write,
        forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] s.pushed.dom().contains(t)
            && s.locks.dom().contains(cfg.c[t].primary) && s.locks[cfg.c[t].primary] == t && !s.pess.dom().contains(cfg.c[t].primary) ==>
            s_.locks.dom().contains(cfg.c[t].primary) && s_.locks[cfg.c[t].primary] == t && !s_.pess.dom().contains(cfg.c[t].primary),
    ensures push_held(cfg, i, v_, s_),
{
    assert forall|kb: Seq<u8>, t: int| #[trigger] rolls_back(v, kb, t) && !plain_rollback(v, kb, t) implies rolls_back(v_, kb, t) && !plain_rollback(v_, kb, t) by {
        assert(has_version(v_, kb, t) == has_version(v, kb, t));
    }
    lemma_push_keep(cfg, i, v, s, v_, s_);
}

/// [PL-2] The two record clauses carried across a step that keeps every rollback record (`rolls_back`), adds no unprotected
/// one, and leaves `aborted` and `gave_up` as they were (or `gave_up` larger).
pub proof fn lemma_giveup_keep(cfg: TCfg, i: int, v: MvccView, s: Proj, v_: MvccView, s_: Proj)
    requires
        giveup_plain(cfg, i, v, s), giveup_gone(cfg, i, v, s),
        s_.aborted == s.aborted, s.gave_up.subset_of(s_.gave_up),
        forall|kb: Seq<u8>, t: int| #[trigger] rolls_back(v, kb, t) ==> rolls_back(v_, kb, t),
        forall|kb: Seq<u8>, t: int| #[trigger] plain_rollback(v_, kb, t) ==> plain_rollback(v, kb, t),
    ensures giveup_plain(cfg, i, v_, s_), giveup_gone(cfg, i, v_, s_),
{
    assert forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] plain_rollback(v_, kof(cfg.c[t].primary), t)
        implies s_.gave_up.contains(t) by {
        assert(plain_rollback(v, kof(cfg.c[t].primary), t));
    }
    assert forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] s_.aborted.contains(t)
        && !rolls_back(v_, kof(cfg.c[t].primary), t) implies s_.gave_up.contains(t) by {
        if rolls_back(v, kof(cfg.c[t].primary), t) { assert(rolls_back(v_, kof(cfg.c[t].primary), t)); }
    }
}

/// [PL-2] The same for a step that leaves the write column as it was (the lock-only steps: prewrite, acquire, the
/// pessimistic rollback, the push, the conversion).
pub proof fn lemma_giveup_keep_writes(cfg: TCfg, i: int, v: MvccView, s: Proj, v_: MvccView, s_: Proj)
    requires
        giveup_plain(cfg, i, v, s), giveup_gone(cfg, i, v, s),
        s_.aborted == s.aborted, s.gave_up.subset_of(s_.gave_up),
        v_.write == v.write,
    ensures giveup_plain(cfg, i, v_, s_), giveup_gone(cfg, i, v_, s_),
{
    assert forall|kb: Seq<u8>, t: int| #[trigger] rolls_back(v, kb, t) implies rolls_back(v_, kb, t) by {
        assert(has_version(v_, kb, t) == has_version(v, kb, t));
    }
    assert forall|kb: Seq<u8>, t: int| #[trigger] plain_rollback(v_, kb, t) implies plain_rollback(v, kb, t) by {
        assert(has_version(v_, kb, t) == has_version(v, kb, t));
    }
    lemma_giveup_keep(cfg, i, v, s, v_, s_);
}

/// The facts a store's projection carries, as the exec certificates use them: the spec invariant's (`store_facts_g`).
/// [PL-2] CS-3's `prim_lock_live` (a transaction holding its primary's lock is not aborted) is gone: it held only under
/// P-1, and TiKV grants a late acquire on a primary whose client's rollback record was collapsed (findings.md T-3, the
/// second variant). The Couple's T1c clause says what holds instead (the client gave the transaction up).
pub open spec fn store_facts(cfg: TCfg, i: int, s: Proj) -> bool {
    &&& store_facts_g(cfg, i, s)
}

/// The facts of the spec's invariant a store's projection carries (`model.rs`, `wf`), as the exec certificates use
/// them: a locked key is not installed for its locker, and a primary locked by `t` carries no rollback of `t`. To
/// be proved of every reachable composed state by the composition (`compose.rs`; an obligation of acceptance
/// point 1, `coupling.md` §5).
pub open spec fn store_facts_g(cfg: TCfg, i: int, s: Proj) -> bool {
    &&& forall|k: int| #[trigger] s.locks.dom().contains(k) ==>
        tx_known(cfg, s.locks[k])
        && !s.installed.dom().contains((s.locks[k], k))
        && (k == cfg.c[s.locks[k]].primary ==> !s.rollback.contains((s.locks[k], k)))
    // an installed record's transaction is known (`partition_ok`)
    &&& forall|p: (int, int)| #[trigger] s.installed.dom().contains(p) ==> tx_known(cfg, p.0)
    // [T1c] a rollback record's transaction is known (it began: `wf`)
    &&& forall|p: (int, int)| #[trigger] s.rollback.contains(p) ==> tx_known(cfg, p.0)
    // [T3b-3] a fence is a known transaction's, at one of its secondaries (`wf`)
    &&& forall|p: (int, int)| #[trigger] s.fence.contains(p) ==> tx_known(cfg, p.0) && cfg.c[p.0].keys.contains(p.1) && p.1 != cfg.c[p.0].primary
    // [T3b-4 step 2] a decided transaction holds its primary with a minimum (an async lock) until its commit lands there:
    // what keeps the abort side off a decided transaction (its primary's lock is not a classic one)
    &&& forall|t: int| #[trigger] s.decided.dom().contains(t) ==> tx_known(cfg, t) && (s.installed.dom().contains((t, cfg.c[t].primary))
        || (s.locks.dom().contains(cfg.c[t].primary) && s.locks[cfg.c[t].primary] == t && s.mins.dom().contains(cfg.c[t].primary)))
    // [T3b-4 step 2b] the authority is the store's own commit (`authority_sound`); a decided transaction's status is its
    // own authority (`wf`): the decision authorizes `ResolveCommit` at every key, the primary's included
    &&& forall|t: int| #[trigger] s.commit_auth.dom().contains(t) ==> s.commits.dom().contains(t) && s.commit_auth[t] == s.commits[t]
    &&& forall|t: int| #[trigger] s.decided.dom().contains(t) ==> s.commit_auth.dom().contains(t) && s.commit_auth[t] == s.decided[t]
    // [T3b-4 step 2b-3] the abort authority is of aborted transactions (`authority_sound`); a minimum is a lock's (`wf`)
    &&& forall|t: int| #[trigger] s.abort_auth.contains(t) ==> s.aborted.contains(t)
    &&& forall|k: int| #[trigger] s.mins.dom().contains(k) ==> s.locks.dom().contains(k)
    // [T4c] a pessimistic lock is a pessimistic transaction's (`store_ok`)
    &&& forall|k: int| #[trigger] s.pess.dom().contains(k) ==> s.locks.dom().contains(k) && cfg.pessimistic.contains(s.locks[k])
}

/// [T4c] An optimistic transaction's lock on a hosted key is not a pessimistic one (`store_facts`: a pessimistic lock is a
/// pessimistic transaction's; the Couple).
pub proof fn lemma_no_pess_lock(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>)
    requires couple(cfg, i, v, s), store_facts(cfg, i, s), is_encoded(kb), mine(cfg, i, kid(kb)),
        lock_at(v, kb) is Some ==> !cfg.pessimistic.contains(lock_txn(lock_at(v, kb).unwrap())),
    ensures lock_at(v, kb) is Some ==> !is_pess_lock(lock_at(v, kb).unwrap()),
{
    let k = kid(kb);
    assert(kof(k) == kb);
    if lock_at(v, kb) is Some && is_pess_lock(lock_at(v, kb).unwrap()) {
        assert(lock_at(v, kof(k)) is Some);
        assert(s.pess.dom().contains(k));
        assert(cfg.pessimistic.contains(s.locks[k]));
    }
}

/// [T3b-5 step 3c-ii] The Couple reads nothing of a lock's rollback marks: the view with the key's lock record rewritten
/// as the same lock with one more mark represents the same projection.
pub proof fn lemma_couple_marked(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, mb: Seq<u8>, t: int)
    requires
        couple(cfg, i, v, s), v.lock.dom().contains(kb), lock_of(v.lock[kb]) is Some, lock_of(mb) is Some,
        crate::ports::tikv::surface::views::marks_lock(lock_of(v.lock[kb]).unwrap(), lock_of(mb).unwrap(), t),
    ensures couple(cfg, i, MvccView { lock: v.lock.insert(kb, mb), ..v }, s),
{
    let v2 = MvccView { lock: v.lock.insert(kb, mb), ..v };
    let l0 = lock_of(v.lock[kb]).unwrap();
    let l1 = lock_of(mb).unwrap();
    assert(lock_txn(l1) == lock_txn(l0) && lock_floor(l1) == lock_floor(l0) && l1.use_async_commit == l0.use_async_commit
        && is_data_lock(l1) == is_data_lock(l0));
    assert forall|k2: int| #![auto] (lock_at(v2, kof(k2)) is Some) == (lock_at(v, kof(k2)) is Some)
        && (lock_at(v, kof(k2)) is Some ==> lock_txn(lock_at(v2, kof(k2)).unwrap()) == lock_txn(lock_at(v, kof(k2)).unwrap())
            && lock_floor(lock_at(v2, kof(k2)).unwrap()) == lock_floor(lock_at(v, kof(k2)).unwrap())
            && lock_at(v2, kof(k2)).unwrap().use_async_commit == lock_at(v, kof(k2)).unwrap().use_async_commit
            && is_data_lock(lock_at(v2, kof(k2)).unwrap()) == is_data_lock(lock_at(v, kof(k2)).unwrap())) by {
        if kof(k2) == kb { assert(lock_at(v2, kb) == Some(l1) && lock_at(v, kb) == Some(l0)); }
    }
    assert(v2.write == v.write && v2.default == v.default);
    assert forall|k2: int, t2: int, c2: int| #[trigger] installs(v2, kof(k2), t2, c2) == installs(v, kof(k2), t2, c2) by {}
    assert forall|k2: int, t2: int| #[trigger] rolls_back(v2, kof(k2), t2) == rolls_back(v, kof(k2), t2)
        && plain_rollback(v2, kof(k2), t2) == plain_rollback(v, kof(k2), t2) by {}
    assert forall|k2: int, c2: int| #[trigger] has_version(v2, kof(k2), c2) == has_version(v, kof(k2), c2)
        && write_at(v2, kof(k2), c2) == write_at(v, kof(k2), c2) by {}
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies
        (#[trigger] s.installed.dom().contains((t2, k2)) <==> exists|c2: int| #[trigger] installs(v2, kof(k2), t2, c2)) by {
        if s.installed.dom().contains((t2, k2)) {
            let c = choose|c: int| #[trigger] installs(v, kof(k2), t2, c);
            assert(installs(v2, kof(k2), t2, c));
        } else if exists|c2: int| #[trigger] installs(v2, kof(k2), t2, c2) {
            let c = choose|c: int| #[trigger] installs(v2, kof(k2), t2, c);
            assert(installs(v, kof(k2), t2, c));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s.aborted.contains(t2) implies
        rolls_back(v2, kof(cfg.c[t2].primary), t2) || exists|c: int| #[trigger] has_version(v2, kof(cfg.c[t2].primary), c) && c > t2 by {
        let p2 = kof(cfg.c[t2].primary);
        if !rolls_back(v, p2, t2) {
            let c = choose|c: int| #[trigger] has_version(v, p2, c) && c > t2;
            assert(has_version(v2, p2, c));
        }
    }
    lemma_giveup_keep_writes(cfg, i, v, s, v2, s); // [PL-2]
    lemma_push_keep_writes(cfg, i, v, s, v2, s); // [PL-2]
}

/// [T3b-4 step 2b-3] The minima-shrink frame composes.
pub proof fn lemma_mins_shrink_trans(s0: Proj, s1: Proj, s2: Proj)
    requires mins_shrink(s0, s1), mins_shrink(s1, s2),
    ensures mins_shrink(s0, s2),
{
    assert forall|k: int| #[trigger] s2.mins.dom().contains(k) && s2.locks.dom().contains(k) implies
        s0.mins.dom().contains(k) && s0.locks.dom().contains(k) && s2.locks[k] == s0.locks[k] by {
        assert(s1.mins.dom().contains(k) && s1.locks.dom().contains(k));
    }
}

/// [T3b-4 step 2b-3] No async lock appears under a step: an async lock after was one before, with the same owner (the
/// host admits no async prewrite yet; the chains remove minima or keep them). What keeps the resolver's fence evidence
/// across the other commands' effects.
pub open spec fn mins_shrink(s0: Proj, s1: Proj) -> bool {
    forall|k: int| #[trigger] s1.mins.dom().contains(k) && s1.locks.dom().contains(k) ==>
        s0.mins.dom().contains(k) && s0.locks.dom().contains(k) && s1.locks[k] == s0.locks[k]
}

/// A commit timestamp is fresh at key `k`: no installed record of `k` carries it, no rollback of `k` sits at it
/// (the spec's `wf`: tickets are distinct and never a begun transaction's timestamp; `coupling.md` §5).
pub open spec fn fresh_at(s: Proj, k: int, cts: int) -> bool {
    &&& fresh_installed(s, k, cts)
    &&& !s.rollback.contains((cts, k))
    &&& !s.fence.contains((cts, k)) // [T3b-3]
}

/// [T3b-5 step 3b] The part of `fresh_at` a commit needs of the projection: no installed record of the key carries
/// the commit timestamp (a rollback or a fence at it is admitted: the record then carries the flag).
pub open spec fn fresh_installed(s: Proj, k: int, cts: int) -> bool {
    forall|u: int| #[trigger] s.installed.dom().contains((u, k)) ==> s.installed[(u, k)] != cts
}

/// [T3b-5 step 3b] A rollback at the commit timestamp, if any, is marked on the key's lock (`lock_marks_ok`'s M2' for
/// a protected one under an async lock; a classic lock's commit timestamp meets none; a plain one under an async
/// lock is the residual premise `cmd_overlap_free` keeps until `commit_log` carries a collapse stage).
pub open spec fn commit_marked(v: MvccView, kb: Seq<u8>, cts: int) -> bool {
    rolls_back(v, kb, cts) ==> lock_at(v, kb) is Some && rb_marked(lock_at(v, kb).unwrap().rollback_ts@, cts)
}

/// [T3b-5 step 3b] The classic freshness gives both: no rollback at the timestamp at all (through the Couple).
pub proof fn lemma_marked_of_fresh(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, cts: int)
    requires view_ok(v), couple(cfg, i, v, s), is_encoded(kb), mine(cfg, i, kid(kb)), fresh_at(s, kid(kb), cts),
    ensures fresh_installed(s, kid(kb), cts), commit_marked(v, kb, cts),
{
    let k = kid(kb);
    assert(kof(k) == kb);
    if rolls_back(v, kb, cts) {
        assert(rolls_back(v, kof(k), cts));
        assert(s.rollback.contains((cts, k)) || s.fence.contains((cts, k)));
    }
}

// ---------------------------------------------------------------------------------------------------
// The write buffer as a change of the view
// ---------------------------------------------------------------------------------------------------

/// One batch entry applied to a view (the engine's effect, entry by entry).
pub open spec fn apply_modify(v: MvccView, m: Modify) -> MvccView {
    match m {
        Modify::Put(cf, k, val) =>
            if cf@ == CF_LOCK@ { MvccView { lock: v.lock.insert(k.0@, val@), ..v } }
            else if cf@ == CF_WRITE@ { MvccView { write: v.write.insert(k.0@, val@), ..v } }
            else if cf@ == CF_DEFAULT@ { MvccView { default: v.default.insert(k.0@, val@), ..v } }
            else { v },
        Modify::Delete(cf, k) =>
            if cf@ == CF_LOCK@ { MvccView { lock: v.lock.remove(k.0@), ..v } }
            else if cf@ == CF_WRITE@ { MvccView { write: v.write.remove(k.0@), ..v } }
            else if cf@ == CF_DEFAULT@ { MvccView { default: v.default.remove(k.0@), ..v } }
            else { v },
        // [T4b] a pessimistic lock: the engine puts its record into CF_LOCK
        Modify::PessimisticLock(k, pl) => MvccView { lock: v.lock.insert(k.0@, crate::ports::tikv::surface::codec::pess_lock_bytes(pl)), ..v },
        _ => v,
    }
}

/// The view after a batch.
pub open spec fn view_after(v: MvccView, ms: Seq<Modify>) -> MvccView
    decreases ms.len(),
{
    if ms.len() == 0 { v } else { apply_modify(view_after(v, ms.drop_last()), ms.last()) }
}

/// Entry `m` concerns user key `kb`: a lock entry on it, or a versioned entry of one of its versions (the other
/// entry kinds are outside the gate and count as concerning every key).
pub open spec fn concerns(m: Modify, kb: Seq<u8>) -> bool {
    match m {
        Modify::Put(cf, k, _) => if cf@ == CF_LOCK@ { k.0@ == kb } else { user_of(k.0@) == kb },
        Modify::Delete(cf, k) => if cf@ == CF_LOCK@ { k.0@ == kb } else { user_of(k.0@) == kb },
        Modify::PessimisticLock(k, _) => k.0@ == kb, // [T4b] a lock entry
        _ => true,
    }
}

/// No entry of the batch concerns `kb`.
pub open spec fn untouched(ms: Seq<Modify>, kb: Seq<u8>) -> bool {
    forall|j: int| 0 <= j < ms.len() ==> !concerns(#[trigger] ms[j], kb)
}

/// [T2] Entry `m` writes a key whose hash is in `dom` (the hashes a command holds the tokens of): a lock entry on a
/// user key, or a versioned entry of one of its versions; the other entry kinds are outside the gate.
pub open spec fn held(m: Modify, dom: ISet<u64>) -> bool {
    match m {
        Modify::Put(cf, k, _) => dom.contains(if cf@ == CF_LOCK@ { key_hash(k.0@) } else { key_hash(user_of(k.0@)) }),
        Modify::Delete(cf, k) => dom.contains(if cf@ == CF_LOCK@ { key_hash(k.0@) } else { key_hash(user_of(k.0@)) }),
        Modify::PessimisticLock(k, _) => dom.contains(key_hash(k.0@)), // [T4c-H3j] a CF_LOCK put of the key (the engine's)
        _ => false,
    }
}

/// [T2] Every entry of the batch writes a held hash (the precondition of the store's `write_held`).
pub open spec fn batch_held(ms: Seq<Modify>, dom: ISet<u64>) -> bool {
    forall|j: int| 0 <= j < ms.len() ==> held(#[trigger] ms[j], dom)
}

/// [T2] A commit batch for `kb` adds entries of `kb` alone.
pub proof fn lemma_commit_batch_held(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, cts: int, dom: ISet<u64>)
    requires commit_batch(old, new, kb, cts), batch_held(old, dom), dom.contains(key_hash(kb)),
    ensures batch_held(new, dom),
{
    let n = old.len() as int;
    axiom_with_ts(kb, cts);
    assert(CF_WRITE@ != CF_LOCK@);
    assert forall|j: int| 0 <= j < new.len() implies held(#[trigger] new[j], dom) by {
        if j < n { assert(new[j] == old[j]); }
        else if j == n { assert(held(new[n], dom)); }
        else { assert(held(new[n + 1], dom)); }
    }
}

/// [T4c] The unlock of `kb` alone (a commit removing a stale pessimistic lock) adds an entry of `kb` alone.
pub proof fn lemma_unlock_batch_held(old: MvccTxn, new: MvccTxn, kb: Seq<u8>, dom: ISet<u64>)
    requires crate::ports::tikv::storage::mvcc::appended_del(old, new, CF_LOCK, kb), batch_held(old.modifies@, dom), dom.contains(key_hash(kb)),
    ensures batch_held(new.modifies@, dom),
{
    let n = old.modifies@.len() as int;
    assert forall|j: int| 0 <= j < new.modifies@.len() implies held(#[trigger] new.modifies@[j], dom) by {
        if j < n { assert(new.modifies@[j] == old.modifies@[j]); }
    }
}

/// [T4c] The unlock of `kb` alone concerns no other key.
pub proof fn lemma_unlock_keeps_untouched(old: MvccTxn, new: MvccTxn, kb: Seq<u8>, other: Seq<u8>)
    requires crate::ports::tikv::storage::mvcc::appended_del(old, new, CF_LOCK, kb), untouched(old.modifies@, other), other != kb,
    ensures untouched(new.modifies@, other),
{
    let n = old.modifies@.len() as int;
    assert forall|j: int| 0 <= j < new.modifies@.len() implies !concerns(#[trigger] new.modifies@[j], other) by {
        if j < n { assert(new.modifies@[j] == old.modifies@[j]); }
    }
}

/// A batch that does not concern `kb` leaves `kb`'s lock and versions as they were.
pub proof fn lemma_untouched(v: MvccView, ms: Seq<Modify>, kb: Seq<u8>)
    requires untouched(ms, kb),
    ensures
        view_after(v, ms).lock.dom().contains(kb) == v.lock.dom().contains(kb),
        lock_at(view_after(v, ms), kb) == lock_at(v, kb),
        forall|c: int| #[trigger] has_version(view_after(v, ms), kb, c) == has_version(v, kb, c),
        forall|c: int| #[trigger] write_at(view_after(v, ms), kb, c) == write_at(v, kb, c),
    decreases ms.len(),
{
    if ms.len() > 0 {
        let ms0 = ms.drop_last();
        assert(untouched(ms0, kb));
        lemma_untouched(v, ms0, kb);
        let v1 = view_after(v, ms0);
        let m = ms.last();
        assert(!concerns(m, kb));
        let v2 = view_after(v, ms);
        assert(v2 == apply_modify(v1, m));
        assert forall|c: int| #[trigger] has_version(v2, kb, c) == has_version(v1, kb, c) by {
            let q = with_ts(kb, c);
            axiom_with_ts(kb, c);
            match m {
                Modify::Put(cf, k, _) => { if k.0@ == q { assert(user_of(k.0@) == kb); } },
                Modify::Delete(cf, k) => { if k.0@ == q { assert(user_of(k.0@) == kb); } },
                _ => {},
            }
        }
        assert forall|c: int| #[trigger] write_at(v2, kb, c) == write_at(v1, kb, c) by {
            let q = with_ts(kb, c);
            axiom_with_ts(kb, c);
            match m {
                Modify::Put(cf, k, _) => { if k.0@ == q { assert(user_of(k.0@) == kb); } },
                Modify::Delete(cf, k) => { if k.0@ == q { assert(user_of(k.0@) == kb); } },
                _ => {},
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------
// The commit of one key (`actions/commit.rs`): its outcome, its batch, its certificate
// ---------------------------------------------------------------------------------------------------

/// The write type a lock's commit record carries (`WriteType::from_lock_type`, on the lock kinds the gate admits).
pub open spec fn write_type_of_lock(lt: LockType) -> WriteType {
    match lt { LockType::Put => WriteType::Put, LockType::Delete => WriteType::Delete, _ => WriteType::Lock }
}

/// The record a commit writes for a lock: the lock's kind, value, last-change hint and source, at the
/// transaction's start timestamp (`actions/commit.rs`: `Write::new(..).set_last_change(..).set_txn_source(..)`);
/// [T3b-5] flagged (`has_overlapped_rollback`) when the lock's marks name the commit timestamp (`rb_marked`: the
/// rollback record at that version is carried over).
pub open spec fn commit_record(lock: Lock, start_ts: TimeStamp, cts: int) -> Write {
    Write {
        write_type: write_type_of_lock(lock.lock_type), start_ts, short_value: lock.short_value,
        has_overlapped_rollback: rb_marked(lock.rollback_ts@, cts), gc_fence: None, last_change: lock.last_change, txn_source: lock.txn_source,
    }
}

/// The batch gained a commit's two entries for `kb`: the write record at `(kb, cts)`, then the unlock.
pub open spec fn commit_batch(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, cts: int) -> bool {
    let n = old.len() as int;
    &&& new.len() == n + 2 && new == old.push(new[n]).push(new[n + 1])
    &&& new[n] is Put && new[n]->Put_0@ == CF_WRITE@ && new[n]->Put_1.0@ == with_ts(kb, cts)
    &&& new[n + 1] is Delete && new[n + 1]->Delete_0@ == CF_LOCK@ && new[n + 1]->Delete_1.0@ == kb
}

/// The record bytes a commit batch wrote.
pub open spec fn commit_bytes(old: Seq<Modify>, new: Seq<Modify>) -> Seq<u8> { new[old.len() as int]->Put_2@ }

/// What `actions::commit::commit` reports of key `kb` (`coupling.md` §3): the lock was the transaction's and
/// admitted the commit timestamp, and the batch gained the record and the unlock; or a duplicate, the record
/// already installed and nothing written.
pub open spec fn commit_outcome(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, commit_ts: TimeStamp,
    old: MvccTxn, new: MvccTxn, r: Option<ReleasedLock>) -> bool
{
    match r {
        Some(rel) => {
            let lock = lock_at(v, kb).unwrap();
            &&& lock_at(v, kb) is Some && lock.ts == start_ts && lock.min_commit_ts.0 <= commit_ts.0
            &&& rel.start_ts == start_ts && rel.key.0@ == kb
            // a prewrite lock: committed (its record, then the unlock)
            &&& (!is_pess_lock(lock) ==> rel.commit_ts == commit_ts
                && commit_batch(old.modifies@, new.modifies@, kb, commit_ts.0 as int)
                && write_of(commit_bytes(old.modifies@, new.modifies@)) is Some
                && write_matches(write_of(commit_bytes(old.modifies@, new.modifies@)).unwrap(), commit_record(lock, start_ts, commit_ts.0 as int)))
            // [T4c] the transaction's stale pessimistic lock: removed with no record (`commit.rs`: "rollback a pessimistic
            // lock when trying to commit", the client's `PessimisticRollback` lost or a stale acquire)
            &&& (is_pess_lock(lock) ==> rel.commit_ts == TimeStamp(0)
                && crate::ports::tikv::storage::mvcc::appended_del(old, new, CF_LOCK, kb)
                // [fix T-3] at the lock's primary, only for a transaction committed there
                && (kb == crate::ports::tikv::surface::codec::enc_key(lock.primary@) ==>
                    exists|c: int| #[trigger] installs(v, kb, start_ts.0 as int, c)))
        },
        None => new == old && exists|c: int| #[trigger] installs(v, kb, start_ts.0 as int, c),
    }
}

/// The bytes a commit of key `kb` charges the batch at most: the write record (`WRITE_BYTES_OVERHEAD` plus a short
/// value of at most 255 bytes, `codec.rs`) and the unlock.
pub open spec fn per_key_cost(kb: Seq<u8>) -> int {
    cf_size(CF_WRITE) + cf_size(CF_LOCK) + 2 * kb.len() + 8 + WRITE_BYTES_OVERHEAD + 255
}

/// [T-slice] The batch's byte counter can take a commit's two entries (a resource bound, `gate.md`).
pub open spec fn commit_fits(txn: MvccTxn, kb: Seq<u8>) -> bool {
    txn.write_size + per_key_cost(kb) <= usize::MAX
}

/// The bytes a commit command's keys charge at most, in order.
pub open spec fn commit_keys_cost(keys: Seq<Key>) -> int
    decreases keys.len(),
{
    if keys.len() == 0 { 0 } else { commit_keys_cost(keys.drop_last()) + per_key_cost(keys.last().0@) }
}

pub proof fn lemma_cost_step(keys: Seq<Key>, i: int)
    requires 0 <= i < keys.len(),
    ensures commit_keys_cost(keys.take(i + 1)) == commit_keys_cost(keys.take(i)) + per_key_cost(keys[i].0@),
{
    assert(keys.take(i + 1).drop_last() =~= keys.take(i));
    assert(keys.take(i + 1).last() == keys[i]);
}

pub proof fn lemma_cost_prefix(keys: Seq<Key>, i: int)
    requires 0 <= i <= keys.len(),
    ensures commit_keys_cost(keys.take(i)) <= commit_keys_cost(keys),
    decreases keys.len() - i,
{
    if i < keys.len() {
        lemma_cost_step(keys, i);
        lemma_cost_prefix(keys, i + 1);
    } else {
        assert(keys.take(i) =~= keys);
    }
}

/// A batch that does not concern `key` has nothing pending on it.
pub proof fn lemma_untouched_pending(ms: Seq<Modify>, key: Key)
    requires untouched(ms, key.0@),
    ensures pending_lock(ms, key) is None,
    decreases ms.len(),
{
    if ms.len() > 0 {
        assert(untouched(ms.drop_last(), key.0@));
        lemma_untouched_pending(ms.drop_last(), key);
        assert(!concerns(ms.last(), key.0@));
    }
}

/// A commit batch for `kb` concerns no other key.
pub proof fn lemma_commit_keeps_untouched(old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, cts: int, other: Seq<u8>)
    requires commit_batch(old, new, kb, cts), untouched(old, other), other != kb,
    ensures untouched(new, other),
{
    let n = old.len() as int;
    axiom_with_ts(kb, cts);
    assert(CF_WRITE@ != CF_LOCK@);
    assert forall|j: int| 0 <= j < new.len() implies !concerns(#[trigger] new[j], other) by {
        if j < n { assert(new[j] == old[j]); }
        else if j == n { assert(!concerns(new[n], other)); }
        else { assert(!concerns(new[n + 1], other)); }
    }
}

/// The chain of a commit command over its keys (`commands/commit.rs`): the buffer states between the keys and
/// each key's outcome, from an empty buffer of the transaction.
pub open spec fn commit_chain(v: MvccView, keys: Seq<Key>, start_ts: TimeStamp, cts: TimeStamp,
    states: Seq<MvccTxn>, outs: Seq<Option<ReleasedLock>>) -> bool
{
    &&& states.len() == keys.len() + 1 && outs.len() == keys.len()
    &&& states[0].modifies@.len() == 0 && states[0].start_ts == start_ts
    &&& forall|j: int| 0 <= j < keys.len() ==>
        #[trigger] commit_outcome(v, keys[j].0@, start_ts, cts, states[j], states[j + 1], outs[j])
}

/// The evidence a commit request carries: `Begin{t}` (its start timestamp), `IssueCommit{t, cts}` (its commit
/// timestamp) and, for a secondary, the primary's commit (the client resolved it).
pub open spec fn commit_ev(cts: int) -> Ev { Ev { begun: true, ticket: Some(cts), commit: Some(cts), ..no_ev() } }

/// The action a commit of key `k` by `t` is (`coupling.md` §3): `CommitPrimary` on the primary of an undecided
/// transaction, `ResolveCommit` elsewhere — [T3b-4 step 2b] a decided transaction's primary included (its commit is
/// in `commits` since the decision; the record installs under its own `commit_auth`).
pub open spec fn commit_action(cfg: TCfg, s: Proj, k: int, t: int) -> Action {
    if k == cfg.c[t].primary && !s.decided.dom().contains(t) { Action::CommitPrimary { txn: t } } else { Action::ResolveCommit { txn: t, key: k } }
}

pub open spec fn commit_label(cfg: TCfg, s: Proj, k: int, t: int, cts: int) -> TLabel {
    TLabel { action: commit_action(cfg, s, k, t), ev: commit_ev(cts) }
}

/// [T3b-4 step 2b] The decision of `t` is at `cts`.
pub open spec fn decided_at(s: Proj, t: int, cts: int) -> bool { s.decided.dom().contains(t) && s.decided[t] == cts }

/// [T3b-4 step 2b] What a commit at `cts` needs of a decision: if `t` is decided, the decision and the store's own
/// commit are at `cts` (`run_wf`: a decided transaction is committed at its decision); a ticketed transaction is not
/// decided at all. The ticket or the authority is the composition's check (`lemma_ev_commit`).
pub open spec fn decided_commit(s: Proj, t: int, cts: int) -> bool {
    s.decided.dom().contains(t) ==> s.decided[t] == cts && s.commits.dom().contains(t) && s.commits[t] == cts
}

/// The view after a commit's two entries: the record at `(kb, cts)`, the lock gone.
pub open spec fn commit_view(v: MvccView, kb: Seq<u8>, cts: int, b: Seq<u8>) -> MvccView {
    MvccView { lock: v.lock.remove(kb), write: v.write.insert(with_ts(kb, cts), b), ..v }
}

/// A commit batch's effect on the view is `commit_view`.
pub proof fn lemma_commit_batch_view(v0: MvccView, old: Seq<Modify>, new: Seq<Modify>, kb: Seq<u8>, cts: int)
    requires commit_batch(old, new, kb, cts),
    ensures view_after(v0, new) == commit_view(view_after(v0, old), kb, cts, commit_bytes(old, new)),
{
    let n = old.len() as int;
    let m1 = new[n];
    let m2 = new[n + 1];
    assert(new.drop_last() =~= old.push(m1));
    assert(old.push(m1).drop_last() =~= old);
    assert(new.last() == m2);
    assert(old.push(m1).last() == m1);
    assert(view_after(v0, new) == apply_modify(view_after(v0, old.push(m1)), m2));
    assert(view_after(v0, old.push(m1)) == apply_modify(view_after(v0, old), m1));
    assert(CF_WRITE@ != CF_LOCK@);
}

/// [T3b-5 step 3b] A commit timestamp no installed record carries holds at most a rollback record at the key (through
/// the Couple): the version a commit overwrites, carrying the rollback as its flag.
pub proof fn lemma_fresh_slot(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, cts: int)
    requires view_ok(v), couple(cfg, i, v, s), is_encoded(kb), mine(cfg, i, kid(kb)), fresh_installed(s, kid(kb), cts),
    ensures has_version(v, kb, cts) ==> write_at(v, kb, cts).unwrap().write_type == WriteType::Rollback && rolls_back(v, kb, cts),
{
    let k = kid(kb);
    assert(kof(k) == kb);
    if has_version(v, kb, cts) {
        let p = with_ts(kb, cts);
        assert(v.write.dom().contains(p));
        let w0 = write_at(v, kb, cts).unwrap();
        if w0.write_type != WriteType::Rollback {
            let t0 = w0.start_ts.0 as int;
            assert(installs(v, kb, t0, cts));
            assert(s.installed.dom().contains((t0, k)) && s.installed[(t0, k)] == cts);
        }
    }
}

/// The guard of a commit on `kb`, from the lock the store read: the lock is `t`'s and admits `cts`; on the primary,
/// `t` is undecided (through the Couple and the store's facts).
pub proof fn lemma_commit_guard(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, lock: Lock, start_ts: TimeStamp, cts: int)
    requires
        view_ok(v), couple(cfg, i, v, s), store_facts(cfg, i, s),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, start_ts.0 as int), cfg.c[start_ts.0 as int].keys.contains(kid(kb)),
        lock_at(v, kb) == Some(lock), lock.ts == start_ts, lock.min_commit_ts.0 <= cts, start_ts.0 < cts,
        !is_pess_lock(lock), // [T4b] a prewrite lock
        decided_commit(s, start_ts.0 as int, cts), // [T3b-4 step 2b] a decided transaction: decided and committed at `cts`
        // [PL-2] the client contract: no commit of a transaction its client gave up (`BatchRollback`, pessimistic.md §5.9)
        kid(kb) == cfg.c[start_ts.0 as int].primary && !s.decided.dom().contains(start_ts.0 as int) ==> !s.gave_up.contains(start_ts.0 as int),
    ensures
        local_guard(cfg, i, s, commit_ev(cts), commit_action(cfg, s, kid(kb), start_ts.0 as int)),
        s.locks.dom().contains(kid(kb)) && s.locks[kid(kb)] == start_ts.0 as int,
        s.lock_min.dom().contains(kid(kb)) && s.lock_min[kid(kb)] == lock_floor(lock),
        !s.installed.dom().contains((start_ts.0 as int, kid(kb))),
{
    let k = kid(kb);
    let t = start_ts.0 as int;
    assert(kof(k) == kb);
    assert(lock_at(v, kof(k)) is Some);
    assert(s.locks.dom().contains(k));
    assert(s.locks[k] == t);
    assert(s.lock_min[k] == lock_floor(lock));
    assert(!s.installed.dom().contains((t, k)));
    assert(hosted(cfg, k) && home_of(cfg, k) == i);
    if k == cfg.c[t].primary && !s.decided.dom().contains(t) {
        assert(primary_home(cfg, t) == i);
        assert(!s.commits.dom().contains(t));
        assert(!s.rollback.contains((t, k)));
        // not aborted: the lock on `t`'s primary is `t`'s, and an aborted transaction's would be one its client gave up
        // (the Couple's T1c clause), which the client contract excludes
        assert(s.locks.dom().contains(cfg.c[t].primary));
        assert(!s.gave_up.contains(t));
        assert(!s.aborted.contains(t));
    }
}

/// The certificate of a commit on `kb` (roadmap §3.4): the local guard holds of the projection, the two entries
/// carry the Couple to the action's effect, and the view stays well formed.
pub proof fn lemma_commit_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, lock: Lock, start_ts: TimeStamp, cts: int, b: Seq<u8>)
    requires
        coupled(cfg, i, v, s), store_facts(cfg, i, s),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, start_ts.0 as int), cfg.c[start_ts.0 as int].keys.contains(kid(kb)),
        // [T3b-5 step 3b] no installed record at `cts`; a rollback at it, if any, marked on the lock (the record then
        // carries it as its flag: TiKV's overlapped rollback)
        fresh_installed(s, kid(kb), cts), commit_marked(v, kb, cts),
        // [T3b-4 step 2b] a decided transaction's commit is `ResolveCommit` at every key: decided and committed at `cts`
        decided_commit(s, start_ts.0 as int, cts),
        lock_at(v, kb) == Some(lock), lock.ts == start_ts, lock.min_commit_ts.0 <= cts, start_ts.0 < cts <= u64::MAX,
        !is_pess_lock(lock), // [T4b] a prewrite lock is committed (a pessimistic one is not: TiKV deletes it, T4c)
        // [PL-2] the client contract (`lemma_commit_guard`)
        kid(kb) == cfg.c[start_ts.0 as int].primary && !s.decided.dom().contains(start_ts.0 as int) ==> !s.gave_up.contains(start_ts.0 as int),
        write_of(b) is Some, write_matches(write_of(b).unwrap(), commit_record(lock, start_ts, cts)),
    ensures
        local_cert(cfg, i, s, local_apply(cfg, s, commit_ev(cts), commit_action(cfg, s, kid(kb), start_ts.0 as int)),
            commit_label(cfg, s, kid(kb), start_ts.0 as int, cts)),
        coupled(cfg, i, commit_view(v, kb, cts, b), local_apply(cfg, s, commit_ev(cts), commit_action(cfg, s, kid(kb), start_ts.0 as int))),
{
    broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM]
    let k = kid(kb);
    let t = start_ts.0 as int;
    let ev = commit_ev(cts);
    let a = commit_action(cfg, s, k, t);
    let s_ = local_apply(cfg, s, ev, a);
    let v_ = commit_view(v, kb, cts, b);
    let p = with_ts(kb, cts);
    let w = write_of(b).unwrap();
    assert(kof(k) == kb);
    lemma_commit_guard(cfg, i, v, s, kb, lock, start_ts, cts);
    lemma_fresh_slot(cfg, i, v, s, kb, cts);
    assert(v.lock.dom().contains(kb));
    // [T3b-5 step 3b] the record's flag is the rollback at `cts`: a mark names a rollback on the key (`lock_marks_ok`),
    // and a rollback at `cts` is marked (`commit_marked`); so `over` — the record overwrites `cts`'s rollback — iff
    // the record is flagged, and the flag keeps `rolls_back(v_, kb, cts)` as it was
    let over = rolls_back(v, kb, cts);
    assert(w.has_overlapped_rollback == over) by {
        if rb_marked(lock.rollback_ts@, cts) {
            let j = choose|j: int| 0 <= j < lock.rollback_ts@.len() && (#[trigger] lock.rollback_ts@[j]).0 as int == cts;
            assert(lock_marks_ok(v, kb));
            assert(rolls_back(v, kb, cts));
        }
    }
    assert(!over ==> !has_version(v, kb, cts));
    assert(over ==> s.rollback.contains((cts, k)) || s.fence.contains((cts, k))) by { if over { assert(rolls_back(v, kof(k), cts)); } }
    // `kof` is injective
    assert forall|k2: int| kof(k2) == kb implies k2 == k by { assert(kid(kof(k2)) == k2); }
    // the position of the new record names `kb` and `cts`
    assert forall|k2: int, c2: int| with_ts(kof(k2), c2) == p implies k2 == k && c2 == cts by {
        assert(user_of(with_ts(kof(k2), c2)) == kof(k2));
        assert(ts_of(with_ts(kof(k2), c2)) == Some(c2));
    }
    // the projection after
    assert(s_.locks == s.locks.remove(k));
    assert(s_.lock_min == s.lock_min.remove(k));
    assert(s_.installed == s.installed.insert((t, k), cts));
    assert(s_.rollback == s.rollback);
    assert(s_.aborted == s.aborted);
    if k == cfg.c[t].primary && !s.decided.dom().contains(t) { assert(s_.commits == s.commits.insert(t, cts)); } else { assert(s_.commits == s.commits); } // [T3b-4 step 2b]
    assert(s_.decided == s.decided); // [T3b-4 step 2]
    // the new record
    assert(v_.write.dom().contains(p));
    assert(has_version(v_, kb, cts));
    assert(write_at(v_, kb, cts) == Some(w));
    assert(w.write_type != WriteType::Rollback);
    assert(w.start_ts == start_ts);
    assert(installs(v_, kb, t, cts));
    assert(is_data_write(w) <==> is_data_lock(lock));
    // the other positions are as they were
    assert forall|k2: int, c2: int| #[trigger] with_ts(kof(k2), c2) != p implies
        has_version(v_, kof(k2), c2) == has_version(v, kof(k2), c2) && write_at(v_, kof(k2), c2) == write_at(v, kof(k2), c2) by {}
    assert forall|k2: int| k2 != k implies lock_at(v_, #[trigger] kof(k2)) == lock_at(v, kof(k2)) by { assert(kof(k2) != kb); }

    // ---- the Couple, clause by clause ----
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.locks.dom().contains(k2) <==> lock_at(v_, kof(k2)) is Some) by {
        if k2 == k { assert(lock_at(v_, kb) is None); }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) implies
        s_.locks[k2] == lock_txn(lock_at(v_, kof(k2)).unwrap())
        && s_.lock_min.dom().contains(k2)
        && (!is_pess_lock(lock_at(v_, kof(k2)).unwrap()) ==> s_.lock_min[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap())) by { // [T4b]
        assert(k2 != k);
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies
        (#[trigger] s_.installed.dom().contains((t2, k2)) <==> exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2)) by {
        if t2 == t && k2 == k {
            assert(installs(v_, kof(k2), t2, cts));
        } else {
            assert forall|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) == installs(v, kof(k2), t2, c2) by {
                if with_ts(kof(k2), c2) == p {
                    assert(k2 == k && c2 == cts);
                    assert(!installs(v_, kb, t2, cts));
                    assert(!installs(v, kb, t2, cts));
                }
            }
            assert(s_.installed.dom().contains((t2, k2)) == s.installed.dom().contains((t2, k2)));
            if s.installed.dom().contains((t2, k2)) {
                let c = choose|c: int| #[trigger] installs(v, kof(k2), t2, c);
                assert(installs(v_, kof(k2), t2, c));
            } else if exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) {
                let c = choose|c: int| #[trigger] installs(v_, kof(k2), t2, c);
                assert(installs(v, kof(k2), t2, c));
                assert(s.installed.dom().contains((t2, k2)));
            }
        }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        s_.installed.dom().contains((t2, k2)) && s_.installed[(t2, k2)] == c2 by {
        if with_ts(kof(k2), c2) == p {
            assert(k2 == k && c2 == cts);
            assert(t2 == t);
        } else {
            assert(installs(v, kof(k2), t2, c2));
            assert(s.installed.dom().contains((t2, k2)) && s.installed[(t2, k2)] == c2);
            assert(!(t2 == t && k2 == k));
        }
    }
    // [T3b-5 step 3b] at the new record's position `rolls_back` is as it was: the flag carries `cts`'s rollback
    assert(rolls_back(v_, kb, cts) == over);
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.rollback.contains((t2, k2)) ==> rolls_back(v_, kof(k2), t2)) by {
        if with_ts(kof(k2), t2) == p {
            assert(k2 == k && t2 == cts);
            if s.rollback.contains((cts, k)) { assert(rolls_back(v, kof(k), cts)); assert(over); }
        } else {
            assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
        }
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.fence.contains((t2, k2)) ==>
        rolls_back(v_, kof(k2), t2) && !plain_rollback(v_, kof(k2), t2)) by {
        if with_ts(kof(k2), t2) == p {
            assert(k2 == k && t2 == cts);
            if s.fence.contains((cts, k)) { assert(rolls_back(v, kof(k), cts)); assert(over); assert(w.write_type != WriteType::Rollback); }
        } else {
            assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
            assert(write_at(v_, kof(k2), t2) == write_at(v, kof(k2), t2));
        }
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) && #[trigger] rolls_back(v_, kof(k2), t2) implies
        s_.rollback.contains((t2, k2)) || s_.fence.contains((t2, k2)) by {
        if with_ts(kof(k2), t2) == p {
            assert(k2 == k && t2 == cts);
            assert(over);
        } else {
            assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i implies
        (#[trigger] s_.commits.dom().contains(t2) <==> s_.installed.dom().contains((t2, cfg.c[t2].primary)) || s_.decided.dom().contains(t2)) by {
        if t2 == t {
            if k == cfg.c[t].primary {
                if s.decided.dom().contains(t) { assert(s.commits.dom().contains(t)); } // [T3b-4 step 2b] decided: committed since
                assert(s_.commits.dom().contains(t));
                assert(s_.installed.dom().contains((t, k)));
            } else {
                assert(s_.installed.dom().contains((t, cfg.c[t].primary)) == s.installed.dom().contains((t, cfg.c[t].primary)));
            }
        } else {
            assert(s_.installed.dom().contains((t2, cfg.c[t2].primary)) == s.installed.dom().contains((t2, cfg.c[t2].primary)));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.commits.dom().contains(t2) && s_.installed.dom().contains((t2, cfg.c[t2].primary)) implies
        s_.commits[t2] == s_.installed[(t2, cfg.c[t2].primary)] by {
        if t2 == t {
            if k == cfg.c[t].primary {
                if s.decided.dom().contains(t) { assert(s_.commits[t] == s.commits[t]); assert(s.commits[t] == cts); } // [T3b-4 step 2b]
            } else {
                assert(s_.commits[t2] == s.commits[t2]);
            }
        } else {
            assert(s_.commits[t2] == s.commits[t2]);
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && rolls_back(v_, kof(cfg.c[t2].primary), t2) implies
        #[trigger] s_.aborted.contains(t2) by {
        let p2 = kof(cfg.c[t2].primary);
        if with_ts(p2, t2) == p {
            // [T3b-5 step 3b] the new record is a commit record: it rolls `cts` back only by its flag, as the old one did
            assert(cfg.c[t2].primary == k && t2 == cts);
            assert(over);
            assert(rolls_back(v, p2, t2));
        } else {
            assert(rolls_back(v, p2, t2));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.aborted.contains(t2) implies
        rolls_back(v_, kof(cfg.c[t2].primary), t2) || exists|c: int| #[trigger] has_version(v_, kof(cfg.c[t2].primary), c) && c > t2 by {
        let p2 = kof(cfg.c[t2].primary);
        assert(s.aborted.contains(t2));
        if rolls_back(v, p2, t2) {
            // [T3b-5 step 3b] at the new record's position the flag carries the rollback
            if with_ts(p2, t2) == p { assert(p2 == kb && t2 == cts); assert(over); }
            assert(rolls_back(v_, p2, t2));
        } else {
            let c = choose|c: int| #[trigger] has_version(v, p2, c) && c > t2;
            assert(has_version(v_, p2, c));
        }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) && tx_known(cfg, s_.locks[k2])
        && !is_pess_lock(lock_at(v_, kof(k2)).unwrap()) implies // [T4b] a prewrite record's kind
        (is_data_lock(lock_at(v_, kof(k2)).unwrap()) <==> cfg.c[s_.locks[k2]].data_keys.contains(k2)) by {
        assert(k2 != k);
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && tx_known(cfg, t2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        (is_data_write(write_at(v_, kof(k2), c2).unwrap()) <==> cfg.c[t2].data_keys.contains(k2)) by {
        if with_ts(kof(k2), c2) == p {
            assert(k2 == k && c2 == cts && t2 == t);
            assert(is_data_lock(lock) <==> cfg.c[t].data_keys.contains(k));
        } else {
            assert(installs(v, kof(k2), t2, c2));
        }
    }

    // ---- the view stays well formed ----
    assert forall|q: Seq<u8>| #[trigger] v_.write.dom().contains(q) implies ts_of(q) is Some && is_encoded(user_of(q))
        && q == with_ts(user_of(q), ts_of(q).unwrap()) && 0 < ts_of(q).unwrap() <= u64::MAX && {
        let w2 = write_of(v_.write[q]);
        &&& w2 is Some
        &&& (w2.unwrap().gc_fence is Some ==> w2.unwrap().has_overlapped_rollback)
        &&& (w2.unwrap().has_overlapped_rollback ==> w2.unwrap().write_type != WriteType::Rollback)
        &&& (w2.unwrap().gc_fence is Some && w2.unwrap().gc_fence.unwrap().0 != 0 ==>
            fence_target(v_, user_of(q), ts_of(q).unwrap(), w2.unwrap().gc_fence.unwrap().0 as int))
        &&& w2.unwrap().last_change == LastChange::Unknown
        &&& short_len(w2.unwrap().short_value) <= 255 // [T3b-5 step 3c-i]
        &&& w2.unwrap().start_ts.0 <= ts_of(q).unwrap()
    } by {
        if q == p {
            assert(v_.write[p] == b);
            assert(lock.last_change == LastChange::Unknown);
            assert(short_len(w.short_value) == short_len(lock.short_value)); // [T3b-5 step 3c-i] the lock's value, bounded by `view_ok`
        } else {
            assert(v.write.dom().contains(q));
            // [T3b-5] a GC fence's target stands: it is not the new record's position (free before)
            let w3 = write_of(v.write[q]).unwrap();
            if w3.gc_fence is Some && w3.gc_fence.unwrap().0 != 0 {
                let c2 = w3.gc_fence.unwrap().0 as int;
                assert(fence_target(v, user_of(q), ts_of(q).unwrap(), c2));
                assert(with_ts(user_of(q), c2) != p);
            }
        }
    }
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies v.lock.dom().contains(q) && v_.lock[q] == v.lock[q] by {}
    // [T3b-5] the other keys' locks keep their marks' clauses: their records are untouched (the new record is at `kb`)
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies lock_marks_ok(v_, q) by {
        assert(q != kb);
        assert forall|c2: int| #[trigger] has_version(v_, q, c2) == has_version(v, q, c2) by {
            if with_ts(q, c2) == p { assert(user_of(with_ts(q, c2)) == q); assert(user_of(p) == kb); }
        }
        assert forall|c2: int| #[trigger] write_at(v_, q, c2) == write_at(v, q, c2) by {
            if with_ts(q, c2) == p { assert(user_of(with_ts(q, c2)) == q); assert(user_of(p) == kb); }
        }
        assert(key_same(v, v_, q));
        lemma_lock_marks_of_key_same(v, v_, q);
    }
    // the lock on a primary is not an aborted transaction's: the locks after are a subset, `aborted` is as it was
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.locks.dom().contains(cfg.c[t2].primary)
        && s_.locks[cfg.c[t2].primary] == t2 && s_.aborted.contains(t2) implies s_.gave_up.contains(t2) by {
        assert(s.locks.dom().contains(cfg.c[t2].primary));
    }
    // [PL-2] the commit's record keeps every rollback (the overlapped flag) and adds no unprotected one
    assert forall|kb2: Seq<u8>, t2: int| #[trigger] rolls_back(v, kb2, t2) implies rolls_back(v_, kb2, t2) by {
        if with_ts(kb2, t2) == p { assert(kb2 == kb && t2 == cts) by { crate::ports::tikv::surface::codec::axiom_with_ts(kb2, t2); crate::ports::tikv::surface::codec::axiom_with_ts(kb, cts); } }
    }
    assert forall|kb2: Seq<u8>, t2: int| #[trigger] plain_rollback(v_, kb2, t2) implies plain_rollback(v, kb2, t2) by {
        if with_ts(kb2, t2) == p { assert(kb2 == kb && t2 == cts) by { crate::ports::tikv::surface::codec::axiom_with_ts(kb2, t2); crate::ports::tikv::surface::codec::axiom_with_ts(kb, cts); } }
    }
    lemma_giveup_keep(cfg, i, v, s, v_, s_);
    // [PL-2] the pushed transactions: a pushed one's primary lock leaves only by its commit
    assert forall|kb2: Seq<u8>, t2: int| #[trigger] rolls_back(v, kb2, t2) && !plain_rollback(v, kb2, t2) implies rolls_back(v_, kb2, t2) && !plain_rollback(v_, kb2, t2) by {
        if with_ts(kb2, t2) == p { assert(kb2 == kb && t2 == cts) by { crate::ports::tikv::surface::codec::axiom_with_ts(kb2, t2); crate::ports::tikv::surface::codec::axiom_with_ts(kb, cts); } }
    }
    lemma_push_keep(cfg, i, v, s, v_, s_);
}


// ---------------------------------------------------------------------------------------------------
// The prewrite of one key (`actions/prewrite.rs`): its certificate
// ---------------------------------------------------------------------------------------------------

/// A start timestamp is fresh at key `k`: no installed record of `k` carries it (the spec's `wf`: a commit
/// timestamp is never a begun transaction's timestamp; `coupling.md` §5).
pub open spec fn fresh_start(s: Proj, k: int, t: int) -> bool {
    forall|u: int| #[trigger] s.installed.dom().contains((u, k)) ==> s.installed[(u, k)] != t
}

/// The evidence a prewrite request carries: `Begin{t}` (its start timestamp).
pub open spec fn prewrite_ev() -> Ev { Ev { begun: true, above_sp: true, ..no_ev() } } // [GC] above the safe point: `begun`

pub open spec fn prewrite_label(k: int, t: int) -> TLabel {
    TLabel { action: Action::Prewrite { txn: t, key: k }, ev: prewrite_ev() }
}

/// The view after a prewrite's lock entry (the long value, in the default CF, is not in the relation).
pub open spec fn prewrite_view(v: MvccView, kb: Seq<u8>, b: Seq<u8>) -> MvccView {
    MvccView { lock: v.lock.insert(kb, b), ..v }
}

/// A lock record the gate admits: none of the excluded features, a short value (`view_ok`'s lock clause).
pub open spec fn lock_record_ok(l: Lock) -> bool {
    &&& l.lock_type != LockType::Shared && l.lock_type != LockType::Pessimistic
    &&& !l.use_async_commit && !l.use_one_pc && l.for_update_ts.0 == 0
    &&& l.rollback_ts@.len() == 0 && l.last_change == LastChange::Unknown && l.generation == 0
    &&& short_len(l.short_value) <= 255
    &&& l.ts.0 > 0
    &&& l.ttl < TTL_BOUND
    &&& l.secondaries@.len() == 0
}

/// The certificate of a prewrite on `kb` (roadmap §3.4): from the facts the action read (the key unlocked, no
/// version committed after the start timestamp, no rollback of the transaction on the key), the local guard of
/// `Prewrite{t, k}` holds of the projection, the lock entry carries the Couple to the action's effect (the lock's
/// minimum is the transaction's initial floor: the client contract), and the view stays well formed.
pub proof fn lemma_prewrite_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, l: Lock, start_ts: TimeStamp, b: Seq<u8>)
    requires
        coupled(cfg, i, v, s),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, start_ts.0 as int), cfg.c[start_ts.0 as int].keys.contains(kid(kb)),
        lock_at(v, kb) is None,
        forall|c: int| #[trigger] has_version(v, kb, c) ==> c <= start_ts.0,
        !rolls_back(v, kb, start_ts.0 as int),
        lock_of(b) == Some(l), lock_record_ok(l), l.ts == start_ts,
        kid(kb) == cfg.c[start_ts.0 as int].primary ==> crate::ports::tikv::surface::codec::enc_key(l.primary@) == kb, // [T3b-5 step 3c (C)] the lock on the primary names it
        // the client contract: the request's minimum is the transaction's initial floor, its mutation kind its data keys
        lock_floor(l) == cfg.c[start_ts.0 as int].initial_floor,
        is_data_lock(l) <==> cfg.c[start_ts.0 as int].data_keys.contains(kid(kb)),
    ensures
        local_cert(cfg, i, s, local_apply(cfg, s, prewrite_ev(), Action::Prewrite { txn: start_ts.0 as int, key: kid(kb) }),
            prewrite_label(kid(kb), start_ts.0 as int)),
        coupled(cfg, i, prewrite_view(v, kb, b), local_apply(cfg, s, prewrite_ev(), Action::Prewrite { txn: start_ts.0 as int, key: kid(kb) })),
{
    broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM]
    let k = kid(kb);
    let t = start_ts.0 as int;
    let a = Action::Prewrite { txn: t, key: k };
    let s_ = local_apply(cfg, s, prewrite_ev(), a);
    let v_ = prewrite_view(v, kb, b);
    assert(kof(k) == kb);
    assert forall|k2: int| kof(k2) == kb implies k2 == k by { assert(kid(kof(k2)) == k2); }
    // --- the guard
    assert(!s.locks.dom().contains(k));
    assert(hosted(cfg, k) && home_of(cfg, k) == i);
    assert(!s.installed.dom().contains((t, k))) by {
        if s.installed.dom().contains((t, k)) {
            let c = choose|c: int| #[trigger] installs(v, kof(k), t, c);
            // a record of `t` sits above `t` (`view_ok`), yet every version is at or below `t`
            assert(v.write.dom().contains(with_ts(kb, c)));
            assert(write_at(v, kb, c).unwrap().start_ts.0 < c);
        }
    }
    assert(!s.rollback.contains((t, k)));
    assert(!s.fence.contains((t, k))); // [T3b-3] a fence is a rollback record
    // [T3b-5] every installed version is at or below `t` (a commit at `t` itself is TiKV's overlapped write, admitted)
    assert forall|u: int| s.installed.dom().contains((u, k)) implies #[trigger] s.installed[(u, k)] <= t by {
        let c = choose|c: int| #[trigger] installs(v, kof(k), u, c);
        assert(s.installed[(u, k)] == c);
        assert(c <= t);
    }
    // [T1c] on the primary, `t` is not aborted: no rollback record of `t` there, and no version above `t`
    if k == cfg.c[t].primary {
        assert(primary_home(cfg, t) == i);
        if s.aborted.contains(t) {
            assert(rolls_back(v, kb, t) || exists|c: int| #[trigger] has_version(v, kb, c) && c > t);
            if exists|c: int| #[trigger] has_version(v, kb, c) && c > t {
                let c = choose|c: int| #[trigger] has_version(v, kb, c) && c > t;
                assert(c <= start_ts.0);
            }
            assert(false);
        }
    }
    assert(local_guard(cfg, i, s, prewrite_ev(), a));
    // --- the projection after
    assert(s_.locks == s.locks.insert(k, t));
    assert(s_.lock_min == s.lock_min.insert(k, cfg.c[t].initial_floor));
    assert(s_.installed == s.installed && s_.rollback == s.rollback && s_.commits == s.commits && s_.aborted == s.aborted);
    // --- the view after: the lock, and the versions untouched
    assert(lock_at(v_, kb) == Some(l));
    assert forall|k2: int| k2 != k implies lock_at(v_, #[trigger] kof(k2)) == lock_at(v, kof(k2)) by { assert(kof(k2) != kb); }
    assert(v_.write == v.write);
    // --- the Couple, clause by clause
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.locks.dom().contains(k2) <==> lock_at(v_, kof(k2)) is Some) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) implies
        s_.locks[k2] == lock_txn(lock_at(v_, kof(k2)).unwrap())
        && s_.lock_min.dom().contains(k2)
        && (!is_pess_lock(lock_at(v_, kof(k2)).unwrap()) ==> s_.lock_min[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap())) by {} // [T4b]
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies
        (#[trigger] s_.installed.dom().contains((t2, k2)) <==> exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2)) by {
        assert forall|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) == installs(v, kof(k2), t2, c2) by {}
        if s.installed.dom().contains((t2, k2)) {
            let c = choose|c: int| #[trigger] installs(v, kof(k2), t2, c);
            assert(installs(v_, kof(k2), t2, c));
        } else if exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) {
            let c = choose|c: int| #[trigger] installs(v_, kof(k2), t2, c);
            assert(installs(v, kof(k2), t2, c));
        }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        s_.installed.dom().contains((t2, k2)) && s_.installed[(t2, k2)] == c2 by {
        assert(installs(v, kof(k2), t2, c2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.rollback.contains((t2, k2)) ==> rolls_back(v_, kof(k2), t2)) by {
        assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.fence.contains((t2, k2)) ==>
        rolls_back(v_, kof(k2), t2) && !plain_rollback(v_, kof(k2), t2)) by {
        assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
        assert(write_at(v_, kof(k2), t2) == write_at(v, kof(k2), t2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) && #[trigger] rolls_back(v_, kof(k2), t2) implies
        s_.rollback.contains((t2, k2)) || s_.fence.contains((t2, k2)) by {
        assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) && tx_known(cfg, s_.locks[k2])
        && !is_pess_lock(lock_at(v_, kof(k2)).unwrap()) implies // [T4b] a prewrite record's kind
        (is_data_lock(lock_at(v_, kof(k2)).unwrap()) <==> cfg.c[s_.locks[k2]].data_keys.contains(k2)) by {}
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && tx_known(cfg, t2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        (is_data_write(write_at(v_, kof(k2), c2).unwrap()) <==> cfg.c[t2].data_keys.contains(k2)) by {
        assert(installs(v, kof(k2), t2, c2));
    }
    // --- the abort clauses: the write CF and `aborted` are unchanged
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && rolls_back(v_, kof(cfg.c[t2].primary), t2) implies
        #[trigger] s_.aborted.contains(t2) by {
        assert(rolls_back(v, kof(cfg.c[t2].primary), t2));
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.aborted.contains(t2) implies
        rolls_back(v_, kof(cfg.c[t2].primary), t2) || exists|c: int| #[trigger] has_version(v_, kof(cfg.c[t2].primary), c) && c > t2 by {
        let p2 = kof(cfg.c[t2].primary);
        assert(s.aborted.contains(t2));
        if rolls_back(v, p2, t2) {
            assert(rolls_back(v_, p2, t2));
        } else {
            let c = choose|c: int| #[trigger] has_version(v, p2, c) && c > t2;
            assert(has_version(v_, p2, c));
        }
    }
    // --- the view stays well formed
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies is_encoded(q) && {
        let l2 = lock_of(v_.lock[q]);
        &&& l2 is Some
        &&& l2.unwrap().lock_type != LockType::Shared
        &&& (l2.unwrap().lock_type == LockType::Pessimistic ==>
            !l2.unwrap().use_async_commit && l2.unwrap().for_update_ts.0 >= l2.unwrap().ts.0) // [T4c] the widened view
        &&& (l2.unwrap().lock_type != LockType::Pessimistic ==> l2.unwrap().for_update_ts.0 == 0 || l2.unwrap().for_update_ts.0 >= l2.unwrap().ts.0)
        &&& !l2.unwrap().use_one_pc
        &&& lock_marks_ok(v_, q) // [T3b-5]
        &&& l2.unwrap().last_change == LastChange::Unknown
        &&& l2.unwrap().generation == 0
        &&& short_len(l2.unwrap().short_value) <= 255
        &&& (l2.unwrap().use_async_commit ==> l2.unwrap().min_commit_ts.0 > l2.unwrap().ts.0)
    } by {
        if q == kb {
            assert(v_.lock[kb] == b);
            assert forall|c2: int| #[trigger] has_version(v_, kb, c2) implies c2 <= start_ts.0 by { assert(has_version(v, kb, c2)); }
            lemma_lock_marks_fresh(v_, kb, start_ts.0 as int); // [T3b-5] no marks, nothing above the start to mark
        } else {
            assert(v.lock.dom().contains(q));
            assert(key_same(v, v_, q));
            lemma_lock_marks_of_key_same(v, v_, q); // [T3b-5]
        }
    }
    // the lock on a primary is not an aborted transaction's: the new lock is `t`'s, not aborted on its primary
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.locks.dom().contains(cfg.c[t2].primary)
        && s_.locks[cfg.c[t2].primary] == t2 && s_.aborted.contains(t2) implies s_.gave_up.contains(t2) by {
        if cfg.c[t2].primary == k {
            assert(t2 == t);
        } else {
            assert(s.locks.dom().contains(cfg.c[t2].primary));
        }
    }
    lemma_giveup_keep_writes(cfg, i, v, s, v_, s_); // [PL-2]
    lemma_push_keep_writes(cfg, i, v, s, v_, s_); // [PL-2]
}


// ---------------------------------------------------------------------------------------------------
// [T3b-2] The async prewrite's certificate
// ---------------------------------------------------------------------------------------------------

/// [T3b-2] An async-commit lock record the gate admits: `lock_record_ok` with the async flag on (the secondaries free),
/// the minimum above the start (`view_ok`'s lock clause).
pub open spec fn lock_record_async_ok(l: Lock) -> bool {
    &&& l.lock_type != LockType::Shared && l.lock_type != LockType::Pessimistic
    &&& l.use_async_commit && !l.use_one_pc && l.for_update_ts.0 == 0
    &&& l.rollback_ts@.len() == 0 && l.last_change == LastChange::Unknown && l.generation == 0
    &&& short_len(l.short_value) <= 255
    &&& l.ts.0 > 0 && l.min_commit_ts.0 > l.ts.0
    &&& l.ttl < TTL_BOUND
}

/// [T3b-2] The evidence of an async prewrite: the transaction begun; `fb`: it fell back (the fence waived, roadmap §5
/// T3b-2 step C: the fallback step's classic record stands in the log first).
pub open spec fn prewrite_async_ev(fb: bool) -> Ev { Ev { begun: true, fallen_back: fb, above_sp: true, ..no_ev() } } // [GC]

pub open spec fn prewrite_async_label(k: int, t: int, min: int, fb: bool) -> TLabel {
    TLabel { action: Action::PrewriteAsync { txn: t, key: k, min }, ev: prewrite_async_ev(fb) }
}

/// [T3b-2] The certificate of an async prewrite on `kb` (`lemma_prewrite_cert` with the async record): the same facts
/// read, the record's minimum the spec's (`lock_floor(l)`, the record's `min_commit_ts`: above the start), at the
/// primary at least the initial floor (the record's minimum is `max(request's, computed)`), and the fence — every read
/// the store recorded at a data key is below the minimum — unless the transaction fell back (`fb`).
pub proof fn lemma_prewrite_async_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, l: Lock, start_ts: TimeStamp, b: Seq<u8>, fb: bool)
    requires
        view_ok(v), couple(cfg, i, v, s),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, start_ts.0 as int), cfg.c[start_ts.0 as int].keys.contains(kid(kb)),
        lock_at(v, kb) is None,
        forall|c: int| #[trigger] has_version(v, kb, c) ==> c <= start_ts.0,
        !rolls_back(v, kb, start_ts.0 as int),
        lock_of(b) == Some(l), lock_record_async_ok(l), l.ts == start_ts,
        kid(kb) == cfg.c[start_ts.0 as int].primary ==> crate::ports::tikv::surface::codec::enc_key(l.primary@) == kb, // [T3b-5 step 3c (C)] the lock on the primary names it
        kid(kb) == cfg.c[start_ts.0 as int].primary ==> lock_floor(l) >= cfg.c[start_ts.0 as int].initial_floor,
        is_data_lock(l) <==> cfg.c[start_ts.0 as int].data_keys.contains(kid(kb)),
        cfg.c[start_ts.0 as int].data_keys.contains(kid(kb)) ==>
            (forall|r: Read| #[trigger] s.reads.contains(r) && r.key == kid(kb) ==> lock_floor(l) > r.ts) || fb,
    ensures ({
        let a = Action::PrewriteAsync { txn: start_ts.0 as int, key: kid(kb), min: lock_floor(l) };
        let s_ = local_apply(cfg, s, prewrite_async_ev(fb), a);
        &&& local_cert(cfg, i, s, s_, prewrite_async_label(kid(kb), start_ts.0 as int, lock_floor(l), fb))
        &&& couple(cfg, i, prewrite_view(v, kb, b), s_)
        &&& view_ok(prewrite_view(v, kb, b))
        &&& s_.locks == s.locks.insert(kid(kb), start_ts.0 as int)
        &&& s_.mins == s.mins.insert(kid(kb), lock_floor(l))
        &&& s_.installed == s.installed && s_.rollback == s.rollback && s_.commits == s.commits && s_.aborted == s.aborted
        &&& s_.reads == s.reads && s_.commit_auth == s.commit_auth && s_.abort_auth == s.abort_auth
        &&& forall|t2: int| t2 != start_ts.0 as int ==>
            (#[trigger] s_.pushed.dom().contains(t2) == s.pushed.dom().contains(t2)) && (s.pushed.dom().contains(t2) ==> s_.pushed[t2] == s.pushed[t2])
    }),
{
    let k = kid(kb);
    let t = start_ts.0 as int;
    let min = lock_floor(l);
    let ev = prewrite_async_ev(fb);
    let a = Action::PrewriteAsync { txn: t, key: k, min };
    let s_ = local_apply(cfg, s, ev, a);
    let v_ = prewrite_view(v, kb, b);
    assert(kof(k) == kb);
    assert forall|k2: int| kof(k2) == kb implies k2 == k by { assert(kid(kof(k2)) == k2); }
    assert(min == l.min_commit_ts.0 as int);
    // --- the guard (`lemma_prewrite_cert`'s, with the minimum's clauses)
    assert(!s.locks.dom().contains(k));
    assert(hosted(cfg, k) && home_of(cfg, k) == i);
    assert(!s.installed.dom().contains((t, k))) by {
        if s.installed.dom().contains((t, k)) {
            let c = choose|c: int| #[trigger] installs(v, kof(k), t, c);
            assert(v.write.dom().contains(with_ts(kb, c)));
            assert(write_at(v, kb, c).unwrap().start_ts.0 < c);
        }
    }
    assert(!s.rollback.contains((t, k)));
    assert(!s.fence.contains((t, k))); // [T3b-3]
    // [T3b-5] every installed version is at or below `t` (a commit at `t` itself is TiKV's overlapped write, admitted)
    assert forall|u: int| s.installed.dom().contains((u, k)) implies #[trigger] s.installed[(u, k)] <= t by {
        let c = choose|c: int| #[trigger] installs(v, kof(k), u, c);
        assert(s.installed[(u, k)] == c);
        assert(c <= t);
    }
    if k == cfg.c[t].primary {
        assert(primary_home(cfg, t) == i);
        if s.aborted.contains(t) {
            assert(rolls_back(v, kb, t) || exists|c: int| #[trigger] has_version(v, kb, c) && c > t);
            if exists|c: int| #[trigger] has_version(v, kb, c) && c > t {
                let c = choose|c: int| #[trigger] has_version(v, kb, c) && c > t;
                assert(c <= start_ts.0);
            }
            assert(false);
        }
    }
    assert(min > t);
    assert(local_guard(cfg, i, s, ev, a));
    // --- the projection after
    assert(s_.locks == s.locks.insert(k, t));
    assert(s_.lock_min == s.lock_min.insert(k, min));
    assert(s_.mins == s.mins.insert(k, min));
    assert(s_.installed == s.installed && s_.rollback == s.rollback && s_.commits == s.commits && s_.aborted == s.aborted);
    // --- the view after: the lock, and the versions untouched
    assert(lock_at(v_, kb) == Some(l));
    assert forall|k2: int| k2 != k implies lock_at(v_, #[trigger] kof(k2)) == lock_at(v, kof(k2)) by { assert(kof(k2) != kb); }
    assert(v_.write == v.write);
    // --- the Couple, clause by clause
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.locks.dom().contains(k2) <==> lock_at(v_, kof(k2)) is Some) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) implies
        s_.locks[k2] == lock_txn(lock_at(v_, kof(k2)).unwrap())
        && s_.lock_min.dom().contains(k2)
        && (!is_pess_lock(lock_at(v_, kof(k2)).unwrap()) ==> s_.lock_min[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap())) by {} // [T4b]
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.mins.dom().contains(k2) <==>
        (lock_at(v_, kof(k2)) is Some && has_min(cfg, k2, lock_at(v_, kof(k2)).unwrap()))) by {} // [1PC-3] the async record has its minimum
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.mins.dom().contains(k2) implies s_.mins[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap()) by {}
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies
        (#[trigger] s_.installed.dom().contains((t2, k2)) <==> exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2)) by {
        assert forall|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) == installs(v, kof(k2), t2, c2) by {}
        if s.installed.dom().contains((t2, k2)) {
            let c = choose|c: int| #[trigger] installs(v, kof(k2), t2, c);
            assert(installs(v_, kof(k2), t2, c));
        } else if exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) {
            let c = choose|c: int| #[trigger] installs(v_, kof(k2), t2, c);
            assert(installs(v, kof(k2), t2, c));
        }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        s_.installed.dom().contains((t2, k2)) && s_.installed[(t2, k2)] == c2 by {
        assert(installs(v, kof(k2), t2, c2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.rollback.contains((t2, k2)) ==> rolls_back(v_, kof(k2), t2)) by {
        assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.fence.contains((t2, k2)) ==>
        rolls_back(v_, kof(k2), t2) && !plain_rollback(v_, kof(k2), t2)) by {
        assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
        assert(write_at(v_, kof(k2), t2) == write_at(v, kof(k2), t2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) && #[trigger] rolls_back(v_, kof(k2), t2) implies
        s_.rollback.contains((t2, k2)) || s_.fence.contains((t2, k2)) by {
        assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) && tx_known(cfg, s_.locks[k2])
        && !is_pess_lock(lock_at(v_, kof(k2)).unwrap()) implies // [T4b] a prewrite record's kind
        (is_data_lock(lock_at(v_, kof(k2)).unwrap()) <==> cfg.c[s_.locks[k2]].data_keys.contains(k2)) by {}
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && tx_known(cfg, t2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        (is_data_write(write_at(v_, kof(k2), c2).unwrap()) <==> cfg.c[t2].data_keys.contains(k2)) by {
        assert(installs(v, kof(k2), t2, c2));
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && rolls_back(v_, kof(cfg.c[t2].primary), t2) implies
        #[trigger] s_.aborted.contains(t2) by {
        assert(rolls_back(v, kof(cfg.c[t2].primary), t2));
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.aborted.contains(t2) implies
        rolls_back(v_, kof(cfg.c[t2].primary), t2) || exists|c: int| #[trigger] has_version(v_, kof(cfg.c[t2].primary), c) && c > t2 by {
        let p2 = kof(cfg.c[t2].primary);
        assert(s.aborted.contains(t2));
        if rolls_back(v, p2, t2) {
            assert(rolls_back(v_, p2, t2));
        } else {
            let c = choose|c: int| #[trigger] has_version(v, p2, c) && c > t2;
            assert(has_version(v_, p2, c));
        }
    }
    // --- the view stays well formed
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies is_encoded(q) && {
        let l2 = lock_of(v_.lock[q]);
        &&& l2 is Some
        &&& l2.unwrap().lock_type != LockType::Shared
        &&& (l2.unwrap().lock_type == LockType::Pessimistic ==>
            !l2.unwrap().use_async_commit && l2.unwrap().for_update_ts.0 >= l2.unwrap().ts.0) // [T4c] the widened view
        &&& (l2.unwrap().lock_type != LockType::Pessimistic ==> l2.unwrap().for_update_ts.0 == 0 || l2.unwrap().for_update_ts.0 >= l2.unwrap().ts.0)
        &&& !l2.unwrap().use_one_pc
        &&& lock_marks_ok(v_, q) // [T3b-5]
        &&& l2.unwrap().last_change == LastChange::Unknown
        &&& l2.unwrap().generation == 0
        &&& short_len(l2.unwrap().short_value) <= 255
        &&& l2.unwrap().ts.0 > 0
        &&& l2.unwrap().ttl < TTL_BOUND
        &&& (l2.unwrap().use_async_commit ==> l2.unwrap().min_commit_ts.0 > l2.unwrap().ts.0)
    } by {
        if q == kb {
            assert(v_.lock[kb] == b);
            assert forall|c2: int| #[trigger] has_version(v_, kb, c2) implies c2 <= start_ts.0 by { assert(has_version(v, kb, c2)); }
            lemma_lock_marks_fresh(v_, kb, start_ts.0 as int); // [T3b-5] no marks, nothing above the start to mark
        } else {
            assert(v.lock.dom().contains(q));
            assert(key_same(v, v_, q));
            lemma_lock_marks_of_key_same(v, v_, q); // [T3b-5]
        }
    }
    // the lock on a primary is not an aborted transaction's: the new lock is `t`'s, not aborted on its primary
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.locks.dom().contains(cfg.c[t2].primary)
        && s_.locks[cfg.c[t2].primary] == t2 && s_.aborted.contains(t2) implies s_.gave_up.contains(t2) by {
        if cfg.c[t2].primary == k {
            assert(t2 == t);
        } else {
            assert(s.locks.dom().contains(cfg.c[t2].primary));
        }
    }
    lemma_giveup_keep_writes(cfg, i, v, s, v_, s_); // [PL-2]
    lemma_push_keep_writes(cfg, i, v, s, v_, s_); // [PL-2]
}

// ---------------------------------------------------------------------------------------------------
// The point read of one key (`mvcc/reader/point_getter.rs`): its certificate
// ---------------------------------------------------------------------------------------------------

/// The evidence a read carries: `Snapshot{ts}` (its read timestamp).
pub open spec fn read_ev() -> Ev { Ev { snapshot: true, above_sp: true, ..no_ev() } } // [GC] above the safe point: `snapshotted`

/// The read the getter certifies: the key, the timestamp, the newest data version's writer (0 when none).
pub open spec fn read_of(v: MvccView, kb: Seq<u8>, ts: int) -> Read {
    Read { ts, key: kid(kb), writer: newest_writer(v, kb, ts) }
}

pub open spec fn read_label(v: MvccView, kb: Seq<u8>, ts: int) -> TLabel {
    TLabel { action: Action::ReadKey { read: read_of(v, kb, ts) }, ev: read_ev() }
}

/// The certificate of a point read on `kb` at `ts` (roadmap §3.4; `coupling.md` §3, the point read): from the lock
/// the getter saw (none, or one that lets the read through under snapshot isolation) and the newest data version it
/// found (or that there is none), the local guard of `ReadKey` holds of the projection: `readable_local` and
/// `latest_local` with the version's start timestamp as the writer. The read changes no stored state: the Couple
/// is untouched.
pub proof fn lemma_read_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, key: Key, ts: TimeStamp, bypass: TsSet)
    requires
        coupled(cfg, i, v, s), store_facts(cfg, i, s),
        is_encoded(key.0@), mine(cfg, i, kid(key.0@)),
        ts.0 < u64::MAX,
        forall|t: TimeStamp| !(#[trigger] ts_set_has(bypass, t)),
        lock_at(v, key.0@) is Some ==> lock_lets_through(lock_at(v, key.0@).unwrap(), key, ts, bypass, false),
        (exists|c: int| #[trigger] is_newest_data(v, key.0@, ts.0 as int, c)) || no_data_below(v, key.0@, ts.0 as int),
    ensures
        local_cert(cfg, i, s, local_apply(cfg, s, read_ev(), Action::ReadKey { read: read_of(v, key.0@, ts.0 as int) }),
            read_label(v, key.0@, ts.0 as int)),
        coupled(cfg, i, v, local_apply(cfg, s, read_ev(), Action::ReadKey { read: read_of(v, key.0@, ts.0 as int) })),
{
    broadcast use crate::ports::tikv::surface::state_match::lemma_couple_format; // [SM]
    let kb = key.0@;
    let k = kid(kb);
    let t = ts.0 as int;
    let r = read_of(v, kb, t);
    let s_ = local_apply(cfg, s, read_ev(), Action::ReadKey { read: r });
    assert(kof(k) == kb);
    assert(hosted(cfg, k) && home_of(cfg, k) == i);
    // --- readable: the lock, if any, lets the read through
    if s.locks.dom().contains(k) {
        let l = lock_at(v, kb).unwrap();
        assert(s.locks[k] == l.ts.0 as int);
        assert(tx_known(cfg, s.locks[k]));
        if is_pess_lock(l) {
            assert(s.pess.dom().contains(k)); // [T4b] a pessimistic lock does not block the read (`check_ts_conflict`)
        } else if l.ts.0 > ts.0 {
        } else if l.lock_type == LockType::Lock {
            assert(!is_data_lock(l));
            assert(!cfg.c[s.locks[k]].data_keys.contains(k));
        } else if l.min_commit_ts.0 > ts.0 {
            assert(s.lock_min[k] == lock_floor(l));
            assert(s.lock_min[k] > t);
        } else {
            assert(false);
        }
    }
    assert(readable_local(cfg, s, r));
    // --- latest: the writer is the newest data version, and every installed data version is at or below it
    if exists|c: int| #[trigger] is_newest_data(v, kb, t, c) {
        let c = choose|c: int| #[trigger] is_newest_data(v, kb, t, c);
        let w = write_at(v, kb, c).unwrap();
        assert(v.write.dom().contains(with_ts(kb, c)));
        assert(r.writer == w.start_ts.0 as int);
        assert(r.writer != 0);
        assert(installs(v, kb, r.writer, c));
        assert(s.installed.dom().contains((r.writer, k)) && s.installed[(r.writer, k)] == c);
        assert(tx_known(cfg, r.writer));
        assert(cfg.c[r.writer].data_keys.contains(k));
        assert forall|u: int| s.installed.dom().contains((u, k)) && cfg.c[u].data_keys.contains(k) && #[trigger] s.installed[(u, k)] <= t
            implies s.installed[(u, k)] <= c by {
            let c2 = choose|c2: int| #[trigger] installs(v, kof(k), u, c2);
            assert(s.installed[(u, k)] == c2);
            assert(tx_known(cfg, u));
            assert(is_data_write(write_at(v, kb, c2).unwrap()));
            if c2 > c { assert(!is_data(write_at(v, kb, c2).unwrap())); }
        }
    } else {
        assert(r.writer == 0);
        assert forall|u: int| s.installed.dom().contains((u, k)) && cfg.c[u].data_keys.contains(k) && #[trigger] s.installed[(u, k)] <= t
            implies false by {
            let c2 = choose|c2: int| #[trigger] installs(v, kof(k), u, c2);
            assert(s.installed[(u, k)] == c2);
            assert(tx_known(cfg, u));
            assert(is_data_write(write_at(v, kb, c2).unwrap()));
            assert(has_version(v, kb, c2) && c2 <= t);
        }
    }
    assert(latest_local(cfg, s, r));
    assert(local_guard(cfg, i, s, read_ev(), Action::ReadKey { read: r }));
    // --- the projection after: the read recorded, the stored fields as they were
    assert(s_.locks == s.locks && s_.lock_min == s.lock_min && s_.installed == s.installed && s_.rollback == s.rollback);
    assert(s_.commits == s.commits && s_.aborted == s.aborted);
}


// ---------------------------------------------------------------------------------------------------
// [T4b] The acquire of one key (`actions/acquire_pessimistic_lock.rs`): its certificate
// ---------------------------------------------------------------------------------------------------

/// [T4b] The evidence an acquire request carries: `Begin{t}` (its start timestamp), above the safe point.
pub open spec fn acquire_ev() -> Ev { Ev { begun: true, above_sp: true, ..no_ev() } }

pub open spec fn acquire_label(k: int, t: int, f: int) -> TLabel {
    TLabel { action: Action::AcquirePessimistic { txn: t, key: k, fut: f }, ev: acquire_ev() }
}

/// [T4b] The view after an acquire's lock entry (`Modify::PessimisticLock`: a CF_LOCK put of the record).
pub open spec fn acquire_view(v: MvccView, kb: Seq<u8>, pl: PessimisticLock) -> MvccView {
    MvccView { lock: v.lock.insert(kb, pess_lock_bytes(pl)), ..v }
}

/// [T4b] (`actions/acquire_pessimistic_lock.rs`'s, T4b-2) What a successful acquire establishes of the key, for the lock it writes at `f`: on a free key, every record
/// at or below `f` (the conflict check on the newest record of any type, `f` the request's `for_update_ts` or, under
/// `allow_lock_with_conflict`, the newest record's commit timestamp above it) and no rollback of the transaction at its
/// start; on the transaction's own pessimistic lock, a larger `for_update_ts` than the lock's (the rewrite).
pub open spec fn acquire_facts(v: MvccView, kb: Seq<u8>, start_ts: TimeStamp, fut: TimeStamp, allow_lock_with_conflict: bool,
    f: TimeStamp) -> bool
{
    ||| {
        &&& lock_at(v, kb) is None
        &&& forall|c: int| #[trigger] has_version(v, kb, c) ==> c <= f.0
        &&& !rolls_back(v, kb, start_ts.0 as int)
        &&& (f == fut || (allow_lock_with_conflict && f.0 > fut.0))
        &&& no_own_commit(v, kb, start_ts.0 as int) // [fix T-3] the transaction has not committed the key
    }
    ||| {
        &&& lock_at(v, kb) is Some && lock_at(v, kb).unwrap().ts == start_ts
        &&& lock_at(v, kb).unwrap().lock_type == LockType::Pessimistic
        &&& f == fut && fut.0 > lock_at(v, kb).unwrap().for_update_ts.0
    }
}

/// [fix T-3] No commit record of `t` on `kb` (the acquire's check of the transaction's own commit, `get_txn_commit_record`).
pub open spec fn no_own_commit(v: MvccView, kb: Seq<u8>, t: int) -> bool {
    forall|c: int| !#[trigger] installs(v, kb, t, c)
}

/// [T4c-H3l] The Couple's floor clause read at a key: a pessimistic lock record at a secondary of its transaction carries a
/// floor at most the transaction's.
pub proof fn lemma_pess_floor(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>)
    requires
        couple(cfg, i, v, s), is_encoded(kb), mine(cfg, i, kid(kb)),
        lock_at(v, kb) is Some, is_pess_lock(lock_at(v, kb).unwrap()),
    ensures
        kid(kb) != cfg.c[lock_txn(lock_at(v, kb).unwrap())].primary ==>
            lock_floor(lock_at(v, kb).unwrap()) <= cfg.c[lock_txn(lock_at(v, kb).unwrap())].initial_floor,
{
    let k = kid(kb);
    assert(kof(k) == kb);
    assert(lock_at(v, kof(k)) is Some);
    assert(s.locks.dom().contains(k));
    assert(s.locks[k] == lock_txn(lock_at(v, kof(k)).unwrap()));
    assert(s.pess.dom().contains(k));
}

/// [T4c-H3g] A pessimistic transaction's prewrite of a key (`PrewritePessimistic`: the pessimistic mark gone) keeps the
/// store's facts.
pub proof fn lemma_prewrite_pess_keeps_facts(cfg: TCfg, i: int, s: Proj, k: int, t: int)
    requires store_facts(cfg, i, s),
    ensures store_facts(cfg, i, local_apply(cfg, s, no_ev(), Action::PrewritePessimistic { txn: t, key: k })),
{
    let s_ = local_apply(cfg, s, no_ev(), Action::PrewritePessimistic { txn: t, key: k });
    assert(s_ == (Proj { pess: s.pess.remove(k), ..s }));
    assert forall|k2: int| #[trigger] s_.pess.dom().contains(k2) implies s_.locks.dom().contains(k2) && cfg.pessimistic.contains(s_.locks[k2]) by {
        assert(s.pess.dom().contains(k2));
    }
}

/// [T4c-H3g] A push (`PushMin`: the transaction's floor and its primary's lock minimum) keeps the store's facts.
pub proof fn lemma_push_keeps_facts(cfg: TCfg, i: int, s: Proj, ev: Ev, t: int, lower: int)
    requires store_facts(cfg, i, s),
    ensures store_facts(cfg, i, local_apply(cfg, s, ev, Action::PushMin { txn: t, lower })),
{
    let s_ = local_apply(cfg, s, ev, Action::PushMin { txn: t, lower });
    assert(s_ == (Proj { pushed: s.pushed.insert(t, lower), lock_min: s.lock_min.insert(cfg.c[t].primary, lower), ..s }));
}

/// [T4c-H3f] What an acquire established of its key holds at any view that agrees on the key.
pub proof fn lemma_acquire_facts_same(v: MvccView, v2: MvccView, kb: Seq<u8>, start_ts: TimeStamp, fut: TimeStamp,
    allow_lock_with_conflict: bool, f: TimeStamp)
    requires
        acquire_facts(v, kb, start_ts, fut, allow_lock_with_conflict, f),
        lock_at(v2, kb) == lock_at(v, kb),
        forall|c: int| #[trigger] has_version(v2, kb, c) == has_version(v, kb, c),
        forall|c: int| #[trigger] write_at(v2, kb, c) == write_at(v, kb, c),
    ensures acquire_facts(v2, kb, start_ts, fut, allow_lock_with_conflict, f),
{
    assert(rolls_back(v2, kb, start_ts.0 as int) == rolls_back(v, kb, start_ts.0 as int));
    // [fix T-3] the transaction's commit records on the key are the same
    assert forall|c: int| #[trigger] installs(v2, kb, start_ts.0 as int, c) == installs(v, kb, start_ts.0 as int, c) by {}
}

/// [T4c-H3f] An acquire keeps the store's facts: its guard (a fresh lock: no record of the transaction on the key, no
/// rollback of it there) and a pessimistic transaction's lock.
pub proof fn lemma_acquire_keeps_facts(cfg: TCfg, i: int, s: Proj, k: int, t: int, f: int)
    requires
        store_facts(cfg, i, s), tx_known(cfg, t), cfg.pessimistic.contains(t),
        local_guard(cfg, i, s, acquire_ev(), Action::AcquirePessimistic { txn: t, key: k, fut: f }),
    ensures store_facts(cfg, i, local_apply(cfg, s, acquire_ev(), Action::AcquirePessimistic { txn: t, key: k, fut: f })),
{
    let s_ = local_apply(cfg, s, acquire_ev(), Action::AcquirePessimistic { txn: t, key: k, fut: f });
    if s.locks.dom().contains(k) {
        assert(s_.locks == s.locks && s_.mins == s.mins && s_.installed == s.installed && s_.rollback == s.rollback);
        assert forall|k2: int| #[trigger] s_.pess.dom().contains(k2) implies s_.locks.dom().contains(k2) && cfg.pessimistic.contains(s_.locks[k2]) by {
            if k2 != k { assert(s.pess.dom().contains(k2)); }
        }
    } else {
        assert(s_.locks == s.locks.insert(k, t) && s_.mins == s.mins && s_.installed == s.installed && s_.rollback == s.rollback);
        assert forall|k2: int| #[trigger] s_.locks.dom().contains(k2) implies
            tx_known(cfg, s_.locks[k2]) && !s_.installed.dom().contains((s_.locks[k2], k2))
            && (k2 == cfg.c[s_.locks[k2]].primary ==> !s_.rollback.contains((s_.locks[k2], k2))) by {
            if k2 != k { assert(s.locks.dom().contains(k2)); }
        }
        assert forall|k2: int| #[trigger] s_.pess.dom().contains(k2) implies s_.locks.dom().contains(k2) && cfg.pessimistic.contains(s_.locks[k2]) by {
            if k2 != k { assert(s.pess.dom().contains(k2)); }
        }
        assert forall|k2: int| #[trigger] s_.mins.dom().contains(k2) implies s_.locks.dom().contains(k2) by {
            assert(s.mins.dom().contains(k2));
        }
        assert forall|t2: int| #[trigger] s_.decided.dom().contains(t2) implies tx_known(cfg, t2) && (s_.installed.dom().contains((t2, cfg.c[t2].primary))
            || (s_.locks.dom().contains(cfg.c[t2].primary) && s_.locks[cfg.c[t2].primary] == t2 && s_.mins.dom().contains(cfg.c[t2].primary))) by {
            assert(s.decided.dom().contains(t2));
            if !s.installed.dom().contains((t2, cfg.c[t2].primary)) {
                assert(s.locks.dom().contains(cfg.c[t2].primary));
                assert(cfg.c[t2].primary != k);
            }
        }
    }
}

/// [T4b] The certificate of an acquire on `kb` (`acquire_step`'s entry, the record at `pl.for_update_ts`): the local
/// guard of `AcquirePessimistic{t, k, f}` holds of the projection, the lock entry carries the Couple to the action's
/// effect (a fresh lock's minimum is the start's floor; a re-lock raises `pess` and the conflict point to the new
/// `for_update_ts`), and the view stays well formed (the widened `view_ok`).
#[verifier::rlimit(40)]
pub proof fn lemma_acquire_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, start_ts: TimeStamp, fut: TimeStamp,
    allow_lock_with_conflict: bool, pl: PessimisticLock)
    requires
        view_ok(v), couple(cfg, i, v, s), store_facts(cfg, i, s),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, start_ts.0 as int),
        // the client contract: a pessimistic transaction's request, on a key it may lock, at a `for_update_ts` at or
        // above its start; the lock on the primary names it; a TSO start; a bounded TTL
        cfg.pessimistic.contains(start_ts.0 as int), cfg.c[start_ts.0 as int].lockable.contains(kid(kb)),
        fut.0 >= start_ts.0, start_ts.0 > 0, pl.ttl < TTL_BOUND,
        kid(kb) == cfg.c[start_ts.0 as int].primary ==> crate::ports::tikv::surface::codec::enc_key(pl.primary@) == kb,
        // what the action established (`acquire_step`'s entry; the feature switch off, `gate.md` H1)
        acquire_facts(v, kb, start_ts, fut, allow_lock_with_conflict, pl.for_update_ts),
        pl.start_ts == start_ts, pl.last_change == LastChange::Unknown,
        // [T4c-H3l] the client contract: the request's minimum puts a floor at most the transaction's (`floor_of`)
        (if pl.min_commit_ts.0 as int > start_ts.0 as int + 1 { pl.min_commit_ts.0 as int } else { start_ts.0 as int + 1 })
            <= cfg.c[start_ts.0 as int].initial_floor,
    ensures
        local_cert(cfg, i, s, local_apply(cfg, s, acquire_ev(),
            Action::AcquirePessimistic { txn: start_ts.0 as int, key: kid(kb), fut: pl.for_update_ts.0 as int }),
            acquire_label(kid(kb), start_ts.0 as int, pl.for_update_ts.0 as int)),
        couple(cfg, i, acquire_view(v, kb, pl), local_apply(cfg, s, acquire_ev(),
            Action::AcquirePessimistic { txn: start_ts.0 as int, key: kid(kb), fut: pl.for_update_ts.0 as int })),
        view_ok(acquire_view(v, kb, pl)),
{
    let k = kid(kb);
    let t = start_ts.0 as int;
    let f = pl.for_update_ts.0 as int;
    let a = Action::AcquirePessimistic { txn: t, key: k, fut: f };
    let s_ = local_apply(cfg, s, acquire_ev(), a);
    let v_ = acquire_view(v, kb, pl);
    axiom_pess_lock_bytes(pl);
    let l = lock_of(pess_lock_bytes(pl)).unwrap();
    assert(pess_record(l, pl));
    assert(kof(k) == kb);
    assert forall|k2: int| kof(k2) == kb implies k2 == k by { assert(kid(kof(k2)) == k2); }
    let relock = lock_at(v, kb) is Some;
    assert(hosted(cfg, k) && home_of(cfg, k) == i);
    assert(s.locks.dom().contains(k) == relock);
    // [fix T-3] a fresh lock: the transaction has no commit record on the key (the acquire's own check)
    if !relock {
        assert(no_own_commit(v, kb, t));
        assert(!s.installed.dom().contains((t, k))) by {
            if s.installed.dom().contains((t, k)) {
                let c = choose|c: int| #[trigger] installs(v, kof(k), t, c);
                assert(installs(v, kb, t, c));
            }
        }
    }
    // --- the guard
    if relock {
        let l0 = lock_at(v, kb).unwrap();
        assert(s.locks[k] == lock_txn(l0) && lock_txn(l0) == t);
        assert(is_pess_lock(l0));
        assert(s.pess.dom().contains(k));
        assert(s.pess[k] == l0.for_update_ts.0);
        assert(f > s.pess[k]);
        assert(acquired_fut_local(s, t, k, f) == f);
        assert(f >= t);
    } else {
        assert(acquired_fut_local(s, t, k, f) == f);
        assert(!s.rollback.contains((t, k)));
        assert(!s.fence.contains((t, k)));
        assert(f >= t);
    }
    if !relock {
        // a fresh lock: every installed version at or below it (a re-lock's: `lock_order`, read by the lift)
        assert forall|u: int| s.installed.dom().contains((u, k)) implies #[trigger] s.installed[(u, k)] <= f by {
            let c = choose|c: int| #[trigger] installs(v, kof(k), u, c);
            assert(s.installed[(u, k)] == c);
            assert(has_version(v, kb, c));
        }
    }
    // [PL-2] a fresh lock on the primary: `t` neither committed (no record of it there, and a decided one holds the primary)
    // nor pushed (`push_held`: a pushed one holds its primary, committed, or has a rollback record there, which the acquire
    // refuses)
    if !relock && k == cfg.c[t].primary {
        assert(primary_home(cfg, t) == i);
        assert(!rolls_back(v, kb, t));
        assert(!s.installed.dom().contains((t, k))) by {
            if s.installed.dom().contains((t, k)) { let c = choose|c: int| #[trigger] installs(v, kof(k), t, c); assert(installs(v, kb, t, c)); }
        }
        if s.decided.dom().contains(t) { assert(s.locks.dom().contains(k)); assert(false); }
        assert(!s.commits.dom().contains(t));
        assert(!s.pushed.dom().contains(t));
    }
    assert(local_guard(cfg, i, s, acquire_ev(), a));
    // --- the projection after
    assert(s_.pess == s.pess.insert(k, f) && s_.cp == s.cp.insert((t, k), f));
    assert(s_.locks.dom().contains(k) && s_.locks[k] == t);
    assert(s_.lock_min.dom().contains(k) && s_.lock_min[k] == cfg.c[t].initial_floor) by {
        if relock { assert(s.pess.dom().contains(k)); }
    }
    assert(forall|k2: int| k2 != k ==> (#[trigger] s_.locks.dom().contains(k2)) == s.locks.dom().contains(k2)
        && (s.locks.dom().contains(k2) ==> s_.locks[k2] == s.locks[k2]));
    assert(forall|k2: int| k2 != k && #[trigger] s_.lock_min.dom().contains(k2) ==> s_.lock_min[k2] == s.lock_min[k2]);
    assert(s_.mins == s.mins && s_.installed == s.installed && s_.rollback == s.rollback && s_.fence == s.fence);
    assert(s_.commits == s.commits && s_.aborted == s.aborted && s_.decided == s.decided);
    assert(!s.mins.dom().contains(k)) by {
        if relock { assert(!has_min(cfg, k, lock_at(v, kb).unwrap())); }
    }
    // --- the view after: the lock, and the versions untouched
    assert(lock_at(v_, kb) == Some(l));
    assert forall|k2: int| k2 != k implies lock_at(v_, #[trigger] kof(k2)) == lock_at(v, kof(k2)) by { assert(kof(k2) != kb); }
    assert(v_.write == v.write);
    // --- the Couple, clause by clause
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.locks.dom().contains(k2) <==> lock_at(v_, kof(k2)) is Some) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) implies
        s_.locks[k2] == lock_txn(lock_at(v_, kof(k2)).unwrap())
        && s_.lock_min.dom().contains(k2)
        && (!is_pess_lock(lock_at(v_, kof(k2)).unwrap()) ==> s_.lock_min[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap())) by {}
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.pess.dom().contains(k2) <==>
        (lock_at(v_, kof(k2)) is Some && is_pess_lock(lock_at(v_, kof(k2)).unwrap()))) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.pess.dom().contains(k2) implies
        s_.pess[k2] == lock_at(v_, kof(k2)).unwrap().for_update_ts.0
        && s_.cp.dom().contains((s_.locks[k2], k2)) && s_.cp[(s_.locks[k2], k2)] == s_.pess[k2]
        && tx_known(cfg, s_.locks[k2]) && s_.lock_min[k2] == cfg.c[s_.locks[k2]].initial_floor by {
        if k2 != k {
            assert(s.pess.dom().contains(k2));
            assert(s.locks[k2] != t || (t, k2) != (t, k));
        }
    }
    // [T4c-H3l] the new record's floor is the request's
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.pess.dom().contains(k2) && k2 != cfg.c[s_.locks[k2]].primary implies
        lock_floor(lock_at(v_, kof(k2)).unwrap()) <= cfg.c[s_.locks[k2]].initial_floor by {
        if k2 != k { assert(s.pess.dom().contains(k2)); } else { assert(l.min_commit_ts == pl.min_commit_ts && l.ts == start_ts); }
    }
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.mins.dom().contains(k2) <==>
        (lock_at(v_, kof(k2)) is Some && has_min(cfg, k2, lock_at(v_, kof(k2)).unwrap()))) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.mins.dom().contains(k2) implies
        s_.mins[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap()) by {}
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies
        (#[trigger] s_.installed.dom().contains((t2, k2)) <==> exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2)) by {
        assert forall|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) == installs(v, kof(k2), t2, c2) by {}
        if s.installed.dom().contains((t2, k2)) {
            let c = choose|c: int| #[trigger] installs(v, kof(k2), t2, c);
            assert(installs(v_, kof(k2), t2, c));
        } else if exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) {
            let c = choose|c: int| #[trigger] installs(v_, kof(k2), t2, c);
            assert(installs(v, kof(k2), t2, c));
        }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        s_.installed.dom().contains((t2, k2)) && s_.installed[(t2, k2)] == c2 by {
        assert(installs(v, kof(k2), t2, c2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.rollback.contains((t2, k2)) ==> rolls_back(v_, kof(k2), t2)) by {
        assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.fence.contains((t2, k2)) ==>
        rolls_back(v_, kof(k2), t2) && !plain_rollback(v_, kof(k2), t2)) by {
        assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
        assert(write_at(v_, kof(k2), t2) == write_at(v, kof(k2), t2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) && #[trigger] rolls_back(v_, kof(k2), t2) implies
        s_.rollback.contains((t2, k2)) || s_.fence.contains((t2, k2)) by {
        assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) && tx_known(cfg, s_.locks[k2])
        && !is_pess_lock(lock_at(v_, kof(k2)).unwrap()) implies
        (is_data_lock(lock_at(v_, kof(k2)).unwrap()) <==> cfg.c[s_.locks[k2]].data_keys.contains(k2)) by {}
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && tx_known(cfg, t2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        (is_data_write(write_at(v_, kof(k2), c2).unwrap()) <==> cfg.c[t2].data_keys.contains(k2)) by {
        assert(installs(v, kof(k2), t2, c2));
    }
    // --- the abort clauses: the write CF and `aborted` are unchanged
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && rolls_back(v_, kof(cfg.c[t2].primary), t2) implies
        #[trigger] s_.aborted.contains(t2) by {
        assert(rolls_back(v, kof(cfg.c[t2].primary), t2));
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.aborted.contains(t2) implies
        rolls_back(v_, kof(cfg.c[t2].primary), t2) || exists|c: int| #[trigger] has_version(v_, kof(cfg.c[t2].primary), c) && c > t2 by {
        let p2 = kof(cfg.c[t2].primary);
        assert(s.aborted.contains(t2));
        if rolls_back(v, p2, t2) {
            assert(rolls_back(v_, p2, t2));
        } else {
            let c = choose|c: int| #[trigger] has_version(v, p2, c) && c > t2;
            assert(has_version(v_, p2, c));
        }
    }
    // [PL-2] the lock on a primary is an aborted transaction's only if its client gave it up: a re-lock's stood already;
    // a fresh one is taken with no rollback record of `t` on the key (the acquire refuses after one), so an aborted `t`'s
    // record was collapsed: its client's (`giveup_gone`). P-1 is not needed
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.locks.dom().contains(cfg.c[t2].primary)
        && s_.locks[cfg.c[t2].primary] == t2 && s_.aborted.contains(t2) implies s_.gave_up.contains(t2) by {
        if cfg.c[t2].primary == k {
            assert(t2 == t);
            if relock { assert(s.locks.dom().contains(cfg.c[t2].primary)); }
            else { assert(!rolls_back(v, kb, t)); assert(s.aborted.contains(t)); assert(giveup_gone(cfg, i, v, s)); }
        } else {
            assert(s.locks.dom().contains(cfg.c[t2].primary));
        }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) && tx_known(cfg, s_.locks[k2]) && k2 == cfg.c[s_.locks[k2]].primary implies
        crate::ports::tikv::surface::codec::enc_key(lock_at(v_, kof(k2)).unwrap().primary@) == kof(k2) by {
        if k2 != k { assert(s.locks.dom().contains(k2)); }
    }
    // the primary-store fields: unchanged
    lemma_giveup_keep_writes(cfg, i, v, s, v_, s_); // [PL-2]
    lemma_push_keep_writes(cfg, i, v, s, v_, s_); // [PL-2]
    assert(couple(cfg, i, v_, s_));
    // --- the view stays well formed
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies is_encoded(q) && {
        let l2 = lock_of(v_.lock[q]);
        &&& l2 is Some
        &&& l2.unwrap().lock_type != LockType::Shared
        &&& (l2.unwrap().lock_type == LockType::Pessimistic ==>
            !l2.unwrap().use_async_commit && l2.unwrap().for_update_ts.0 >= l2.unwrap().ts.0)
        &&& (l2.unwrap().lock_type != LockType::Pessimistic ==> l2.unwrap().for_update_ts.0 == 0 || l2.unwrap().for_update_ts.0 >= l2.unwrap().ts.0)
        &&& !l2.unwrap().use_one_pc
        &&& lock_marks_ok(v_, q)
        &&& l2.unwrap().last_change == LastChange::Unknown
        &&& l2.unwrap().generation == 0
        &&& short_len(l2.unwrap().short_value) <= 255
        &&& l2.unwrap().ts.0 > 0
        &&& l2.unwrap().ttl < TTL_BOUND
        &&& (l2.unwrap().use_async_commit ==> l2.unwrap().min_commit_ts.0 > l2.unwrap().ts.0)
    } by {
        if q == kb {
            assert(v_.lock[kb] == pess_lock_bytes(pl));
            crate::ports::tikv::surface::views::lemma_lock_marks_classic(v_, kb);
        } else {
            assert(v.lock.dom().contains(q));
            assert(key_same(v, v_, q));
            lemma_lock_marks_of_key_same(v, v_, q);
        }
    }
    assert(view_ok(v_));
}

// ---------------------------------------------------------------------------------------------------
// [T4b] The pessimistic rollback of one key (`commands/pessimistic_rollback.rs`): its certificate
// ---------------------------------------------------------------------------------------------------

/// [T4b] The view after a pessimistic rollback's entry (`unlock_key`: a CF_LOCK delete).
pub open spec fn pess_rollback_view(v: MvccView, kb: Seq<u8>) -> MvccView { MvccView { lock: v.lock.remove(kb), ..v } }

/// [T4b] A pessimistic rollback carries no evidence (its guard is the store's own fields).
pub open spec fn pess_rollback_label(k: int, t: int) -> TLabel {
    TLabel { action: Action::PessimisticRollback { txn: t, key: k }, ev: no_ev() }
}

/// [T4c] The push of a pessimistic record (the check's, a stutter: the T4b decision): the record's minimum alone
/// rewritten, the same projection represented and the view well formed.
pub proof fn lemma_pess_push_couple(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, l2: Lock, b: Seq<u8>)
    requires
        view_ok(v), couple(cfg, i, v, s), is_encoded(kb), mine(cfg, i, kid(kb)),
        lock_at(v, kb) is Some, is_pess_lock(lock_at(v, kb).unwrap()),
        l2 == (Lock { min_commit_ts: l2.min_commit_ts, ..lock_at(v, kb).unwrap() }), lock_of(b) == Some(l2),
        // [T4c-H3l] the record pushed is its transaction's primary (`check_txn_status`'s key)
        kid(kb) == cfg.c[lock_txn(lock_at(v, kb).unwrap())].primary,
    ensures
        couple(cfg, i, crate::ports::tikv::surface::abort::push_view(v, kb, b), s),
        view_ok(crate::ports::tikv::surface::abort::push_view(v, kb, b)),
{
    let k = kid(kb);
    let v_ = crate::ports::tikv::surface::abort::push_view(v, kb, b);
    let lock = lock_at(v, kb).unwrap();
    assert(kof(k) == kb);
    assert forall|k2: int| kof(k2) == kb implies k2 == k by { assert(kid(kof(k2)) == k2); }
    // --- the view after: the lock on `kb` is `l2` (a pessimistic one, the minimum aside), the others as they were; the
    // records untouched
    assert(lock_at(v_, kb) == Some(l2));
    assert forall|k2: int| k2 != k implies lock_at(v_, #[trigger] kof(k2)) == lock_at(v, kof(k2)) by { assert(kof(k2) != kb); }
    assert(v_.write == v.write);
    assert forall|kb2: Seq<u8>, c: int| #[trigger] write_at(v_, kb2, c) == write_at(v, kb2, c) by {}
    assert forall|kb2: Seq<u8>, c: int| #[trigger] has_version(v_, kb2, c) == has_version(v, kb2, c) by {}
    assert forall|kb2: Seq<u8>, t2: int, c: int| #[trigger] installs(v_, kb2, t2, c) == installs(v, kb2, t2, c) by {}
    assert forall|kb2: Seq<u8>, t2: int| #[trigger] rolls_back(v_, kb2, t2) == rolls_back(v, kb2, t2) by {}
    assert forall|kb2: Seq<u8>, t2: int| #[trigger] plain_rollback(v_, kb2, t2) == plain_rollback(v, kb2, t2) by {}
    assert(is_pess_lock(l2) && lock_txn(l2) == lock_txn(lock) && l2.for_update_ts == lock.for_update_ts);
    assert(!has_min(cfg, k, lock) && !has_min(cfg, k, l2));

    // ---- the Couple, clause by clause ----
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s.locks.dom().contains(k2) <==> lock_at(v_, kof(k2)) is Some) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s.locks.dom().contains(k2) implies
        s.locks[k2] == lock_txn(lock_at(v_, kof(k2)).unwrap())
        && s.lock_min.dom().contains(k2)
        && (!is_pess_lock(lock_at(v_, kof(k2)).unwrap()) ==> s.lock_min[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap())) by {
        if k2 == k { assert(lock_at(v_, kof(k2)) == Some(l2)); }
    }
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s.pess.dom().contains(k2) <==>
        (lock_at(v_, kof(k2)) is Some && is_pess_lock(lock_at(v_, kof(k2)).unwrap()))) by {
        if k2 == k { assert(lock_at(v_, kof(k2)) == Some(l2)); }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s.pess.dom().contains(k2) implies
        s.pess[k2] == lock_at(v_, kof(k2)).unwrap().for_update_ts.0
        && s.cp.dom().contains((s.locks[k2], k2)) && s.cp[(s.locks[k2], k2)] == s.pess[k2]
        && tx_known(cfg, s.locks[k2]) && s.lock_min[k2] == cfg.c[s.locks[k2]].initial_floor by {
        if k2 == k { assert(lock_at(v_, kof(k2)) == Some(l2)); }
    }
    // [T4c-H3l] a primary's record is pushed: the secondaries' floors as they were
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s.pess.dom().contains(k2) && k2 != cfg.c[s.locks[k2]].primary implies
        lock_floor(lock_at(v_, kof(k2)).unwrap()) <= cfg.c[s.locks[k2]].initial_floor by {
        if k2 == k { assert(lock_at(v, kof(k)) is Some); assert(s.locks.dom().contains(k)); assert(s.locks[k] == lock_txn(lock)); }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s.pess.dom().contains(k2) implies !rolls_back(v_, kof(k2), s.locks[k2]) by {}
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s.mins.dom().contains(k2) <==>
        (lock_at(v_, kof(k2)) is Some && has_min(cfg, k2, lock_at(v_, kof(k2)).unwrap()))) by {
        if k2 == k { assert(lock_at(v_, kof(k2)) == Some(l2)); }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s.mins.dom().contains(k2) implies s.mins[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap()) by {
        if k2 == k { assert(lock_at(v, kof(k2)) == Some(lock)); }
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies
        (#[trigger] s.installed.dom().contains((t2, k2)) <==> exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2)) by {
        if s.installed.dom().contains((t2, k2)) {
            let c3 = choose|c3: int| #[trigger] installs(v, kof(k2), t2, c3);
            assert(installs(v_, kof(k2), t2, c3));
        } else if exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) {
            let c3 = choose|c3: int| #[trigger] installs(v_, kof(k2), t2, c3);
            assert(installs(v, kof(k2), t2, c3));
        }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        s.installed.dom().contains((t2, k2)) && s.installed[(t2, k2)] == c2 by { assert(installs(v, kof(k2), t2, c2)); }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s.rollback.contains((t2, k2)) ==> rolls_back(v_, kof(k2), t2)) by {}
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s.fence.contains((t2, k2)) ==>
        rolls_back(v_, kof(k2), t2) && !plain_rollback(v_, kof(k2), t2)) by {}
    assert forall|t2: int, k2: int| mine(cfg, i, k2) && #[trigger] rolls_back(v_, kof(k2), t2) implies
        s.rollback.contains((t2, k2)) || s.fence.contains((t2, k2)) by {}
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && rolls_back(v_, kof(cfg.c[t2].primary), t2) implies
        #[trigger] s.aborted.contains(t2) by { assert(rolls_back(v, kof(cfg.c[t2].primary), t2)); }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s.aborted.contains(t2) implies
        rolls_back(v_, kof(cfg.c[t2].primary), t2) || exists|c2: int| #[trigger] has_version(v_, kof(cfg.c[t2].primary), c2) && c2 > t2 by {
        let p2 = kof(cfg.c[t2].primary);
        if !rolls_back(v, p2, t2) {
            let c3 = choose|c3: int| #[trigger] has_version(v, p2, c3) && c3 > t2;
            assert(has_version(v_, p2, c3));
        }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s.locks.dom().contains(k2) && tx_known(cfg, s.locks[k2])
        && !is_pess_lock(lock_at(v_, kof(k2)).unwrap()) implies
        (is_data_lock(lock_at(v_, kof(k2)).unwrap()) <==> cfg.c[s.locks[k2]].data_keys.contains(k2)) by {
        if k2 == k { assert(lock_at(v_, kof(k2)) == Some(l2)); }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && tx_known(cfg, t2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        (is_data_write(write_at(v_, kof(k2), c2).unwrap()) <==> cfg.c[t2].data_keys.contains(k2)) by { assert(installs(v, kof(k2), t2, c2)); }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s.locks.dom().contains(k2) && tx_known(cfg, s.locks[k2]) && k2 == cfg.c[s.locks[k2]].primary implies
        crate::ports::tikv::surface::codec::enc_key(lock_at(v_, kof(k2)).unwrap().primary@) == kof(k2) by {
        if k2 == k { assert(lock_at(v, kof(k2)) == Some(lock)); assert(lock_at(v_, kof(k2)) == Some(l2)); }
    }
    assert(couple(cfg, i, v_, s));

    // ---- the view stays well formed: the new record's fields are the old one's, but the minimum ----
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies is_encoded(q) && {
        let l3 = lock_of(v_.lock[q]);
        &&& l3 is Some
        &&& l3.unwrap().lock_type != LockType::Shared
        &&& (l3.unwrap().lock_type == LockType::Pessimistic ==>
            !l3.unwrap().use_async_commit && l3.unwrap().for_update_ts.0 >= l3.unwrap().ts.0)
        &&& (l3.unwrap().lock_type != LockType::Pessimistic ==> l3.unwrap().for_update_ts.0 == 0 || l3.unwrap().for_update_ts.0 >= l3.unwrap().ts.0)
        &&& !l3.unwrap().use_one_pc
        &&& lock_marks_ok(v_, q)
        &&& l3.unwrap().last_change == LastChange::Unknown
        &&& l3.unwrap().generation == 0
        &&& short_len(l3.unwrap().short_value) <= 255
        &&& l3.unwrap().ts.0 > 0
        &&& l3.unwrap().ttl < TTL_BOUND
        &&& (l3.unwrap().use_async_commit ==> l3.unwrap().min_commit_ts.0 > l3.unwrap().ts.0)
    } by {
        if q == kb {
            assert(v_.lock[kb] == b); assert(v.lock.dom().contains(kb));
            // a pessimistic record carries no marks (it is not an async-commit one: `view_ok`), and the pushed record
            // keeps the lock's lists
            assert(lock_marks_ok(v, kb));
            assert(lock_of(v.lock[kb]) == Some(lock));
            assert(lock.rollback_ts@.len() == 0 && lock.secondaries@.len() == 0);
            assert(lock_of(v_.lock[kb]) == Some(l2));
            crate::ports::tikv::surface::views::lemma_lock_marks_classic(v_, kb);
        } else {
            assert(v.lock.dom().contains(q));
            assert(key_same(v, v_, q));
            lemma_lock_marks_of_key_same(v, v_, q);
        }
    }
    assert(view_ok(v_));
}

/// [T4c] A pessimistic rollback keeps the store's facts: a lock gone, with no minimum (a decision holds a minimum the
/// pessimistic lock does not), nothing installed, rolled back or decided.
pub proof fn lemma_pess_rollback_keeps_facts(cfg: TCfg, i: int, s: Proj, k: int, t: int)
    requires store_facts(cfg, i, s), s.locks.dom().contains(k), s.locks[k] == t, s.pess.dom().contains(k), !s.mins.dom().contains(k),
    ensures store_facts(cfg, i, local_apply(cfg, s, no_ev(), Action::PessimisticRollback { txn: t, key: k })),
{
    let s_ = local_apply(cfg, s, no_ev(), Action::PessimisticRollback { txn: t, key: k });
    assert(s_ == (Proj { locks: s.locks.remove(k), lock_min: s.lock_min.remove(k), mins: s.mins.remove(k), pess: s.pess.remove(k), ..s }));
    assert(s_.mins =~= s.mins);
    assert forall|t2: int| #[trigger] s_.decided.dom().contains(t2) implies tx_known(cfg, t2) && (s_.installed.dom().contains((t2, cfg.c[t2].primary))
        || (s_.locks.dom().contains(cfg.c[t2].primary) && s_.locks[cfg.c[t2].primary] == t2 && s_.mins.dom().contains(cfg.c[t2].primary))) by {
        assert(s.decided.dom().contains(t2));
        if !s.installed.dom().contains((t2, cfg.c[t2].primary)) { assert(s.mins.dom().contains(cfg.c[t2].primary)); }
    }
}

/// [T4b] The certificate of a pessimistic rollback on `kb` (the transaction's own pessimistic lock, at a
/// `for_update_ts` at most the request's, deleted with no record): the local guard of `PessimisticRollback{t, k}`
/// holds of the projection, the unlock carries the Couple to the
/// action's effect, and the view stays well formed.
pub proof fn lemma_pess_rollback_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, start_ts: TimeStamp)
    requires
        view_ok(v), couple(cfg, i, v, s),
        is_encoded(kb), mine(cfg, i, kid(kb)),
        lock_at(v, kb) is Some, is_pess_lock(lock_at(v, kb).unwrap()), lock_at(v, kb).unwrap().ts == start_ts,
    ensures
        local_cert(cfg, i, s, local_apply(cfg, s, no_ev(), Action::PessimisticRollback { txn: start_ts.0 as int, key: kid(kb) }),
            pess_rollback_label(kid(kb), start_ts.0 as int)),
        couple(cfg, i, pess_rollback_view(v, kb),
            local_apply(cfg, s, no_ev(), Action::PessimisticRollback { txn: start_ts.0 as int, key: kid(kb) })),
        view_ok(pess_rollback_view(v, kb)),
{
    let k = kid(kb);
    let t = start_ts.0 as int;
    let a = Action::PessimisticRollback { txn: t, key: k };
    let s_ = local_apply(cfg, s, no_ev(), a);
    let v_ = pess_rollback_view(v, kb);
    let l0 = lock_at(v, kb).unwrap();
    assert(kof(k) == kb);
    assert forall|k2: int| kof(k2) == kb implies k2 == k by { assert(kid(kof(k2)) == k2); }
    assert(hosted(cfg, k) && home_of(cfg, k) == i);
    // --- the guard
    assert(s.locks.dom().contains(k) && s.locks[k] == lock_txn(l0) && lock_txn(l0) == t);
    assert(s.pess.dom().contains(k));
    assert(tx_known(cfg, t));
    assert(local_guard(cfg, i, s, no_ev(), a));
    // --- the projection after
    assert(!s.mins.dom().contains(k)) by { assert(!has_min(cfg, k, l0)); }
    assert(s_.locks == s.locks.remove(k) && s_.lock_min == s.lock_min.remove(k) && s_.pess == s.pess.remove(k));
    assert(s_.mins == s.mins.remove(k));
    assert(s_.mins =~= s.mins);
    assert(s_.cp == s.cp && s_.installed == s.installed && s_.rollback == s.rollback && s_.fence == s.fence);
    assert(s_.commits == s.commits && s_.aborted == s.aborted && s_.decided == s.decided);
    // --- the view after: the lock gone, and the versions untouched
    assert(lock_at(v_, kb) is None);
    assert forall|k2: int| k2 != k implies lock_at(v_, #[trigger] kof(k2)) == lock_at(v, kof(k2)) by { assert(kof(k2) != kb); }
    assert(v_.write == v.write);
    // --- the Couple, clause by clause
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.locks.dom().contains(k2) <==> lock_at(v_, kof(k2)) is Some) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) implies
        s_.locks[k2] == lock_txn(lock_at(v_, kof(k2)).unwrap())
        && s_.lock_min.dom().contains(k2)
        && (!is_pess_lock(lock_at(v_, kof(k2)).unwrap()) ==> s_.lock_min[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap())) by {}
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.pess.dom().contains(k2) <==>
        (lock_at(v_, kof(k2)) is Some && is_pess_lock(lock_at(v_, kof(k2)).unwrap()))) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.pess.dom().contains(k2) implies
        s_.pess[k2] == lock_at(v_, kof(k2)).unwrap().for_update_ts.0
        && s_.cp.dom().contains((s_.locks[k2], k2)) && s_.cp[(s_.locks[k2], k2)] == s_.pess[k2]
        && tx_known(cfg, s_.locks[k2]) && s_.lock_min[k2] == cfg.c[s_.locks[k2]].initial_floor by {
        assert(s.pess.dom().contains(k2));
    }
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] s_.mins.dom().contains(k2) <==>
        (lock_at(v_, kof(k2)) is Some && has_min(cfg, k2, lock_at(v_, kof(k2)).unwrap()))) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.mins.dom().contains(k2) implies
        s_.mins[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap()) by {}
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies
        (#[trigger] s_.installed.dom().contains((t2, k2)) <==> exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2)) by {
        assert forall|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) == installs(v, kof(k2), t2, c2) by {}
        if s.installed.dom().contains((t2, k2)) {
            let c = choose|c: int| #[trigger] installs(v, kof(k2), t2, c);
            assert(installs(v_, kof(k2), t2, c));
        } else if exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) {
            let c = choose|c: int| #[trigger] installs(v_, kof(k2), t2, c);
            assert(installs(v, kof(k2), t2, c));
        }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        s_.installed.dom().contains((t2, k2)) && s_.installed[(t2, k2)] == c2 by {
        assert(installs(v, kof(k2), t2, c2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.rollback.contains((t2, k2)) ==> rolls_back(v_, kof(k2), t2)) by {
        assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] s_.fence.contains((t2, k2)) ==>
        rolls_back(v_, kof(k2), t2) && !plain_rollback(v_, kof(k2), t2)) by {
        assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
        assert(write_at(v_, kof(k2), t2) == write_at(v, kof(k2), t2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) && #[trigger] rolls_back(v_, kof(k2), t2) implies
        s_.rollback.contains((t2, k2)) || s_.fence.contains((t2, k2)) by {
        assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) && tx_known(cfg, s_.locks[k2])
        && !is_pess_lock(lock_at(v_, kof(k2)).unwrap()) implies
        (is_data_lock(lock_at(v_, kof(k2)).unwrap()) <==> cfg.c[s_.locks[k2]].data_keys.contains(k2)) by {}
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && tx_known(cfg, t2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        (is_data_write(write_at(v_, kof(k2), c2).unwrap()) <==> cfg.c[t2].data_keys.contains(k2)) by {
        assert(installs(v, kof(k2), t2, c2));
    }
    // --- the abort clauses: the write CF and `aborted` are unchanged
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && rolls_back(v_, kof(cfg.c[t2].primary), t2) implies
        #[trigger] s_.aborted.contains(t2) by {
        assert(rolls_back(v, kof(cfg.c[t2].primary), t2));
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.aborted.contains(t2) implies
        rolls_back(v_, kof(cfg.c[t2].primary), t2) || exists|c: int| #[trigger] has_version(v_, kof(cfg.c[t2].primary), c) && c > t2 by {
        let p2 = kof(cfg.c[t2].primary);
        assert(s.aborted.contains(t2));
        if rolls_back(v, p2, t2) {
            assert(rolls_back(v_, p2, t2));
        } else {
            let c = choose|c: int| #[trigger] has_version(v, p2, c) && c > t2;
            assert(has_version(v_, p2, c));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] s_.locks.dom().contains(cfg.c[t2].primary)
        && s_.locks[cfg.c[t2].primary] == t2 && s_.aborted.contains(t2) implies s_.gave_up.contains(t2) by {
        assert(s.locks.dom().contains(cfg.c[t2].primary));
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] s_.locks.dom().contains(k2) && tx_known(cfg, s_.locks[k2]) && k2 == cfg.c[s_.locks[k2]].primary implies
        crate::ports::tikv::surface::codec::enc_key(lock_at(v_, kof(k2)).unwrap().primary@) == kof(k2) by {
        assert(s.locks.dom().contains(k2));
    }
    lemma_giveup_keep_writes(cfg, i, v, s, v_, s_); // [PL-2]
    lemma_push_keep_writes(cfg, i, v, s, v_, s_); // [PL-2]
    assert(couple(cfg, i, v_, s_));
    // --- the view stays well formed: the other locks as they were
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies lock_marks_ok(v_, q) by {
        assert(v.lock.dom().contains(q));
        assert(key_same(v, v_, q));
        lemma_lock_marks_of_key_same(v, v_, q);
    }
    assert(view_ok(v_));
}

// ---------------------------------------------------------------------------------------------------
// [T4c-5b] A pessimistic transaction's prewrite of one key: the conversion's and the amend's certificates
// ---------------------------------------------------------------------------------------------------

/// [T4c-5b] The label of a conversion (local: the transaction's own pessimistic lock).
pub open spec fn prewrite_pess_label(k: int, t: int) -> TLabel {
    TLabel { action: Action::PrewritePessimistic { txn: t, key: k }, ev: no_ev() }
}

/// [T4c-5b] A pessimistic transaction's prewrite record the widened view admits: classic, at a `for_update_ts` at or
/// above its start (`view_ok`'s lock clause).
pub open spec fn lock_record_pess_ok(l: Lock) -> bool {
    &&& l.lock_type != LockType::Shared && l.lock_type != LockType::Pessimistic
    &&& !l.use_async_commit && !l.use_one_pc && l.for_update_ts.0 >= l.ts.0
    &&& l.rollback_ts@.len() == 0 && l.last_change == LastChange::Unknown && l.generation == 0
    &&& short_len(l.short_value) <= 255
    &&& l.ts.0 > 0
    &&& l.ttl < TTL_BOUND
    &&& l.secondaries@.len() == 0
}

/// [T4c-5b] The conversion of a pushed primary: the record's minimum above the transaction's floor (TiKV keeps the
/// larger of the request's and the lock's).
pub open spec fn conv_pushed(cfg: TCfg, l: Lock) -> bool { lock_floor(l) > cfg.c[l.ts.0 as int].initial_floor }

/// [T4c-5b] The widened view stays well formed when a prewrite record of a pessimistic transaction lands on `kb`.
pub proof fn lemma_view_ok_record(v: MvccView, kb: Seq<u8>, b: Seq<u8>, l: Lock)
    requires view_ok(v), is_encoded(kb), lock_of(b) == Some(l), lock_record_pess_ok(l),
    ensures view_ok(prewrite_view(v, kb, b)),
{
    let v_ = prewrite_view(v, kb, b);
    assert(v_.write == v.write);
    assert forall|q: Seq<u8>| #[trigger] v_.lock.dom().contains(q) implies is_encoded(q) && {
        let l2 = lock_of(v_.lock[q]);
        &&& l2 is Some
        &&& l2.unwrap().lock_type != LockType::Shared
        &&& (l2.unwrap().lock_type == LockType::Pessimistic ==>
            !l2.unwrap().use_async_commit && l2.unwrap().for_update_ts.0 >= l2.unwrap().ts.0)
        &&& (l2.unwrap().lock_type != LockType::Pessimistic ==> l2.unwrap().for_update_ts.0 == 0 || l2.unwrap().for_update_ts.0 >= l2.unwrap().ts.0)
        &&& !l2.unwrap().use_one_pc
        &&& lock_marks_ok(v_, q)
        &&& l2.unwrap().last_change == LastChange::Unknown
        &&& l2.unwrap().generation == 0
        &&& short_len(l2.unwrap().short_value) <= 255
        &&& l2.unwrap().ts.0 > 0
        &&& l2.unwrap().ttl < TTL_BOUND
        &&& (l2.unwrap().use_async_commit ==> l2.unwrap().min_commit_ts.0 > l2.unwrap().ts.0)
    } by {
        if q == kb {
            assert(v_.lock[kb] == b);
            crate::ports::tikv::surface::views::lemma_lock_marks_classic(v_, kb);
        } else {
            assert(v.lock.dom().contains(q));
            assert(key_same(v, v_, q));
            lemma_lock_marks_of_key_same(v, v_, q);
        }
    }
}

/// [T4c-5b] The Couple after a prewrite record of `t` lands on `kb` over `t`'s pessimistic lock or over no lock: the
/// projection `sf` holds `t`'s lock there at the record's floor, with no pessimistic mark and no minimum; the rest is
/// `s`'s (the conflict point of `(t, k)` is not read at a prewrite record; the pushes not at all).
pub proof fn lemma_couple_pess_record(cfg: TCfg, i: int, v: MvccView, s: Proj, sf: Proj, kb: Seq<u8>, l: Lock, b: Seq<u8>)
    requires
        couple(cfg, i, v, s), is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, l.ts.0 as int),
        lock_at(v, kb) is None || (lock_at(v, kb).unwrap().ts == l.ts && is_pess_lock(lock_at(v, kb).unwrap())),
        lock_of(b) == Some(l), !is_pess_lock(l),
        // [PL-2] at the primary: an aborted transaction's record only if its client gave it up
        kid(kb) == cfg.c[l.ts.0 as int].primary ==>
            crate::ports::tikv::surface::codec::enc_key(l.primary@) == kb
            && (s.aborted.contains(l.ts.0 as int) ==> s.gave_up.contains(l.ts.0 as int)),
        is_data_lock(l) <==> cfg.c[l.ts.0 as int].data_keys.contains(kid(kb)),
        sf.locks == s.locks.insert(kid(kb), l.ts.0 as int),
        sf.lock_min == s.lock_min.insert(kid(kb), lock_floor(l)),
        sf.pess == s.pess.remove(kid(kb)),
        // [T4d-3a] a classic record leaves the minima, an async one (`has_min`) sets the key's
        sf.mins == (if has_min(cfg, kid(kb), l) { s.mins.insert(kid(kb), lock_floor(l)) } else { s.mins }), !s.mins.dom().contains(kid(kb)),
        forall|p: (int, int)| p.1 != kid(kb) ==> (#[trigger] sf.cp.dom().contains(p) == s.cp.dom().contains(p))
            && (s.cp.dom().contains(p) ==> sf.cp[p] == s.cp[p]),
        sf.installed == s.installed, sf.rollback == s.rollback, sf.fence == s.fence,
        sf.commits == s.commits, sf.aborted == s.aborted, sf.decided == s.decided, sf.gave_up == s.gave_up, // [PL-2]
        // [PL-2] `pushed` as it was, or the record's transaction pushed at its primary (the conversion's `PushMin`)
        forall|u: int| #[trigger] sf.pushed.dom().contains(u) ==> s.pushed.dom().contains(u) || (u == l.ts.0 as int && kid(kb) == cfg.c[u].primary),
    ensures couple(cfg, i, prewrite_view(v, kb, b), sf),
{
    let k = kid(kb);
    let t = l.ts.0 as int;
    let v_ = prewrite_view(v, kb, b);
    assert(kof(k) == kb);
    assert forall|k2: int| kof(k2) == kb implies k2 == k by { assert(kid(kof(k2)) == k2); }
    assert(hosted(cfg, k) && home_of(cfg, k) == i);
    assert(lock_at(v_, kb) == Some(l));
    assert forall|k2: int| k2 != k implies lock_at(v_, #[trigger] kof(k2)) == lock_at(v, kof(k2)) by { assert(kof(k2) != kb); }
    assert(v_.write == v.write);
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] sf.locks.dom().contains(k2) <==> lock_at(v_, kof(k2)) is Some) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] sf.locks.dom().contains(k2) implies
        sf.locks[k2] == lock_txn(lock_at(v_, kof(k2)).unwrap())
        && sf.lock_min.dom().contains(k2)
        && (!is_pess_lock(lock_at(v_, kof(k2)).unwrap()) ==> sf.lock_min[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap())) by {}
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] sf.pess.dom().contains(k2) <==>
        (lock_at(v_, kof(k2)) is Some && is_pess_lock(lock_at(v_, kof(k2)).unwrap()))) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] sf.pess.dom().contains(k2) implies
        sf.pess[k2] == lock_at(v_, kof(k2)).unwrap().for_update_ts.0
        && sf.cp.dom().contains((sf.locks[k2], k2)) && sf.cp[(sf.locks[k2], k2)] == sf.pess[k2]
        && tx_known(cfg, sf.locks[k2]) && sf.lock_min[k2] == cfg.c[sf.locks[k2]].initial_floor by {
        assert(k2 != k);
        assert(s.pess.dom().contains(k2));
        assert(sf.cp.dom().contains((s.locks[k2], k2)) == s.cp.dom().contains((s.locks[k2], k2)));
    }
    assert forall|k2: int| mine(cfg, i, k2) implies (#[trigger] sf.mins.dom().contains(k2) <==>
        (lock_at(v_, kof(k2)) is Some && has_min(cfg, k2, lock_at(v_, kof(k2)).unwrap()))) by {}
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] sf.mins.dom().contains(k2) implies
        sf.mins[k2] == lock_floor(lock_at(v_, kof(k2)).unwrap()) by {}
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies
        (#[trigger] sf.installed.dom().contains((t2, k2)) <==> exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2)) by {
        assert forall|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) == installs(v, kof(k2), t2, c2) by {}
        if s.installed.dom().contains((t2, k2)) {
            let c = choose|c: int| #[trigger] installs(v, kof(k2), t2, c);
            assert(installs(v_, kof(k2), t2, c));
        } else if exists|c2: int| #[trigger] installs(v_, kof(k2), t2, c2) {
            let c = choose|c: int| #[trigger] installs(v_, kof(k2), t2, c);
            assert(installs(v, kof(k2), t2, c));
        }
    }
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        sf.installed.dom().contains((t2, k2)) && sf.installed[(t2, k2)] == c2 by {
        assert(installs(v, kof(k2), t2, c2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] sf.rollback.contains((t2, k2)) ==> rolls_back(v_, kof(k2), t2)) by {
        assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) implies (#[trigger] sf.fence.contains((t2, k2)) ==>
        rolls_back(v_, kof(k2), t2) && !plain_rollback(v_, kof(k2), t2)) by {
        assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
        assert(write_at(v_, kof(k2), t2) == write_at(v, kof(k2), t2));
    }
    assert forall|t2: int, k2: int| mine(cfg, i, k2) && #[trigger] rolls_back(v_, kof(k2), t2) implies
        sf.rollback.contains((t2, k2)) || sf.fence.contains((t2, k2)) by {
        assert(rolls_back(v_, kof(k2), t2) == rolls_back(v, kof(k2), t2));
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] sf.locks.dom().contains(k2) && tx_known(cfg, sf.locks[k2])
        && !is_pess_lock(lock_at(v_, kof(k2)).unwrap()) implies
        (is_data_lock(lock_at(v_, kof(k2)).unwrap()) <==> cfg.c[sf.locks[k2]].data_keys.contains(k2)) by {}
    assert forall|t2: int, k2: int, c2: int| mine(cfg, i, k2) && tx_known(cfg, t2) && #[trigger] installs(v_, kof(k2), t2, c2) implies
        (is_data_write(write_at(v_, kof(k2), c2).unwrap()) <==> cfg.c[t2].data_keys.contains(k2)) by {
        assert(installs(v, kof(k2), t2, c2));
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && rolls_back(v_, kof(cfg.c[t2].primary), t2) implies
        #[trigger] sf.aborted.contains(t2) by {
        assert(rolls_back(v, kof(cfg.c[t2].primary), t2));
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] sf.aborted.contains(t2) implies
        rolls_back(v_, kof(cfg.c[t2].primary), t2) || exists|c: int| #[trigger] has_version(v_, kof(cfg.c[t2].primary), c) && c > t2 by {
        let p2 = kof(cfg.c[t2].primary);
        assert(s.aborted.contains(t2));
        if rolls_back(v, p2, t2) {
            assert(rolls_back(v_, p2, t2));
        } else {
            let c = choose|c: int| #[trigger] has_version(v, p2, c) && c > t2;
            assert(has_version(v_, p2, c));
        }
    }
    assert forall|t2: int| tx_known(cfg, t2) && primary_home(cfg, t2) == i && #[trigger] sf.locks.dom().contains(cfg.c[t2].primary)
        && sf.locks[cfg.c[t2].primary] == t2 && sf.aborted.contains(t2) implies sf.gave_up.contains(t2) by {
        if cfg.c[t2].primary == k { assert(t2 == t); } else { assert(s.locks.dom().contains(cfg.c[t2].primary)); }
    }
    assert forall|k2: int| mine(cfg, i, k2) && #[trigger] sf.locks.dom().contains(k2) && tx_known(cfg, sf.locks[k2]) && k2 == cfg.c[sf.locks[k2]].primary implies
        crate::ports::tikv::surface::codec::enc_key(lock_at(v_, kof(k2)).unwrap().primary@) == kof(k2) by {
        if k2 != k { assert(s.locks.dom().contains(k2)); }
    }
    lemma_giveup_keep_writes(cfg, i, v, s, v_, sf); // [PL-2]
    lemma_push_keep_writes(cfg, i, v, s, v_, sf); // [PL-2]
}

/// [T4c-5b] The certificate of a conversion on `kb`: the transaction's own pessimistic lock overwritten by its prewrite
/// record `l` is `PrewritePessimistic{t, k}`, the record's minimum the transaction's floor; on the primary whose
/// pessimistic record was pushed (the record's minimum above the floor), `PrewritePessimistic` then
/// `PushMin{t, lock_floor(l)}` (pessimistic.md §4, the T4b decision).
pub proof fn lemma_conversion_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, l: Lock, b: Seq<u8>)
    requires
        view_ok(v), couple(cfg, i, v, s), store_facts(cfg, i, s),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, l.ts.0 as int), cfg.c[l.ts.0 as int].keys.contains(kid(kb)),
        lock_at(v, kb) is Some, is_pess_lock(lock_at(v, kb).unwrap()), lock_at(v, kb).unwrap().ts == l.ts,
        lock_of(b) == Some(l), lock_record_pess_ok(l),
        kid(kb) == cfg.c[l.ts.0 as int].primary ==> crate::ports::tikv::surface::codec::enc_key(l.primary@) == kb,
        // the client contract: the request's minimum is the floor (TiKV keeps the larger of it and the lock's); the
        // record's is above it only on the primary (a secondary's pessimistic record is not pushed)
        lock_floor(l) >= cfg.c[l.ts.0 as int].initial_floor,
        kid(kb) != cfg.c[l.ts.0 as int].primary ==> lock_floor(l) == cfg.c[l.ts.0 as int].initial_floor,
        is_data_lock(l) <==> cfg.c[l.ts.0 as int].data_keys.contains(kid(kb)),
    ensures ({
        let t = l.ts.0 as int;
        let k = kid(kb);
        let s1 = local_apply(cfg, s, no_ev(), Action::PrewritePessimistic { txn: t, key: k });
        let s2 = local_apply(cfg, s1, crate::ports::tikv::surface::abort::push_label(t, lock_floor(l)).ev,
            Action::PushMin { txn: t, lower: lock_floor(l) });
        &&& local_cert(cfg, i, s, s1, prewrite_pess_label(k, t))
        &&& !conv_pushed(cfg, l) ==> couple(cfg, i, prewrite_view(v, kb, b), s1)
        &&& conv_pushed(cfg, l) ==> local_cert(cfg, i, s1, s2, crate::ports::tikv::surface::abort::push_label(t, lock_floor(l)))
            && couple(cfg, i, prewrite_view(v, kb, b), s2)
        &&& view_ok(prewrite_view(v, kb, b))
    }),
{
    let t = l.ts.0 as int;
    let k = kid(kb);
    let l0 = lock_at(v, kb).unwrap();
    let a = Action::PrewritePessimistic { txn: t, key: k };
    let s1 = local_apply(cfg, s, no_ev(), a);
    assert(kof(k) == kb);
    assert(hosted(cfg, k) && home_of(cfg, k) == i && mine(cfg, i, k));
    assert(lock_at(v, kof(k)) == Some(l0));
    assert(s.locks.dom().contains(k));
    assert(s.locks[k] == lock_txn(l0));
    assert(lock_txn(l0) == t);
    assert(s.pess.dom().contains(k));
    assert(s.lock_min[k] == cfg.c[t].initial_floor);
    assert(!s.mins.dom().contains(k)) by { assert(!has_min(cfg, k, l0)); }
    assert(local_guard(cfg, i, s, no_ev(), a));
    assert(s1 == (Proj { pess: s.pess.remove(k), ..s }));
    assert(!raised_classic(cfg, k, l)) by {
        if raised_classic(cfg, k, l) { assert(k != cfg.c[t].primary); }
    }
    // [PL-2] the lock on the primary is an aborted transaction's only if its client gave it up (the Couple's: the
    // transaction's own pessimistic lock stands there)
    if k == cfg.c[t].primary { assert(primary_home(cfg, t) == i); assert(s.locks.dom().contains(k) && s.locks[k] == t); }
    lemma_view_ok_record(v, kb, b, l);
    if !conv_pushed(cfg, l) {
        assert(s.locks.insert(k, t) =~= s.locks);
        assert(s.lock_min.insert(k, lock_floor(l)) =~= s.lock_min);
        lemma_couple_pess_record(cfg, i, v, s, s1, kb, l, b);
    } else {
        // the primary (a secondary's record is at the floor): `PushMin` to the record's floor, `t` pending (its lock on
        // the primary: not aborted, the Couple's; not committed: nothing installed of it there, `store_facts`, and no
        // decision, which holds a minimum the pessimistic lock does not)
        assert(k == cfg.c[t].primary);
        assert(primary_home(cfg, t) == i);
        let lower = lock_floor(l);
        let ev = crate::ports::tikv::surface::abort::push_label(t, lower).ev;
        let a2 = Action::PushMin { txn: t, lower };
        let s2 = local_apply(cfg, s1, ev, a2);
        assert(!s.installed.dom().contains((t, k)));
        assert(!s.decided.dom().contains(t)) by {
            if s.decided.dom().contains(t) { assert(s.mins.dom().contains(cfg.c[t].primary)); }
        }
        assert(!s.commits.dom().contains(t));
        assert(local_guard(cfg, i, s1, ev, a2));
        assert(s2 == (Proj { pushed: s1.pushed.insert(t, lower), lock_min: s1.lock_min.insert(k, lower), ..s1 }));
        assert(s.locks.insert(k, t) =~= s.locks);
        lemma_couple_pess_record(cfg, i, v, s, s2, kb, l, b);
    }
}

/// [T4c-5b] The certificate of an amend on `kb` (no lock, every version below the start: `amend_pessimistic_lock`):
/// `AcquirePessimistic{t, k, t}` — the lock at the start, which the amend's check is — then `PrewritePessimistic{t, k}`;
/// the record's minimum the transaction's floor (the request's, the client contract).
pub proof fn lemma_amend_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, l: Lock, b: Seq<u8>)
    requires
        view_ok(v), couple(cfg, i, v, s), store_facts(cfg, i, s),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, l.ts.0 as int), cfg.c[l.ts.0 as int].keys.contains(kid(kb)),
        cfg.c[l.ts.0 as int].lockable.contains(kid(kb)), cfg.pessimistic.contains(l.ts.0 as int),
        lock_at(v, kb) is None,
        forall|c: int| #[trigger] has_version(v, kb, c) ==> c < l.ts.0,
        lock_of(b) == Some(l), lock_record_pess_ok(l),
        kid(kb) == cfg.c[l.ts.0 as int].primary ==> crate::ports::tikv::surface::codec::enc_key(l.primary@) == kb,
        lock_floor(l) == cfg.c[l.ts.0 as int].initial_floor,
        is_data_lock(l) <==> cfg.c[l.ts.0 as int].data_keys.contains(kid(kb)),
    ensures ({
        let t = l.ts.0 as int;
        let k = kid(kb);
        let s1 = local_apply(cfg, s, acquire_ev(), Action::AcquirePessimistic { txn: t, key: k, fut: t });
        let s2 = local_apply(cfg, s1, no_ev(), Action::PrewritePessimistic { txn: t, key: k });
        &&& local_cert(cfg, i, s, s1, acquire_label(k, t, t))
        &&& local_cert(cfg, i, s1, s2, prewrite_pess_label(k, t))
        &&& couple(cfg, i, prewrite_view(v, kb, b), s2)
        &&& view_ok(prewrite_view(v, kb, b))
    }),
{
    let t = l.ts.0 as int;
    let k = kid(kb);
    let a1 = Action::AcquirePessimistic { txn: t, key: k, fut: t };
    let s1 = local_apply(cfg, s, acquire_ev(), a1);
    let a2 = Action::PrewritePessimistic { txn: t, key: k };
    let s2 = local_apply(cfg, s1, no_ev(), a2);
    assert(kof(k) == kb);
    assert(hosted(cfg, k) && home_of(cfg, k) == i);
    assert(!s.locks.dom().contains(k));
    assert(!s.pess.dom().contains(k));
    assert(!s.mins.dom().contains(k));
    // --- the acquire's guard: every version below the start
    assert(!s.installed.dom().contains((t, k))) by {
        if s.installed.dom().contains((t, k)) {
            let c = choose|c: int| #[trigger] installs(v, kof(k), t, c);
            assert(v.write.dom().contains(crate::ports::tikv::surface::codec::with_ts(kb, c)));
            assert(write_at(v, kb, c).unwrap().start_ts.0 < c);
        }
    }
    assert(!s.rollback.contains((t, k))) by { if s.rollback.contains((t, k)) { assert(rolls_back(v, kb, t)); assert(has_version(v, kb, t)); } }
    assert(!s.fence.contains((t, k))) by { if s.fence.contains((t, k)) { assert(rolls_back(v, kb, t)); assert(has_version(v, kb, t)); } }
    if k == cfg.c[t].primary {
        assert(primary_home(cfg, t) == i);
        assert(!s.aborted.contains(t)) by {
            if s.aborted.contains(t) {
                assert(rolls_back(v, kb, t) || exists|c: int| #[trigger] has_version(v, kb, c) && c > t);
                if rolls_back(v, kb, t) { assert(has_version(v, kb, t)); }
                else { let c = choose|c: int| #[trigger] has_version(v, kb, c) && c > t; assert(c < t); }
            }
        }
        assert(!s.commits.dom().contains(t)) by {
            if s.commits.dom().contains(t) {
                if s.decided.dom().contains(t) { assert(s.installed.dom().contains((t, k)) || s.locks.dom().contains(k)); }
            }
        }
    }
    assert forall|u: int| s.installed.dom().contains((u, k)) implies #[trigger] s.installed[(u, k)] <= acquired_fut_local(s, t, k, t) by {
        let c = choose|c: int| #[trigger] installs(v, kof(k), u, c);
        assert(s.installed[(u, k)] == c);
        assert(has_version(v, kb, c));
    }
    assert(acquired_fut_local(s, t, k, t) == t);
    assert(local_guard(cfg, i, s, acquire_ev(), a1));
    assert(s1 == (Proj { locks: s.locks.insert(k, t), lock_min: s.lock_min.insert(k, cfg.c[t].initial_floor),
        pess: s.pess.insert(k, t), cp: s.cp.insert((t, k), t), ..s }));
    // --- the conversion's guard
    assert(local_guard(cfg, i, s1, no_ev(), a2));
    assert(s2 == (Proj { pess: s1.pess.remove(k), ..s1 }));
    assert(s2.pess =~= s.pess.remove(k));
    assert(!raised_classic(cfg, k, l));
    assert forall|p: (int, int)| p.1 != k implies (#[trigger] s2.cp.dom().contains(p) == s.cp.dom().contains(p))
        && (s.cp.dom().contains(p) ==> s2.cp[p] == s.cp[p]) by {}
    lemma_couple_pess_record(cfg, i, v, s, s2, kb, l, b);
    lemma_view_ok_record(v, kb, b, l);
}

// ---------------------------------------------------------------------------------------------------
// [T4d-3a] A pessimistic transaction's async prewrite of one key: the conversion's and the amend's certificates
// ---------------------------------------------------------------------------------------------------

/// [T4d-3a] The evidence of a pessimistic transaction's async prewrite: `fb`, the transaction fell back (the fence waived).
pub open spec fn prewrite_pess_async_ev(fb: bool) -> Ev { Ev { fallen_back: fb, ..no_ev() } }

pub open spec fn prewrite_pess_async_label(k: int, t: int, min: int, fb: bool) -> TLabel {
    TLabel { action: Action::PrewritePessimisticAsync { txn: t, key: k, min }, ev: prewrite_pess_async_ev(fb) }
}

/// [T4d-3a] A pessimistic transaction's async-commit prewrite record the view admits: `lock_record_pess_ok` with the
/// async flag on (the secondaries free) and the minimum above the start (`view_ok`'s lock clause).
pub open spec fn lock_record_pess_async_ok(l: Lock) -> bool {
    &&& l.lock_type != LockType::Shared && l.lock_type != LockType::Pessimistic
    &&& l.use_async_commit && !l.use_one_pc && l.for_update_ts.0 >= l.ts.0
    &&& l.rollback_ts@.len() == 0 && l.last_change == LastChange::Unknown && l.generation == 0
    &&& short_len(l.short_value) <= 255
    &&& l.ts.0 > 0 && l.min_commit_ts.0 > l.ts.0
    &&& l.ttl < TTL_BOUND
}

/// [T4d-3a] No protected rollback on `kb` at or above `m`: what an async record with minimum `m` and no marks needs
/// (`lock_marks_ok`). TiKV's writers of protected rollbacks (`Cleanup`, `CheckTxnStatus`, `CheckSecondaryLocks`) push
/// `max_ts` to the rolled-back transaction first, "so that a commit never overwrites a protected rollback", and the async
/// minimum is above `max_ts`: the manager's fact, a premise here (as the fence over the reads).
pub open spec fn no_protected_rb_from(v: MvccView, kb: Seq<u8>, m: int) -> bool {
    forall|c: int| #[trigger] has_version(v, kb, c) && c >= m ==>
        !(write_at(v, kb, c).unwrap().write_type == crate::ports::tikv::txn_types::WriteType::Rollback
            && crate::ports::tikv::txn_types::protected_write(write_at(v, kb, c).unwrap()))
}

/// [T4d-3a] The view stays well formed when a pessimistic transaction's async record lands on `kb` (no protected rollback
/// at or above its minimum: the record carries no marks).
pub proof fn lemma_view_ok_async_record(v: MvccView, kb: Seq<u8>, b: Seq<u8>, l: Lock)
    requires view_ok(v), is_encoded(kb), lock_of(b) == Some(l), lock_record_pess_async_ok(l),
        no_protected_rb_from(v, kb, l.min_commit_ts.0 as int),
    ensures view_ok(prewrite_view(v, kb, b)),
{
    let v_ = prewrite_view(v, kb, b);
    assert(v_.write == v.write);
    assert forall|c: int| #[trigger] has_version(v_, kb, c) implies has_version(v, kb, c) by {}
    assert(lock_marks_ok(v_, kb));
    // the other keys' locks and records as they were
    assert forall|k: Seq<u8>| #[trigger] v_.lock.dom().contains(k) && k != kb implies lock_marks_ok(v_, k) by {
        assert(v.lock.dom().contains(k));
        lemma_lock_marks_of_key_same(v, v_, k);
    }
}

/// [T4d-3a] The certificate of an async conversion on `kb`: the transaction's own pessimistic lock overwritten by its
/// async record `l` is `PrewritePessimisticAsync{t, k, min}`, the record's minimum — above the lock's `for_update_ts` (its
/// conflict point; [fix T-4] the prewrite step's, now that the minimum is computed from the converted lock's `for_update_ts`;
/// before the fix the client contract P-3, pessimistic.md §5.7), above the start and at least the transaction's floor (the pessimistic lock's minimum, the
/// Couple's) — and above every read the store served at a data key unless the transaction fell back.
pub proof fn lemma_conversion_async_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, l: Lock, b: Seq<u8>, fb: bool)
    requires
        view_ok(v), couple(cfg, i, v, s), store_facts(cfg, i, s),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, l.ts.0 as int), cfg.c[l.ts.0 as int].keys.contains(kid(kb)),
        lock_at(v, kb) is Some, is_pess_lock(lock_at(v, kb).unwrap()), lock_at(v, kb).unwrap().ts == l.ts,
        lock_of(b) == Some(l), lock_record_pess_async_ok(l),
        kid(kb) == cfg.c[l.ts.0 as int].primary ==> crate::ports::tikv::surface::codec::enc_key(l.primary@) == kb,
        lock_floor(l) >= cfg.c[l.ts.0 as int].initial_floor,
        lock_floor(l) > lock_at(v, kb).unwrap().for_update_ts.0, // [fix T-4] the step's (was P-3)
        no_protected_rb_from(v, kb, l.min_commit_ts.0 as int), // the manager's `max_ts` over the protected rollbacks
        is_data_lock(l) <==> cfg.c[l.ts.0 as int].data_keys.contains(kid(kb)),
        cfg.c[l.ts.0 as int].data_keys.contains(kid(kb)) ==>
            (forall|r: Read| #[trigger] s.reads.contains(r) && r.key == kid(kb) ==> lock_floor(l) > r.ts) || fb,
    ensures ({
        let t = l.ts.0 as int;
        let k = kid(kb);
        let s1 = local_apply(cfg, s, prewrite_pess_async_ev(fb), Action::PrewritePessimisticAsync { txn: t, key: k, min: lock_floor(l) });
        &&& local_cert(cfg, i, s, s1, prewrite_pess_async_label(k, t, lock_floor(l), fb))
        &&& couple(cfg, i, prewrite_view(v, kb, b), s1)
        &&& view_ok(prewrite_view(v, kb, b))
    }),
{
    let t = l.ts.0 as int;
    let k = kid(kb);
    let l0 = lock_at(v, kb).unwrap();
    let min = lock_floor(l);
    let ev = prewrite_pess_async_ev(fb);
    let a = Action::PrewritePessimisticAsync { txn: t, key: k, min };
    let s1 = local_apply(cfg, s, ev, a);
    assert(kof(k) == kb);
    assert(hosted(cfg, k) && home_of(cfg, k) == i && mine(cfg, i, k));
    assert(lock_at(v, kof(k)) == Some(l0));
    assert(s.locks.dom().contains(k));
    assert(s.locks[k] == lock_txn(l0));
    assert(lock_txn(l0) == t);
    assert(s.pess.dom().contains(k));
    assert(s.pess[k] == l0.for_update_ts.0);
    assert(s.lock_min[k] == cfg.c[t].initial_floor);
    assert(!s.mins.dom().contains(k)) by { assert(!has_min(cfg, k, l0)); }
    assert(min == l.min_commit_ts.0 as int);
    assert(local_guard(cfg, i, s, ev, a));
    // [PL-2] the lock on the primary is an aborted transaction's only if its client gave it up (the Couple's: the
    // transaction's own pessimistic lock stands there)
    if k == cfg.c[t].primary { assert(primary_home(cfg, t) == i); assert(s.locks.dom().contains(k) && s.locks[k] == t); }
    lemma_view_ok_async_record(v, kb, b, l);
    assert(has_min(cfg, k, l));
    assert(s.locks.insert(k, t) =~= s.locks);
    lemma_couple_pess_record(cfg, i, v, s, s1, kb, l, b);
}

/// [T4d-3a] The certificate of an async amend on `kb` (no lock, every version below the start): `AcquirePessimistic{t, k,
/// t}` then `PrewritePessimisticAsync{t, k, min}` — the conflict point the start, below the minimum.
pub proof fn lemma_amend_async_cert(cfg: TCfg, i: int, v: MvccView, s: Proj, kb: Seq<u8>, l: Lock, b: Seq<u8>, fb: bool)
    requires
        view_ok(v), couple(cfg, i, v, s), store_facts(cfg, i, s),
        is_encoded(kb), mine(cfg, i, kid(kb)), tx_known(cfg, l.ts.0 as int), cfg.c[l.ts.0 as int].keys.contains(kid(kb)),
        cfg.c[l.ts.0 as int].lockable.contains(kid(kb)), cfg.pessimistic.contains(l.ts.0 as int),
        lock_at(v, kb) is None,
        forall|c: int| #[trigger] has_version(v, kb, c) ==> c < l.ts.0,
        lock_of(b) == Some(l), lock_record_pess_async_ok(l),
        kid(kb) == cfg.c[l.ts.0 as int].primary ==> crate::ports::tikv::surface::codec::enc_key(l.primary@) == kb,
        lock_floor(l) >= cfg.c[l.ts.0 as int].initial_floor,
        is_data_lock(l) <==> cfg.c[l.ts.0 as int].data_keys.contains(kid(kb)),
        cfg.c[l.ts.0 as int].data_keys.contains(kid(kb)) ==>
            (forall|r: Read| #[trigger] s.reads.contains(r) && r.key == kid(kb) ==> lock_floor(l) > r.ts) || fb,
    ensures ({
        let t = l.ts.0 as int;
        let k = kid(kb);
        let s1 = local_apply(cfg, s, acquire_ev(), Action::AcquirePessimistic { txn: t, key: k, fut: t });
        let s2 = local_apply(cfg, s1, prewrite_pess_async_ev(fb), Action::PrewritePessimisticAsync { txn: t, key: k, min: lock_floor(l) });
        &&& local_cert(cfg, i, s, s1, acquire_label(k, t, t))
        &&& local_cert(cfg, i, s1, s2, prewrite_pess_async_label(k, t, lock_floor(l), fb))
        &&& couple(cfg, i, prewrite_view(v, kb, b), s2)
        &&& view_ok(prewrite_view(v, kb, b))
    }),
{
    let t = l.ts.0 as int;
    let k = kid(kb);
    let min = lock_floor(l);
    let a1 = Action::AcquirePessimistic { txn: t, key: k, fut: t };
    let s1 = local_apply(cfg, s, acquire_ev(), a1);
    let ev2 = prewrite_pess_async_ev(fb);
    let a2 = Action::PrewritePessimisticAsync { txn: t, key: k, min };
    let s2 = local_apply(cfg, s1, ev2, a2);
    assert(kof(k) == kb);
    assert(hosted(cfg, k) && home_of(cfg, k) == i);
    assert(!s.locks.dom().contains(k));
    assert(!s.pess.dom().contains(k));
    assert(!s.mins.dom().contains(k));
    // --- the acquire's guard: every version below the start
    assert(!s.installed.dom().contains((t, k))) by {
        if s.installed.dom().contains((t, k)) {
            let c = choose|c: int| #[trigger] installs(v, kof(k), t, c);
            assert(v.write.dom().contains(crate::ports::tikv::surface::codec::with_ts(kb, c)));
            assert(write_at(v, kb, c).unwrap().start_ts.0 < c);
        }
    }
    assert(!s.rollback.contains((t, k))) by { if s.rollback.contains((t, k)) { assert(rolls_back(v, kb, t)); assert(has_version(v, kb, t)); } }
    assert(!s.fence.contains((t, k))) by { if s.fence.contains((t, k)) { assert(rolls_back(v, kb, t)); assert(has_version(v, kb, t)); } }
    if k == cfg.c[t].primary {
        assert(primary_home(cfg, t) == i);
        assert(!s.aborted.contains(t)) by {
            if s.aborted.contains(t) {
                assert(rolls_back(v, kb, t) || exists|c: int| #[trigger] has_version(v, kb, c) && c > t);
                if rolls_back(v, kb, t) { assert(has_version(v, kb, t)); }
                else { let c = choose|c: int| #[trigger] has_version(v, kb, c) && c > t; assert(c < t); }
            }
        }
        assert(!s.commits.dom().contains(t)) by {
            if s.commits.dom().contains(t) {
                if s.decided.dom().contains(t) { assert(s.installed.dom().contains((t, k)) || s.locks.dom().contains(k)); }
            }
        }
    }
    assert forall|u: int| s.installed.dom().contains((u, k)) implies #[trigger] s.installed[(u, k)] <= acquired_fut_local(s, t, k, t) by {
        let c = choose|c: int| #[trigger] installs(v, kof(k), u, c);
        assert(s.installed[(u, k)] == c);
        assert(has_version(v, kb, c));
    }
    assert(acquired_fut_local(s, t, k, t) == t);
    assert(local_guard(cfg, i, s, acquire_ev(), a1));
    assert(s1 == (Proj { locks: s.locks.insert(k, t), lock_min: s.lock_min.insert(k, cfg.c[t].initial_floor),
        pess: s.pess.insert(k, t), cp: s.cp.insert((t, k), t), ..s }));
    // --- the async conversion's guard: the minimum above the start (the conflict point here) and the floor
    assert(min == l.min_commit_ts.0 as int);
    assert(s1.reads == s.reads);
    assert(local_guard(cfg, i, s1, ev2, a2));
    assert(s2.pess =~= s.pess.remove(k));
    assert(s2.locks == s.locks.insert(k, t));
    assert(s2.lock_min =~= s.lock_min.insert(k, min));
    assert(s2.mins == s.mins.insert(k, min));
    assert(has_min(cfg, k, l));
    assert forall|p: (int, int)| p.1 != k implies (#[trigger] s2.cp.dom().contains(p) == s.cp.dom().contains(p))
        && (s.cp.dom().contains(p) ==> s2.cp[p] == s.cp[p]) by {}
    lemma_couple_pess_record(cfg, i, v, s, s2, kb, l, b);
    assert(no_protected_rb_from(v, kb, l.min_commit_ts.0 as int)) by {
        assert forall|c: int| #[trigger] has_version(v, kb, c) && c >= l.min_commit_ts.0 implies false by { assert(c < l.ts.0); }
    }
    lemma_view_ok_async_record(v, kb, b, l);
}

/// [T4d-3a] A pessimistic transaction's async prewrite of a key it locks (the pessimistic mark gone, the minimum set) keeps
/// the store's facts.
pub proof fn lemma_prewrite_pess_async_keeps_facts(cfg: TCfg, i: int, s: Proj, k: int, t: int, min: int, fb: bool)
    requires store_facts(cfg, i, s), s.locks.dom().contains(k),
    ensures store_facts(cfg, i, local_apply(cfg, s, prewrite_pess_async_ev(fb), Action::PrewritePessimisticAsync { txn: t, key: k, min })),
{
    let s_ = local_apply(cfg, s, prewrite_pess_async_ev(fb), Action::PrewritePessimisticAsync { txn: t, key: k, min });
    assert(s_.locks == s.locks && s_.installed == s.installed && s_.rollback == s.rollback && s_.decided == s.decided);
    assert forall|k2: int| #[trigger] s_.pess.dom().contains(k2) implies s_.locks.dom().contains(k2) && cfg.pessimistic.contains(s_.locks[k2]) by {
        assert(s.pess.dom().contains(k2));
    }
    assert forall|k2: int| #[trigger] s_.mins.dom().contains(k2) implies s_.locks.dom().contains(k2) by {
        if k2 != k { assert(s.mins.dom().contains(k2)); }
    }
    assert forall|t2: int| #[trigger] s_.decided.dom().contains(t2) implies tx_known(cfg, t2) && (s_.installed.dom().contains((t2, cfg.c[t2].primary))
        || (s_.locks.dom().contains(cfg.c[t2].primary) && s_.locks[cfg.c[t2].primary] == t2 && s_.mins.dom().contains(cfg.c[t2].primary))) by {
        assert(s.decided.dom().contains(t2));
    }
}

// ---------------------------------------------------------------------------------------------------
// The spec-side obligations, discharged: the certificates' hypotheses hold of every reachable composed state
// (acceptance point 1, `coupling.md` §5)
// ---------------------------------------------------------------------------------------------------

/// `store_facts_g` of store `i` follows from the spec's `wf` on the composed state, through `global_chars`.
pub proof fn lemma_store_facts(cfg: TCfg, ds: DState, i: int)
    requires crate::protocol::TiKV::model::config_ok(cfg.c), partition_ok(cfg, ds), inv(cfg.c, global(cfg, ds)), 0 <= i < cfg.n, // [T3b-4 step 2] `config_ok`: the primary is a key
        global(cfg, ds).safe_point == 0, // [GC-3] no record collected yet (GC-4 maintains `store_facts` along the collections instead)
    ensures store_facts_g(cfg, i, ds.stores[i]),
{
    let s = ds.stores[i];
    let g = global(cfg, ds);
    lemma_global_chars(cfg, ds);
    assert forall|k: int| #[trigger] s.locks.dom().contains(k) implies
        tx_known(cfg, s.locks[k])
        && !s.installed.dom().contains((s.locks[k], k))
        && (k == cfg.c[s.locks[k]].primary ==> !s.rollback.contains((s.locks[k], k))) by {
        assert(hosted(cfg, k) && home_of(cfg, k) == i);
        assert(g.locks.dom().contains(k));
        let t = g.locks[k];
        assert(t == s.locks[k]);
        assert(g.lower.dom().contains(t));
        assert(cfg.c.dom().contains(t));
        assert(!g.installed.contains((t, k)));
        if k == cfg.c[t].primary {
            assert(!g.rollback.contains((t, k)));
        }
    }
    assert forall|p: (int, int)| #[trigger] s.installed.dom().contains(p) implies tx_known(cfg, p.0) by {
        assert(hosted(cfg, p.1) && home_of(cfg, p.1) == i);
        assert(g.installed.contains(p));
        assert(g.commits.dom().contains(p.0));
        assert(g.tickets.dom().contains(p.0));
        assert(g.lower.dom().contains(p.0));
    }
    assert forall|p: (int, int)| #[trigger] s.rollback.contains(p) implies tx_known(cfg, p.0) by {
        assert(hosted(cfg, p.1) && home_of(cfg, p.1) == i);
        assert(g.rollback.contains(p));
        // [T3b-3] `wf`: a rollback's transaction began ([GC] stated as such: its fence may be collected)
        assert(g.lower.dom().contains(p.0));
    }
    // [T3b-3] a fence: a known transaction's, at one of its secondaries (`wf`)
    assert forall|p: (int, int)| #[trigger] s.fence.contains(p) implies
        tx_known(cfg, p.0) && cfg.c[p.0].keys.contains(p.1) && p.1 != cfg.c[p.0].primary by {
        assert(hosted(cfg, p.1) && home_of(cfg, p.1) == i);
        assert(g.fence.contains(p));
        assert(g.lower.dom().contains(p.0));
    }
    // [T3b-4 step 2] a decided transaction: its primary installed or held with a minimum (`commit_ready`, `wf`)
    assert forall|t: int| #[trigger] s.decided.dom().contains(t) implies tx_known(cfg, t) && (s.installed.dom().contains((t, cfg.c[t].primary))
        || (s.locks.dom().contains(cfg.c[t].primary) && s.locks[cfg.c[t].primary] == t && s.mins.dom().contains(cfg.c[t].primary))) by {
        assert(crate::protocol::TiKV::compose::store_ok(cfg, s, i));
        assert(primary_home(cfg, t) == i);
        assert(crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t));
        assert(g.async_decided.contains(t) && g.commits.dom().contains(t));
        let p = cfg.c[t].primary;
        assert(cfg.c[t].keys.contains(p));
        assert(g.commits[t] == g.tickets[t] && t < g.tickets[t] && 0 < t); // [GC] a commit is above the start, above 0: not collected
        assert(g.installed.contains((t, p)) || crate::protocol::TiKV::model::owns(g, t, p));
        assert(hosted(cfg, p) && home_of(cfg, p) == i);
        if crate::protocol::TiKV::model::owns(g, t, p) { assert(g.mins.dom().contains(p)); }
    }
    // [T3b-4 step 2b] the authority: the global `commit_auth` is the primary's own (`global_chars`), its commit's
    // (`authority_sound`); a decided transaction has one (`wf`) at its decision (`store_ok`: the commit is the decision)
    assert forall|t: int| #[trigger] s.commit_auth.dom().contains(t) implies s.commits.dom().contains(t) && s.commit_auth[t] == s.commits[t] by {
        assert(crate::protocol::TiKV::compose::store_ok(cfg, s, i));
        assert(primary_home(cfg, t) == i);
        assert(g.commit_auth.dom().contains(t) && g.commit_auth[t] == s.commit_auth[t]);
        assert(g.commits.dom().contains(t) && g.commit_auth[t] == g.commits[t]);
        assert(g.commits[t] == s.commits[t]);
    }
    assert forall|t: int| #[trigger] s.decided.dom().contains(t) implies s.commit_auth.dom().contains(t) && s.commit_auth[t] == s.decided[t] by {
        assert(crate::protocol::TiKV::compose::store_ok(cfg, s, i));
        assert(primary_home(cfg, t) == i);
        assert(crate::protocol::TiKV::compose::gdecided(cfg, ds).dom().contains(t));
        assert(g.async_decided.contains(t));
        assert(g.commit_auth.dom().contains(t));
        assert(g.commit_auth[t] == s.commit_auth[t]);
        assert(g.commit_auth[t] == g.commits[t]);
        assert(g.commits[t] == s.commits[t]);
        assert(s.commits[t] == s.decided[t]);
    }
    // [T3b-4 step 2b-3] the abort authority: the primary's own (`global_chars`), of an aborted transaction (`authority_sound`)
    assert forall|t: int| #[trigger] s.abort_auth.contains(t) implies s.aborted.contains(t) by {
        assert(crate::protocol::TiKV::compose::store_ok(cfg, s, i));
        assert(primary_home(cfg, t) == i);
        assert(g.abort_auth.contains(t));
        assert(g.aborted.contains(t));
    }
    // [T3b-4 step 2b-3] a minimum is a lock's (`store_ok`)
    assert forall|k: int| #[trigger] s.mins.dom().contains(k) implies s.locks.dom().contains(k) by {
        assert(crate::protocol::TiKV::compose::store_ok(cfg, s, i));
    }
    // [T4c] a pessimistic lock is a pessimistic transaction's (`store_ok`)
    assert forall|k: int| #[trigger] s.pess.dom().contains(k) implies s.locks.dom().contains(k) && cfg.pessimistic.contains(s.locks[k]) by {
        assert(crate::protocol::TiKV::compose::store_ok(cfg, s, i));
    }
}

// [T3b-5] the two global freshness lemmas (`lemma_fresh_at`, `lemma_fresh_start`: the tickets' uniqueness) are gone:
// the host reads freshness off the view and the lock order (`ready.rs`), since a decided timestamp may coincide
// with a begun transaction's.

} // verus!
