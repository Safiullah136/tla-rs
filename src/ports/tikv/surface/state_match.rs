//! [SM] StateMatch in the one format (`theory/contract-framework.md` §8.4) for a store: the view `sview` of the
//! store's applied MVCC state equals the replay of its history (`state_match`), and one tie per field the view takes
//! from the replay (`replay_fields_inv`). With the code's own clauses (`code_inv`) and the clauses of the replay alone
//! (`replay_shape`) this is `coupled`, the store's coupling as `store_inv` and the certificates state it
//! (`coupling.md` §4.45).
//!
//! The proofs keep working on the Couple (`couple.rs`), the relation the certificates were written against;
//! `lemma_couple_format` proves the two equal (`coupled` is `view_ok` and the Couple), so a reviewer reads this file,
//! not the Couple. The fields the view computes are the keys this store hosts (`mine`): their locks, installed records,
//! async minima and pessimistic marks. The other keys' entries are the replay's (`[mixed]`, by key).

use vstd::prelude::*;
use crate::protocol::TiKV::ghost_log::{Proj, TCfg, primary_home};
use crate::protocol::TiKV::compose::tx_known;
use crate::ports::tikv::surface::codec::{kid, kof, user_of, write_of, with_ts, enc_key, axiom_kid, axiom_kof, axiom_with_ts};
use crate::ports::tikv::surface::views::{MvccView, lock_at, write_at, view_ok, rolls_back, plain_rollback};
use crate::ports::tikv::surface::couple::{couple, mine, lock_txn, lock_floor, has_min, is_pess_lock, is_data_lock,
    is_data_write, installs, giveup_lock, giveup_plain, giveup_gone, push_held};

verus! {

broadcast use axiom_kid, axiom_kof, axiom_with_ts;

// ---------------------------------------------------------------------------------------------------
// What the view computes: the hosted keys' records
// ---------------------------------------------------------------------------------------------------

/// The ids of the keys the lock column holds a record for.
pub open spec fn lock_ids(v: MvccView) -> Set<int> {
    v.lock.dom().map(|kb: Seq<u8>| kid(kb))
}

/// The (start timestamp, key id) of every record of the write column.
pub open spec fn write_ids(v: MvccView) -> Set<(int, int)> {
    v.write.dom().map(|wk: Seq<u8>| (write_of(v.write[wk]).unwrap().start_ts.0 as int, kid(user_of(wk))))
}

/// `locks`: on a hosted key, present iff the key has a lock record, and then the record's transaction; on another key,
/// the replay's `r`.
pub open spec fn locks_of(cfg: TCfg, i: int, v: MvccView, r: Map<int, int>) -> Map<int, int> {
    Map::new(
        lock_ids(v).filter(|k: int| mine(cfg, i, k) && lock_at(v, kof(k)) is Some) + r.dom().filter(|k: int| !mine(cfg, i, k)),
        |k: int| if mine(cfg, i, k) { lock_txn(lock_at(v, kof(k)).unwrap()) } else { r[k] },
    )
}

/// A record installs `t`'s write of key `kb` (at some commit timestamp).
pub open spec fn installed_some(v: MvccView, kb: Seq<u8>, t: int) -> bool {
    exists|c: int| #[trigger] installs(v, kb, t, c)
}

/// The commit timestamp of the record that installs `t`'s write of `kb` (one at most: `code_inv`).
pub open spec fn installed_ts(v: MvccView, kb: Seq<u8>, t: int) -> int {
    choose|c: int| #[trigger] installs(v, kb, t, c)
}

/// `installed`: on a hosted key, `(t, k)` present iff a record installs `t`'s write of the key, and then that record's
/// commit timestamp; on another key, the replay's `r`.
pub open spec fn installed_of(cfg: TCfg, i: int, v: MvccView, r: Map<(int, int), int>) -> Map<(int, int), int> {
    Map::new(
        write_ids(v).filter(|p: (int, int)| mine(cfg, i, p.1) && installed_some(v, kof(p.1), p.0))
            + r.dom().filter(|p: (int, int)| !mine(cfg, i, p.1)),
        |p: (int, int)| if mine(cfg, i, p.1) { installed_ts(v, kof(p.1), p.0) } else { r[p] },
    )
}

/// `mins`: on a hosted key, present iff its lock record is an async-commit one or a raised classic one (`has_min`), and
/// then the record's minimum; on another key, the replay's `r`.
pub open spec fn mins_of(cfg: TCfg, i: int, v: MvccView, r: Map<int, int>) -> Map<int, int> {
    Map::new(
        lock_ids(v).filter(|k: int| mine(cfg, i, k) && lock_at(v, kof(k)) is Some && has_min(cfg, k, lock_at(v, kof(k)).unwrap()))
            + r.dom().filter(|k: int| !mine(cfg, i, k)),
        |k: int| if mine(cfg, i, k) { lock_floor(lock_at(v, kof(k)).unwrap()) } else { r[k] },
    )
}

/// `pess`: on a hosted key, present iff its lock record is a pessimistic one, and then the record's `for_update_ts`; on
/// another key, the replay's `r`.
pub open spec fn pess_of(cfg: TCfg, i: int, v: MvccView, r: Map<int, int>) -> Map<int, int> {
    Map::new(
        lock_ids(v).filter(|k: int| mine(cfg, i, k) && lock_at(v, kof(k)) is Some && is_pess_lock(lock_at(v, kof(k)).unwrap()))
            + r.dom().filter(|k: int| !mine(cfg, i, k)),
        |k: int| if mine(cfg, i, k) { lock_at(v, kof(k)).unwrap().for_update_ts.0 as int } else { r[k] },
    )
}

// ---------------------------------------------------------------------------------------------------
// The view and StateMatch
// ---------------------------------------------------------------------------------------------------

/// The store's view of the spec state `s` (its replay): every field marked with its source. The view reads the code on
/// the keys this store hosts and nothing else; every other field, and the other keys' entries, are `s`'s.
pub open spec fn sview(cfg: TCfg, i: int, v: MvccView, s: Proj) -> Proj {
    Proj {
        locks: locks_of(cfg, i, v, s.locks), // [mixed: hosted keys code (the lock record's transaction), other keys replay]
        installed: installed_of(cfg, i, v, s.installed), // [mixed: hosted keys code (the installing record's commit timestamp), other keys replay]
        rollback: s.rollback, // [replay]
        reads: s.reads, // [replay]
        lock_min: s.lock_min, // [replay]
        mins: mins_of(cfg, i, v, s.mins), // [mixed: hosted keys code (an async or raised lock record's minimum), other keys replay]
        fence: s.fence, // [replay]
        pess: pess_of(cfg, i, v, s.pess), // [mixed: hosted keys code (a pessimistic lock record's for_update_ts), other keys replay]
        cp: s.cp, // [replay]
        commits: s.commits, // [replay]
        decided: s.decided, // [replay]
        aborted: s.aborted, // [replay]
        gave_up: s.gave_up, // [replay]
        pushed: s.pushed, // [replay]
        commit_auth: s.commit_auth, // [replay]
        abort_auth: s.abort_auth, // [replay]
        clock: s.clock, // [replay]
        snapshots: s.snapshots, // [replay]
        tickets: s.tickets, // [replay]
        cancelled: s.cancelled, // [replay]
        bypass: s.bypass, // [replay]
        initial_floor: s.initial_floor, // [replay]
        safe_point: s.safe_point, // [replay]
    }
}

/// [CS-1] The paper's `StateMatch` (§4.2) for a store, in the one format: the view equals the spec state (the replay of
/// the store's history, `store_inv`).
pub open spec fn state_match(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool {
    sview(cfg, i, v, s) == s
}

// ---------------------------------------------------------------------------------------------------
// The ties: one per field the view takes from the replay, in the order of `Proj`'s fields
// ---------------------------------------------------------------------------------------------------

/// when: -; relation: true. reason: the code part is the hosted keys' (the view); the other keys are another store's,
/// and nothing here stands for them.
pub open spec fn tie_locks(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// when: -; relation: true. reason: as `tie_locks`, for the installed records of the other keys.
pub open spec fn tie_installed(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// when: a hosted key. relation: subset (every rollback is a rollback record, `rolls_back`) and cover (every rollback
/// record is a rollback or a fence: the one clause about two fields, under this one; `tie_fence` names it).
pub open spec fn tie_rollback(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool {
    &&& forall|t: int, k: int| mine(cfg, i, k) ==> (#[trigger] s.rollback.contains((t, k)) ==> rolls_back(v, kof(k), t))
    &&& forall|t: int, k: int| mine(cfg, i, k) && #[trigger] rolls_back(v, kof(k), t) ==> s.rollback.contains((t, k)) || s.fence.contains((t, k))
}

/// when: -; relation: true. reason: a read changes no state of the store; its reply is matched to its record by IOMatch
/// (`read_out`, `reply_matched`).
pub open spec fn tie_reads(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// when: a hosted key with a lock record. relation: eq — present; a prewrite record's minimum (`lock_floor`); a
/// pessimistic record's minimum is not coupled: the transaction's initial floor (pessimistic.md §4).
pub open spec fn tie_lock_min(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool {
    forall|k: int| mine(cfg, i, k) && (#[trigger] lock_at(v, kof(k))) is Some ==>
        s.lock_min.dom().contains(k)
        && (!is_pess_lock(lock_at(v, kof(k)).unwrap()) ==> s.lock_min[k] == lock_floor(lock_at(v, kof(k)).unwrap()))
        && (is_pess_lock(lock_at(v, kof(k)).unwrap()) ==> s.lock_min[k] == cfg.c[lock_txn(lock_at(v, kof(k)).unwrap())].initial_floor)
}

/// when: -; relation: true. reason: as `tie_locks`, for the minima of the other keys.
pub open spec fn tie_mins(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// when: a hosted key. relation: subset (a fence is a protected rollback record: `check_secondary_locks`'s, never
/// collapsed); the cover of the rollback records is `tie_rollback`'s.
pub open spec fn tie_fence(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool {
    forall|t: int, k: int| mine(cfg, i, k) ==> (#[trigger] s.fence.contains((t, k)) ==>
        rolls_back(v, kof(k), t) && !plain_rollback(v, kof(k), t))
}

/// when: -; relation: true. reason: as `tie_locks`, for the pessimistic marks of the other keys.
pub open spec fn tie_pess(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// when: a hosted key with a pessimistic lock record. relation: eq (the lock's transaction's conflict point on the key
/// is the record's `for_update_ts`); the other entries stay after their lock goes, and no clause reads them.
pub open spec fn tie_cp(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool {
    forall|k: int| mine(cfg, i, k) && (#[trigger] lock_at(v, kof(k))) is Some && is_pess_lock(lock_at(v, kof(k)).unwrap()) ==>
        s.cp.dom().contains((lock_txn(lock_at(v, kof(k)).unwrap()), k))
        && s.cp[(lock_txn(lock_at(v, kof(k)).unwrap()), k)] == lock_at(v, kof(k)).unwrap().for_update_ts.0
}

/// when: -; relation: true. reason: no clause reads the view; a commit is its primary's installed record or the decision
/// (`replay_shape`), and the installed record is the view's.
pub open spec fn tie_commits(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// when: -; relation: true. reason: the async decision is told to the primary and is not in its storage until the commit
/// lands there; `replay_shape` connects it to `commits`.
pub open spec fn tie_decided(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// when: a known transaction whose primary this store homes. relation: a rollback record of the transaction on its
/// primary says it aborted; an aborted transaction has that record or a later version on its primary (the record
/// collapsed, `Collapse`). An aborted transaction without the record is a given-up one (`tie_gave_up`).
pub open spec fn tie_aborted(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool {
    &&& forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && rolls_back(v, kof(cfg.c[t].primary), t) ==>
        #[trigger] s.aborted.contains(t)
    &&& forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] s.aborted.contains(t) ==>
        rolls_back(v, kof(cfg.c[t].primary), t) || exists|c: int| #[trigger] crate::ports::tikv::surface::views::has_version(v, kof(cfg.c[t].primary), c) && c > t
}

/// when: a known transaction whose primary this store homes. relation: superset — an unprotected rollback record on the
/// primary (`giveup_plain`), and an aborted transaction whose record there is gone (`giveup_gone`, the clause about
/// `aborted` too), were given up by the client. Its clause on the replay alone (`giveup_lock`) is `replay_shape`'s.
pub open spec fn tie_gave_up(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool {
    &&& giveup_plain(cfg, i, v, s)
    &&& giveup_gone(cfg, i, v, s)
}

/// when: a known transaction whose primary this store homes. relation: bound — a pushed transaction holds its primary
/// with a prewrite lock, or committed, or has a protected rollback record there (`push_held`).
pub open spec fn tie_pushed(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool {
    push_held(cfg, i, v, s)
}

/// when: -; relation: true. reason: the commit authority the store gives out; `store_facts` ties it to `commits`.
pub open spec fn tie_commit_auth(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// when: -; relation: true. reason: the abort authority the store gives out; `store_facts` ties it to `aborted`.
pub open spec fn tie_abort_auth(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// when: -; relation: true. reason: the environment node's field (the TSO's clock); a store's projection keeps its
/// initial value (`compose.rs`'s `dinv`).
pub open spec fn tie_clock(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// when: -; relation: true. reason: the environment node's field, as `tie_clock`.
pub open spec fn tie_snapshots(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// when: -; relation: true. reason: the environment node's field, as `tie_clock`.
pub open spec fn tie_tickets(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// when: -; relation: true. reason: the environment node's field, as `tie_clock`.
pub open spec fn tie_cancelled(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// when: -; relation: true. reason: the environment node's field, as `tie_clock`.
pub open spec fn tie_bypass(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// when: -; relation: true. reason: the environment node's field, as `tie_clock`.
pub open spec fn tie_initial_floor(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// when: -; relation: true. reason: the environment node's field, as `tie_clock`.
pub open spec fn tie_safe_point(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool { true }

/// The ties, together, in the order of `Proj`'s fields.
pub open spec fn replay_fields_inv(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool {
    &&& tie_locks(cfg, i, v, s)
    &&& tie_installed(cfg, i, v, s)
    &&& tie_rollback(cfg, i, v, s)
    &&& tie_reads(cfg, i, v, s)
    &&& tie_lock_min(cfg, i, v, s)
    &&& tie_mins(cfg, i, v, s)
    &&& tie_fence(cfg, i, v, s)
    &&& tie_pess(cfg, i, v, s)
    &&& tie_cp(cfg, i, v, s)
    &&& tie_commits(cfg, i, v, s)
    &&& tie_decided(cfg, i, v, s)
    &&& tie_aborted(cfg, i, v, s)
    &&& tie_gave_up(cfg, i, v, s)
    &&& tie_pushed(cfg, i, v, s)
    &&& tie_commit_auth(cfg, i, v, s)
    &&& tie_abort_auth(cfg, i, v, s)
    &&& tie_clock(cfg, i, v, s)
    &&& tie_snapshots(cfg, i, v, s)
    &&& tie_tickets(cfg, i, v, s)
    &&& tie_cancelled(cfg, i, v, s)
    &&& tie_bypass(cfg, i, v, s)
    &&& tie_initial_floor(cfg, i, v, s)
    &&& tie_safe_point(cfg, i, v, s)
}

// ---------------------------------------------------------------------------------------------------
// The code's own clauses, the replay's own clauses, the coupling
// ---------------------------------------------------------------------------------------------------

/// The clauses of the code alone (the view and the configuration's constants): the view is well formed; one installing
/// record per transaction and hosted key; a pessimistic lock record's transaction is known, its floor at a secondary at
/// most the transaction's [T4c-H3l], and it has no rollback record on the key [T4c]; the client contract on the
/// records' kinds (a prewrite lock's and an installed record's kind says whether the key is a data key of the
/// transaction) and on the lock on a primary (it names the key) [T3b-5 step 3c (C)].
pub open spec fn code_inv(cfg: TCfg, i: int, v: MvccView) -> bool {
    &&& view_ok(v)
    &&& forall|t: int, k: int, c1: int, c2: int| mine(cfg, i, k) && #[trigger] installs(v, kof(k), t, c1) && #[trigger] installs(v, kof(k), t, c2) ==> c1 == c2
    &&& forall|k: int| mine(cfg, i, k) && (#[trigger] lock_at(v, kof(k))) is Some && is_pess_lock(lock_at(v, kof(k)).unwrap()) ==>
        tx_known(cfg, lock_txn(lock_at(v, kof(k)).unwrap()))
        && (k != cfg.c[lock_txn(lock_at(v, kof(k)).unwrap())].primary ==>
            lock_floor(lock_at(v, kof(k)).unwrap()) <= cfg.c[lock_txn(lock_at(v, kof(k)).unwrap())].initial_floor)
        && !rolls_back(v, kof(k), lock_txn(lock_at(v, kof(k)).unwrap()))
    &&& forall|k: int| mine(cfg, i, k) && (#[trigger] lock_at(v, kof(k))) is Some && tx_known(cfg, lock_txn(lock_at(v, kof(k)).unwrap()))
        && !is_pess_lock(lock_at(v, kof(k)).unwrap()) ==>
        (is_data_lock(lock_at(v, kof(k)).unwrap()) <==> cfg.c[lock_txn(lock_at(v, kof(k)).unwrap())].data_keys.contains(k))
    &&& forall|t: int, k: int, c: int| mine(cfg, i, k) && tx_known(cfg, t) && #[trigger] installs(v, kof(k), t, c) ==>
        (is_data_write(write_at(v, kof(k), c).unwrap()) <==> cfg.c[t].data_keys.contains(k))
    &&& forall|k: int| mine(cfg, i, k) && (#[trigger] lock_at(v, kof(k))) is Some && tx_known(cfg, lock_txn(lock_at(v, kof(k)).unwrap()))
        && k == cfg.c[lock_txn(lock_at(v, kof(k)).unwrap())].primary ==>
        enc_key(lock_at(v, kof(k)).unwrap().primary@) == kof(k)
}

/// The clauses of the replay alone (rule 4): for a transaction whose primary this store homes, committed iff its
/// primary's write is installed or it is decided, at the installed record's timestamp; the lock on its primary is an
/// aborted transaction's only if its client gave it up (`giveup_lock`).
pub open spec fn replay_shape(cfg: TCfg, i: int, s: Proj) -> bool {
    &&& forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i ==>
        (#[trigger] s.commits.dom().contains(t) <==> s.installed.dom().contains((t, cfg.c[t].primary)) || s.decided.dom().contains(t))
    &&& forall|t: int| tx_known(cfg, t) && primary_home(cfg, t) == i && #[trigger] s.commits.dom().contains(t) && s.installed.dom().contains((t, cfg.c[t].primary)) ==>
        s.commits[t] == s.installed[(t, cfg.c[t].primary)]
    &&& giveup_lock(cfg, i, s)
}

/// The store's view coupled to the spec state `s`: StateMatch, the ties, the code's own clauses, the replay's own
/// clauses. `store_inv` states it of the replay; the certificates state it before and after their step.
#[verifier::opaque]
pub open spec fn coupled(cfg: TCfg, i: int, v: MvccView, s: Proj) -> bool {
    &&& state_match(cfg, i, v, s)
    &&& replay_fields_inv(cfg, i, v, s)
    &&& code_inv(cfg, i, v)
    &&& replay_shape(cfg, i, s)
}

// ---------------------------------------------------------------------------------------------------
// The format and the Couple are the same
// ---------------------------------------------------------------------------------------------------

proof fn lemma_lock_ids(v: MvccView, k: int)
    ensures lock_at(v, kof(k)) is Some ==> lock_ids(v).contains(k),
{
    if lock_at(v, kof(k)) is Some {
        assert(v.lock.dom().contains(kof(k)) && k == kid(kof(k)));
    }
}

proof fn lemma_write_ids(v: MvccView, t: int, k: int, c: int)
    ensures installs(v, kof(k), t, c) ==> write_ids(v).contains((t, k)),
{
    if installs(v, kof(k), t, c) {
        let wk = with_ts(kof(k), c);
        axiom_with_ts(kof(k), c);
        assert(v.write.dom().contains(wk) && (t, k) == (write_of(v.write[wk]).unwrap().start_ts.0 as int, kid(user_of(wk))));
    }
}

/// What `locks_of`, `mins_of` and `pess_of` hold, key by key.
proof fn lemma_lock_maps(cfg: TCfg, i: int, v: MvccView, r1: Map<int, int>, r2: Map<int, int>, r3: Map<int, int>, k: int)
    ensures
        locks_of(cfg, i, v, r1).dom().contains(k) == if mine(cfg, i, k) { lock_at(v, kof(k)) is Some } else { r1.dom().contains(k) },
        locks_of(cfg, i, v, r1).dom().contains(k) ==>
            locks_of(cfg, i, v, r1)[k] == if mine(cfg, i, k) { lock_txn(lock_at(v, kof(k)).unwrap()) } else { r1[k] },
        mins_of(cfg, i, v, r2).dom().contains(k) == if mine(cfg, i, k) {
            lock_at(v, kof(k)) is Some && has_min(cfg, k, lock_at(v, kof(k)).unwrap()) } else { r2.dom().contains(k) },
        mins_of(cfg, i, v, r2).dom().contains(k) ==>
            mins_of(cfg, i, v, r2)[k] == if mine(cfg, i, k) { lock_floor(lock_at(v, kof(k)).unwrap()) } else { r2[k] },
        pess_of(cfg, i, v, r3).dom().contains(k) == if mine(cfg, i, k) {
            lock_at(v, kof(k)) is Some && is_pess_lock(lock_at(v, kof(k)).unwrap()) } else { r3.dom().contains(k) },
        pess_of(cfg, i, v, r3).dom().contains(k) ==>
            pess_of(cfg, i, v, r3)[k] == if mine(cfg, i, k) { lock_at(v, kof(k)).unwrap().for_update_ts.0 as int } else { r3[k] },
{
    lemma_lock_ids(v, k);
}

/// What `installed_of` holds, pair by pair.
proof fn lemma_installed_map(cfg: TCfg, i: int, v: MvccView, r: Map<(int, int), int>, t: int, k: int)
    ensures
        installed_of(cfg, i, v, r).dom().contains((t, k)) == if mine(cfg, i, k) { installed_some(v, kof(k), t) } else { r.dom().contains((t, k)) },
        installed_of(cfg, i, v, r).dom().contains((t, k)) ==>
            installed_of(cfg, i, v, r)[(t, k)] == if mine(cfg, i, k) { installed_ts(v, kof(k), t) } else { r[(t, k)] },
{
    if mine(cfg, i, k) && installed_some(v, kof(k), t) {
        lemma_write_ids(v, t, k, installed_ts(v, kof(k), t));
    }
}

/// The Couple gives the format.
proof fn lemma_format_of_couple(cfg: TCfg, i: int, v: MvccView, s: Proj)
    requires view_ok(v), couple(cfg, i, v, s),
    ensures state_match(cfg, i, v, s), replay_fields_inv(cfg, i, v, s), code_inv(cfg, i, v), replay_shape(cfg, i, s),
{
    assert forall|k: int| #[trigger] locks_of(cfg, i, v, s.locks).dom().contains(k) == s.locks.dom().contains(k)
        && mins_of(cfg, i, v, s.mins).dom().contains(k) == s.mins.dom().contains(k)
        && pess_of(cfg, i, v, s.pess).dom().contains(k) == s.pess.dom().contains(k) by {
        lemma_lock_maps(cfg, i, v, s.locks, s.mins, s.pess, k);
        if mine(cfg, i, k) { assert(s.locks.dom().contains(k) == (lock_at(v, kof(k)) is Some)); }
    }
    assert(locks_of(cfg, i, v, s.locks) =~= s.locks) by {
        assert forall|k: int| #[trigger] locks_of(cfg, i, v, s.locks).dom().contains(k) implies locks_of(cfg, i, v, s.locks)[k] == s.locks[k] by {
            lemma_lock_maps(cfg, i, v, s.locks, s.mins, s.pess, k);
        }
    }
    assert(mins_of(cfg, i, v, s.mins) =~= s.mins) by {
        assert forall|k: int| #[trigger] mins_of(cfg, i, v, s.mins).dom().contains(k) implies mins_of(cfg, i, v, s.mins)[k] == s.mins[k] by {
            lemma_lock_maps(cfg, i, v, s.locks, s.mins, s.pess, k);
        }
    }
    assert(pess_of(cfg, i, v, s.pess) =~= s.pess) by {
        assert forall|k: int| #[trigger] pess_of(cfg, i, v, s.pess).dom().contains(k) implies pess_of(cfg, i, v, s.pess)[k] == s.pess[k] by {
            lemma_lock_maps(cfg, i, v, s.locks, s.mins, s.pess, k);
        }
    }
    assert(installed_of(cfg, i, v, s.installed) =~= s.installed) by {
        assert forall|p: (int, int)| #[trigger] installed_of(cfg, i, v, s.installed).dom().contains(p) == s.installed.dom().contains(p) by {
            lemma_installed_map(cfg, i, v, s.installed, p.0, p.1);
        }
        assert forall|p: (int, int)| #[trigger] installed_of(cfg, i, v, s.installed).dom().contains(p) implies
            installed_of(cfg, i, v, s.installed)[p] == s.installed[p] by {
            lemma_installed_map(cfg, i, v, s.installed, p.0, p.1);
            if mine(cfg, i, p.1) {
                let c = installed_ts(v, kof(p.1), p.0);
                assert(installs(v, kof(p.1), p.0, c));
            }
        }
    }
    assert(sview(cfg, i, v, s) == s);
    assert(tie_lock_min(cfg, i, v, s)) by {
        assert forall|k: int| mine(cfg, i, k) && (#[trigger] lock_at(v, kof(k))) is Some implies
            s.lock_min.dom().contains(k)
            && (!is_pess_lock(lock_at(v, kof(k)).unwrap()) ==> s.lock_min[k] == lock_floor(lock_at(v, kof(k)).unwrap()))
            && (is_pess_lock(lock_at(v, kof(k)).unwrap()) ==> s.lock_min[k] == cfg.c[lock_txn(lock_at(v, kof(k)).unwrap())].initial_floor) by {
            assert(s.locks.dom().contains(k));
            if is_pess_lock(lock_at(v, kof(k)).unwrap()) { assert(s.pess.dom().contains(k)); }
        }
    }
    assert(tie_cp(cfg, i, v, s)) by {
        assert forall|k: int| mine(cfg, i, k) && (#[trigger] lock_at(v, kof(k))) is Some && is_pess_lock(lock_at(v, kof(k)).unwrap()) implies
            s.cp.dom().contains((lock_txn(lock_at(v, kof(k)).unwrap()), k))
            && s.cp[(lock_txn(lock_at(v, kof(k)).unwrap()), k)] == lock_at(v, kof(k)).unwrap().for_update_ts.0 by {
            assert(s.locks.dom().contains(k) && s.pess.dom().contains(k));
        }
    }
    assert(code_inv(cfg, i, v)) by {
        assert forall|t: int, k: int, c1: int, c2: int| mine(cfg, i, k) && #[trigger] installs(v, kof(k), t, c1) && #[trigger] installs(v, kof(k), t, c2)
            implies c1 == c2 by {
            assert(s.installed[(t, k)] == c1 && s.installed[(t, k)] == c2);
        }
        assert forall|k: int| mine(cfg, i, k) && (#[trigger] lock_at(v, kof(k))) is Some && is_pess_lock(lock_at(v, kof(k)).unwrap()) implies
            tx_known(cfg, lock_txn(lock_at(v, kof(k)).unwrap()))
            && (k != cfg.c[lock_txn(lock_at(v, kof(k)).unwrap())].primary ==>
                lock_floor(lock_at(v, kof(k)).unwrap()) <= cfg.c[lock_txn(lock_at(v, kof(k)).unwrap())].initial_floor)
            && !rolls_back(v, kof(k), lock_txn(lock_at(v, kof(k)).unwrap())) by {
            assert(s.locks.dom().contains(k) && s.pess.dom().contains(k));
        }
        assert forall|k: int| mine(cfg, i, k) && (#[trigger] lock_at(v, kof(k))) is Some && tx_known(cfg, lock_txn(lock_at(v, kof(k)).unwrap()))
            && !is_pess_lock(lock_at(v, kof(k)).unwrap()) implies
            (is_data_lock(lock_at(v, kof(k)).unwrap()) <==> cfg.c[lock_txn(lock_at(v, kof(k)).unwrap())].data_keys.contains(k)) by {
            assert(s.locks.dom().contains(k));
        }
        assert forall|k: int| mine(cfg, i, k) && (#[trigger] lock_at(v, kof(k))) is Some && tx_known(cfg, lock_txn(lock_at(v, kof(k)).unwrap()))
            && k == cfg.c[lock_txn(lock_at(v, kof(k)).unwrap())].primary implies
            enc_key(lock_at(v, kof(k)).unwrap().primary@) == kof(k) by {
            assert(s.locks.dom().contains(k));
        }
    }
}

/// The format gives the Couple.
proof fn lemma_couple_of_format(cfg: TCfg, i: int, v: MvccView, s: Proj)
    requires state_match(cfg, i, v, s), replay_fields_inv(cfg, i, v, s), code_inv(cfg, i, v), replay_shape(cfg, i, s),
    ensures view_ok(v), couple(cfg, i, v, s),
{
    assert(s.locks == locks_of(cfg, i, v, s.locks) && s.mins == mins_of(cfg, i, v, s.mins) && s.pess == pess_of(cfg, i, v, s.pess)
        && s.installed == installed_of(cfg, i, v, s.installed));
    assert forall|k: int| mine(cfg, i, k) implies
        (#[trigger] s.locks.dom().contains(k) == (lock_at(v, kof(k)) is Some))
        && (s.locks.dom().contains(k) ==> s.locks[k] == lock_txn(lock_at(v, kof(k)).unwrap()))
        && (s.mins.dom().contains(k) == (lock_at(v, kof(k)) is Some && has_min(cfg, k, lock_at(v, kof(k)).unwrap())))
        && (s.mins.dom().contains(k) ==> s.mins[k] == lock_floor(lock_at(v, kof(k)).unwrap()))
        && (s.pess.dom().contains(k) == (lock_at(v, kof(k)) is Some && is_pess_lock(lock_at(v, kof(k)).unwrap())))
        && (s.pess.dom().contains(k) ==> s.pess[k] == lock_at(v, kof(k)).unwrap().for_update_ts.0) by {
        lemma_lock_maps(cfg, i, v, s.locks, s.mins, s.pess, k);
    }
    assert forall|t: int, k: int| mine(cfg, i, k) implies
        (#[trigger] s.installed.dom().contains((t, k)) <==> exists|c: int| #[trigger] installs(v, kof(k), t, c)) by {
        lemma_installed_map(cfg, i, v, s.installed, t, k);
    }
    assert forall|t: int, k: int, c: int| mine(cfg, i, k) && #[trigger] installs(v, kof(k), t, c) implies
        s.installed.dom().contains((t, k)) && s.installed[(t, k)] == c by {
        lemma_installed_map(cfg, i, v, s.installed, t, k);
        let c2 = installed_ts(v, kof(k), t);
        assert(installs(v, kof(k), t, c2));
    }
}

/// `coupled` is the view well formed and the Couple: a reviewer reads `coupled`, the proofs use the Couple.
pub broadcast proof fn lemma_couple_format(cfg: TCfg, i: int, v: MvccView, s: Proj)
    ensures #[trigger] coupled(cfg, i, v, s) <==> view_ok(v) && couple(cfg, i, v, s),
{
    reveal(coupled);
    if view_ok(v) && couple(cfg, i, v, s) { lemma_format_of_couple(cfg, i, v, s); }
    if coupled(cfg, i, v, s) { lemma_couple_of_format(cfg, i, v, s); }
}

} // verus!
