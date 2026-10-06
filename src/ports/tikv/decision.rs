//! Decoded classic decisions from TiKV a1fdd6a59bb9c8a282c15677e1894501a52425cf.
//! Source spans below are relative to src/storage/txn/actions. The whole-keyspace
//! classic gate removes shared/pessimistic locks, async commit, rollback_ts and
//! pipelined generation; these are not runtime success assumptions. Snapshot
//! CF_WRITE reads deliberately do not observe the request-local modify buffer.
use vstd::prelude::*;
use super::storage::{Physical, Store, MvccTxn, Modify, Lock, Write, Kind, LastChange,
    pending_lock, last_write};
use super::types::{Error, ReleasedLock, TxnStatus, TxnCommitRecord, OverlappedWrite};
use super::reader::{records_ok, txn_record, get_txn_commit_record};

verus! {

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum MissingLockAction { Rollback, ProtectedRollback, ReturnError }

pub open spec fn snapshot_lock(p: Physical, key: u64) -> Option<Lock> {
    if p.locks.contains_key(key) { Some(p.locks[key]) } else { None }
}

pub open spec fn effective_lock(p: Physical, mods: Seq<Modify>, key: u64) -> Option<Lock> {
    match pending_lock(mods,key) { Some(l) => l, None => snapshot_lock(p,key) }
}

pub fn load_effective_lock(txn: &MvccTxn, store: &Store, key: u64) -> (out: Option<Lock>)
    ensures out == effective_lock(store.view(),txn.modifies@,key),
{
    match txn.get_pending_lock(key) { Some(l) => l, None => store.get_lock(key) }
}

pub open spec fn released(key: u64, start: u64, commit: u64) -> ReleasedLock {
    ReleasedLock { key, start_ts: start, commit_ts: commit }
}

pub open spec fn commit_write(lock: Lock, start: u64) -> Write {
    Write { start_ts: start, kind: lock.kind, short_value: lock.short_value,
        protected: false, overlapped: false, last_change: lock.last_change,
        gc_fence: None, txn_source: lock.txn_source }
}

pub open spec fn determined(record: TxnCommitRecord) -> Option<TxnStatus> {
    match record {
        TxnCommitRecord::SingleRecord { commit_ts, write } => Some(
            if write.kind == Kind::Rollback { TxnStatus::RolledBack }
            else { TxnStatus::Committed { commit_ts } }),
        TxnCommitRecord::OverlappedRollback { .. } => Some(TxnStatus::RolledBack),
        TxnCommitRecord::None { .. } => None,
    }
}

pub open spec fn lock_not_found_result(p: Physical, key: u64, start: u64, c: u64)
    -> Result<Option<ReleasedLock>,Error>
{
    match txn_record(p,key,start) {
        TxnCommitRecord::SingleRecord { write, .. } if write.kind != Kind::Rollback => Ok(None),
        _ => Err(Error::TxnLockNotFound { key, start_ts: start, commit_ts: c }),
    }
}

pub open spec fn commit_plan(p: Physical, mods: Seq<Modify>, start: u64, key: u64, c: u64)
    -> (Seq<Modify>,Result<Option<ReleasedLock>,Error>)
{
    match effective_lock(p,mods,key) {
        Some(lock) if lock.start_ts == start => {
            if c < lock.min_commit_ts {
                (mods,Err(Error::CommitTsExpired { key, start_ts: start,
                    commit_ts: c, min_commit_ts: lock.min_commit_ts }))
            } else {
                (mods.push(Modify::PutWrite { key, ts: c, write: commit_write(lock,start) })
                    .push(Modify::DeleteLock { key }),Ok(Some(released(key,start,c))))
            }
        },
        _ => (mods,lock_not_found_result(p,key,start,c)),
    }
}

/// commit.rs:17-44. A duplicate reports no release and does not compare the
/// request timestamp with the actual stored commit. The command echoes c.
pub fn handle_lock_not_found(store: &Store, key: u64, start: u64, c: u64)
    -> (out: Result<Option<ReleasedLock>,Error>)
    requires records_ok(store.view()), start > 0,
    ensures out == lock_not_found_result(store.view(),key,start,c),
{
    match get_txn_commit_record(store,key,start) {
        TxnCommitRecord::SingleRecord { write, .. } if write.kind != Kind::Rollback => Ok(None),
        _ => Err(Error::TxnLockNotFound { key, start_ts: start, commit_ts: c }),
    }
}

/// commit.rs:48-179. Pending-lock precedence, minimum check, write, unlock.
/// Excluded shared/pessimistic dispatch and the empty rollback_ts loop have no
/// classic effect. c>start is a COMMAND requirement, not a fabricated guard here.
pub fn commit(txn: &mut MvccTxn, store: &Store, key: u64, commit_ts: u64)
    -> (out: Result<Option<ReleasedLock>,Error>)
    requires records_ok(store.view()), old(txn).start_ts > 0,
    ensures final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
        old(txn).trace@ == old(txn).modifies@ ==> final(txn).trace@ == final(txn).modifies@,
        (final(txn).modifies@,out) == commit_plan(store.view(),old(txn).modifies@,
            old(txn).start_ts,key,commit_ts),
{
    hide(records_ok);
    hide(effective_lock);
    hide(lock_not_found_result);
    let start_ts = txn.start_ts;
    // End the immutable reborrow before either branch changes the buffer.
    let observed_lock = load_effective_lock(&*txn,store,key);
    assert(*txn == *old(txn));
    let result = if let Some(lock) = observed_lock {
        if lock.start_ts != start_ts {
            handle_lock_not_found(store,key,start_ts,commit_ts)
        } else {
            if commit_ts < lock.min_commit_ts {
                Err(Error::CommitTsExpired { key, start_ts,
                    commit_ts, min_commit_ts: lock.min_commit_ts })
            } else {
                let write = Write { start_ts, kind: lock.kind,
                    short_value: lock.short_value, protected: false, overlapped: false,
                    last_change: lock.last_change, gc_fence: None, txn_source: lock.txn_source };
                txn.put_write(key,commit_ts,write);
                assert(txn.start_ts == start_ts);
                txn.unlock_key(key);
                Ok(Some(ReleasedLock { key, start_ts, commit_ts }))
            }
        }
    } else {
        handle_lock_not_found(store,key,start_ts,commit_ts)
    };
    assert(txn.start_ts == old(txn).start_ts);
    assert(txn.concurrency_manager == old(txn).concurrency_manager);
    result
}

pub open spec fn rollback_write(start: u64, protected: bool, overlap: Option<OverlappedWrite>)
    -> Option<Write>
{
    match overlap {
        Some(o) => if protected {
            Some(Write { overlapped: true, gc_fence: Some(o.gc_fence), ..o.write })
        } else { None },
        None => Some(Write { start_ts: start, kind: Kind::Rollback,
            short_value: if protected { Some(1) } else { None }, protected,
            overlapped: false, last_change: LastChange::Unknown, gc_fence: None, txn_source: 0 }),
    }
}

/// check_txn_status.rs:438-454; txn_types/write.rs:204-230. The injective
/// codec reserves identity 1 for b"p" (0 for empty); `protected` decodes the
/// marker predicate. Overlap preserves ALL original fields except its two flags.
pub fn make_rollback(start: u64, protected: bool, overlap: Option<OverlappedWrite>)
    -> (out: Option<Write>)
    requires match overlap { Some(o) => start > o.write.start_ts, None => true },
    ensures out == rollback_write(start,protected,overlap),
{
    match overlap {
        Some(o) => {
            assert(start > o.write.start_ts);
            if protected { Some(Write { overlapped: true, gc_fence: Some(o.gc_fence), ..o.write }) }
            else { None }
        },
        None => Some(Write { start_ts: start, kind: Kind::Rollback,
            short_value: if protected { Some(1) } else { None }, protected,
            overlapped: false, last_change: LastChange::Unknown, gc_fence: None, txn_source: 0 }),
    }
}

pub open spec fn collapse_plan(p: Physical, mods: Seq<Modify>, key: u64, start: u64)
    -> Seq<Modify>
{
    match last_write(p,key,start) {
        Some((ts,w)) if w.kind == Kind::Rollback && !w.protected =>
            mods.push(Modify::DeleteWrite { key, ts }),
        _ => mods,
    }
}

/// check_txn_status.rs:423-434. A single SNAPSHOT seek, never staged CF_WRITE.
pub fn collapse_prev_rollback(txn: &mut MvccTxn, store: &Store, key: u64)
    ensures final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
        old(txn).trace@ == old(txn).modifies@ ==> final(txn).trace@ == final(txn).modifies@,
        final(txn).modifies@ == collapse_plan(store.view(),old(txn).modifies@,key,old(txn).start_ts),
{
    if let Some((ts,w)) = store.seek_write(key,txn.start_ts) {
        if w.kind == Kind::Rollback && !w.protected { txn.delete_write(key,ts); }
    }
}

pub open spec fn append_rollback(mods: Seq<Modify>, key: u64, start: u64,
    protected: bool, overlap: Option<OverlappedWrite>) -> Seq<Modify>
{
    match rollback_write(start,protected,overlap) {
        Some(write) => mods.push(Modify::PutWrite { key, ts: start, write }),
        None => mods,
    }
}

pub open spec fn missing_plan(p: Physical, mods: Seq<Modify>, key: u64, start: u64,
    action: MissingLockAction) -> (Seq<Modify>,Result<TxnStatus,Error>)
{
    match txn_record(p,key,start) {
        TxnCommitRecord::SingleRecord { commit_ts, write } => (mods,Ok(
            if write.kind == Kind::Rollback { TxnStatus::RolledBack }
            else { TxnStatus::Committed { commit_ts } })),
        TxnCommitRecord::OverlappedRollback { .. } => (mods,Ok(TxnStatus::RolledBack)),
        TxnCommitRecord::None { overlapped_write } => {
            if action == MissingLockAction::ReturnError {
                (mods,Err(Error::TxnNotFound { key, start_ts: start }))
            } else {
                let before = if action == MissingLockAction::Rollback {
                    collapse_plan(p,mods,key,start)
                } else { mods };
                (append_rollback(before,key,start,action == MissingLockAction::ProtectedRollback,
                    overlapped_write),Ok(TxnStatus::LockNotExist))
            }
        },
    }
}

/// mvcc/txn.rs:207-237. The remaining classic helper is a true no-effect:
/// use_async_commit is false for EVERY admitted lock, including another owner.
pub fn mark_rollback_on_mismatching_lock(txn: &mut MvccTxn, key: u64,
    lock: Lock, protected: bool)
    ensures *final(txn) == *old(txn),
{
}

/// check_txn_status.rs:241-296. Collapse BEFORE insertion; mismatch preserved.
pub fn check_txn_status_missing_lock(txn: &mut MvccTxn, store: &Store, key: u64,
    mismatch_lock: Option<Lock>, action: MissingLockAction) -> (out: Result<TxnStatus,Error>)
    requires records_ok(store.view()), old(txn).start_ts > 0,
    ensures final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
        old(txn).trace@ == old(txn).modifies@ ==> final(txn).trace@ == final(txn).modifies@,
        (final(txn).modifies@,out) == missing_plan(store.view(),old(txn).modifies@,key,old(txn).start_ts,action),
{
    match get_txn_commit_record(store,key,txn.start_ts) {
        TxnCommitRecord::SingleRecord { commit_ts, write } => Ok(
            if write.kind == Kind::Rollback { TxnStatus::RolledBack }
            else { TxnStatus::Committed { commit_ts } }),
        TxnCommitRecord::OverlappedRollback { .. } => Ok(TxnStatus::RolledBack),
        TxnCommitRecord::None { overlapped_write } => {
            if action == MissingLockAction::ReturnError {
                return Err(Error::TxnNotFound { key, start_ts: txn.start_ts });
            }
            if action == MissingLockAction::Rollback { collapse_prev_rollback(txn,store,key); }
            if let (Some(l),None) = (mismatch_lock,overlapped_write) {
                mark_rollback_on_mismatching_lock(txn,key,l,action == MissingLockAction::ProtectedRollback);
            }
            if let Some(write) = make_rollback(txn.start_ts,
                action == MissingLockAction::ProtectedRollback,overlapped_write) {
                txn.put_write(key,txn.start_ts,write);
            }
            Ok(TxnStatus::LockNotExist)
        },
    }
}

/// Representation obligation only: a matching lock cannot coexist with its
/// already-committed snapshot record. Historical rollback IS permitted.
pub open spec fn rollback_record_ok(p: Physical, key: u64, start: u64) -> bool {
    match txn_record(p,key,start) {
        TxnCommitRecord::SingleRecord { write, .. } => write.kind == Kind::Rollback,
        _ => true,
    }
}

/// Trusted abort is callable only after proving the source panic unreachable;
/// unlike a trusted success fallback it establishes no protocol result.
#[verifier::external_body]
fn invariant_abort() -> !
    requires false,
{
    panic!("matching classic lock coexists with committed record")
}

pub open spec fn rollback_plan(p: Physical, mods: Seq<Modify>, key: u64, start: u64,
    lock: Lock, collapse: bool) -> Seq<Modify>
{
    let before_unlock = match txn_record(p,key,start) {
        TxnCommitRecord::None { overlapped_write } => {
            let data = if lock.kind == Kind::Put && lock.short_value.is_none() {
                mods.push(Modify::DeleteValue { key, ts: lock.start_ts })
            } else { mods };
            let written = append_rollback(data,key,start,key == lock.primary,overlapped_write);
            if collapse { collapse_plan(p,written,key,start) } else { written }
        },
        // Nonrollback SingleRecord is outside rollback_record_ok's domain.
        _ => mods,
    };
    before_unlock.push(Modify::DeleteLock { key })
}

/// check_txn_status.rs:299-357. Long-value deletion, insert, optional collapse,
/// unlock LAST. Existing rollback takes the early unlock-only branch.
pub fn rollback_lock(txn: &mut MvccTxn, store: &Store, key: u64, lock: &Lock,
    collapse_rollback: bool) -> (out: Result<Option<ReleasedLock>,Error>)
    requires records_ok(store.view()), old(txn).start_ts > 0,
        lock.start_ts == old(txn).start_ts,
        rollback_record_ok(store.view(),key,old(txn).start_ts),
    ensures final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
        old(txn).trace@ == old(txn).modifies@ ==> final(txn).trace@ == final(txn).modifies@,
        final(txn).modifies@ == rollback_plan(store.view(),old(txn).modifies@,key,old(txn).start_ts,*lock,collapse_rollback),
        out == Ok(Some(released(key,old(txn).start_ts,0))),
{
    let overlap = match get_txn_commit_record(store,key,txn.start_ts) {
        TxnCommitRecord::None { overlapped_write } => overlapped_write,
        TxnCommitRecord::SingleRecord { write, .. } if write.kind != Kind::Rollback => invariant_abort(),
        _ => {
            txn.unlock_key(key);
            return Ok(Some(ReleasedLock { key, start_ts: txn.start_ts, commit_ts: 0 }));
        },
    };
    if lock.short_value.is_none() && lock.kind == Kind::Put { txn.delete_value(key,lock.start_ts); }
    if let Some(write) = make_rollback(txn.start_ts,key == lock.primary,overlap) {
        txn.put_write(key,txn.start_ts,write);
    }
    if collapse_rollback { collapse_prev_rollback(txn,store,key); }
    txn.unlock_key(key);
    Ok(Some(ReleasedLock { key, start_ts: txn.start_ts, commit_ts: 0 }))
}

pub open spec fn lock_arithmetic_ok(lock: Lock) -> bool {
    (lock.start_ts >> 18) as int + lock.ttl as int <= u64::MAX
}

pub open spec fn cleanup_domain(p: Physical, mods: Seq<Modify>, key: u64, start: u64) -> bool {
    match effective_lock(p,mods,key) {
        Some(l) if l.start_ts == start => lock_arithmetic_ok(l) && rollback_record_ok(p,key,start),
        _ => true,
    }
}

pub open spec fn cleanup_plan(p: Physical, mods: Seq<Modify>, key: u64, start: u64,
    current: u64, protect: bool) -> (Seq<Modify>,Result<Option<ReleasedLock>,Error>)
{
    match effective_lock(p,mods,key) {
        Some(l) if l.start_ts == start => {
            if current != 0 && (l.start_ts >> 18) as int + l.ttl as int >= (current >> 18) as int {
                (mods,Err(Error::KeyIsLocked { key, lock: l }))
            } else {
                (rollback_plan(p,mods,key,start,l,!protect),Ok(Some(released(key,start,0))))
            }
        },
        _ => {
            let r = missing_plan(p,mods,key,start,if protect { MissingLockAction::ProtectedRollback }
                else { MissingLockAction::Rollback });
            (r.0,match r.1 {
                Ok(TxnStatus::Committed { commit_ts }) => Err(Error::Committed { key, start_ts: start, commit_ts }),
                Err(e) => Err(e),
                _ => Ok(None),
            })
        },
    }
}

/// cleanup.rs:24-134. Zero current_ts skips TTL; equality is still live.
pub fn cleanup(txn: &mut MvccTxn, store: &Store, key: u64, current_ts: u64,
    protect_rollback: bool) -> (out: Result<Option<ReleasedLock>,Error>)
    requires records_ok(store.view()), old(txn).start_ts > 0,
        cleanup_domain(store.view(),old(txn).modifies@,key,old(txn).start_ts),
    ensures final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
        old(txn).trace@ == old(txn).modifies@ ==> final(txn).trace@ == final(txn).modifies@,
        (final(txn).modifies@,out) == cleanup_plan(store.view(),old(txn).modifies@,key,
            old(txn).start_ts,current_ts,protect_rollback),
{
    let lock = load_effective_lock(txn,store,key);
    if let Some(l) = lock {
        if l.start_ts == txn.start_ts {
            if current_ts != 0 {
                let expire = (l.start_ts >> 18) + l.ttl;
                if expire >= (current_ts >> 18) { return Err(Error::KeyIsLocked { key, lock: l }); }
            }
            return rollback_lock(txn,store,key,&l,!protect_rollback);
        }
    }
    let action = if protect_rollback { MissingLockAction::ProtectedRollback } else { MissingLockAction::Rollback };
    match check_txn_status_missing_lock(txn,store,key,lock,action) {
        Err(e) => Err(e),
        Ok(TxnStatus::Committed { commit_ts }) => Err(Error::Committed { key, start_ts: txn.start_ts, commit_ts }),
        Ok(TxnStatus::RolledBack) | Ok(TxnStatus::LockNotExist) => Ok(None),
        _ => invariant_abort(),
    }
}

pub open spec fn status_lock_plan(p: Physical, mods: Seq<Modify>, key: u64, start: u64,
    l: Lock, current: u64, caller: u64, verify: bool)
    -> (Seq<Modify>,Result<(TxnStatus,Option<ReleasedLock>),Error>)
{
    if verify && key != l.primary {
        (mods,Err(Error::PrimaryMismatch { key, lock: l }))
    } else if (l.start_ts >> 18) as int + (l.ttl as int) < (current >> 18) as int {
        (rollback_plan(p,mods,key,start,l,true),Ok((TxnStatus::TtlExpire,Some(released(key,start,0)))))
    } else {
        let push = l.min_commit_ts != 0 && caller != u64::MAX && caller >= l.min_commit_ts;
        let next = if caller < u64::MAX { (caller + 1) as u64 } else { caller };
        let updated = if push { Lock { min_commit_ts: if next < current { current } else { next }, ..l } } else { l };
        (if push { mods.push(Modify::PutLock { key, lock: updated }) } else { mods },
            Ok((TxnStatus::Uncommitted { lock: updated,
                min_commit_ts_pushed: (caller != 0 && updated.min_commit_ts > caller) || caller == u64::MAX },None)))
    }
}

/// check_txn_status.rs:92-216. Classic TTL, compatibility-zero and MAX branches.
pub fn check_txn_status_lock_exists(txn: &mut MvccTxn, store: &Store, key: u64,
    lock: Lock, current_ts: u64, caller_start_ts: u64, verify_is_primary: bool)
    -> (out: Result<(TxnStatus,Option<ReleasedLock>),Error>)
    requires records_ok(store.view()), old(txn).start_ts > 0,
        lock.start_ts == old(txn).start_ts, lock_arithmetic_ok(lock),
        rollback_record_ok(store.view(),key,old(txn).start_ts),
    ensures final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
        old(txn).trace@ == old(txn).modifies@ ==> final(txn).trace@ == final(txn).modifies@,
        (final(txn).modifies@,out) == status_lock_plan(store.view(),old(txn).modifies@,key,
            old(txn).start_ts,lock,current_ts,caller_start_ts,verify_is_primary),
{
    let mut lock = lock;
    if verify_is_primary && key != lock.primary { return Err(Error::PrimaryMismatch { key, lock }); }
    if (lock.start_ts >> 18) + lock.ttl < (current_ts >> 18) {
        let release = rollback_lock(txn,store,key,&lock,true);
        return match release { Ok(r) => Ok((TxnStatus::TtlExpire,r)), Err(e) => Err(e) };
    }
    if lock.min_commit_ts != 0 && caller_start_ts != u64::MAX && caller_start_ts >= lock.min_commit_ts {
        lock.min_commit_ts = caller_start_ts + 1;
        if lock.min_commit_ts < current_ts { lock.min_commit_ts = current_ts; }
        txn.put_lock(key,lock);
    }
    let pushed = (caller_start_ts != 0 && lock.min_commit_ts > caller_start_ts) || caller_start_ts == u64::MAX;
    Ok((TxnStatus::Uncommitted { lock, min_commit_ts_pushed: pushed },None))
}

pub open spec fn status_domain(p: Physical, key: u64, start: u64) -> bool {
    match snapshot_lock(p,key) {
        Some(l) if l.start_ts == start => lock_arithmetic_ok(l) && rollback_record_ok(p,key,start),
        _ => true,
    }
}

pub open spec fn status_plan(p: Physical, mods: Seq<Modify>, key: u64, start: u64,
    current: u64, caller: u64, verify: bool, rollback_if_not_exist: bool)
    -> (Seq<Modify>,Result<(TxnStatus,Option<ReleasedLock>),Error>)
{
    match snapshot_lock(p,key) {
        Some(l) if l.start_ts == start => status_lock_plan(p,mods,key,start,l,current,caller,verify),
        _ => {
            let r = missing_plan(p,mods,key,start,if rollback_if_not_exist {
                MissingLockAction::ProtectedRollback } else { MissingLockAction::ReturnError });
            (r.0,match r.1 { Ok(s) => Ok((s,None)), Err(e) => Err(e) })
        },
    }
}

/// commands/check_txn_status.rs:86-207 dispatch AFTER host CM.max_ts update.
/// Unlike commit/cleanup this command reads the snapshot lock, not pending_lock.
/// The host owns the fallible CM update before constructing this request txn.
pub fn check_txn_status(txn: &mut MvccTxn, store: &Store, primary_key: u64,
    current_ts: u64, caller_start_ts: u64, verify_is_primary: bool, rollback_if_not_exist: bool)
    -> (out: Result<(TxnStatus,Option<ReleasedLock>),Error>)
    requires records_ok(store.view()), old(txn).start_ts > 0,
        status_domain(store.view(),primary_key,old(txn).start_ts),
    ensures final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
        old(txn).trace@ == old(txn).modifies@ ==> final(txn).trace@ == final(txn).modifies@,
        (final(txn).modifies@,out) == status_plan(store.view(),old(txn).modifies@,primary_key,
            old(txn).start_ts,current_ts,caller_start_ts,verify_is_primary,rollback_if_not_exist),
{
    let lock = store.get_lock(primary_key);
    if let Some(l) = lock {
        if l.start_ts == txn.start_ts {
            return check_txn_status_lock_exists(txn,store,primary_key,l,current_ts,caller_start_ts,verify_is_primary);
        }
    }
    let action = if rollback_if_not_exist { MissingLockAction::ProtectedRollback } else { MissingLockAction::ReturnError };
    match check_txn_status_missing_lock(txn,store,primary_key,lock,action) {
        Ok(s) => Ok((s,None)), Err(e) => Err(e),
    }
}

/// check_txn_status.rs:219-239. Actual durable record, never echoed request c.
pub fn check_determined_txn_status(store: &Store, key: u64, start: u64)
    -> (out: Option<TxnStatus>)
    requires records_ok(store.view()), start > 0,
    ensures out == determined(txn_record(store.view(),key,start)),
{
    match get_txn_commit_record(store,key,start) {
        TxnCommitRecord::SingleRecord { commit_ts, write } => Some(
            if write.kind == Kind::Rollback { TxnStatus::RolledBack }
            else { TxnStatus::Committed { commit_ts } }),
        TxnCommitRecord::OverlappedRollback { .. } => Some(TxnStatus::RolledBack),
        TxnCommitRecord::None { .. } => None,
    }
}

} // verus!
