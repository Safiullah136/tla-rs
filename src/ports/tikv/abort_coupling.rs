//! Cleanup and primary-status coupling from the decoded source plans.
//! TTL and missing-lock branches are classified from observations, not from an
//! assumed model guard. Physical rollback collapse does not erase history; its
//! retained-image preservation is a separate obligation of the applied boundary.
use vstd::prelude::*;
use crate::protocol::TiKV::{model as m, safety};
use super::storage::{self, Physical, Modify, Lock, Kind};
use super::types::{Error, ReleasedLock, TxnStatus, TxnCommitRecord};
use super::representation::*;
use super::coupling::{abort_authority, record_not_overlapped, matching_lock_has_no_record};
use super::{decision, reader, ghost_log};

verus! {

/// The source and representation use the same physical timestamp bits.
pub proof fn lock_domain(c: m::Config, s: m::State, p: Physical, values: Values,
    key: u64, start: u64)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        p.locks.contains_key(key), p.locks[key].start_ts == start,
    ensures decision::lock_arithmetic_ok(p.locks[key]),
        decision::rollback_record_ok(p,key,start),
{
    matching_lock_has_no_record(c,s,p,values,start,key);
}

pub proof fn cleanup_domain(c: m::Config, s: m::State, p: Physical, values: Values,
    key: u64, start: u64)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
    ensures decision::cleanup_domain(p,Seq::empty(),key,start),
{
    if p.locks.contains_key(key) && p.locks[key].start_ts == start {
        lock_domain(c,s,p,values,key,start);
    }
}

pub proof fn status_domain(c: m::Config, s: m::State, p: Physical, values: Values,
    key: u64, start: u64)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
    ensures decision::status_domain(p,key,start),
{
    if p.locks.contains_key(key) && p.locks[key].start_ts == start {
        lock_domain(c,s,p,values,key,start);
    }
}

pub open spec fn abort_action(c: m::Config, start: u64, key: u64) -> m::Action {
    if key as int == c[start as int].primary {
        m::Action::AbortPrimary { txn: start as int }
    } else { m::Action::ResolveAbort { txn: start as int, key: key as int } }
}

/// Negative CF_WRITE evidence rules out a committed PRIMARY. Secondary abort
/// authority is supplied by an authentic abort observation or ticket-free cancel.
pub proof fn absent_abort_enabled(c: m::Config, s: m::State, p: Physical,
    values: Values, start: u64, key: u64)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        abort_authority(c,s,start as int,key as int),
        reader::txn_record(p,key,start) == (TxnCommitRecord::None { overlapped_write: None }),
    ensures m::enabled(c,s,abort_action(c,start,key)),
{
    assert(start > 0);
    reader::txn_record_observation(p,key,start);
    if key as int == c[start as int].primary && s.commits.dom().contains(start as int) {
        assert(s.installed.contains((start as int,key as int)));
        installed_record(c,s,p,values,start as int,key);
        assert(false);
    }
}

/// Unfold one append only; callers keep the recursive projection opaque.
proof fn project_append(c: m::Config, s: m::State, mods: Seq<Modify>, modification: Modify)
    ensures ghost_log::project_modifies(c,s,mods.push(modification)) ==
        ghost_log::project_modify(c,ghost_log::project_modifies(c,s,mods),modification),
{
    assert(mods.push(modification).drop_last() =~= mods);
    reveal_with_fuel(ghost_log::project_modifies,1);
}

pub(super) proof fn edits_append(p: Physical, mods: Seq<Modify>, modification: Modify)
    ensures storage::edits(p,mods.push(modification)) ==
        storage::edit(storage::edits(p,mods),modification),
{
    assert(mods.push(modification).drop_last() =~= mods);
    reveal_with_fuel(storage::edits,1);
}

/// This lemma says ONLY that DeleteWrite is a logical-history no-op. It does
/// not claim corresponds for the resulting physical image.
pub proof fn collapse_projection(c: m::Config, s: m::State, p: Physical,
    mods: Seq<Modify>, key: u64, start: u64)
    ensures ghost_log::project_modifies(c,s,decision::collapse_plan(p,mods,key,start))
        == ghost_log::project_modifies(c,s,mods),
        storage::edits(p,decision::collapse_plan(p,mods,key,start)).locks
            == storage::edits(p,mods).locks,
{
    match storage::last_write(p,key,start) {
        Some((ts,w)) if w.kind == Kind::Rollback && !w.protected => {
            project_append(c,s,mods,Modify::DeleteWrite { key, ts });
            edits_append(p,mods,Modify::DeleteWrite { key, ts });
        },
        _ => {},
    }
}

/// Collapse's concrete victim really is an old rollback, never a committed
/// record or the freshly inserted marker. This is usable by the separate
/// representation-preservation proof, including the primary-fence argument.
pub proof fn collapse_victim(c: m::Config, s: m::State, p: Physical, values: Values,
    key: u64, start: u64)
    requires corresponds(c,s,p,values), start > 0,
        reader::txn_record(p,key,start) == (TxnCommitRecord::None { overlapped_write: None }),
    ensures match storage::last_write(p,key,start) {
        Some((ts,w)) if w.kind == Kind::Rollback && !w.protected =>
            p.writes.contains_key((key,ts)) && p.writes[(key,ts)] == w
                && ts < start && w.start_ts == ts
                && s.rollback.contains((w.start_ts as int,key as int)),
        _ => true,
    },
{
    reader::last_write_observation(p,key,start);
    reader::txn_record_observation(p,key,start);
}

/// Algebra of the literal rollback/write/unlock sequence, separated from the
/// quantified source image. In particular this does not exclude old logical
/// rollback history for a re-prepared secondary.
proof fn rollback_plan_projection(c: m::Config, s: m::State, p: Physical,
    key: u64, start: u64, collapse: bool)
    requires c.dom().contains(start as int),
        p.locks.contains_key(key), p.locks[key].start_ts == start,
        m::owns(s,start as int,key as int),
        reader::txn_record(p,key,start) == (TxnCommitRecord::None { overlapped_write: None }),
    ensures ghost_log::project_modifies(c,s,
        decision::rollback_plan(p,Seq::empty(),key,start,p.locks[key],collapse))
            == m::apply(c,s,abort_action(c,start,key)),
{
    hide(ghost_log::project_modifies);
    hide(reader::txn_record);
    hide(storage::last_write);
    hide(decision::collapse_plan);
    let l = p.locks[key];
    let empty = Seq::<Modify>::empty();
    let data = if l.kind == Kind::Put && l.short_value.is_none() {
        empty.push(Modify::DeleteValue { key, ts: start })
    } else { empty };
    assert(ghost_log::project_modifies(c,s,empty) == s) by {
        reveal(ghost_log::project_modifies);
    }
    if l.kind == Kind::Put && l.short_value.is_none() {
        project_append(c,s,empty,Modify::DeleteValue { key, ts: start });
    }
    assert(ghost_log::project_modifies(c,s,data) == s);
    let write = decision::rollback_write(start,key == l.primary,None).unwrap();
    let written = decision::append_rollback(data,key,start,key == l.primary,None);
    project_append(c,s,data,Modify::PutWrite { key, ts: start, write });
    let marked = m::State {
        rollback: s.rollback.insert((start as int,key as int)),
        aborted: if key as int == c[start as int].primary {
            s.aborted.insert(start as int)
        } else { s.aborted }, ..s
    };
    assert(ghost_log::project_modifies(c,s,written) == marked);
    if collapse { collapse_projection(c,s,p,written,key,start); }
    let before = if collapse { decision::collapse_plan(p,written,key,start) } else { written };
    assert(ghost_log::project_modifies(c,s,before) == marked);
    project_append(c,s,before,Modify::DeleteLock { key });
    assert(decision::rollback_plan(p,empty,key,start,l,collapse)
        == before.push(Modify::DeleteLock { key }));
}

pub proof fn rollback_projection(c: m::Config, s: m::State, p: Physical,
    values: Values, key: u64, start: u64, collapse: bool)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        abort_authority(c,s,start as int,key as int),
        p.locks.contains_key(key), p.locks[key].start_ts == start,
    ensures ghost_log::project_modifies(c,s,
        decision::rollback_plan(p,Seq::empty(),key,start,p.locks[key],collapse))
            == m::apply(c,s,abort_action(c,start,key)),
        m::enabled(c,s,abort_action(c,start,key)),
{
    hide(decision::rollback_plan);
    hide(ghost_log::project_modifies);
    hide(reader::txn_record);
    hide(corresponds);
    hide(m::inv);
    matching_lock_has_no_record(c,s,p,values,start,key);
    absent_abort_enabled(c,s,p,values,start,key);
    lock_owner(c,s,p,values,key,start as int);
    assert(c.dom().contains(start as int)) by { reveal(m::inv); }
    rollback_plan_projection(c,s,p,key,start,collapse);
}

pub(super) proof fn missing_rollback_projection(c: m::Config, s: m::State, p: Physical,
    key: u64, start: u64, missing: decision::MissingLockAction)
    requires c.dom().contains(start as int), !m::owns(s,start as int,key as int),
        reader::txn_record(p,key,start) == (TxnCommitRecord::None { overlapped_write: None }),
        missing != decision::MissingLockAction::ReturnError,
    ensures ghost_log::project_modifies(c,s,decision::missing_plan(p,Seq::empty(),key,start,missing).0)
            == m::apply(c,s,abort_action(c,start,key)),
        storage::edits(p,decision::missing_plan(p,Seq::empty(),key,start,missing).0).locks == p.locks,
{
    hide(ghost_log::project_modifies);
    hide(storage::edits);
    hide(reader::txn_record);
    hide(storage::last_write);
    hide(decision::collapse_plan);
    let empty = Seq::<Modify>::empty();
    assert(ghost_log::project_modifies(c,s,empty) == s) by {
        reveal(ghost_log::project_modifies);
    }
    assert(storage::edits(p,empty) == p) by { reveal(storage::edits); }
    let before = if missing == decision::MissingLockAction::Rollback {
        collapse_projection(c,s,p,empty,key,start);
        decision::collapse_plan(p,empty,key,start)
    } else { empty };
    assert(ghost_log::project_modifies(c,s,before) == s);
    assert(storage::edits(p,before).locks == p.locks);
    let protected = missing == decision::MissingLockAction::ProtectedRollback;
    let write = decision::rollback_write(start,protected,None).unwrap();
    let modification = Modify::PutWrite { key, ts: start, write };
    project_append(c,s,before,modification);
    edits_append(p,before,modification);
    assert(decision::missing_plan(p,empty,key,start,missing).0 == before.push(modification));
}

/// Missing/mismatching locks use the record lookup, not the request timestamp
/// echoed by Commit. Classic mismatch marking is a no-op on the other owner.
pub proof fn missing_closes(c: m::Config, s: m::State, p: Physical, values: Values,
    key: u64, start: u64, missing: decision::MissingLockAction)
    -> (action: m::Action)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        abort_authority(c,s,start as int,key as int),
        !p.locks.contains_key(key) || p.locks[key].start_ts != start,
    ensures m::enabled(c,s,action),
        ghost_log::project_modifies(c,s,decision::missing_plan(p,Seq::empty(),key,start,missing).0)
            == m::apply(c,s,action),
        storage::edits(p,decision::missing_plan(p,Seq::empty(),key,start,missing).0).locks == p.locks,
{
    hide(corresponds);
    hide(m::inv);
    hide(decision::collapse_plan);
    hide(decision::rollback_plan);
    hide(ghost_log::project_modifies);
    hide(storage::edits);
    hide(reader::txn_record);
    hide(storage::last_write);
    assert(c.dom().contains(start as int)) by { reveal(m::inv); }
    record_not_overlapped(c,s,p,values,start,key);
    lock_owner(c,s,p,values,key,start as int);
    match reader::txn_record(p,key,start) {
        TxnCommitRecord::None { overlapped_write } => {
            if missing == decision::MissingLockAction::ReturnError {
                assert(decision::missing_plan(p,Seq::empty(),key,start,missing).0.len() == 0);
                reveal(ghost_log::project_modifies);
                reveal(storage::edits);
                m::Action::Stutter
            } else {
                absent_abort_enabled(c,s,p,values,start,key);
                missing_rollback_projection(c,s,p,key,start,missing);
                abort_action(c,start,key)
            }
        },
        _ => {
            assert(decision::missing_plan(p,Seq::empty(),key,start,missing).0.len() == 0);
            reveal(ghost_log::project_modifies);
            reveal(storage::edits);
            m::Action::Stutter
        },
    }
}

pub proof fn cleanup_closes(c: m::Config, s: m::State, p: Physical, values: Values,
    start: u64, key: u64, current: u64, protect: bool, mods: Seq<Modify>,
    result: Result<Option<ReleasedLock>,Error>) -> (action: m::Action)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        abort_authority(c,s,start as int,key as int),
        (mods,result) == decision::cleanup_plan(p,Seq::empty(),key,start,current,protect),
    ensures m::enabled(c,s,action),
        ghost_log::project_modifies(c,s,mods) == m::apply(c,s,action),
        m::inv(c,ghost_log::project_modifies(c,s,mods)),
        (!p.locks.contains_key(key) || p.locks[key].start_ts != start) ==>
            storage::edits(p,mods).locks == p.locks,
{
    cleanup_domain(c,s,p,values,key,start);
    let action = if p.locks.contains_key(key) && p.locks[key].start_ts == start {
        let l = p.locks[key];
        if current != 0 && (l.start_ts >> 18) as int + l.ttl as int >= (current >> 18) as int {
            assert(mods.len() == 0);
            m::Action::Stutter
        } else {
            rollback_projection(c,s,p,values,key,start,!protect);
            abort_action(c,start,key)
        }
    } else {
        missing_closes(c,s,p,values,key,start,if protect {
            decision::MissingLockAction::ProtectedRollback
        } else { decision::MissingLockAction::Rollback })
    };
    safety::step_safe(c,s,action);
    action
}

/// The addressed key is authentic client input. This is intentionally NOT a
/// claim that verify_is_primary rejects every incorrectly addressed request.
pub open spec fn status_request(c: m::Config, s: m::State, start: u64, key: u64) -> bool {
    s.lower.dom().contains(start as int) && key as int == c[start as int].primary
}

/// Evidence is for the actual applied state. MAX is the source's sentinel:
/// its pushed flag alone is never evidence that a u64 bound exceeds MAX.
pub open spec fn status_reply(c: m::Config, after: m::State, start: u64, key: u64,
    caller: u64, result: Result<(TxnStatus,Option<ReleasedLock>),Error>) -> bool {
    let t = start as int;
    match result {
        Ok((TxnStatus::Committed { commit_ts },release)) =>
            after.commits.dom().contains(t) && after.commits[t] == commit_ts as int
                && after.installed.contains((t,key as int)) && release.is_none(),
        Ok((TxnStatus::RolledBack, _)) | Ok((TxnStatus::LockNotExist, _))
            | Ok((TxnStatus::TtlExpire, _)) => after.aborted.contains(t),
        Ok((TxnStatus::Uncommitted { lock, min_commit_ts_pushed },release)) => {
            &&& m::pending(after,t)
            &&& m::owns(after,t,c[t].primary)
            &&& lock.start_ts == start && lock.primary == key
            &&& lock.min_commit_ts as int <= after.lower[t]
            &&& release.is_none()
            &&& min_commit_ts_pushed == ((caller != 0 && lock.min_commit_ts > caller)
                || caller == u64::MAX)
            &&& (min_commit_ts_pushed && caller != u64::MAX ==> after.lower[t] > caller as int)
        },
        Err(_) => true,
    }
}

/// A matching PRIMARY lock excludes both durable decisions by wf and the
/// primary commit/rollback coherence invariants, independently of TTL.
pub proof fn matching_primary_pending(c: m::Config, s: m::State, p: Physical,
    values: Values, start: u64, key: u64)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        status_request(c,s,start,key), p.locks.contains_key(key), p.locks[key].start_ts == start,
    ensures m::pending(s,start as int), m::owns(s,start as int,key as int),
        p.locks[key].primary == key,
{
    lock_owner(c,s,p,values,key,start as int);
    assert(!s.installed.contains((start as int,key as int)));
    assert(!s.rollback.contains((start as int,key as int)));
}

proof fn minimum_projection(c: m::Config, s: m::State, key: u64, l: Lock, minimum: u64)
    requires c.dom().contains(l.start_ts as int), s.lower.dom().contains(l.start_ts as int),
        key as int == c[l.start_ts as int].primary,
        m::owns(s,l.start_ts as int,key as int),
    ensures ghost_log::project_modifies(c,s,seq![Modify::PutLock { key,
            lock: Lock { min_commit_ts: minimum, ..l } }]) ==
        m::apply(c,s,m::Action::PushMin { txn: l.start_ts as int,
            lower: if minimum as int > s.lower[l.start_ts as int] {
                minimum as int
            } else { s.lower[l.start_ts as int] } }),
{
    let t = l.start_ts as int;
    let empty = Seq::<Modify>::empty();
    let modification = Modify::PutLock { key, lock: Lock { min_commit_ts: minimum, ..l } };
    project_append(c,s,empty,modification);
    assert(ghost_log::project_modifies(c,s,empty) == s);
    assert(seq![modification] =~= empty.push(modification));
    assert(s.locks.insert(key as int,t) =~= s.locks);
    if minimum as int <= s.lower[t] {
        assert(s.lower.insert(t,s.lower[t]) =~= s.lower);
    }
}

proof fn missing_status_reply(c: m::Config, s: m::State, p: Physical, values: Values,
    start: u64, key: u64, caller: u64, rollback: bool)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        status_request(c,s,start,key),
        !p.locks.contains_key(key) || p.locks[key].start_ts != start,
    ensures {
        let plan = decision::missing_plan(p,Seq::empty(),key,start,
            if rollback { decision::MissingLockAction::ProtectedRollback }
            else { decision::MissingLockAction::ReturnError });
        status_reply(c,ghost_log::project_modifies(c,s,plan.0),start,key,caller,
            match plan.1 { Ok(status) => Ok((status,None)), Err(e) => Err(e) })
    },
{
    hide(ghost_log::project_modifies);
    hide(reader::txn_record);
    hide(storage::last_write);
    hide(decision::collapse_plan);
    let t = start as int;
    let k = key as int;
    assert(c.dom().contains(t));
    let missing = if rollback { decision::MissingLockAction::ProtectedRollback }
        else { decision::MissingLockAction::ReturnError };
    let mods = decision::missing_plan(p,Seq::empty(),key,start,missing).0;
    record_not_overlapped(c,s,p,values,start,key);
    reader::txn_record_observation(p,key,start);
    lock_owner(c,s,p,values,key,t);
    match reader::txn_record(p,key,start) {
        TxnCommitRecord::SingleRecord { commit_ts, write } => {
            assert(mods.len() == 0);
            assert(ghost_log::project_modifies(c,s,mods) == s) by {
                reveal(ghost_log::project_modifies);
            }
            assert(p.writes.contains_key((key,commit_ts)));
            assert(p.writes[(key,commit_ts)] == write);
            assert(write.start_ts == start);
            if write.kind == Kind::Rollback {
                assert(s.aborted.contains(t));
            } else {
                assert(s.installed.contains((t,k)));
                assert(s.commits[t] == commit_ts as int);
            }
        },
        TxnCommitRecord::None { .. } => {
            if rollback {
                missing_rollback_projection(c,s,p,key,start,missing);
                assert(ghost_log::project_modifies(c,s,mods).aborted.contains(t));
            }
        },
        TxnCommitRecord::OverlappedRollback { .. } => { assert(false); },
    }
}

pub proof fn status_closes(c: m::Config, s: m::State, p: Physical, values: Values,
    start: u64, key: u64, current: u64, caller: u64, verify: bool,
    rollback_if_not_exist: bool, mods: Seq<Modify>,
    result: Result<(TxnStatus,Option<ReleasedLock>),Error>) -> (action: m::Action)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        status_request(c,s,start,key),
        (mods,result) == decision::status_plan(p,Seq::empty(),key,start,current,caller,
            verify,rollback_if_not_exist),
    ensures m::enabled(c,s,action),
        ghost_log::project_modifies(c,s,mods) == m::apply(c,s,action),
        m::inv(c,ghost_log::project_modifies(c,s,mods)),
        status_reply(c,ghost_log::project_modifies(c,s,mods),start,key,caller,result),
        (!p.locks.contains_key(key) || p.locks[key].start_ts != start) ==>
            storage::edits(p,mods).locks == p.locks,
{
    hide(corresponds);
    hide(m::inv);
    hide(decision::rollback_plan);
    hide(decision::collapse_plan);
    hide(ghost_log::project_modifies);
    hide(storage::edits);
    hide(reader::txn_record);
    hide(storage::last_write);
    hide(decision::missing_plan);
    let t = start as int;
    let k = key as int;
    assert(start > 0 && c.dom().contains(t)) by { reveal(m::inv); }
    assert(c[t].keys.contains(k));
    assert(abort_authority(c,s,t,k));
    status_domain(c,s,p,values,key,start);
    let action = if p.locks.contains_key(key) && p.locks[key].start_ts == start {
        let l = p.locks[key];
        matching_primary_pending(c,s,p,values,start,key);
        assert(l.min_commit_ts as int <= s.lower[t]) by { reveal(corresponds); }
        assert(key == l.primary);
        if ((l.start_ts >> 18) as int + l.ttl as int) < (current >> 18) as int {
            rollback_projection(c,s,p,values,key,start,true);
            m::Action::AbortPrimary { txn: t }
        } else if l.min_commit_ts != 0 && caller != u64::MAX && caller >= l.min_commit_ts {
            let next = (caller + 1) as u64;
            let minimum = if next < current { current } else { next };
            let updated = Lock { min_commit_ts: minimum, ..l };
            let lower = if minimum as int > s.lower[t] { minimum as int } else { s.lower[t] };
            assert(mods == seq![Modify::PutLock { key, lock: updated }]);
            minimum_projection(c,s,key,l,minimum);
            assert(ghost_log::project_modifies(c,s,mods) ==
                m::apply(c,s,m::Action::PushMin { txn: t, lower }));
            m::Action::PushMin { txn: t, lower }
        } else {
            // Includes compatibility min=0, caller=MAX, and caller below min.
            assert(mods.len() == 0);
            assert(ghost_log::project_modifies(c,s,mods) == s) by {
                reveal(ghost_log::project_modifies);
            }
            m::Action::Stutter
        }
    } else {
        let action = missing_closes(c,s,p,values,key,start,if rollback_if_not_exist {
            decision::MissingLockAction::ProtectedRollback
        } else { decision::MissingLockAction::ReturnError });
        missing_status_reply(c,s,p,values,start,key,caller,rollback_if_not_exist);
        action
    };
    safety::step_safe(c,s,action);
    assert(status_reply(c,ghost_log::project_modifies(c,s,mods),start,key,caller,result));
    action
}

} // verus!
