//! Source-owned guard discharge. Preconditions describe the old representation,
//! actual local result/effects and named client obligations, never model::Next.
use vstd::prelude::*;
use crate::protocol::TiKV::{model as m, safety};
use super::storage::{Physical, Modify, Kind};
use super::types::{Mutation, MutationKind, TransactionProperties, OldValue, Error, ReleasedLock};
use super::representation::*;
use super::{prewrite, decision, reader, ghost_log};

verus! {

pub open spec fn prewrite_request(c: m::Config, s: m::State, values: Values,
    props: TransactionProperties, mutation: Mutation) -> bool {
    let t = props.start_ts as int;
    let k = mutation.key as int;
    if mutation.kind == MutationKind::CheckNotExists {
        s.snapshots.contains(t)
            && (s.lower.dom().contains(t) ==> !c[t].keys.contains(k))
    } else {
        &&& s.lower.dom().contains(t)
        &&& c[t].keys.contains(k)
        &&& c[t].primary == props.primary as int
        &&& props.min_commit_ts as int <= c[t].initial_floor
        &&& kind_matches(c,values,t,k,prewrite::mutation_lock_kind(mutation))
        &&& prewrite::has_value(mutation) ==> values[(t,k)] == Some(mutation.value)
        &&& (props.start_ts >> 18) as int + props.lock_ttl as int <= u64::MAX
    }
}

/// The command's internal empty-range optimization must prove this per-key
/// consequence. The caller-provided skip bit alone is NOT a safety premise.
pub open spec fn constraint_skip_justified(p: Physical, props: TransactionProperties,
    mutation: Mutation) -> bool {
    props.skip_constraint_check ==>
        forall|ts: u64| !p.writes.contains_key((mutation.key,ts))
}

pub open spec fn commit_authority(c: m::Config, s: m::State, t: int, k: int, ts: int) -> bool {
    &&& s.lower.dom().contains(t)
    &&& c[t].keys.contains(k)
    &&& m::owns(s,t,k) ==> if k == c[t].primary {
        s.tickets.dom().contains(t) && ts >= c[t].initial_floor
            && (ts == s.tickets[t] || ts < s.lower[t])
    } else {
        s.commit_auth.dom().contains(t) && s.commit_auth[t] == ts
    }
}

pub open spec fn abort_authority(c: m::Config, s: m::State, t: int, k: int) -> bool {
    s.lower.dom().contains(t) && c[t].keys.contains(k)
        && (k == c[t].primary || s.abort_auth.contains(t) || s.cancelled.contains(t))
}

pub proof fn project_prewrite(c: m::Config, s: m::State, values: Values,
    props: TransactionProperties, mutation: Mutation, change: super::storage::LastChange)
    requires m::config_ok(c), m::inv(c,s), prewrite_request(c,s,values,props,mutation),
        mutation.kind != MutationKind::CheckNotExists,
    ensures ghost_log::project_modifies(c,s,prewrite::fresh_mods(props,mutation,change)) ==
        m::apply(c,s,m::Action::Prewrite { txn: props.start_ts as int, key: mutation.key as int }),
{
    let t = props.start_ts as int;
    let lock = Modify::PutLock { key: mutation.key,
        lock: prewrite::fresh_lock(props,mutation,change) };
    assert(s.lower.dom().contains(t));
    assert(props.min_commit_ts as int <= s.lower[t]);
    // The raw fold consumes drop_last first: a long value precedes its lock.
    // Two edits require the empty-prefix unfolding as well.
    reveal_with_fuel(ghost_log::project_modifies,3);
    if prewrite::has_value(mutation) && !mutation.short {
        let value = Modify::PutValue { key: mutation.key, ts: props.start_ts,
            value: mutation.value };
        assert(prewrite::fresh_mods(props,mutation,change) == seq![value,lock]);
        assert(seq![value,lock].drop_last() == seq![value]);
        assert(seq![value].drop_last() == Seq::<Modify>::empty());
        assert(ghost_log::project_modifies(c,s,seq![value]) == s);
    } else {
        assert(prewrite::fresh_mods(props,mutation,change) == seq![lock]);
        assert(seq![lock].drop_last() == Seq::<Modify>::empty());
    }
    assert(ghost_log::project_modify(c,s,lock) ==
        m::apply(c,s,m::Action::Prewrite { txn: t, key: mutation.key as int }));
}

/// A fresh preparation derives its conflict and rollback fences from the MAX
/// snapshot seek. An aborted secondary retry may coexist with retained rollback
/// HISTORY, but a primary's physical fence still prevents resurrection.
pub proof fn prewrite_closes(c: m::Config, s: m::State, p: Physical, values: Values,
    props: TransactionProperties, mutation: Mutation, mods: Seq<Modify>,
    result: Result<(u64,OldValue),Error>) -> (action: m::Action)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        prewrite_request(c,s,values,props,mutation), constraint_skip_justified(p,props,mutation),
        match result {
            Err(_) => mods.len() == 0,
            Ok((minimum,value)) => minimum == 0 && prewrite::success_effect(
                p,Seq::empty(),mods,props,mutation,value),
        },
    ensures m::enabled(c,s,action),
        ghost_log::project_modifies(c,s,mods) == m::apply(c,s,action),
        m::inv(c,ghost_log::project_modifies(c,s,mods)),
{
    let action = if mods.len() == 0 {
        m::Action::Stutter
    } else {
        let t = props.start_ts as int;
        let k = mutation.key as int;
        assert(result.is_ok());
        assert(!p.locks.contains_key(mutation.key));
        assert(mutation.kind != MutationKind::CheckNotExists);
        if props.skip_constraint_check {
            assert(prewrite::versions_conflict_free(p,mutation.key,props.start_ts));
        }
        assert(!s.locks.dom().contains(k));
        assert forall|u: int| s.installed.contains((u,k)) implies s.commits[u] < t by {
            installed_record(c,s,p,values,u,mutation.key);
            assert((s.commits[u] as u64) <= props.start_ts);
            assert(s.lower.dom().contains(t));
            assert(s.tickets.dom().contains(u));
            assert(s.tickets[u] != t);
            assert(s.commits[u] != t);
        }
        if s.installed.contains((t,k)) {
            assert(s.commits[t] < t);
            assert(false);
        }
        if s.rollback.contains((t,k)) && k == c[t].primary {
            assert(s.aborted.contains(t));
            assert(primary_fence(c,p,t));
            let ts = choose|ts: u64| #[trigger] p.writes.contains_key((c[t].primary as u64,ts))
                && ((ts as int) > t || ((ts as int) == t
                    && p.writes[(c[t].primary as u64,ts)].kind == Kind::Rollback));
            assert(c[t].primary as u64 == mutation.key);
            assert(ts <= props.start_ts);
            assert(ts == props.start_ts);
            assert(p.writes[(mutation.key,props.start_ts)].kind != Kind::Rollback);
            assert(false);
        }
        let change = prewrite::preparation_change(p,props,mutation.key);
        assert(mods == prewrite::fresh_mods(props,mutation,change));
        project_prewrite(c,s,values,props,mutation,change);
        m::Action::Prewrite { txn: t, key: k }
    };
    safety::step_safe(c,s,action);
    action
}

/// Projection of the source append order, independent of the guard proof.
/// In particular, the primary's decision is recorded before its lock is removed.
proof fn project_commit(c: m::Config, s: m::State, lock: super::storage::Lock,
    start: u64, key: u64, timestamp: u64)
    requires c.dom().contains(start as int), lock.kind != Kind::Rollback,
        key as int == c[start as int].primary ==> timestamp as int == s.tickets[start as int],
    ensures ghost_log::project_modifies(c,s,seq![
        Modify::PutWrite { key, ts: timestamp, write: decision::commit_write(lock,start) },
        Modify::DeleteLock { key }]) == m::apply(c,s,
            if key as int == c[start as int].primary {
                m::Action::CommitPrimary { txn: start as int }
            } else { m::Action::ResolveCommit { txn: start as int, key: key as int } }),
{
    let put = Modify::PutWrite { key, ts: timestamp, write: decision::commit_write(lock,start) };
    let unlock = Modify::DeleteLock { key };
    reveal_with_fuel(ghost_log::project_modifies,3);
    assert(seq![put,unlock].drop_last() == seq![put]);
    assert(seq![put].drop_last() == Seq::<Modify>::empty());
    assert(ghost_log::project_modifies(c,s,seq![put,unlock]) ==
        ghost_log::project_modify(c,ghost_log::project_modify(c,s,put),unlock));
}

/// Source Commit's only accepted write branch must have a matching lock and
/// pass the LOCAL min check. The client floor/ticket contract supplies exactly
/// what that local check cannot establish about other participants.
pub proof fn commit_closes(c: m::Config, s: m::State, p: Physical, values: Values,
    start: u64, key: u64, timestamp: u64, mods: Seq<Modify>,
    result: Result<Option<ReleasedLock>,Error>) -> (action: m::Action)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        commit_authority(c,s,start as int,key as int,timestamp as int),
        (mods,result) == decision::commit_plan(p,Seq::empty(),start,key,timestamp),
    ensures m::enabled(c,s,action),
        ghost_log::project_modifies(c,s,mods) == m::apply(c,s,action),
        m::inv(c,ghost_log::project_modifies(c,s,mods)),
{
    let t = start as int;
    let k = key as int;
    let action = if mods.len() == 0 {
        m::Action::Stutter
    } else {
        assert(p.locks.contains_key(key));
        let lock = p.locks[key];
        assert(lock.start_ts == start);
        assert(timestamp >= lock.min_commit_ts);
        lock_owner(c,s,p,values,key,t);
        assert(m::owns(s,t,k));
        assert(lock.kind != Kind::Rollback);
        let action = if k == c[t].primary {
            assert(!s.installed.contains((t,k)));
            assert(!s.commits.dom().contains(t));
            assert(!s.aborted.contains(t));
            assert((timestamp as int) >= s.lower[t]);
            assert(timestamp as int == s.tickets[t]);
            m::Action::CommitPrimary { txn: t }
        } else {
            assert(s.commit_auth[t] == s.commits[t]);
            m::Action::ResolveCommit { txn: t, key: k }
        };
        assert(mods == seq![Modify::PutWrite { key, ts: timestamp,
            write: decision::commit_write(lock,start) },Modify::DeleteLock { key }]);
        project_commit(c,s,lock,start,key,timestamp);
        assert(ghost_log::project_modifies(c,s,mods) == m::apply(c,s,action));
        action
    };
    safety::step_safe(c,s,action);
    action
}

/// Timestamp uniqueness excludes the async-style CF_WRITE collision at another
/// transaction's start in the admitted all-classic history. No special-case key
/// or trace is used, and the runtime overlap helpers remain intact.
pub proof fn no_overlapping_commit(c: m::Config, s: m::State, p: Physical,
    values: Values, start: u64, key: u64)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        s.lower.dom().contains(start as int),
    ensures p.writes.contains_key((key,start)) ==> p.writes[(key,start)].kind == Kind::Rollback
        && p.writes[(key,start)].start_ts == start,
{
    if p.writes.contains_key((key,start)) {
        let w = p.writes[(key,start)];
        if w.kind != Kind::Rollback {
            let t = w.start_ts as int;
            assert(s.commits.dom().contains(t));
            assert(s.tickets.dom().contains(t));
            assert(s.tickets[t] == start as int);
            assert(s.tickets[t] != start as int);
        }
    }
}

pub proof fn record_not_overlapped(c: m::Config, s: m::State, p: Physical,
    values: Values, start: u64, key: u64)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        s.lower.dom().contains(start as int), start > 0,
    ensures match reader::txn_record(p,key,start) {
        super::types::TxnCommitRecord::None { overlapped_write } => overlapped_write.is_none(),
        super::types::TxnCommitRecord::OverlappedRollback { .. } => false,
        _ => true,
    },
{
    no_overlapping_commit(c,s,p,values,start,key);
    reader::txn_record_observation(p,key,start);
}

pub proof fn matching_lock_has_no_record(c: m::Config, s: m::State, p: Physical,
    values: Values, start: u64, key: u64)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        p.locks.contains_key(key), p.locks[key].start_ts == start,
    ensures reader::txn_record(p,key,start) ==
        (super::types::TxnCommitRecord::None { overlapped_write: None }),
{
    assert(start > 0);
    record_not_overlapped(c,s,p,values,start,key);
    reader::txn_record_observation(p,key,start);
}

} // verus!
