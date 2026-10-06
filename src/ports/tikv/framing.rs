//! Snapshot/latch footprint lemmas. Disjoint regional changes need not freeze the
//! entire store: source observations depend only on the addressed key's three CFs.
//! Framing preserves raw source observations, including fences and overlapping
//! rollback records. Prewrite proofs factor constraint/assertion/value/metadata
//! reads; cleanup proofs factor snapshot collapse and prefix-preserving appends.
//! Neither proof requires the abstract transaction to be enabled.
use vstd::prelude::*;
use super::storage::{self, Physical, Modify, Kind, LastChange};
use super::{reader, prewrite, decision};
use super::types::*;

verus! {

pub open spec fn same_key(p: Physical, q: Physical, key: u64) -> bool {
    &&& p.locks.contains_key(key) == q.locks.contains_key(key)
    &&& p.locks.contains_key(key) ==> p.locks[key] == q.locks[key]
    &&& forall|ts: u64|
        #![trigger p.writes.contains_key((key,ts))]
        #![trigger q.writes.contains_key((key,ts))]
        p.writes.contains_key((key,ts)) == q.writes.contains_key((key,ts))
        && (p.writes.contains_key((key,ts)) ==> p.writes[(key,ts)] == q.writes[(key,ts)])
    &&& forall|ts: u64|
        #![trigger p.data.contains_key((key,ts))]
        #![trigger q.data.contains_key((key,ts))]
        p.data.contains_key((key,ts)) == q.data.contains_key((key,ts))
        && (p.data.contains_key((key,ts)) ==> p.data[(key,ts)] == q.data[(key,ts)])
}

pub open spec fn modification_key(m: Modify) -> u64 {
    match m {
        Modify::PutLock { key, .. } | Modify::DeleteLock { key }
        | Modify::PutWrite { key, .. } | Modify::DeleteWrite { key, .. }
        | Modify::PutValue { key, .. } | Modify::DeleteValue { key, .. } => key,
    }
}

pub open spec fn untouched(mods: Seq<Modify>, key: u64) -> bool {
    forall|i: int| 0 <= i < mods.len() ==> modification_key(mods[i]) != key
}

// Frame each CF separately: map equality outside the addressed key is neither
// needed nor true when a disjoint modification changes the regional snapshot.
proof fn disjoint_edit(p: Physical, m: Modify, key: u64)
    requires modification_key(m) != key,
    ensures same_key(p,storage::edit(p,m),key),
{
    let q = storage::edit(p,m);
    match m {
        Modify::PutLock { key: k, .. } | Modify::DeleteLock { key: k } => {
            assert(k != key);
            assert(p.writes == q.writes);
            assert(p.data == q.data);
        },
        Modify::PutWrite { key: k, ts: t, .. } | Modify::DeleteWrite { key: k, ts: t } => {
            assert forall|ts: u64|
                #![trigger p.writes.contains_key((key,ts))]
                #![trigger q.writes.contains_key((key,ts))]
                p.writes.contains_key((key,ts)) == q.writes.contains_key((key,ts))
                && (p.writes.contains_key((key,ts)) ==> p.writes[(key,ts)] == q.writes[(key,ts)]) by {
                assert((key,ts) != (k,t));
            }
        },
        Modify::PutValue { key: k, ts: t, .. } | Modify::DeleteValue { key: k, ts: t } => {
            assert forall|ts: u64|
                #![trigger p.data.contains_key((key,ts))]
                #![trigger q.data.contains_key((key,ts))]
                p.data.contains_key((key,ts)) == q.data.contains_key((key,ts))
                && (p.data.contains_key((key,ts)) ==> p.data[(key,ts)] == q.data[(key,ts)]) by {
                assert((key,ts) != (k,t));
            }
        },
    }
}

pub proof fn disjoint_edits(p: Physical, mods: Seq<Modify>, key: u64)
    requires untouched(mods,key),
    ensures same_key(p,storage::edits(p,mods),key), storage::pending_lock(mods,key).is_none(),
    decreases mods.len(),
{
    if mods.len() > 0 {
        assert forall|i: int| 0 <= i < mods.drop_last().len()
            implies modification_key(mods.drop_last()[i]) != key by {
            assert(mods.drop_last()[i] == mods[i]);
        }
        disjoint_edits(p,mods.drop_last(),key);
        assert(modification_key(mods.last()) != key);
        let middle = storage::edits(p,mods.drop_last());
        disjoint_edit(middle,mods.last(),key);
        let out = storage::edit(middle,mods.last());
        assert forall|ts: u64|
            #![trigger p.writes.contains_key((key,ts))]
            #![trigger out.writes.contains_key((key,ts))]
            p.writes.contains_key((key,ts)) == out.writes.contains_key((key,ts))
            && (p.writes.contains_key((key,ts)) ==> p.writes[(key,ts)] == out.writes[(key,ts)]) by {
            assert(p.writes.contains_key((key,ts)) == middle.writes.contains_key((key,ts)));
            assert(middle.writes.contains_key((key,ts)) == out.writes.contains_key((key,ts)));
            if p.writes.contains_key((key,ts)) {
                assert(p.writes[(key,ts)] == middle.writes[(key,ts)]);
                assert(middle.writes[(key,ts)] == out.writes[(key,ts)]);
            }
        }
        assert forall|ts: u64|
            #![trigger p.data.contains_key((key,ts))]
            #![trigger out.data.contains_key((key,ts))]
            p.data.contains_key((key,ts)) == out.data.contains_key((key,ts))
            && (p.data.contains_key((key,ts)) ==> p.data[(key,ts)] == out.data[(key,ts)]) by {
            assert(p.data.contains_key((key,ts)) == middle.data.contains_key((key,ts)));
            assert(middle.data.contains_key((key,ts)) == out.data.contains_key((key,ts)));
            if p.data.contains_key((key,ts)) {
                assert(p.data[(key,ts)] == middle.data[(key,ts)]);
                assert(middle.data[(key,ts)] == out.data[(key,ts)]);
            }
        }
        match mods.last() {
            Modify::PutLock { key: k, .. } | Modify::DeleteLock { key: k } => {
                assert(k != key);
            },
            _ => {},
        }
        assert(storage::pending_lock(mods,key) == storage::pending_lock(mods.drop_last(),key));
        assert(storage::edits(p,mods) == out);
    } else {
        assert(storage::edits(p,mods) == p);
        assert(storage::pending_lock(mods,key).is_none());
    }
}

pub proof fn last_write_frame(p: Physical, q: Physical, key: u64, bound: u64)
    requires same_key(p,q,key),
    ensures storage::last_write(p,key,bound) == storage::last_write(q,key,bound),
{
    hide(storage::last_write);
    reader::last_write_observation(p,key,bound);
    reader::last_write_observation(q,key,bound);
    match (storage::last_write(p,key,bound),storage::last_write(q,key,bound)) {
        (Some((a,_)),Some((b,_))) => { assert(a <= b && b <= a); },
        (Some((a,_)),None) => { assert(q.writes.contains_key((key,a))); },
        (None,Some((b,_))) => { assert(p.writes.contains_key((key,b))); },
        _ => {},
    }
}

pub proof fn txn_scan_frame(p: Physical, q: Physical, key: u64, start: u64,
    bound: u64, fence: u64)
    requires same_key(p,q,key),
    ensures reader::txn_scan(p,key,start,bound,fence) == reader::txn_scan(q,key,start,bound,fence),
    decreases bound,
{
    hide(storage::last_write);
    hide(reader::txn_scan);
    reveal_with_fuel(reader::txn_scan,1);
    last_write_frame(p,q,key,bound);
    if let Some((c,w)) = storage::last_write(p,key,bound) {
        if w.start_ts != start && c != start && c >= start && c > 0 && c <= bound {
            txn_scan_frame(p,q,key,start,(c-1) as u64,if reader::is_data(w) { c } else { fence });
        }
    }
}

pub proof fn data_frame(p: Physical, q: Physical, key: u64, bound: u64, limit: u64)
    requires same_key(p,q,key),
    ensures reader::data_record(p,key,bound,limit) == reader::data_record(q,key,bound,limit),
        reader::data_nexts(p,key,bound,limit) == reader::data_nexts(q,key,bound,limit),
    decreases bound,
{
    hide(storage::last_write);
    hide(reader::data_record);
    hide(reader::data_nexts);
    reveal_with_fuel(reader::data_record,1);
    reveal_with_fuel(reader::data_nexts,1);
    last_write_frame(p,q,key,bound);
    if let Some((c,w)) = storage::last_write(p,key,bound) {
        if reader::fence_ok(w,limit) && !reader::is_data(w) {
            match w.last_change {
                LastChange::NotExist => {},
                LastChange::Exist { ts, estimated } if estimated >= reader::SEEK_BOUND => {
                    assert(p.writes.contains_key((key,ts)) == q.writes.contains_key((key,ts)));
                },
                _ => if c > 0 && c <= bound { data_frame(p,q,key,(c-1) as u64,limit); },
            }
        }
    }
}

pub proof fn all_data_frame(p: Physical, q: Physical, key: u64)
    requires same_key(p,q,key),
    ensures forall|bound: u64, limit: u64|
        reader::data_record(p,key,bound,limit) == reader::data_record(q,key,bound,limit)
        && reader::data_nexts(p,key,bound,limit) == reader::data_nexts(q,key,bound,limit),
{
    assert forall|bound: u64, limit: u64|
        reader::data_record(p,key,bound,limit) == reader::data_record(q,key,bound,limit)
        && reader::data_nexts(p,key,bound,limit) == reader::data_nexts(q,key,bound,limit) by {
        data_frame(p,q,key,bound,limit);
    }
}

// Transfer the universal seek bounds in both directions, independently of the
// constraint reader's remaining branches.
proof fn latest_observation_frame(p: Physical, q: Physical, key: u64,
    prev: Option<(storage::Write,u64)>)
    requires same_key(p,q,key),
    ensures prewrite::latest_observation(p,key,prev)
        == prewrite::latest_observation(q,key,prev),
{
    match prev {
        None => {
            if prewrite::latest_observation(p,key,prev) {
                assert forall|ts: u64| !q.writes.contains_key((key,ts)) by {
                    assert(!p.writes.contains_key((key,ts)));
                }
            }
            if prewrite::latest_observation(q,key,prev) {
                assert forall|ts: u64| !p.writes.contains_key((key,ts)) by {
                    assert(!q.writes.contains_key((key,ts)));
                }
            }
        },
        Some((w,ts)) => {
            assert(p.writes.contains_key((key,ts)) == q.writes.contains_key((key,ts)));
            if prewrite::latest_observation(p,key,prev) {
                assert forall|other: u64| q.writes.contains_key((key,other))
                    implies other <= ts by {
                    assert(p.writes.contains_key((key,other)));
                }
            }
            if prewrite::latest_observation(q,key,prev) {
                assert forall|other: u64| p.writes.contains_key((key,other))
                    implies other <= ts by {
                    assert(q.writes.contains_key((key,other)));
                }
            }
        },
    }
}

proof fn constraint_frame(p: Physical, q: Physical, props: TransactionProperties,
    m: Mutation, prev: Option<(storage::Write,u64)>)
    requires same_key(p,q,m.key),
    ensures prewrite::observed_constraint(p,props,m,prev)
        == prewrite::observed_constraint(q,props,m,prev),
{
    latest_observation_frame(p,q,m.key,prev);
    if let Some((w,ts)) = prev {
        if ts > 0 { data_frame(p,q,m.key,(ts-1) as u64,props.start_ts); }
        assert(prewrite::constraint_holds(p,
            matches!(m.kind,MutationKind::Insert | MutationKind::CheckNotExists),w,ts,m.key,props.start_ts)
            == prewrite::constraint_holds(q,
            matches!(m.kind,MutationKind::Insert | MutationKind::CheckNotExists),w,ts,m.key,props.start_ts));
    }
}

proof fn assertion_reload_frame(p: Physical, q: Physical, props: TransactionProperties,
    m: Mutation, prev: Option<(storage::Write,u64)>, loaded: bool)
    requires same_key(p,q,m.key),
    ensures prewrite::assertion_reload(p,props,m,prev,loaded)
        == prewrite::assertion_reload(q,props,m,prev,loaded),
        prewrite::assertion_holds(p,props,m,prev,loaded)
        == prewrite::assertion_holds(q,props,m,prev,loaded),
{
    all_data_frame(p,q,m.key);
    assert(prewrite::assertion_reload(p,props,m,prev,loaded)
        == prewrite::assertion_reload(q,props,m,prev,loaded));
}

proof fn old_value_frame(p: Physical, q: Physical, props: TransactionProperties,
    m: Mutation, prev: Option<(storage::Write,u64)>)
    requires same_key(p,q,m.key),
    ensures prewrite::fresh_old_value(p,props,m,prev) == prewrite::fresh_old_value(q,props,m,prev),
{
    hide(prewrite::assertion_reload);
    assertion_reload_frame(p,q,props,m,prev,true);
    data_frame(p,q,m.key,props.start_ts,props.start_ts);
    let reload = prewrite::assertion_reload(p,props,m,prev,true);
    let observed = if reload.1 { reload.0 } else { prev };
    let previous = match observed { Some((w,_)) => Some(w), None => None };
    assert(reader::old_value_result(p,m.key,props.start_ts,true,previous)
        == reader::old_value_result(q,m.key,props.start_ts,true,previous));
}

proof fn success_observation_frame(p: Physical, q: Physical, props: TransactionProperties,
    m: Mutation, prev: Option<(storage::Write,u64)>, value: OldValue)
    requires same_key(p,q,m.key),
    ensures prewrite::success_observation(p,props,m,prev,value)
        == prewrite::success_observation(q,props,m,prev,value),
{
    hide(prewrite::observed_constraint);
    hide(prewrite::assertion_holds);
    hide(prewrite::fresh_old_value);
    constraint_frame(p,q,props,m,prev);
    assertion_reload_frame(p,q,props,m,prev,!props.skip_constraint_check);
    old_value_frame(p,q,props,m,prev);
}

proof fn preparation_change_frame(p: Physical, q: Physical, props: TransactionProperties, key: u64)
    requires same_key(p,q,key),
    ensures prewrite::preparation_change(p,props,key) == prewrite::preparation_change(q,props,key),
{
    hide(storage::last_write);
    hide(reader::data_record);
    hide(reader::data_nexts);
    hide(reader::next_change_result);
    last_write_frame(p,q,key,u64::MAX);
    if let Some((commit,w)) = storage::last_write(p,key,u64::MAX) {
        data_frame(p,q,key,commit,props.start_ts);
        assert(reader::next_change_result(p,key,w,props.start_ts,commit)
            == reader::next_change_result(q,key,w,props.start_ts,commit)) by {
            reveal(reader::next_change_result);
        }
    }
    assert(prewrite::checked_change(p,props,key) == prewrite::checked_change(q,props,key));
}

proof fn versions_conflict_frame(p: Physical, q: Physical, key: u64, start: u64)
    requires same_key(p,q,key),
    ensures prewrite::versions_conflict_free(p,key,start)
        == prewrite::versions_conflict_free(q,key,start),
{
    assert(p.writes.contains_key((key,start)) == q.writes.contains_key((key,start)));
    if prewrite::versions_conflict_free(p,key,start) {
        assert forall|ts: u64| q.writes.contains_key((key,ts)) implies ts <= start by {
            assert(p.writes.contains_key((key,ts)));
        }
    }
    if prewrite::versions_conflict_free(q,key,start) {
        assert forall|ts: u64| p.writes.contains_key((key,ts)) implies ts <= start by {
            assert(q.writes.contains_key((key,ts)));
        }
    }
}

pub proof fn prewrite_frame(p: Physical, q: Physical, props: TransactionProperties,
    mutation: Mutation, before: Seq<Modify>, after: Seq<Modify>, value: OldValue)
    requires same_key(p,q,mutation.key), prewrite::success_effect(p,before,after,props,mutation,value),
    ensures prewrite::success_effect(q,before,after,props,mutation,value),
        prewrite::preparation_change(p,props,mutation.key) == prewrite::preparation_change(q,props,mutation.key),
        prewrite::versions_conflict_free(p,mutation.key,props.start_ts)
            == prewrite::versions_conflict_free(q,mutation.key,props.start_ts),
{
    // Keep the existential source observations opaque here; their reader
    // branches are discharged separately, without any model-enabled premise.
    hide(prewrite::success_observation);
    hide(prewrite::observed_constraint);
    hide(prewrite::preparation_change);
    preparation_change_frame(p,q,props,mutation.key);
    versions_conflict_frame(p,q,mutation.key,props.start_ts);
    if !p.locks.contains_key(mutation.key) {
        if !props.skip_constraint_check {
            let prev = choose|prev: Option<(storage::Write,u64)>|
                prewrite::observed_constraint(p,props,mutation,prev);
            constraint_frame(p,q,props,mutation,prev);
            assert(prewrite::observed_constraint(q,props,mutation,prev));
        }
        let prev = choose|prev: Option<(storage::Write,u64)>|
            prewrite::success_observation(p,props,mutation,prev,value);
        success_observation_frame(p,q,props,mutation,prev,value);
        assert(prewrite::success_observation(q,props,mutation,prev,value));
    }
}

pub proof fn commit_frame(p: Physical, q: Physical, prefix: Seq<Modify>, key: u64,
    start: u64, timestamp: u64)
    requires same_key(p,q,key), untouched(prefix,key),
    ensures decision::commit_plan(p,prefix,start,key,timestamp) == {
        let one = decision::commit_plan(q,Seq::empty(),start,key,timestamp);
        (prefix + one.0,one.1)
    },
{
    disjoint_edits(p,prefix,key);
    txn_scan_frame(p,q,key,start,u64::MAX,0);
}

proof fn push_prefix(prefix: Seq<Modify>, suffix: Seq<Modify>, m: Modify)
    ensures (prefix + suffix).push(m) == prefix + suffix.push(m),
{
    assert((prefix + suffix).push(m) =~= prefix + suffix.push(m));
}

proof fn collapse_frame(p: Physical, q: Physical, prefix: Seq<Modify>,
    suffix: Seq<Modify>, key: u64, start: u64)
    requires same_key(p,q,key),
    ensures decision::collapse_plan(p,prefix+suffix,key,start)
        == prefix + decision::collapse_plan(q,suffix,key,start),
{
    hide(storage::last_write);
    last_write_frame(p,q,key,start);
    if let Some((ts,w)) = storage::last_write(p,key,start) {
        if w.kind == Kind::Rollback && !w.protected {
            push_prefix(prefix,suffix,Modify::DeleteWrite { key, ts });
        }
    }
}

proof fn append_rollback_prefix(prefix: Seq<Modify>, suffix: Seq<Modify>,
    key: u64, start: u64, protected: bool, overlap: Option<OverlappedWrite>)
    ensures decision::append_rollback(prefix+suffix,key,start,protected,overlap)
        == prefix + decision::append_rollback(suffix,key,start,protected,overlap),
{
    match decision::rollback_write(start,protected,overlap) {
        Some(write) => push_prefix(prefix,suffix,Modify::PutWrite { key, ts: start, write }),
        None => {},
    }
}

proof fn rollback_frame(p: Physical, q: Physical, prefix: Seq<Modify>, key: u64,
    start: u64, lock: storage::Lock, collapse: bool)
    requires same_key(p,q,key),
    ensures decision::rollback_plan(p,prefix,key,start,lock,collapse)
        == prefix + decision::rollback_plan(q,Seq::empty(),key,start,lock,collapse),
{
    hide(storage::last_write);
    hide(reader::txn_scan);
    hide(decision::append_rollback);
    hide(decision::collapse_plan);
    txn_scan_frame(p,q,key,start,u64::MAX,0);
    assert(reader::txn_record(p,key,start) == reader::txn_record(q,key,start));
    assert(prefix + Seq::<Modify>::empty() == prefix);
    match reader::txn_record(p,key,start) {
        TxnCommitRecord::None { overlapped_write } => {
            let empty = Seq::<Modify>::empty();
            let data = if lock.kind == Kind::Put && lock.short_value.is_none() {
                push_prefix(prefix,empty,Modify::DeleteValue { key, ts: lock.start_ts });
                empty.push(Modify::DeleteValue { key, ts: lock.start_ts })
            } else { empty };
            append_rollback_prefix(prefix,data,key,start,key == lock.primary,overlapped_write);
            let written = decision::append_rollback(data,key,start,key == lock.primary,overlapped_write);
            if collapse { collapse_frame(p,q,prefix,written,key,start); }
            let before_unlock = if collapse {
                decision::collapse_plan(q,written,key,start)
            } else { written };
            push_prefix(prefix,before_unlock,Modify::DeleteLock { key });
        },
        _ => { push_prefix(prefix,Seq::empty(),Modify::DeleteLock { key }); },
    }
}

proof fn missing_frame(p: Physical, q: Physical, prefix: Seq<Modify>, key: u64,
    start: u64, action: decision::MissingLockAction)
    requires same_key(p,q,key),
    ensures decision::missing_plan(p,prefix,key,start,action) == {
        let one = decision::missing_plan(q,Seq::empty(),key,start,action);
        (prefix + one.0,one.1)
    },
{
    hide(storage::last_write);
    hide(reader::txn_scan);
    hide(decision::append_rollback);
    hide(decision::collapse_plan);
    txn_scan_frame(p,q,key,start,u64::MAX,0);
    assert(reader::txn_record(p,key,start) == reader::txn_record(q,key,start));
    assert(prefix + Seq::<Modify>::empty() == prefix);
    match reader::txn_record(p,key,start) {
        TxnCommitRecord::None { overlapped_write } => {
            if action != decision::MissingLockAction::ReturnError {
                if action == decision::MissingLockAction::Rollback {
                    collapse_frame(p,q,prefix,Seq::empty(),key,start);
                }
                let before = if action == decision::MissingLockAction::Rollback {
                    decision::collapse_plan(q,Seq::empty(),key,start)
                } else { Seq::empty() };
                append_rollback_prefix(prefix,before,key,start,
                    action == decision::MissingLockAction::ProtectedRollback,overlapped_write);
            }
        },
        TxnCommitRecord::SingleRecord { .. } => {},
        TxnCommitRecord::OverlappedRollback { .. } => {},
    }
}

pub proof fn cleanup_frame(p: Physical, q: Physical, prefix: Seq<Modify>, key: u64,
    start: u64, current: u64, protect: bool)
    requires same_key(p,q,key), untouched(prefix,key),
    ensures decision::cleanup_plan(p,prefix,key,start,current,protect) == {
        let one = decision::cleanup_plan(q,Seq::empty(),key,start,current,protect);
        (prefix + one.0,one.1)
    },
{
    // Isolate sequence algebra from the outer TTL/effective-lock dispatch.
    hide(decision::rollback_plan);
    hide(decision::missing_plan);
    disjoint_edits(p,prefix,key);
    assert(storage::pending_lock(Seq::empty(),key).is_none());
    assert(decision::effective_lock(p,prefix,key)
        == decision::effective_lock(q,Seq::empty(),key));
    assert(prefix + Seq::<Modify>::empty() == prefix);
    match decision::effective_lock(p,prefix,key) {
        Some(l) if l.start_ts == start => {
            if current == 0 || ((l.start_ts >> 18) as int + l.ttl as int) < ((current >> 18) as int) {
                rollback_frame(p,q,prefix,key,start,l,!protect);
            }
        },
        _ => {
            missing_frame(p,q,prefix,key,start,if protect {
                decision::MissingLockAction::ProtectedRollback
            } else { decision::MissingLockAction::Rollback });
        },
    }
}

pub proof fn edits_concat(p: Physical, a: Seq<Modify>, b: Seq<Modify>)
    ensures storage::edits(p,a+b) == storage::edits(storage::edits(p,a),b),
    decreases b.len(),
{
    if b.len() > 0 {
        assert((a+b).drop_last() =~= a+b.drop_last());
        edits_concat(p,a,b.drop_last());
    }
}

pub proof fn physical_commute(p: Physical, a: Modify, b: Modify)
    requires modification_key(a) != modification_key(b),
    ensures storage::edit(storage::edit(p,a),b) == storage::edit(storage::edit(p,b),a),
{
    let ab = storage::edit(storage::edit(p,a),b);
    let ba = storage::edit(storage::edit(p,b),a);
    assert(ab.locks =~= ba.locks);
    assert(ab.writes =~= ba.writes);
    assert(ab.data =~= ba.data);
}

} // verus!
