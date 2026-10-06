//! Pinned TiKV decoded snapshot readers: reader.rs 565-653, 921-968;
//! actions/common.rs 11-60; point_getter.rs 187-479; lock.rs 363-421.
//! Store is the elementary decoded engine boundary, not a protocol oracle.
//! Payload identity zero denotes the empty byte string only for omit_value.
use vstd::prelude::*;
use super::storage::{Store, Physical, Write, Lock, Kind, LastChange, last_write};
use super::types::{TxnCommitRecord, OverlappedWrite, OldValue, ValueEntry, Error};

verus! {

pub const SEEK_BOUND: u64 = 8;

pub open spec fn is_data(w: Write) -> bool {
    w.kind == Kind::Put || w.kind == Kind::Delete
}

pub open spec fn records_ok(p: Physical) -> bool {
    &&& forall|k: u64, c: u64| p.writes.contains_key((k,c)) ==> {
        let w = p.writes[(k,c)];
        &&& c > 0
        &&& w.start_ts > 0
        &&& if w.kind == Kind::Rollback { c == w.start_ts } else { c > w.start_ts }
    }
    &&& forall|k: u64| p.locks.contains_key(k) ==> {
        p.locks[k].start_ts > 0 && p.locks[k].kind != Kind::Rollback
    }
}

pub open spec fn no_data_between(p: Physical, key: u64, lower: u64, upper: u64) -> bool {
    forall|c: u64| lower < c && c <= upper && p.writes.contains_key((key,c))
        ==> !is_data(p.writes[(key,c)])
}

/// Absence can be represented by a later tombstone or an invalidated Put,
/// not only by an empty write CF (LastChange::NotExist includes Delete).
pub open spec fn no_remaining_value(p: Physical, key: u64, bound: u64) -> bool {
    forall|c: u64| c <= bound && p.writes.contains_key((key,c))
        && p.writes[(key,c)].kind == Kind::Put ==> {
        !fence_ok(p.writes[(key,c)],bound)
        || exists|d: u64| c < d && d <= bound && p.writes.contains_key((key,d))
            && is_data(p.writes[(key,d)])
    }
}

/// Physical shortcut integrity, separate from timestamp shape and all model
/// invariants. A collected shortcut target is permitted, but must not hide a
/// surviving older data version. Fences remain observable in the scan below.
pub open spec fn metadata_ok(p: Physical) -> bool {
    forall|k: u64, c: u64| p.writes.contains_key((k,c)) ==> {
        let w = p.writes[(k,c)];
        is_data(w) || match w.last_change {
            LastChange::Unknown => true,
            LastChange::NotExist => no_remaining_value(p,k,c),
            LastChange::Exist { ts, estimated } => {
                &&& 0 < ts < c
                &&& 0 < estimated < c
                &&& no_data_between(p,k,ts,c)
                &&& if p.writes.contains_key((k,ts)) {
                    is_data(p.writes[(k,ts)])
                } else { no_remaining_value(p,k,c) }
            },
        }
    }
}

pub open spec fn seek_matches(p: Physical, key: u64, bound: u64,
    r: Option<(u64,Write)>) -> bool {
    match r {
        None => forall|c: u64| c <= bound ==> !p.writes.contains_key((key,c)),
        Some((c,w)) => {
            &&& c <= bound
            &&& p.writes.contains_key((key,c))
            &&& p.writes[(key,c)] == w
            &&& forall|d: u64| p.writes.contains_key((key,d)) && d <= bound ==> d <= c
        },
    }
}

proof fn bounded_write_maximum(p: Physical, key: u64, bound: u64)
    requires exists|c: u64| c <= bound && p.writes.contains_key((key,c)),
    ensures exists|c: u64| c <= bound && p.writes.contains_key((key,c))
        && forall|d: u64| d <= bound && p.writes.contains_key((key,d)) ==> d <= c,
    decreases bound,
{
    if p.writes.contains_key((key,bound)) {
        assert(bound <= bound && p.writes.contains_key((key,bound))
            && forall|d: u64| d <= bound && p.writes.contains_key((key,d)) ==> d <= bound);
    } else {
        let witness = choose|c: u64| c <= bound && p.writes.contains_key((key,c));
        assert(witness < bound);
        assert(bound > 0);
        let lower = (bound - 1) as u64;
        assert(witness <= lower && p.writes.contains_key((key,witness)));
        bounded_write_maximum(p,key,lower);
        let maximum = choose|c: u64| c <= lower && p.writes.contains_key((key,c))
            && forall|d: u64| d <= lower && p.writes.contains_key((key,d)) ==> d <= c;
        assert forall|d: u64| d <= bound && p.writes.contains_key((key,d))
            implies d <= maximum by {
            assert(d != bound);
            assert(d <= lower);
        }
        assert(maximum <= bound && p.writes.contains_key((key,maximum))
            && forall|d: u64| d <= bound && p.writes.contains_key((key,d)) ==> d <= maximum);
    }
}

/// Mathematical finite-domain fact, not an additional engine assumption.
pub proof fn last_write_observation(p: Physical, key: u64, bound: u64)
    ensures seek_matches(p,key,bound,last_write(p,key,bound)),
{
    if exists|c: u64| c <= bound && p.writes.contains_key((key,c)) {
        bounded_write_maximum(p,key,bound);
    }
}

fn seek(store: &Store, key: u64, bound: u64) -> (out: Option<(u64,Write)>)
    ensures out == last_write(store.view(),key,bound),
        seek_matches(store.view(),key,bound,out),
{
    let out = store.seek_write(key,bound);
    out
}

pub open spec fn fence_ok(w: Write, limit: u64) -> bool {
    match w.gc_fence { None => true, Some(f) => f == 0 || limit < f }
}

pub fn check_gc_fence(w: Write, limit: u64) -> (out: bool)
    ensures out == fence_ok(w,limit),
{
    match w.gc_fence { None => true, Some(f) => f == 0 || limit < f }
}

/// Exact source record scan, including start-match BEFORE overlap and before
/// the below-start stop. The fence is the nearest later Put/Delete encountered.
pub open spec fn txn_scan(p: Physical, key: u64, start: u64, bound: u64,
    fence: u64) -> TxnCommitRecord
    decreases bound,
{
    match last_write(p,key,bound) {
        None => TxnCommitRecord::None { overlapped_write: None },
        Some((c,w)) => {
            if w.start_ts == start {
                TxnCommitRecord::SingleRecord { commit_ts: c, write: w }
            } else if c == start {
                if w.overlapped { TxnCommitRecord::OverlappedRollback { commit_ts: c } }
                else { TxnCommitRecord::None {
                    overlapped_write: Some(OverlappedWrite { write: w, gc_fence: fence }) } }
            } else if c < start || c == 0 || c > bound {
                TxnCommitRecord::None { overlapped_write: None }
            } else { txn_scan(p,key,start,(c-1) as u64,if is_data(w) { c } else { fence }) }
        },
    }
}

pub open spec fn txn_record(p: Physical, key: u64, start: u64) -> TxnCommitRecord {
    txn_scan(p,key,start,u64::MAX,0)
}

/// A negative transaction lookup excludes all surviving physical records
/// belonging to that transaction; a positive lookup is its newest record.
pub open spec fn record_observation(p: Physical, key: u64, start: u64,
    record: TxnCommitRecord) -> bool {
    match record {
        TxnCommitRecord::SingleRecord { commit_ts, write } => {
            &&& p.writes.contains_key((key,commit_ts))
            &&& p.writes[(key,commit_ts)] == write && write.start_ts == start
            &&& forall|c: u64| p.writes.contains_key((key,c))
                && p.writes[(key,c)].start_ts == start ==> c <= commit_ts
        },
        _ => {
            &&& forall|c: u64| p.writes.contains_key((key,c))
                ==> p.writes[(key,c)].start_ts != start
            &&& match record {
                TxnCommitRecord::None { overlapped_write: Some(o) } => {
                    &&& p.writes.contains_key((key,start))
                    &&& p.writes[(key,start)] == o.write
                    &&& o.write.start_ts != start && !o.write.overlapped
                },
                TxnCommitRecord::OverlappedRollback { commit_ts } => {
                    &&& commit_ts == start
                    &&& p.writes.contains_key((key,start))
                    &&& p.writes[(key,start)].overlapped
                    &&& p.writes[(key,start)].start_ts != start
                },
                _ => true,
            }
        },
    }
}

proof fn txn_scan_observation(p: Physical, key: u64, start: u64, bound: u64, fence: u64)
    requires records_ok(p), start > 0,
        forall|c: u64| bound < c && p.writes.contains_key((key,c))
            ==> p.writes[(key,c)].start_ts != start,
    ensures record_observation(p,key,start,txn_scan(p,key,start,bound,fence)),
    decreases bound,
{
    last_write_observation(p,key,bound);
    reveal_with_fuel(txn_scan,2);
    match last_write(p,key,bound) {
        None => {
            assert forall|c: u64| p.writes.contains_key((key,c))
                implies p.writes[(key,c)].start_ts != start by {
                if c <= bound { assert(!p.writes.contains_key((key,c))); }
            }
        },
        Some((c,w)) => {
            if w.start_ts == start {
                assert forall|d: u64| p.writes.contains_key((key,d))
                    && p.writes[(key,d)].start_ts == start implies d <= c by {
                    if d > bound { assert(p.writes[(key,d)].start_ts != start); }
                }
            } else if c <= start {
                assert forall|d: u64| p.writes.contains_key((key,d))
                    implies p.writes[(key,d)].start_ts != start by {
                    if d <= bound && p.writes[(key,d)].start_ts == start {
                        assert(d <= c);
                        assert(d >= p.writes[(key,d)].start_ts);
                        assert(d == c);
                    }
                }
                if c == start {
                    assert(p.writes.contains_key((key,start)));
                    assert(p.writes[(key,start)] == w);
                    assert(w.start_ts != start);
                }
            } else {
                assert(c > 0 && c <= bound);
                assert forall|d: u64| c - 1 < d && p.writes.contains_key((key,d))
                    implies p.writes[(key,d)].start_ts != start by {
                    if d <= bound {
                        assert(d <= c);
                        assert(d == c);
                    }
                }
                txn_scan_observation(p,key,start,(c-1) as u64,
                    if is_data(w) { c } else { fence });
            }
        },
    }
}

pub proof fn txn_record_observation(p: Physical, key: u64, start: u64)
    requires records_ok(p), start > 0,
    ensures record_observation(p,key,start,txn_record(p,key,start)),
{
    txn_scan_observation(p,key,start,u64::MAX,0);
}

pub fn get_txn_commit_record(store: &Store, key: u64, start_ts: u64)
    -> (out: TxnCommitRecord)
    requires records_ok(store.view()), start_ts > 0,
    ensures out == txn_record(store.view(),key,start_ts),
        record_observation(store.view(),key,start_ts,out),
        match out {
            TxnCommitRecord::SingleRecord { commit_ts, write } =>
                store.view().writes.contains_key((key,commit_ts))
                && store.view().writes[(key,commit_ts)] == write
                && write.start_ts == start_ts,
            TxnCommitRecord::OverlappedRollback { commit_ts } => commit_ts == start_ts
                && store.view().writes.contains_key((key,commit_ts))
                && store.view().writes[(key,commit_ts)].overlapped,
            TxnCommitRecord::None { overlapped_write: Some(o) } =>
                store.view().writes.contains_key((key,start_ts))
                && store.view().writes[(key,start_ts)] == o.write
                && o.write.start_ts != start_ts && !o.write.overlapped,
            _ => true,
        },
{
    proof { txn_record_observation(store.view(),key,start_ts); }
    let mut seek_ts = u64::MAX;
    let mut gc_fence = 0;
    loop
        invariant records_ok(store.view()), start_ts > 0,
            txn_record(store.view(),key,start_ts)
                == txn_scan(store.view(),key,start_ts,seek_ts,gc_fence),
            record_observation(store.view(),key,start_ts,txn_record(store.view(),key,start_ts)),
        decreases seek_ts,
    {
        let found = seek(store,key,seek_ts);
        proof { reveal_with_fuel(txn_scan,2); }
        match found {
            None => return TxnCommitRecord::None { overlapped_write: None },
            Some((commit_ts,write)) => {
                if write.start_ts == start_ts {
                    return TxnCommitRecord::SingleRecord { commit_ts, write };
                }
                if commit_ts == start_ts {
                    if write.overlapped {
                        return TxnCommitRecord::OverlappedRollback { commit_ts };
                    }
                    return TxnCommitRecord::None { overlapped_write:
                        Some(OverlappedWrite { write, gc_fence }) };
                }
                if write.kind == Kind::Put || write.kind == Kind::Delete {
                    gc_fence = commit_ts;
                }
                if commit_ts < start_ts {
                    return TxnCommitRecord::None { overlapped_write: None };
                }
                seek_ts = commit_ts - 1;
            },
        }
    }
}

/// One candidate's data result. Called on a shortcut only after the physical
/// metadata invariant proves the source's Put-or-Delete assertion.
pub open spec fn data_candidate(w: Write, c: u64, limit: u64) -> Option<(Write,u64)> {
    if fence_ok(w,limit) && w.kind == Kind::Put { Some((w,c)) } else { None }
}

/// Exact CF_WRITE selection, not the abstract model's latest operation. Its
/// recursion includes fence termination, NotExist, and direct exact-key gets.
pub open spec fn data_record(p: Physical, key: u64, bound: u64, limit: u64)
    -> Option<(Write,u64)>
    decreases bound,
{
    match last_write(p,key,bound) {
        None => None,
        Some((c,w)) => {
            if !fence_ok(w,limit) { None }
            else if is_data(w) { data_candidate(w,c,limit) }
            else {
                match w.last_change {
                    LastChange::NotExist => None,
                    LastChange::Exist { ts, estimated } if estimated >= SEEK_BOUND => {
                        if p.writes.contains_key((key,ts)) {
                            data_candidate(p.writes[(key,ts)],ts,limit)
                        } else { None }
                    },
                    _ => if c == 0 || c > bound { None }
                        else { data_record(p,key,(c-1) as u64,limit) },
                }
            }
        },
    }
}

/// Exact retained `statistics.write.next` for a fresh SnapshotReader scan.
pub open spec fn data_nexts(p: Physical, key: u64, bound: u64, limit: u64) -> nat
    decreases bound,
{
    match last_write(p,key,bound) {
        None => 0,
        Some((c,w)) => {
            if !fence_ok(w,limit) || is_data(w) { 0 }
            else { match w.last_change {
                LastChange::NotExist => 0,
                LastChange::Exist { estimated, .. } if estimated >= SEEK_BOUND => 0,
                _ => if c == 0 || c > bound { 0 }
                    else { 1 + data_nexts(p,key,(c-1) as u64,limit) },
            } }
        },
    }
}

pub open spec fn put_witness(p: Physical, key: u64, bound: u64, limit: u64,
    out: Option<(Write,u64)>) -> bool {
    match out {
        None => true,
        Some((w,c)) => {
            &&& p.writes.contains_key((key,c)) && p.writes[(key,c)] == w
            &&& c <= bound && w.kind == Kind::Put && fence_ok(w,limit)
            &&& no_data_between(p,key,c,bound)
        },
    }
}

/// Same scan as SnapshotReader. `nexts` is the fresh cursor's write.next
/// statistic: initial seek and exact LastChange gets add zero; each older
/// adjacent seek adds one (cursor.rs near_seek 224-230). This statistic is used
/// by common.rs, so it cannot be discarded with other performance counters.
fn scan_data(store: &Store, key: u64, initial: u64, limit: u64)
    -> (out: (Option<(Write,u64)>,u64))
    requires records_ok(store.view()), metadata_ok(store.view()),
    ensures out.0 == data_record(store.view(),key,initial,limit),
        put_witness(store.view(),key,initial,limit,out.0),
        out.1 == data_nexts(store.view(),key,initial,limit),
        out.0.is_some() ==> out.1 < u64::MAX,
{
    let mut bound = initial;
    let mut nexts: u64 = 0;
    let mut found = seek(store,key,bound);
    let ghost mut direct = false;
    loop
        invariant records_ok(store.view()), metadata_ok(store.view()),
            bound <= initial, nexts as int + bound as int <= initial as int,
            no_data_between(store.view(),key,bound,initial),
            !direct ==> nexts + data_nexts(store.view(),key,bound,limit)
                == data_nexts(store.view(),key,initial,limit),
            direct ==> nexts == data_nexts(store.view(),key,initial,limit),
            !direct ==> found == last_write(store.view(),key,bound)
                && seek_matches(store.view(),key,bound,found)
                && data_record(store.view(),key,initial,limit)
                    == data_record(store.view(),key,bound,limit),
            direct ==> match found {
                Some((c,w)) => c > 0 && c <= bound
                    && store.view().writes.contains_key((key,c))
                    && store.view().writes[(key,c)] == w && is_data(w)
                    && no_data_between(store.view(),key,c,initial)
                    && data_record(store.view(),key,initial,limit) == data_candidate(w,c,limit),
                None => false,
            },
        decreases bound, if direct { 0nat } else { 1nat },
    {
        proof {
            reveal_with_fuel(data_record,2);
            reveal_with_fuel(data_nexts,2);
        }
        match found {
            None => return (None,nexts),
            Some((c,w)) => {
                assert(c > 0);
                assert forall|d: u64| c < d && d <= initial
                    && store.view().writes.contains_key((key,d))
                    implies !is_data(store.view().writes[(key,d)]) by {
                    if !direct && d <= bound { assert(d <= c); }
                }
                if !check_gc_fence(w,limit) { return (None,nexts); }
                match w.kind {
                    Kind::Put => return (Some((w,c)),nexts),
                    Kind::Delete => return (None,nexts),
                    Kind::Lock | Kind::Rollback => {
                        match w.last_change {
                            LastChange::NotExist => return (None,nexts),
                            LastChange::Exist { ts, estimated } if estimated >= SEEK_BOUND => {
                                match store.get_write(key,ts) {
                                    None => return (None,nexts),
                                    Some(target) => {
                                        // Source asserts this; it is not a fallback for malformed metadata.
                                        assert(target.kind == Kind::Put || target.kind == Kind::Delete);
                                        assert forall|d: u64| ts < d && d <= initial
                                            && store.view().writes.contains_key((key,d))
                                            implies !is_data(store.view().writes[(key,d)]) by {
                                            if d <= c { assert(no_data_between(store.view(),key,ts,c)); }
                                        }
                                        found = Some((ts,target));
                                        proof { direct = true; }
                                        continue;
                                    },
                                }
                            },
                            _ => {
                                // The source's ts==0 test is unreachable here under records_ok.
                                assert(bound > 0);
                                assert forall|d: u64| c - 1 < d && d <= initial
                                    && store.view().writes.contains_key((key,d))
                                    implies !is_data(store.view().writes[(key,d)]) by {
                                    if d <= c { assert(d == c); }
                                }
                                bound = c - 1;
                                nexts = nexts + 1;
                            },
                        }
                    },
                }
            },
        }
        found = seek(store,key,bound);
    }
}

pub fn get_write_with_commit_ts(store: &Store, key: u64, seek_ts: u64, gc_fence_limit: u64)
    -> (out: Option<(Write,u64)>)
    requires records_ok(store.view()), metadata_ok(store.view()),
    ensures out == data_record(store.view(),key,seek_ts,gc_fence_limit),
        put_witness(store.view(),key,seek_ts,gc_fence_limit,out),
{
    scan_data(store,key,seek_ts,gc_fence_limit).0
}

/// Exact common.rs metadata computation, including the fresh-reader statistic
/// rather than an arbitrary estimate supplied by the caller.
pub open spec fn next_change_result(p: Physical, key: u64, write: Write,
    start: u64, commit: u64) -> LastChange {
    match write.kind {
        Kind::Put | Kind::Delete => LastChange::Exist { ts: commit, estimated: 1 },
        Kind::Lock | Kind::Rollback => match write.last_change {
            LastChange::Exist { ts, estimated } =>
                LastChange::Exist { ts, estimated: (estimated + 1) as u64 },
            LastChange::NotExist => LastChange::NotExist,
            LastChange::Unknown => match data_record(p,key,commit,start) {
                None => LastChange::NotExist,
                Some((_,ts)) => LastChange::Exist {
                    ts, estimated: (data_nexts(p,key,commit,start) + 1) as u64 },
            },
        },
    }
}

pub fn next_last_change_info(store: &Store, key: u64, write: Write,
    start_ts: u64, commit_ts: u64) -> (out: LastChange)
    requires records_ok(store.view()), metadata_ok(store.view()),
        store.view().writes.contains_key((key,commit_ts)),
        store.view().writes[(key,commit_ts)] == write,
    ensures
        out == next_change_result(store.view(),key,write,start_ts,commit_ts),
        is_data(write) ==> out == (LastChange::Exist { ts: commit_ts, estimated: 1 }),
        !is_data(write) && write.last_change == LastChange::NotExist ==> out == LastChange::NotExist,
        !is_data(write) && write.last_change == LastChange::Unknown ==> match out {
            LastChange::NotExist => data_record(store.view(),key,commit_ts,start_ts).is_none(),
            LastChange::Exist { ts, estimated } => estimated > 0
                && estimated == data_nexts(store.view(),key,commit_ts,start_ts) + 1
                && data_record(store.view(),key,commit_ts,start_ts).is_some()
                && data_record(store.view(),key,commit_ts,start_ts).unwrap().1 == ts,
            _ => false,
        },
        !is_data(write) ==> match write.last_change {
            LastChange::Exist { ts, estimated } => out == (LastChange::Exist {
                ts, estimated: (estimated + 1) as u64 }),
            _ => true,
        },
{
    match write.kind {
        Kind::Put | Kind::Delete => LastChange::Exist { ts: commit_ts, estimated: 1 },
        Kind::Lock | Kind::Rollback => match write.last_change {
            LastChange::Exist { ts, estimated } => LastChange::Exist { ts, estimated: estimated + 1 },
            LastChange::NotExist => LastChange::NotExist,
            LastChange::Unknown => {
                let (found,nexts) = scan_data(store,key,commit_ts,start_ts);
                match found {
                    None => LastChange::NotExist,
                    Some((w,ts)) => {
                        assert(w.kind == Kind::Put);
                        LastChange::Exist { ts, estimated: nexts + 1 }
                    },
                }
            },
        },
    }
}

pub open spec fn old_from_write(w: Write) -> OldValue {
    match w.short_value {
        Some(value) => OldValue::Value { value },
        None => OldValue::ValueTimeStamp { start_ts: w.start_ts },
    }
}

pub open spec fn old_value_result(p: Physical, key: u64, start: u64,
    loaded: bool, previous: Option<Write>) -> OldValue {
    if loaded && previous.is_none() { OldValue::None }
    else if previous.is_some() && !fence_ok(previous.unwrap(),start) { OldValue::None }
    else if previous.is_some() && previous.unwrap().kind == Kind::Put { old_from_write(previous.unwrap()) }
    else if previous.is_some() && previous.unwrap().kind == Kind::Delete { OldValue::None }
    else { match data_record(p,key,start,start) {
        None => OldValue::None, Some((w,_)) => old_from_write(w),
    } }
}

fn old_from_put(w: Write) -> (out: OldValue)
    ensures out == old_from_write(w),
{
    match w.short_value {
        Some(value) => OldValue::Value { value },
        None => OldValue::ValueTimeStamp { start_ts: w.start_ts },
    }
}

pub fn get_old_value(store: &Store, key: u64, start_ts: u64,
    prev_write_loaded: bool, prev_write: Option<Write>) -> (out: OldValue)
    requires records_ok(store.view()), metadata_ok(store.view()),
    ensures out == old_value_result(store.view(),key,start_ts,prev_write_loaded,prev_write),
{
    if prev_write_loaded && prev_write.is_none() { return OldValue::None; }
    if let Some(w) = prev_write {
        if !check_gc_fence(w,start_ts) { return OldValue::None; }
        match w.kind {
            Kind::Put => return old_from_put(w),
            Kind::Delete => return OldValue::None,
            Kind::Lock | Kind::Rollback => {},
        }
    }
    match get_write_with_commit_ts(store,key,start_ts,start_ts) {
        Some((w,_)) => old_from_put(w),
        None => OldValue::None,
    }
}

fn contains(values: &Vec<u64>, ts: u64) -> (out: bool)
    ensures out == values@.contains(ts),
{
    let mut i = 0;
    while i < values.len()
        invariant i <= values.len(), forall|j: int| 0 <= j < i ==> values@[j] != ts,
        decreases values.len() - i,
    {
        if values[i] == ts { return true; }
        i += 1;
    }
    false
}

pub open spec fn lock_conflicts(lock: Lock, read_ts: u64, bypass: Seq<u64>) -> bool {
    lock.start_ts <= read_ts && lock.kind != Kind::Lock
        && lock.min_commit_ts <= read_ts && !bypass.contains(lock.start_ts)
}

fn check_ts_conflict_si(lock: Lock, read_ts: u64, bypass: &Vec<u64>) -> (out: bool)
    ensures out == lock_conflicts(lock,read_ts,bypass@),
{
    if lock.start_ts > read_ts || lock.kind == Kind::Lock { return false; }
    if lock.min_commit_ts > read_ts { return false; }
    if contains(bypass,lock.start_ts) { return false; }
    true
}

pub open spec fn value_result(p: Physical, key: u64, start: u64, short: Option<u64>,
    commit: Option<u64>, omit: bool) -> Result<Option<ValueEntry>,Error> {
    if omit { Ok(Some(ValueEntry { value: 0, commit_ts: commit })) }
    else if short.is_some() { Ok(Some(ValueEntry { value: short.unwrap(), commit_ts: commit })) }
    else if p.data.contains_key((key,start)) {
        Ok(Some(ValueEntry { value: p.data[(key,start)], commit_ts: commit }))
    } else { Err(Error::DefaultNotFound { key, start_ts: start }) }
}

fn load_value(store: &Store, key: u64, start: u64, short: Option<u64>,
    commit: Option<u64>, omit: bool) -> (out: Result<Option<ValueEntry>,Error>)
    ensures out == value_result(store.view(),key,start,short,commit,omit),
{
    if omit { return Ok(Some(ValueEntry { value: 0, commit_ts: commit })); }
    if let Some(value) = short { return Ok(Some(ValueEntry { value, commit_ts: commit })); }
    match store.get_value(key,start) {
        Some(value) => Ok(Some(ValueEntry { value, commit_ts: commit })),
        None => Err(Error::DefaultNotFound { key, start_ts: start }),
    }
}

pub open spec fn get_result(p: Physical, key: u64, read_ts: u64,
    bypass: Seq<u64>, access: Seq<u64>, load_commit_ts: bool, omit: bool)
    -> Result<Option<ValueEntry>,Error> {
    if p.locks.contains_key(key) && lock_conflicts(p.locks[key],read_ts,bypass) {
        let lock = p.locks[key];
        if !load_commit_ts && access.contains(lock.start_ts) {
            if lock.kind == Kind::Put { value_result(p,key,lock.start_ts,lock.short_value,None,omit) }
            else { Ok(None) }
        } else { Err(Error::KeyIsLocked { key, lock }) }
    } else {
        match data_record(p,key,read_ts,read_ts) {
            None => Ok(None),
            Some((w,c)) => value_result(p,key,w.start_ts,w.short_value,
                if load_commit_ts { Some(c) } else { None },omit),
        }
    }
}

/// Preserve the source panic; callers must prove this branch unreachable.
#[verifier::external_body]
fn unreachable_lock_kind() -> !
    requires false,
{
    unreachable!("SI read-through reached a non-data classic lock")
}

/// Finite leader SI; MAX/autocommit, replica and non-SI modes are outside this
/// typed entry. Access evidence is a caller composition obligation, not checked
/// by membership. Earlier lock bypass always wins over access membership.
pub fn get(store: &Store, key: u64, read_ts: u64, bypass: &Vec<u64>, access: &Vec<u64>,
    load_commit_ts: bool, omit_value: bool) -> (out: Result<Option<ValueEntry>,Error>)
    requires records_ok(store.view()), metadata_ok(store.view()), read_ts < u64::MAX,
        // Source load_data_from_lock debug_assert: equal-start is NOT own-read access.
        store.view().locks.contains_key(key)
            && lock_conflicts(store.view().locks[key],read_ts,bypass@)
            && !load_commit_ts && access@.contains(store.view().locks[key].start_ts)
            ==> store.view().locks[key].start_ts < read_ts,
    ensures out == get_result(store.view(),key,read_ts,bypass@,access@,load_commit_ts,omit_value),
{
    if let Some(lock) = store.get_lock(key) {
        if check_ts_conflict_si(lock,read_ts,bypass) {
            if !load_commit_ts && contains(access,lock.start_ts) {
                assert(lock.start_ts < read_ts && lock.min_commit_ts <= read_ts);
                match lock.kind {
                    Kind::Put => return load_value(store,key,lock.start_ts,lock.short_value,None,omit_value),
                    Kind::Delete => return Ok(None),
                    Kind::Lock | Kind::Rollback => { assert(false); unreachable_lock_kind() },
                }
            }
            return Err(Error::KeyIsLocked { key, lock });
        }
    }
    // PointGetter's cursor-next sequence and SnapshotReader's adjacent
    // near_seek sequence visit the same candidates, including exact-get target
    // provenance. scan_data retains that target timestamp rather than the
    // cursor's newer neutral record timestamp.
    match scan_data(store,key,read_ts,read_ts).0 {
        None => Ok(None),
        Some((w,c)) => load_value(store,key,w.start_ts,w.short_value,
            if load_commit_ts { Some(c) } else { None },omit_value),
    }
}

} // verus!
