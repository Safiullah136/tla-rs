//! Maintained retained-image correspondence for the actual cleanup/status edits.
//! A collapsed rollback is replaced by a later fence, not deleted from logical
//! history. LastChange targets are data records and are never collapse victims.
use vstd::prelude::*;
use crate::protocol::TiKV::{model as m, safety};
use super::storage::{self, Physical, Modify, Kind, Lock, LastChange};
use super::types::{Error, ReleasedLock, TxnStatus, TxnCommitRecord};
use super::representation::*;
use super::{abort_coupling, coupling, decision, ghost_log, reader};

verus! {

/// Equality of precisely the Put/Delete portion of CF_WRITE. Rollback markers
/// carry no LastChange shortcut and cannot be a retained shortcut's target.
spec fn data_frame(p: Physical, q: Physical) -> bool {
    &&& forall|k: u64, ts: u64| p.writes.contains_key((k,ts))
        && reader::is_data(p.writes[(k,ts)]) ==>
            q.writes.contains_key((k,ts)) && q.writes[(k,ts)] == p.writes[(k,ts)]
    &&& forall|k: u64, ts: u64| q.writes.contains_key((k,ts))
        && reader::is_data(q.writes[(k,ts)]) ==>
            p.writes.contains_key((k,ts)) && p.writes[(k,ts)] == q.writes[(k,ts)]
}

proof fn data_observations_frame(p: Physical, q: Physical, key: u64,
    lower: u64, upper: u64)
    requires data_frame(p,q),
    ensures reader::no_data_between(p,key,lower,upper) ==>
            reader::no_data_between(q,key,lower,upper),
        reader::no_remaining_value(p,key,upper) ==>
            reader::no_remaining_value(q,key,upper),
{
    if reader::no_data_between(p,key,lower,upper) {
        assert forall|ts: u64| lower < ts && ts <= upper
            && q.writes.contains_key((key,ts)) implies
                !reader::is_data(q.writes[(key,ts)]) by {
            if reader::is_data(q.writes[(key,ts)]) {
                assert(p.writes.contains_key((key,ts)));
                assert(p.writes[(key,ts)] == q.writes[(key,ts)]);
            }
        }
    }
    if reader::no_remaining_value(p,key,upper) {
        assert forall|ts: u64| ts <= upper && q.writes.contains_key((key,ts))
            && q.writes[(key,ts)].kind == Kind::Put implies
                !reader::fence_ok(q.writes[(key,ts)],upper)
                || exists|d: u64| ts < d && d <= upper
                    && q.writes.contains_key((key,d))
                    && reader::is_data(q.writes[(key,d)]) by {
            assert(p.writes.contains_key((key,ts)));
            assert(p.writes[(key,ts)] == q.writes[(key,ts)]);
            if reader::fence_ok(q.writes[(key,ts)],upper) {
                let d = choose|d: u64| ts < d && d <= upper
                    && p.writes.contains_key((key,d))
                    && reader::is_data(p.writes[(key,d)]);
                assert(q.writes.contains_key((key,d)));
                assert(reader::is_data(q.writes[(key,d)]));
            }
        }
    }
}

/// The frame permits neutral-lock min-ts updates, removal of locks, and
/// insertion/removal of Unknown rollback markers. It does not assume any
/// poststate metadata predicate or any surviving protected marker.
proof fn metadata_frame(p: Physical, q: Physical)
    requires reader::metadata_ok(p), retained_targets(p), prepared_metadata(p),
        data_frame(p,q),
        forall|k: u64, ts: u64| q.writes.contains_key((k,ts))
            && !reader::is_data(q.writes[(k,ts)]) ==>
                q.writes[(k,ts)].last_change == LastChange::Unknown
                || (p.writes.contains_key((k,ts))
                    && p.writes[(k,ts)] == q.writes[(k,ts)]),
        forall|k: u64| q.locks.contains_key(k) && q.locks[k].kind == Kind::Lock ==>
            p.locks.contains_key(k) && p.locks[k].kind == Kind::Lock
                && p.locks[k].start_ts == q.locks[k].start_ts
                && p.locks[k].last_change == q.locks[k].last_change,
    ensures reader::metadata_ok(q), retained_targets(q), prepared_metadata(q),
{
    assert forall|k: u64, ts: u64| q.writes.contains_key((k,ts)) implies {
        let w = q.writes[(k,ts)];
        reader::is_data(w) || match w.last_change {
            LastChange::Unknown => true,
            LastChange::NotExist => reader::no_remaining_value(q,k,ts),
            LastChange::Exist { ts: target, estimated } => {
                &&& 0 < target < ts
                &&& 0 < estimated < ts
                &&& reader::no_data_between(q,k,target,ts)
                &&& if q.writes.contains_key((k,target)) {
                    reader::is_data(q.writes[(k,target)])
                } else { reader::no_remaining_value(q,k,ts) }
            },
        }
    } by {
        let w = q.writes[(k,ts)];
        if !reader::is_data(w) && w.last_change != LastChange::Unknown {
            assert(p.writes.contains_key((k,ts)));
            assert(p.writes[(k,ts)] == w);
            match w.last_change {
                LastChange::NotExist => data_observations_frame(p,q,k,0,ts),
                LastChange::Exist { ts: target, .. } => {
                    assert(p.writes.contains_key((k,target)));
                    assert(reader::is_data(p.writes[(k,target)]));
                    assert(q.writes.contains_key((k,target)));
                    data_observations_frame(p,q,k,target,ts);
                },
                LastChange::Unknown => {},
            }
        }
    }
    assert forall|k: u64, ts: u64| q.writes.contains_key((k,ts))
        && !reader::is_data(q.writes[(k,ts)]) implies
            match q.writes[(k,ts)].last_change {
                LastChange::Exist { ts: target, .. } => q.writes.contains_key((k,target)),
                _ => true,
            } by {
        if let LastChange::Exist { ts: target, .. } = q.writes[(k,ts)].last_change {
            assert(p.writes.contains_key((k,ts)));
            assert(p.writes[(k,ts)] == q.writes[(k,ts)]);
            assert(p.writes.contains_key((k,target)));
            assert(reader::is_data(p.writes[(k,target)]));
        }
    }
    assert forall|k: u64| q.locks.contains_key(k) && q.locks[k].kind == Kind::Lock implies {
        let l = q.locks[k];
        match l.last_change {
            LastChange::Unknown => true,
            LastChange::NotExist => reader::no_remaining_value(q,k,l.start_ts),
            LastChange::Exist { ts, estimated } => {
                &&& ts <= l.start_ts && ts > 0
                &&& estimated > 0 && estimated <= l.start_ts
                &&& q.writes.contains_key((k,ts))
                &&& reader::is_data(q.writes[(k,ts)])
                &&& reader::no_data_between(q,k,ts,l.start_ts)
            },
        }
    } by {
        let l = q.locks[k];
        assert(p.locks.contains_key(k));
        assert(p.locks[k].kind == Kind::Lock);
        assert(p.locks[k].last_change == l.last_change);
        match l.last_change {
            LastChange::Unknown => {},
            LastChange::NotExist => data_observations_frame(p,q,k,0,l.start_ts),
            LastChange::Exist { ts, .. } => {
                assert(p.writes.contains_key((k,ts)));
                assert(reader::is_data(p.writes[(k,ts)]));
                data_observations_frame(p,q,k,ts,l.start_ts);
            },
        }
    }
}

spec fn victim(p: Physical, key: u64, start: u64, collapse: bool) -> Option<u64> {
    if collapse {
        match storage::last_write(p,key,start) {
            Some((ts,w)) if w.kind == Kind::Rollback && !w.protected => Some(ts),
            _ => None,
        }
    } else { None }
}

/// Normal form of BOTH source orders: matching cleanup inserts then collapses,
/// whereas a missing unprotected cleanup collapses then inserts. The victim is
/// strictly older, so the two concrete orders have this same physical image.
spec fn rollback_physical(p: Physical, key: u64, start: u64,
    protected: bool, collapse: bool) -> Physical
{
    let own = p.locks.contains_key(key) && p.locks[key].start_ts == start;
    let writes = match victim(p,key,start,collapse) {
        Some(ts) => p.writes.remove((key,ts)),
        None => p.writes,
    };
    Physical {
        locks: if own { p.locks.remove(key) } else { p.locks },
        writes: writes.insert((key,start),decision::rollback_write(start,protected,None).unwrap()),
        data: if own && p.locks[key].kind == Kind::Put && p.locks[key].short_value.is_none() {
            p.data.remove((key,start))
        } else { p.data },
    }
}

/// Isolate the retained-write and metadata frame from the lock/floor frame.
proof fn rollback_write_image(c: m::Config, s: m::State, n: m::State,
    p: Physical, values: Values, key: u64, start: u64, protected: bool, collapse: bool)
    requires corresponds(c,s,p,values),
        start > 0, s.lower.dom().contains(start as int),
        c[start as int].keys.contains(key as int),
        !p.writes.contains_key((key,start)),
        n.lower == s.lower, n.installed == s.installed, n.commits == s.commits,
        n.rollback == s.rollback.insert((start as int,key as int)),
        n.aborted == if key as int == c[start as int].primary {
            s.aborted.insert(start as int) } else { s.aborted },
        match victim(p,key,start,collapse) {
            Some(ts) => ts < start && p.writes.contains_key((key,ts))
                && p.writes[(key,ts)].kind == Kind::Rollback
                && p.writes[(key,ts)].start_ts == ts,
            None => true,
        },
    ensures write_image(c,n,rollback_physical(p,key,start,protected,collapse),values),
        reader::records_ok(rollback_physical(p,key,start,protected,collapse)),
        reader::metadata_ok(rollback_physical(p,key,start,protected,collapse)),
        retained_targets(rollback_physical(p,key,start,protected,collapse)),
        prepared_metadata(rollback_physical(p,key,start,protected,collapse)),
{
    hide(victim);
    hide(reader::metadata_ok);
    hide(retained_targets);
    hide(prepared_metadata);
    let t = start as int;
    let k = key as int;
    let own = p.locks.contains_key(key) && p.locks[key].start_ts == start;
    let q = rollback_physical(p,key,start,protected,collapse);
    let gone = victim(p,key,start,collapse);
    assert forall|pair: (int,int)| #[trigger] n.installed.contains(pair) implies {
        let u = pair.0;
        let other = pair.1;
        &&& bounded(u) && bounded(other) && bounded(n.commits[u])
        &&& q.writes.contains_key((other as u64,n.commits[u] as u64))
        &&& q.writes[(other as u64,n.commits[u] as u64)].start_ts as int == u
        &&& q.writes[(other as u64,n.commits[u] as u64)].kind != Kind::Rollback
    } by {
        assert(s.installed.contains(pair));
        let address = (pair.1 as u64,s.commits[pair.0] as u64);
        assert(p.writes.contains_key(address));
        assert(p.writes[address].kind != Kind::Rollback);
        if let Some(ts) = gone {
            assert(address != (key,ts));
        }
        assert(address != (key,start));
        assert(q.writes.contains_key(address));
        assert(q.writes[address] == p.writes[address]);
    }
    assert forall|other: u64, ts: u64| q.writes.contains_key((other,ts)) implies {
        let w = q.writes[(other,ts)];
        let u = w.start_ts as int;
        &&& n.lower.dom().contains(u)
        &&& c[u].keys.contains(other as int)
        &&& !w.overlapped && w.gc_fence.is_none()
        &&& if w.kind == Kind::Rollback {
            n.rollback.contains((u,other as int)) && ts == w.start_ts
                && w.last_change == LastChange::Unknown
                && (other as int == c[u].primary ==> n.aborted.contains(u))
        } else {
            n.installed.contains((u,other as int)) && n.commits[u] == ts as int
                && kind_matches(c,values,u,other as int,w.kind)
                && payload_present(q,values,u,other as int,w.kind,w.short_value)
        }
    } by {
        let w = q.writes[(other,ts)];
        if other == key && ts == start {
            assert(w == decision::rollback_write(start,protected,None).unwrap());
        } else {
            assert(p.writes.contains_key((other,ts)));
            assert(w == p.writes[(other,ts)]);
            if own && other == key {
                assert(p.locks[key].start_ts == start);
                assert(w.start_ts != start);
            }
            assert(payload_present(q,values,w.start_ts as int,other as int,w.kind,w.short_value))
                by { if w.kind == Kind::Put { assert(payload_present(p,values,
                    w.start_ts as int,other as int,w.kind,w.short_value)); } }
        }
    }
    assert forall|u: int| #[trigger] n.aborted.contains(u) implies primary_fence(c,q,u) by {
        if u == t && k == c[t].primary {
            assert(q.writes.contains_key((key,start)));
            assert(q.writes[(key,start)].kind == Kind::Rollback);
            assert(exists|ts: u64| #[trigger] q.writes.contains_key((c[u].primary as u64,ts))
                && ((ts as int) > u || ((ts as int) == u
                    && q.writes[(c[u].primary as u64,ts)].kind == Kind::Rollback))) by {
                assert(c[u].primary == key as int);
                assert(start as int == u);
            }
        } else {
            assert(s.aborted.contains(u));
            assert(primary_fence(c,p,u));
            let ts = choose|ts: u64| #[trigger] p.writes.contains_key((c[u].primary as u64,ts))
                && ((ts as int) > u || ((ts as int) == u
                    && p.writes[(c[u].primary as u64,ts)].kind == Kind::Rollback));
            if c[u].primary as u64 == key && gone == Some(ts) {
                // An old fence may itself be a newer retained record, rather
                // than u's original rollback. Its replacement is newer still.
                assert(ts < start);
                assert(start as int > u);
                assert(q.writes.contains_key((c[u].primary as u64,start)));
                assert(exists|next: u64|
                    #[trigger] q.writes.contains_key((c[u].primary as u64,next))
                    && ((next as int) > u || ((next as int) == u
                        && q.writes[(c[u].primary as u64,next)].kind == Kind::Rollback))) by {
                    assert(q.writes.contains_key((c[u].primary as u64,start)));
                }
            } else {
                assert(p.writes.contains_key((c[u].primary as u64,ts)));
                assert(!p.writes.contains_key((key,start)));
                assert((c[u].primary as u64,ts) != (key,start));
                if let Some(old) = gone {
                    assert((c[u].primary as u64,ts) != (key,old));
                }
                assert(q.writes.contains_key((c[u].primary as u64,ts)));
                assert(q.writes[(c[u].primary as u64,ts)]
                    == p.writes[(c[u].primary as u64,ts)]);
                assert(exists|next: u64|
                    #[trigger] q.writes.contains_key((c[u].primary as u64,next))
                    && ((next as int) > u || ((next as int) == u
                        && q.writes[(c[u].primary as u64,next)].kind == Kind::Rollback))) by {
                    assert(q.writes.contains_key((c[u].primary as u64,ts)));
                }
            }
        }
    }
    assert(write_image(c,n,q,values));
    assert forall|other: u64, ts: u64| q.writes.contains_key((other,ts)) implies {
        let w = q.writes[(other,ts)];
        &&& ts > 0 && w.start_ts > 0
        &&& if w.kind == Kind::Rollback { ts == w.start_ts } else { ts > w.start_ts }
    } by {
        if other != key || ts != start {
            assert(p.writes.contains_key((other,ts)));
            assert(q.writes[(other,ts)] == p.writes[(other,ts)]);
        }
    }
    assert(reader::records_ok(q));
    assert forall|other: u64, ts: u64| p.writes.contains_key((other,ts))
        && reader::is_data(p.writes[(other,ts)]) implies
            q.writes.contains_key((other,ts))
                && q.writes[(other,ts)] == p.writes[(other,ts)] by {
        if let Some(old) = gone {
            assert((other,ts) != (key,old));
        }
        assert((other,ts) != (key,start));
    }
    assert forall|other: u64, ts: u64| q.writes.contains_key((other,ts))
        && reader::is_data(q.writes[(other,ts)]) implies
            p.writes.contains_key((other,ts))
                && p.writes[(other,ts)] == q.writes[(other,ts)] by {
        assert((other,ts) != (key,start));
    }
    assert(data_frame(p,q));
    metadata_frame(p,q);
}

proof fn rollback_image(c: m::Config, s: m::State, p: Physical, values: Values,
    key: u64, start: u64, protected: bool, collapse: bool)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        coupling::abort_authority(c,s,start as int,key as int),
        reader::txn_record(p,key,start) == (TxnCommitRecord::None { overlapped_write: None }),
    ensures corresponds(c,m::apply(c,s,abort_coupling::abort_action(c,start,key)),
        rollback_physical(p,key,start,protected,collapse),values),
{
    hide(m::inv);
    hide(reader::txn_record);
    hide(storage::last_write);
    hide(reader::metadata_ok);
    hide(retained_targets);
    hide(prepared_metadata);
    let t = start as int;
    let k = key as int;
    let own = p.locks.contains_key(key) && p.locks[key].start_ts == start;
    let n = m::apply(c,s,abort_coupling::abort_action(c,start,key));
    let q = rollback_physical(p,key,start,protected,collapse);
    let gone = victim(p,key,start,collapse);
    assert(start > 0) by { reveal(m::inv); }
    lock_owner(c,s,p,values,key,t);
    abort_coupling::absent_abort_enabled(c,s,p,values,start,key);
    safety::step_safe(c,s,abort_coupling::abort_action(c,start,key));
    coupling::no_overlapping_commit(c,s,p,values,start,key);
    reader::txn_record_observation(p,key,start);
    assert(!p.writes.contains_key((key,start)));
    abort_coupling::collapse_victim(c,s,p,values,key,start);
    if let Some(ts) = gone {
        assert(ts < start);
        assert(p.writes.contains_key((key,ts)));
        assert(p.writes[(key,ts)].kind == Kind::Rollback);
        assert(p.writes[(key,ts)].start_ts == ts);
    }
    assert(n.locks == if own { s.locks.remove(k) } else { s.locks });
    assert(n.lower == s.lower && n.installed == s.installed && n.commits == s.commits);
    assert(n.rollback == s.rollback.insert((t,k)));
    assert(n.aborted == if k == c[t].primary { s.aborted.insert(t) } else { s.aborted });
    assert forall|u: int| m::pending(n,u) && !m::owns(n,u,c[u].primary) implies
        n.lower[u] == c[u].initial_floor by {
        assert(m::pending(s,u));
        if m::owns(s,u,c[u].primary) {
            assert(own);
            assert(c[u].primary == k);
            assert(s.locks[k] == t);
            assert(u == t);
            assert(n.aborted.contains(u));
            assert(false);
        }
        assert(!m::owns(s,u,c[u].primary));
        assert(s.lower[u] == c[u].initial_floor);
    }
    assert(floor_provenance(c,n));

    assert forall|other: int| n.locks.dom().contains(other) implies
        bounded(other) && q.locks.contains_key(other as u64) by {
        assert(s.locks.dom().contains(other));
        assert(bounded(other));
        assert(other as u64 as int == other);
        assert(p.locks.contains_key(other as u64));
    }
    assert forall|other: u64| q.locks.contains_key(other) <==>
        n.locks.dom().contains(other as int) by {}
    assert forall|other: u64| q.locks.contains_key(other) implies {
        let l = q.locks[other];
        let u = l.start_ts as int;
        &&& n.locks[other as int] == u
        &&& n.lower.dom().contains(u)
        &&& bounded(c[u].primary)
        &&& l.primary as int == c[u].primary
        &&& kind_matches(c,values,u,other as int,l.kind)
        &&& payload_present(q,values,u,other as int,l.kind,l.short_value)
        &&& l.min_commit_ts as int <= n.lower[u]
        &&& (other as int != c[u].primary ==> l.min_commit_ts as int <= c[u].initial_floor)
        &&& (other as int == c[u].primary ==> n.lower[u] ==
            if l.min_commit_ts as int > c[u].initial_floor {
                l.min_commit_ts as int
            } else { c[u].initial_floor })
        &&& (l.start_ts >> 18) as int + l.ttl as int <= u64::MAX
        &&& forall|ts: u64| q.writes.contains_key((other,ts)) ==>
            q.writes[(other,ts)].start_ts != l.start_ts
    } by {
        let l = q.locks[other];
        assert(p.locks.contains_key(other));
        assert(l == p.locks[other]);
        if own { assert(other != key); }
        if other == key { assert(l.start_ts != start); }
        assert(payload_present(q,values,l.start_ts as int,other as int,l.kind,l.short_value));
        assert forall|ts: u64| q.writes.contains_key((other,ts)) implies
            q.writes[(other,ts)].start_ts != l.start_ts by {
            if other != key || ts != start {
                assert(p.writes.contains_key((other,ts)));
                assert(q.writes[(other,ts)] == p.writes[(other,ts)]);
            }
        }
    }
    assert(lock_image(c,n,q,values));
    rollback_write_image(c,s,n,p,values,key,start,protected,collapse);

    assert(corresponds(c,n,q,values));
}

/// Normalize the snapshot-selected physical deletion without unfolding the
/// prefix's recursive edit interpretation.
proof fn collapse_edits(p: Physical, mods: Seq<Modify>, key: u64, start: u64)
    ensures storage::edits(p,decision::collapse_plan(p,mods,key,start)) ==
        match victim(p,key,start,true) {
            Some(ts) => Physical {
                writes: storage::edits(p,mods).writes.remove((key,ts)),
                ..storage::edits(p,mods)
            },
            None => storage::edits(p,mods),
        },
{
    hide(storage::edits);
    hide(storage::last_write);
    match storage::last_write(p,key,start) {
        Some((ts,w)) if w.kind == Kind::Rollback && !w.protected => {
            abort_coupling::edits_append(p,mods,Modify::DeleteWrite { key, ts });
        },
        _ => {},
    }
}

proof fn matching_physical(p: Physical, key: u64, start: u64, collapse: bool)
    requires p.locks.contains_key(key), p.locks[key].start_ts == start,
        reader::txn_record(p,key,start) == (TxnCommitRecord::None { overlapped_write: None }),
        match victim(p,key,start,collapse) { Some(ts) => ts < start, None => true },
    ensures storage::edits(p,
        decision::rollback_plan(p,Seq::empty(),key,start,p.locks[key],collapse))
            == rollback_physical(p,key,start,key == p.locks[key].primary,collapse),
{
    hide(storage::edits);
    hide(reader::txn_record);
    hide(storage::last_write);
    hide(decision::collapse_plan);
    let l = p.locks[key];
    let empty = Seq::<Modify>::empty();
    assert(storage::edits(p,empty) == p) by { reveal(storage::edits); }
    let data = if l.kind == Kind::Put && l.short_value.is_none() {
        let deletion = Modify::DeleteValue { key, ts: start };
        abort_coupling::edits_append(p,empty,deletion);
        empty.push(deletion)
    } else { empty };
    let base = storage::edits(p,data);
    assert(base == Physical {
        data: if l.kind == Kind::Put && l.short_value.is_none() {
            p.data.remove((key,start))
        } else { p.data }, ..p
    });
    let write = decision::rollback_write(start,key == l.primary,None).unwrap();
    let modification = Modify::PutWrite { key, ts: start, write };
    let written = data.push(modification);
    abort_coupling::edits_append(p,data,modification);
    assert(storage::edits(p,written) ==
        Physical { writes: p.writes.insert((key,start),write), ..base });
    let before = if collapse {
        collapse_edits(p,written,key,start);
        decision::collapse_plan(p,written,key,start)
    } else { written };
    if let Some(ts) = victim(p,key,start,collapse) {
        assert(ts < start);
        assert(p.writes.insert((key,start),write).remove((key,ts)) =~=
            p.writes.remove((key,ts)).insert((key,start),write));
    }
    assert(storage::edits(p,before).writes ==
        rollback_physical(p,key,start,key == l.primary,collapse).writes);
    abort_coupling::edits_append(p,before,Modify::DeleteLock { key });
    assert(decision::rollback_plan(p,empty,key,start,l,collapse)
        == before.push(Modify::DeleteLock { key }));
}

proof fn missing_physical(p: Physical, key: u64, start: u64,
    missing: decision::MissingLockAction)
    requires !p.locks.contains_key(key) || p.locks[key].start_ts != start,
        reader::txn_record(p,key,start) == (TxnCommitRecord::None { overlapped_write: None }),
        missing != decision::MissingLockAction::ReturnError,
    ensures storage::edits(p,decision::missing_plan(p,Seq::empty(),key,start,missing).0)
        == rollback_physical(p,key,start,
            missing == decision::MissingLockAction::ProtectedRollback,
            missing == decision::MissingLockAction::Rollback),
{
    hide(storage::edits);
    hide(reader::txn_record);
    hide(storage::last_write);
    hide(decision::collapse_plan);
    let empty = Seq::<Modify>::empty();
    assert(storage::edits(p,empty) == p) by { reveal(storage::edits); }
    let before = if missing == decision::MissingLockAction::Rollback {
        collapse_edits(p,empty,key,start);
        decision::collapse_plan(p,empty,key,start)
    } else { empty };
    let write = decision::rollback_write(start,
        missing == decision::MissingLockAction::ProtectedRollback,None).unwrap();
    let modification = Modify::PutWrite { key, ts: start, write };
    abort_coupling::edits_append(p,before,modification);
    assert(decision::missing_plan(p,empty,key,start,missing).0 == before.push(modification));
}

proof fn matching_preserves(c: m::Config, s: m::State, p: Physical, values: Values,
    key: u64, start: u64, collapse: bool)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        coupling::abort_authority(c,s,start as int,key as int),
        p.locks.contains_key(key), p.locks[key].start_ts == start,
    ensures corresponds(c,ghost_log::project_modifies(c,s,
            decision::rollback_plan(p,Seq::empty(),key,start,p.locks[key],collapse)),
        storage::edits(p,decision::rollback_plan(p,Seq::empty(),key,start,p.locks[key],collapse)),values),
{
    hide(corresponds);
    hide(m::inv);
    hide(storage::edits);
    hide(reader::txn_record);
    hide(storage::last_write);
    hide(rollback_physical);
    hide(ghost_log::project_modifies);
    hide(decision::rollback_plan);
    assert(start > 0) by { reveal(m::inv); }
    let l = p.locks[key];
    coupling::matching_lock_has_no_record(c,s,p,values,start,key);
    abort_coupling::rollback_projection(c,s,p,values,key,start,collapse);
    abort_coupling::collapse_victim(c,s,p,values,key,start);
    rollback_image(c,s,p,values,key,start,key == l.primary,collapse);
    matching_physical(p,key,start,collapse);
}

proof fn missing_preserves(c: m::Config, s: m::State, p: Physical, values: Values,
    key: u64, start: u64, missing: decision::MissingLockAction)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        coupling::abort_authority(c,s,start as int,key as int),
        !p.locks.contains_key(key) || p.locks[key].start_ts != start,
    ensures corresponds(c,ghost_log::project_modifies(c,s,
            decision::missing_plan(p,Seq::empty(),key,start,missing).0),
        storage::edits(p,decision::missing_plan(p,Seq::empty(),key,start,missing).0),values),
{
    hide(corresponds);
    hide(m::inv);
    hide(storage::edits);
    hide(reader::txn_record);
    hide(storage::last_write);
    hide(rollback_physical);
    hide(ghost_log::project_modifies);
    hide(decision::collapse_plan);
    assert(start > 0 && c.dom().contains(start as int)) by { reveal(m::inv); }
    coupling::record_not_overlapped(c,s,p,values,start,key);
    lock_owner(c,s,p,values,key,start as int);
    let mods = decision::missing_plan(p,Seq::empty(),key,start,missing).0;
    match reader::txn_record(p,key,start) {
        TxnCommitRecord::None { overlapped_write } => {
            if missing == decision::MissingLockAction::ReturnError {
                assert(mods.len() == 0);
                assert(storage::edits(p,mods) == p) by { reveal(storage::edits); }
                assert(ghost_log::project_modifies(c,s,mods) == s) by {
                    reveal(ghost_log::project_modifies);
                }
            } else {
                let protected = missing == decision::MissingLockAction::ProtectedRollback;
                let collapse = missing == decision::MissingLockAction::Rollback;
                rollback_image(c,s,p,values,key,start,protected,collapse);
                missing_physical(p,key,start,missing);
                abort_coupling::missing_rollback_projection(c,s,p,key,start,missing);
            }
        },
        _ => {
            assert(mods.len() == 0);
            assert(storage::edits(p,mods) == p) by { reveal(storage::edits); }
            assert(ghost_log::project_modifies(c,s,mods) == s) by {
                reveal(ghost_log::project_modifies);
            }
        },
    }
}

/// Only the addressed primary minimum changes. The aggregate floor is the
/// maximum of the immutable initial floor and the newly stored local minimum.
proof fn minimum_preserves(c: m::Config, s: m::State, p: Physical, values: Values,
    start: u64, key: u64, minimum: u64)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        abort_coupling::status_request(c,s,start,key),
        p.locks.contains_key(key), p.locks[key].start_ts == start,
        minimum >= p.locks[key].min_commit_ts,
    ensures corresponds(c,ghost_log::project_modifies(c,s,
            seq![Modify::PutLock { key, lock: Lock { min_commit_ts: minimum, ..p.locks[key] } }]),
        storage::edits(p,seq![Modify::PutLock { key,
            lock: Lock { min_commit_ts: minimum, ..p.locks[key] } }]),values),
{
    let t = start as int;
    let l = p.locks[key];
    let updated = Lock { min_commit_ts: minimum, ..l };
    let mods = seq![Modify::PutLock { key, lock: updated }];
    let n = ghost_log::project_modifies(c,s,mods);
    let q = storage::edits(p,mods);
    let lower = if minimum as int > s.lower[t] { minimum as int } else { s.lower[t] };
    abort_coupling::matching_primary_pending(c,s,p,values,start,key);
    assert(s.locks.insert(key as int,t) =~= s.locks);
    if minimum as int <= s.lower[t] { assert(s.lower.insert(t,lower) =~= s.lower); }
    reveal_with_fuel(ghost_log::project_modifies,2);
    reveal_with_fuel(storage::edits,2);
    assert(n == m::State { lower: s.lower.insert(t,lower), ..s });
    assert(q == Physical { locks: p.locks.insert(key,updated), ..p });
    assert(n.lower.dom() =~= s.lower.dom());
    assert(lower == if minimum as int > c[t].initial_floor {
        minimum as int
    } else { c[t].initial_floor });
    assert forall|u: int| m::pending(n,u) && !m::owns(n,u,c[u].primary) implies
        n.lower[u] == c[u].initial_floor by {
        assert(n.locks == s.locks);
        assert(u != t);
        assert(m::pending(s,u));
        assert(!m::owns(s,u,c[u].primary));
        assert(n.lower[u] == s.lower[u]);
    }
    assert(floor_provenance(c,n));
    assert forall|other: u64| q.locks.contains_key(other) implies {
        let lock = q.locks[other];
        let u = lock.start_ts as int;
        &&& n.locks[other as int] == u
        &&& n.lower.dom().contains(u)
        &&& bounded(c[u].primary)
        &&& lock.primary as int == c[u].primary
        &&& kind_matches(c,values,u,other as int,lock.kind)
        &&& payload_present(q,values,u,other as int,lock.kind,lock.short_value)
        &&& lock.min_commit_ts as int <= n.lower[u]
        &&& (other as int != c[u].primary ==> lock.min_commit_ts as int <= c[u].initial_floor)
        &&& (other as int == c[u].primary ==> n.lower[u] ==
            if lock.min_commit_ts as int > c[u].initial_floor {
                lock.min_commit_ts as int
            } else { c[u].initial_floor })
        &&& (lock.start_ts >> 18) as int + lock.ttl as int <= u64::MAX
        &&& forall|ts: u64| q.writes.contains_key((other,ts)) ==>
            q.writes[(other,ts)].start_ts != lock.start_ts
    } by {
        assert(p.locks.contains_key(other));
        if other == key {
            assert(q.locks[other] == updated);
        } else {
            assert(q.locks[other] == p.locks[other]);
            if q.locks[other].start_ts == start {
                assert(other as int != c[t].primary);
            }
        }
    }
    assert(lock_image(c,n,q,values));
    assert forall|pair: (int,int)| #[trigger] n.installed.contains(pair) implies {
        let u = pair.0;
        let other = pair.1;
        &&& bounded(u) && bounded(other) && bounded(n.commits[u])
        &&& q.writes.contains_key((other as u64,n.commits[u] as u64))
        &&& q.writes[(other as u64,n.commits[u] as u64)].start_ts as int == u
        &&& q.writes[(other as u64,n.commits[u] as u64)].kind != Kind::Rollback
    } by {
        assert(s.installed.contains(pair));
    }
    assert forall|other: u64, ts: u64| q.writes.contains_key((other,ts)) implies {
        let w = q.writes[(other,ts)];
        let u = w.start_ts as int;
        &&& n.lower.dom().contains(u)
        &&& c[u].keys.contains(other as int)
        &&& !w.overlapped && w.gc_fence.is_none()
        &&& if w.kind == Kind::Rollback {
            n.rollback.contains((u,other as int)) && ts == w.start_ts
                && w.last_change == LastChange::Unknown
                && (other as int == c[u].primary ==> n.aborted.contains(u))
        } else {
            n.installed.contains((u,other as int)) && n.commits[u] == ts as int
                && kind_matches(c,values,u,other as int,w.kind)
                && payload_present(q,values,u,other as int,w.kind,w.short_value)
        }
    } by {
        assert(p.writes.contains_key((other,ts)));
        assert(q.writes[(other,ts)] == p.writes[(other,ts)]);
        assert(s.lower.dom().contains(p.writes[(other,ts)].start_ts as int));
        if p.writes[(other,ts)].kind != Kind::Rollback {
            assert(payload_present(p,values,p.writes[(other,ts)].start_ts as int,
                other as int,p.writes[(other,ts)].kind,p.writes[(other,ts)].short_value));
        }
    }
    assert forall|u: int| #[trigger] n.aborted.contains(u) implies primary_fence(c,q,u) by {
        assert(s.aborted.contains(u));
        assert(primary_fence(c,p,u));
        assert(q.writes == p.writes);
    }
    assert(write_image(c,n,q,values));
    assert(reader::records_ok(q));
    assert(data_frame(p,q));
    metadata_frame(p,q);
    assert(corresponds(c,n,q,values));
}

/// Exact Cleanup/BatchRollback effects, including zero-current TTL bypass,
/// duplicate/error no-ops, and missing/mismatching-lock rollback creation.
pub proof fn cleanup_preserves(c: m::Config, s: m::State, p: Physical, values: Values,
    start: u64, key: u64, current: u64, protect: bool, mods: Seq<Modify>,
    result: Result<Option<ReleasedLock>,Error>) -> (action: m::Action)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        coupling::abort_authority(c,s,start as int,key as int),
        (mods,result) == decision::cleanup_plan(p,Seq::empty(),key,start,current,protect),
    ensures m::enabled(c,s,action),
        ghost_log::project_modifies(c,s,mods) == m::apply(c,s,action),
        m::inv(c,ghost_log::project_modifies(c,s,mods)),
        corresponds(c,ghost_log::project_modifies(c,s,mods),storage::edits(p,mods),values),
        (!p.locks.contains_key(key) || p.locks[key].start_ts != start) ==>
            storage::edits(p,mods).locks == p.locks,
{
    let action = abort_coupling::cleanup_closes(c,s,p,values,start,key,current,protect,mods,result);
    if p.locks.contains_key(key) && p.locks[key].start_ts == start {
        let l = p.locks[key];
        if current != 0 && (l.start_ts >> 18) as int + l.ttl as int >= (current >> 18) as int {
            assert(mods.len() == 0);
        } else {
            matching_preserves(c,s,p,values,key,start,!protect);
        }
    } else {
        missing_preserves(c,s,p,values,key,start,if protect {
            decision::MissingLockAction::ProtectedRollback
        } else { decision::MissingLockAction::Rollback });
    }
    action
}

/// Authentic primary status preserves the image for expiration, absence,
/// duplicate status, and the source's precise min-ts update/sentinel branches.
pub proof fn status_preserves(c: m::Config, s: m::State, p: Physical, values: Values,
    start: u64, key: u64, current: u64, caller: u64, verify: bool,
    rollback_if_not_exist: bool, mods: Seq<Modify>,
    result: Result<(TxnStatus,Option<ReleasedLock>),Error>) -> (action: m::Action)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        abort_coupling::status_request(c,s,start,key),
        (mods,result) == decision::status_plan(p,Seq::empty(),key,start,current,caller,
            verify,rollback_if_not_exist),
    ensures m::enabled(c,s,action),
        ghost_log::project_modifies(c,s,mods) == m::apply(c,s,action),
        m::inv(c,ghost_log::project_modifies(c,s,mods)),
        corresponds(c,ghost_log::project_modifies(c,s,mods),storage::edits(p,mods),values),
        abort_coupling::status_reply(c,ghost_log::project_modifies(c,s,mods),start,key,caller,result),
        (!p.locks.contains_key(key) || p.locks[key].start_ts != start) ==>
            storage::edits(p,mods).locks == p.locks,
{
    let action = abort_coupling::status_closes(c,s,p,values,start,key,current,caller,
        verify,rollback_if_not_exist,mods,result);
    assert(coupling::abort_authority(c,s,start as int,key as int));
    if p.locks.contains_key(key) && p.locks[key].start_ts == start {
        let l = p.locks[key];
        abort_coupling::matching_primary_pending(c,s,p,values,start,key);
        assert(key == l.primary);
        if ((l.start_ts >> 18) as int + l.ttl as int) < (current >> 18) as int {
            matching_preserves(c,s,p,values,key,start,true);
        } else if l.min_commit_ts != 0 && caller != u64::MAX && caller >= l.min_commit_ts {
            let next = (caller + 1) as u64;
            let minimum = if next < current { current } else { next };
            assert(minimum >= l.min_commit_ts);
            minimum_preserves(c,s,p,values,start,key,minimum);
        } else {
            assert(mods.len() == 0);
        }
    } else {
        missing_preserves(c,s,p,values,key,start,if rollback_if_not_exist {
            decision::MissingLockAction::ProtectedRollback
        } else { decision::MissingLockAction::ReturnError });
    }
    action
}

} // verus!
