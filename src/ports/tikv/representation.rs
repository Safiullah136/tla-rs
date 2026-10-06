//! Decoded CF/history correspondence at an applied, closed boundary.
//! This is a relation to maintain, not an engine promise of protocol safety.
use vstd::prelude::*;
use crate::protocol::TiKV::model as m;
use super::storage::{Physical, Kind, Lock, Write, LastChange};
use super::reader;

verus! {

/// Fixed transaction payloads. None denotes Delete; absent entries are neutral
/// Lock participants or keys outside the transaction. Scalar payloads are codec
/// identities, not a second on-disk format.
pub type Values = Map<(int, int), Option<u64>>;

pub open spec fn values_ok(c: m::Config, values: Values) -> bool {
    forall|t: int, k: int| values.dom().contains((t,k)) <==>
        c.dom().contains(t) && c[t].data_keys.contains(k)
}

pub open spec fn bounded(x: int) -> bool { 0 <= x <= u64::MAX }

pub open spec fn kind_matches(c: m::Config, values: Values, t: int, k: int, kind: Kind) -> bool {
    if c[t].data_keys.contains(k) {
        if values[(t,k)].is_some() { kind == Kind::Put } else { kind == Kind::Delete }
    } else { kind == Kind::Lock }
}

pub open spec fn payload_present(p: Physical, values: Values, t: int, k: int,
    kind: Kind, short: Option<u64>) -> bool {
    kind != Kind::Put || (values.dom().contains((t,k)) && values[(t,k)].is_some()
        && match short {
            Some(v) => v == values[(t,k)].unwrap(),
            None => p.data.contains_key((k as u64,t as u64))
                && p.data[(k as u64,t as u64)] == values[(t,k)].unwrap(),
        })
}

/// A collapsed primary rollback is represented either by its own marker or a
/// newer physical write/rollback. Both make optimistic prewrite reject. GC
/// retirement must separately preserve this fence for every still-admissible RPC.
pub open spec fn primary_fence(c: m::Config, p: Physical, t: int) -> bool {
    exists|ts: u64| #[trigger] p.writes.contains_key((c[t].primary as u64,ts))
        && ((ts as int) > t || ((ts as int) == t
            && p.writes[(c[t].primary as u64,ts)].kind == Kind::Rollback))
}

pub open spec fn lock_image(c: m::Config, s: m::State, p: Physical, values: Values) -> bool {
    &&& forall|k: int| s.locks.dom().contains(k) ==> bounded(k)
        && p.locks.contains_key(k as u64)
    &&& forall|k: u64| p.locks.contains_key(k) <==> s.locks.dom().contains(k as int)
    &&& forall|k: u64| p.locks.contains_key(k) ==> {
        let l = p.locks[k];
        let t = l.start_ts as int;
        &&& s.locks[k as int] == t
        &&& s.lower.dom().contains(t)
        &&& bounded(c[t].primary)
        &&& l.primary as int == c[t].primary
        &&& kind_matches(c,values,t,k as int,l.kind)
        &&& payload_present(p,values,t,k as int,l.kind,l.short_value)
        &&& l.min_commit_ts as int <= s.lower[t]
        &&& (k as int != c[t].primary ==> l.min_commit_ts as int <= c[t].initial_floor)
        &&& (k as int == c[t].primary ==> s.lower[t] ==
            if (l.min_commit_ts as int) > c[t].initial_floor {
                l.min_commit_ts as int
            } else { c[t].initial_floor })
        &&& (l.start_ts >> 18) as int + l.ttl as int <= u64::MAX
        &&& forall|ts: u64| p.writes.contains_key((k,ts)) ==>
            p.writes[(k,ts)].start_ts != l.start_ts
    }
}

pub open spec fn write_image(c: m::Config, s: m::State, p: Physical, values: Values) -> bool {
    &&& forall|pair: (int,int)| #[trigger] s.installed.contains(pair) ==> {
        let t = pair.0;
        let k = pair.1;
        &&& bounded(t) && bounded(k) && bounded(s.commits[t])
        &&& p.writes.contains_key((k as u64,s.commits[t] as u64))
        &&& p.writes[(k as u64,s.commits[t] as u64)].start_ts as int == t
        &&& p.writes[(k as u64,s.commits[t] as u64)].kind != Kind::Rollback
    }
    &&& forall|k: u64, ts: u64| p.writes.contains_key((k,ts)) ==> {
        let w = p.writes[(k,ts)];
        let t = w.start_ts as int;
        &&& s.lower.dom().contains(t)
        &&& c[t].keys.contains(k as int)
        &&& !w.overlapped
        &&& w.gc_fence.is_none()
        &&& if w.kind == Kind::Rollback {
            s.rollback.contains((t,k as int)) && ts == w.start_ts
                && w.last_change == LastChange::Unknown
                && (k as int == c[t].primary ==> s.aborted.contains(t))
        } else {
            s.installed.contains((t,k as int)) && s.commits[t] == ts as int
                && kind_matches(c,values,t,k as int,w.kind)
                && payload_present(p,values,t,k as int,w.kind,w.short_value)
        }
    }
    &&& forall|t: int| s.aborted.contains(t) ==> primary_fence(c,p,t)
}

/// Retained-history epochs keep every producer-created shortcut target. The
/// generic reader also handles collected targets; GC retirement is a separate
/// external lifecycle boundary, not an assumed result of a command handler.
pub open spec fn retained_targets(p: Physical) -> bool {
    forall|k: u64, ts: u64| p.writes.contains_key((k,ts))
        && !reader::is_data(p.writes[(k,ts)]) ==> match p.writes[(k,ts)].last_change {
            LastChange::Exist { ts: target, .. } => p.writes.contains_key((k,target)),
            _ => true,
        }
}

/// LastChange pointers on a prepared neutral lock are already meaningful before
/// commit copies them into CF_WRITE. Other write kinds never use those pointers.
pub open spec fn prepared_metadata(p: Physical) -> bool {
    forall|k: u64| p.locks.contains_key(k) && p.locks[k].kind == Kind::Lock ==> {
        let l = p.locks[k];
        match l.last_change {
            LastChange::Unknown => true,
            LastChange::NotExist => reader::no_remaining_value(p,k,l.start_ts),
            LastChange::Exist { ts, estimated } => {
                &&& ts <= l.start_ts
                &&& ts > 0
                &&& estimated > 0
                &&& estimated <= l.start_ts
                &&& p.writes.contains_key((k,ts))
                &&& reader::is_data(p.writes[(k,ts)])
                &&& reader::no_data_between(p,k,ts,l.start_ts)
            },
        }
    }
}

/// Only a live primary lock can have raised the aggregate floor. Removing that
/// primary decides the transaction; a fresh primary cannot inherit a phantom push.
pub open spec fn floor_provenance(c: m::Config, s: m::State) -> bool {
    forall|t: int| m::pending(s,t) && !m::owns(s,t,c[t].primary) ==>
        s.lower[t] == c[t].initial_floor
}

pub open spec fn corresponds(c: m::Config, s: m::State, p: Physical, values: Values) -> bool {
    &&& s.clock <= u64::MAX
    &&& floor_provenance(c,s)
    &&& values_ok(c,values)
    &&& lock_image(c,s,p,values)
    &&& write_image(c,s,p,values)
    &&& reader::records_ok(p)
    &&& reader::metadata_ok(p)
    &&& retained_targets(p)
    &&& prepared_metadata(p)
}

pub proof fn initial_correspondence(c: m::Config, values: Values)
    requires m::config_ok(c), values_ok(c,values),
    ensures corresponds(c,m::initial(),super::storage::empty(),values),
{}

pub proof fn lock_owner(c: m::Config, s: m::State, p: Physical, values: Values, key: u64, t: int)
    requires corresponds(c,s,p,values),
    ensures m::owns(s,t,key as int) <==>
        (p.locks.contains_key(key) && p.locks[key].start_ts as int == t),
{}

pub proof fn installed_record(c: m::Config, s: m::State, p: Physical, values: Values,
    t: int, key: u64)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        s.installed.contains((t,key as int)),
    ensures p.writes.contains_key((key,s.commits[t] as u64)),
        p.writes[(key,s.commits[t] as u64)].start_ts as int == t,
        p.writes[(key,s.commits[t] as u64)].kind != Kind::Rollback,
        s.commits[t] > t,
{}

} // verus!
