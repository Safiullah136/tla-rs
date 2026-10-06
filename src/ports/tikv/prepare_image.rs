//! Retained physical-image preservation for exact optimistic preparation and
//! commit effects. LastChange comes from the source MAX seek and its real
//! write.next statistic; neither metadata integrity nor a post-image is assumed.
use vstd::prelude::*;
use crate::protocol::TiKV::model as m;
use super::storage::{self, Physical, Modify, Kind, LastChange};
use super::types::{Mutation, MutationKind, TransactionProperties, OldValue, Error, ReleasedLock};
use super::representation::*;
use super::{coupling, prewrite, decision, reader, read_coupling, ghost_log};

verus! {

/// Inclusive form of the prepared-lock metadata invariant. Commit makes both
/// timestamp bounds strict by placing this metadata after the owner's start.
pub open spec fn change_valid(p: Physical, key: u64, bound: u64, change: LastChange) -> bool {
    match change {
        LastChange::Unknown => true,
        LastChange::NotExist => reader::no_remaining_value(p,key,bound),
        LastChange::Exist { ts, estimated } => {
            &&& 0 < ts <= bound
            &&& 0 < estimated <= bound
            &&& p.writes.contains_key((key,ts))
            &&& reader::is_data(p.writes[(key,ts)])
            &&& reader::no_data_between(p,key,ts,bound)
        },
    }
}

/// Each adjacent seek strictly decreases the positive physical timestamp.
/// A successful scan leaves a positive timestamp for its final Put, so adding
/// the source's one extra step cannot overflow or exceed the initial bound.
pub proof fn data_nexts_bound(p: Physical, key: u64, bound: u64, limit: u64)
    requires reader::records_ok(p), reader::metadata_ok(p),
    ensures reader::data_nexts(p,key,bound,limit) <= bound,
        reader::data_record(p,key,bound,limit).is_some() ==>
            reader::data_nexts(p,key,bound,limit) < bound,
    decreases bound,
{
    reader::last_write_observation(p,key,bound);
    reveal_with_fuel(reader::data_nexts,1);
    reveal_with_fuel(reader::data_record,1);
    match storage::last_write(p,key,bound) {
        None => {},
        Some((ts,w)) => {
            assert(0 < ts <= bound);
            if reader::fence_ok(w,limit) && !reader::is_data(w) {
                match w.last_change {
                    LastChange::NotExist => {},
                    LastChange::Exist { estimated, .. } if estimated >= reader::SEEK_BOUND => {},
                    _ => data_nexts_bound(p,key,(ts-1) as u64,limit),
                }
            }
        },
    }
}

/// Extending a bound over exclusively neutral records preserves both absence
/// and a retained shortcut. This is used for the MAX-seek result at prewrite
/// and for copying a prepared neutral lock into its later commit record.
pub proof fn change_extend(p: Physical, key: u64, lower: u64, upper: u64, change: LastChange)
    requires lower <= upper, change_valid(p,key,lower,change),
        reader::no_data_between(p,key,lower,upper),
        forall|ts: u64| p.writes.contains_key((key,ts)) ==> p.writes[(key,ts)].gc_fence.is_none(),
    ensures change_valid(p,key,upper,change),
{
    if change == LastChange::NotExist {
        assert forall|ts: u64| ts <= upper && p.writes.contains_key((key,ts))
            && p.writes[(key,ts)].kind == Kind::Put implies
            !reader::fence_ok(p.writes[(key,ts)],upper)
            || exists|d: u64| ts < d && d <= upper && p.writes.contains_key((key,d))
                && reader::is_data(p.writes[(key,d)]) by {
            assert(ts <= lower);
            assert(reader::fence_ok(p.writes[(key,ts)],lower));
            let d = choose|d: u64| ts < d && d <= lower && p.writes.contains_key((key,d))
                && reader::is_data(p.writes[(key,d)]);
            assert(ts < d && d <= upper);
        }
    }
}

/// Equality only below the inspected bound is enough to transport metadata.
/// In particular, adding a later commit cannot alter an older shortcut.
pub proof fn change_frame(p: Physical, q: Physical, key: u64, bound: u64, change: LastChange)
    requires change_valid(p,key,bound,change),
        forall|ts: u64| ts <= bound ==> (
            p.writes.contains_key((key,ts)) == q.writes.contains_key((key,ts))
            && (p.writes.contains_key((key,ts)) ==> p.writes[(key,ts)] == q.writes[(key,ts)])),
    ensures change_valid(q,key,bound,change),
{
    if change == LastChange::NotExist {
        assert forall|ts: u64| ts <= bound && q.writes.contains_key((key,ts))
            && q.writes[(key,ts)].kind == Kind::Put implies
            !reader::fence_ok(q.writes[(key,ts)],bound)
            || exists|d: u64| ts < d && d <= bound && q.writes.contains_key((key,d))
                && reader::is_data(q.writes[(key,d)]) by {
            if reader::fence_ok(p.writes[(key,ts)],bound) {
                let d = choose|d: u64| ts < d && d <= bound && p.writes.contains_key((key,d))
                    && reader::is_data(p.writes[(key,d)]);
                assert(q.writes.contains_key((key,d)));
            }
        }
    }
}

/// The exact latest-record calculation, including the Unknown scan and its
/// counted near-seeks. Retained targets are used only for a copied Exist tag.
pub proof fn checked_change_valid(p: Physical, props: TransactionProperties, key: u64)
    requires reader::records_ok(p), reader::metadata_ok(p), retained_targets(p),
        read_coupling::unfenced(p),
        forall|ts: u64| p.writes.contains_key((key,ts)) ==> ts <= props.start_ts,
    ensures change_valid(p,key,props.start_ts,prewrite::checked_change(p,props,key)),
{
    reader::last_write_observation(p,key,u64::MAX);
    match storage::last_write(p,key,u64::MAX) {
        None => {},
        Some((commit,w)) => {
            assert(0 < commit <= props.start_ts);
            assert(reader::no_data_between(p,key,commit,props.start_ts));
            let change = reader::next_change_result(p,key,w,props.start_ts,commit);
            if reader::is_data(w) {
                assert(change_valid(p,key,commit,change));
            } else {
                match w.last_change {
                    LastChange::NotExist => {
                        assert(change_valid(p,key,commit,change));
                    },
                    LastChange::Exist { ts, estimated } => {
                        assert(0 < estimated < commit);
                        assert(estimated + 1 <= commit <= u64::MAX);
                        assert(p.writes.contains_key((key,ts)));
                        assert(change_valid(p,key,commit,change));
                    },
                    LastChange::Unknown => {
                        read_coupling::data_record_observation(p,key,commit,props.start_ts);
                        data_nexts_bound(p,key,commit,props.start_ts);
                        match reader::data_record(p,key,commit,props.start_ts) {
                            None => {
                                assert(reader::no_remaining_value(p,key,commit));
                            },
                            Some((found,ts)) => {
                                assert(p.writes.contains_key((key,ts)));
                                assert(ts > 0);
                                assert(reader::data_nexts(p,key,commit,props.start_ts) + 1 <= commit);
                            },
                        }
                        assert(change_valid(p,key,commit,change));
                    },
                }
            }
            change_extend(p,key,commit,props.start_ts,change);
        },
    }
}

pub proof fn preparation_change_valid(c: m::Config, s: m::State, p: Physical, values: Values,
    props: TransactionProperties, mutation: Mutation)
    requires corresponds(c,s,p,values),
        prewrite::versions_conflict_free(p,mutation.key,props.start_ts),
    ensures change_valid(p,mutation.key,props.start_ts,
        prewrite::fresh_lock(props,mutation,prewrite::preparation_change(p,props,mutation.key)).last_change),
{
    if props.last_change_enabled && mutation.kind == MutationKind::Lock && !props.skip_constraint_check {
        assert(read_coupling::unfenced(p));
        checked_change_valid(p,props,mutation.key);
    }
}

/// Keep the physical fold out of the quantified image proofs. A long default-CF
/// value is staged before PutLock, exactly as in the source.
proof fn prewrite_footprint(p: Physical, props: TransactionProperties,
    mutation: Mutation, change: LastChange)
    requires mutation.kind != MutationKind::CheckNotExists,
    ensures {
        let image = storage::edits(p,prewrite::fresh_mods(props,mutation,change));
        &&& image.locks == p.locks.insert(mutation.key,prewrite::fresh_lock(props,mutation,change))
        &&& image.writes == p.writes
        &&& image.data == if prewrite::has_value(mutation) && !mutation.short {
            p.data.insert((mutation.key,props.start_ts),mutation.value)
        } else { p.data }
    },
{
    let put_lock = Modify::PutLock { key: mutation.key,
        lock: prewrite::fresh_lock(props,mutation,change) };
    reveal_with_fuel(storage::edits,3);
    if prewrite::has_value(mutation) && !mutation.short {
        let put_value = Modify::PutValue { key: mutation.key, ts: props.start_ts,
            value: mutation.value };
        assert(prewrite::fresh_mods(props,mutation,change) == seq![put_value,put_lock]);
        assert(seq![put_value,put_lock].drop_last() == seq![put_value]);
        assert(seq![put_value].drop_last() == Seq::<Modify>::empty());
    } else {
        assert(prewrite::fresh_mods(props,mutation,change) == seq![put_lock]);
        assert(seq![put_lock].drop_last() == Seq::<Modify>::empty());
    }
}

/// A successful MAX seek excludes a physical record of this attempt, not its
/// logical rollback history. A collapsed secondary rollback may remain logical.
proof fn prewrite_no_record(p: Physical, key: u64, start: u64)
    requires reader::records_ok(p), prewrite::versions_conflict_free(p,key,start),
    ensures forall|ts: u64| p.writes.contains_key((key,ts)) ==>
        p.writes[(key,ts)].start_ts != start,
{
    assert forall|ts: u64| p.writes.contains_key((key,ts)) implies
        p.writes[(key,ts)].start_ts != start by {
        let w = p.writes[(key,ts)];
        assert(ts <= start);
        if w.start_ts == start {
            if w.kind == Kind::Rollback {
                assert(ts == start);
                assert(p.writes[(key,start)].kind != Kind::Rollback);
            } else {
                assert(ts > w.start_ts);
            }
        }
    }
}

proof fn prewrite_lock_image(c: m::Config, s: m::State, p: Physical, image: Physical,
    values: Values, props: TransactionProperties, mutation: Mutation, change: LastChange)
    requires m::wf(c,s), floor_provenance(c,s), values_ok(c,values),
        lock_image(c,s,p,values), write_image(c,s,p,values),
        coupling::prewrite_request(c,s,values,props,mutation),
        mutation.kind != MutationKind::CheckNotExists,
        !p.locks.contains_key(mutation.key),
        prewrite::versions_conflict_free(p,mutation.key,props.start_ts),
        forall|ts: u64| p.writes.contains_key((mutation.key,ts)) ==>
            p.writes[(mutation.key,ts)].start_ts != props.start_ts,
        image.locks == p.locks.insert(mutation.key,prewrite::fresh_lock(props,mutation,change)),
        image.writes == p.writes,
        image.data == if prewrite::has_value(mutation) && !mutation.short {
            p.data.insert((mutation.key,props.start_ts),mutation.value)
        } else { p.data },
    ensures lock_image(c,m::apply(c,s,m::Action::Prewrite {
            txn: props.start_ts as int, key: mutation.key as int }),image,values),
        floor_provenance(c,m::apply(c,s,m::Action::Prewrite {
            txn: props.start_ts as int, key: mutation.key as int })),
{
    let t = props.start_ts as int;
    let k = mutation.key as int;
    let after = m::apply(c,s,m::Action::Prewrite { txn: t, key: k });
    let lock = prewrite::fresh_lock(props,mutation,change);
    assert(s.lower.dom().contains(t));
    assert(c.dom().contains(t));
    assert(!s.locks.dom().contains(k));
    if k == c[t].primary {
        if s.commits.dom().contains(t) {
            assert(s.installed.contains((t,k)));
            let ts = s.commits[t] as u64;
            assert(p.writes.contains_key((mutation.key,ts)));
            assert(p.writes[(mutation.key,ts)].start_ts == props.start_ts);
            assert(false);
        }
        if s.aborted.contains(t) {
            assert(primary_fence(c,p,t));
            let ts = choose|ts: u64| #[trigger] p.writes.contains_key((c[t].primary as u64,ts))
                && ((ts as int) > t || ((ts as int) == t
                    && p.writes[(c[t].primary as u64,ts)].kind == Kind::Rollback));
            assert(c[t].primary as u64 == mutation.key);
            assert(ts <= props.start_ts);
            assert(ts == props.start_ts);
            assert(p.writes[(mutation.key,ts)].kind != Kind::Rollback);
            assert(false);
        }
        assert(m::pending(s,t));
        assert(!m::owns(s,t,c[t].primary));
        assert(s.lower[t] == c[t].initial_floor);
    }
    assert forall|owner: int| m::pending(after,owner)
        && !m::owns(after,owner,c[owner].primary) implies
        after.lower[owner] == c[owner].initial_floor by {
        assert(m::pending(s,owner));
        if m::owns(s,owner,c[owner].primary) {
            assert(c[owner].primary != k);
            assert(m::owns(after,owner,c[owner].primary));
        }
        assert(!m::owns(s,owner,c[owner].primary));
    }
    assert forall|other: int| after.locks.dom().contains(other) implies
        bounded(other) && image.locks.contains_key(other as u64) by {
        if other != k {
            assert(s.locks.dom().contains(other));
            assert(bounded(other));
            assert(other as u64 as int == other);
            assert(p.locks.contains_key(other as u64)
                <==> s.locks.dom().contains(other as u64 as int));
            assert(p.locks.contains_key(other as u64));
        }
    }
    assert forall|other: u64| image.locks.contains_key(other) <==>
        after.locks.dom().contains(other as int) by {
        assert(p.locks.contains_key(other) <==> s.locks.dom().contains(other as int));
    }
    assert forall|other: u64| image.locks.contains_key(other) implies {
        let l = image.locks[other];
        let owner = l.start_ts as int;
        &&& after.locks[other as int] == owner
        &&& after.lower.dom().contains(owner)
        &&& bounded(c[owner].primary)
        &&& l.primary as int == c[owner].primary
        &&& kind_matches(c,values,owner,other as int,l.kind)
        &&& payload_present(image,values,owner,other as int,l.kind,l.short_value)
        &&& l.min_commit_ts as int <= after.lower[owner]
        &&& (other as int != c[owner].primary ==> l.min_commit_ts as int <= c[owner].initial_floor)
        &&& (other as int == c[owner].primary ==> after.lower[owner] ==
            if l.min_commit_ts as int > c[owner].initial_floor {
                l.min_commit_ts as int
            } else { c[owner].initial_floor })
        &&& (l.start_ts >> 18) as int + l.ttl as int <= u64::MAX
        &&& forall|ts: u64| image.writes.contains_key((other,ts)) ==>
            image.writes[(other,ts)].start_ts != l.start_ts
    } by {
        let l = image.locks[other];
        if other == mutation.key {
            assert(l == lock);
            assert(bounded(c[t].primary));
            if l.kind == Kind::Put {
                assert(c[t].data_keys.contains(k));
                assert(values.dom().contains((t,k)));
                assert(prewrite::has_value(mutation));
                assert(values[(t,k)] == Some(mutation.value));
            }
        } else {
            assert(p.locks.contains_key(other));
            assert(l == p.locks[other]);
            assert(payload_present(p,values,l.start_ts as int,other as int,l.kind,l.short_value));
            if l.kind == Kind::Put && l.short_value.is_none() {
                assert(image.data.contains_key((other,l.start_ts)));
                assert(image.data[(other,l.start_ts)] == p.data[(other,l.start_ts)]);
            }
        }
    }
}

proof fn prewrite_other_image(c: m::Config, s: m::State, p: Physical, image: Physical,
    values: Values, props: TransactionProperties, mutation: Mutation, change: LastChange)
    requires write_image(c,s,p,values), reader::records_ok(p), reader::metadata_ok(p),
        retained_targets(p), prepared_metadata(p), props.start_ts > 0,
        image.locks == p.locks.insert(mutation.key,prewrite::fresh_lock(props,mutation,change)),
        image.writes == p.writes,
        image.data == if prewrite::has_value(mutation) && !mutation.short {
            p.data.insert((mutation.key,props.start_ts),mutation.value)
        } else { p.data },
        forall|ts: u64| p.writes.contains_key((mutation.key,ts)) ==>
            p.writes[(mutation.key,ts)].start_ts != props.start_ts,
        change_valid(p,mutation.key,props.start_ts,
            prewrite::fresh_lock(props,mutation,change).last_change),
    ensures write_image(c,m::apply(c,s,m::Action::Prewrite {
            txn: props.start_ts as int, key: mutation.key as int }),image,values),
        reader::records_ok(image), reader::metadata_ok(image),
        retained_targets(image), prepared_metadata(image),
{
    assert forall|pair: (int,int)| #[trigger] s.installed.contains(pair) implies {
        let owner = pair.0;
        let key = pair.1;
        &&& bounded(owner) && bounded(key) && bounded(s.commits[owner])
        &&& image.writes.contains_key((key as u64,s.commits[owner] as u64))
        &&& image.writes[(key as u64,s.commits[owner] as u64)].start_ts as int == owner
        &&& image.writes[(key as u64,s.commits[owner] as u64)].kind != Kind::Rollback
    } by {
        assert(p.writes.contains_key((pair.1 as u64,s.commits[pair.0] as u64)));
    }
    assert forall|owner: int| s.aborted.contains(owner) implies primary_fence(c,image,owner) by {
        assert(primary_fence(c,p,owner));
    }
    assert forall|other: u64, ts: u64| image.writes.contains_key((other,ts))
        && image.writes[(other,ts)].kind != Kind::Rollback implies {
        let w = image.writes[(other,ts)];
        payload_present(image,values,w.start_ts as int,other as int,w.kind,w.short_value)
    } by {
        let w = p.writes[(other,ts)];
        assert(other != mutation.key || w.start_ts != props.start_ts);
        assert(payload_present(p,values,w.start_ts as int,other as int,w.kind,w.short_value));
        if w.kind == Kind::Put && w.short_value.is_none() {
            assert(image.data.contains_key((other,w.start_ts)));
            assert(image.data[(other,w.start_ts)] == p.data[(other,w.start_ts)]);
        }
    }
    assert forall|other: u64, ts: u64| image.writes.contains_key((other,ts)) implies {
        let w = image.writes[(other,ts)];
        let owner = w.start_ts as int;
        &&& s.lower.dom().contains(owner)
        &&& c[owner].keys.contains(other as int)
        &&& !w.overlapped
        &&& w.gc_fence.is_none()
        &&& if w.kind == Kind::Rollback {
            s.rollback.contains((owner,other as int)) && ts == w.start_ts
                && w.last_change == LastChange::Unknown
                && (other as int == c[owner].primary ==> s.aborted.contains(owner))
        } else {
            s.installed.contains((owner,other as int)) && s.commits[owner] == ts as int
                && kind_matches(c,values,owner,other as int,w.kind)
                && payload_present(image,values,owner,other as int,w.kind,w.short_value)
        }
    } by {
        assert(p.writes.contains_key((other,ts)));
        assert(image.writes[(other,ts)] == p.writes[(other,ts)]);
    }
    assert(write_image(c,s,image,values));
    assert forall|other: u64| image.locks.contains_key(other) implies {
        image.locks[other].start_ts > 0 && image.locks[other].kind != Kind::Rollback
    } by {
        if other != mutation.key {
            assert(p.locks.contains_key(other));
        }
    }
    assert forall|other: u64| image.locks.contains_key(other)
        && image.locks[other].kind == Kind::Lock implies
        change_valid(image,other,image.locks[other].start_ts,image.locks[other].last_change) by {
        let l = image.locks[other];
        if other == mutation.key {
            assert(change_valid(p,other,l.start_ts,l.last_change));
        } else {
            assert(p.locks.contains_key(other));
            assert(change_valid(p,other,l.start_ts,l.last_change));
        }
        change_frame(p,image,other,l.start_ts,l.last_change);
    }
}

/// Source errors, duplicate locks and CheckNotExists stage no modifications.
/// Fresh Put/Insert stores either a short value or the exact default-CF value;
/// Delete and neutral Lock only install the decoded lock record.
pub proof fn prewrite_preserves(c: m::Config, s: m::State, p: Physical, values: Values,
    props: TransactionProperties, mutation: Mutation, mods: Seq<Modify>,
    result: Result<(u64,OldValue),Error>) -> (action: m::Action)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        coupling::prewrite_request(c,s,values,props,mutation),
        coupling::constraint_skip_justified(p,props,mutation),
        match result {
            Err(_) => mods.len() == 0,
            Ok((minimum,value)) => minimum == 0 && prewrite::success_effect(
                p,Seq::empty(),mods,props,mutation,value),
        },
    ensures m::enabled(c,s,action),
        ghost_log::project_modifies(c,s,mods) == m::apply(c,s,action),
        m::inv(c,ghost_log::project_modifies(c,s,mods)),
        corresponds(c,ghost_log::project_modifies(c,s,mods),storage::edits(p,mods),values),
{
    hide(prewrite::success_effect);
    hide(prewrite::preparation_change);
    let action = coupling::prewrite_closes(c,s,p,values,props,mutation,mods,result);
    if mods.len() != 0 {
        let change = prewrite::preparation_change(p,props,mutation.key);
        let image = storage::edits(p,mods);
        assert(result.is_ok() && !p.locks.contains_key(mutation.key)
            && mutation.kind != MutationKind::CheckNotExists
            && mods == prewrite::fresh_mods(props,mutation,change)
            && prewrite::versions_conflict_free(p,mutation.key,props.start_ts)) by {
            reveal(prewrite::success_effect);
            if props.skip_constraint_check {
                assert forall|ts: u64| !p.writes.contains_key((mutation.key,ts)) by {}
            }
        }
        coupling::project_prewrite(c,s,values,props,mutation,change);
        prewrite_footprint(p,props,mutation,change);
        prewrite_no_record(p,mutation.key,props.start_ts);
        preparation_change_valid(c,s,p,values,props,mutation);
        prewrite_lock_image(c,s,p,image,values,props,mutation,change);
        prewrite_other_image(c,s,p,image,values,props,mutation,change);
    } else {
        assert(mods == Seq::<Modify>::empty());
        reveal_with_fuel(storage::edits,1);
        reveal_with_fuel(ghost_log::project_modifies,1);
    }
    action
}

/// The lock-order invariant orders every old nonrollback record, not just data
/// records. Later rollback markers are harmless because make_rollback stores
/// Unknown; retained targets therefore remain untouched by this insertion.
pub proof fn commit_metadata(c: m::Config, s: m::State, p: Physical, values: Values,
    start: u64, key: u64, timestamp: u64)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        p.locks.contains_key(key), p.locks[key].start_ts == start,
        start < timestamp,
        !p.writes.contains_key((key,timestamp)),
    ensures {
        let mods = seq![Modify::PutWrite { key, ts: timestamp,
            write: decision::commit_write(p.locks[key],start) },Modify::DeleteLock { key }];
        let image = storage::edits(p,mods);
        reader::records_ok(image) && reader::metadata_ok(image)
            && retained_targets(image) && prepared_metadata(image)
    },
{
    let lock = p.locks[key];
    let write = decision::commit_write(lock,start);
    let mods = seq![Modify::PutWrite { key, ts: timestamp, write },Modify::DeleteLock { key }];
    let image = storage::edits(p,mods);
    reveal_with_fuel(storage::edits,3);
    assert(image.writes == p.writes.insert((key,timestamp),write));
    assert(image.locks == p.locks.remove(key));
    lock_owner(c,s,p,values,key,start as int);
    assert forall|ts: u64| p.writes.contains_key((key,ts))
        && p.writes[(key,ts)].kind != Kind::Rollback implies ts < start by {
        let old = p.writes[(key,ts)];
        assert(s.installed.contains((old.start_ts as int,key as int)));
        assert(s.commits[old.start_ts as int] < s.locks[key as int]);
    }
    assert forall|other: u64, ts: u64| p.writes.contains_key((other,ts)) implies
        p.writes[(other,ts)].gc_fence.is_none()
        && (p.writes[(other,ts)].kind == Kind::Rollback ==>
            p.writes[(other,ts)].last_change == LastChange::Unknown) by {}
    commit_metadata_frame(p,image,key,start,timestamp);
}

/// Metadata only needs the lock-order consequence, not the complete symbolic
/// invariant while reasoning about every retained LastChange target.
proof fn commit_metadata_frame(p: Physical, image: Physical,
    key: u64, start: u64, timestamp: u64)
    requires reader::records_ok(p), reader::metadata_ok(p),
        retained_targets(p), prepared_metadata(p),
        p.locks.contains_key(key), p.locks[key].start_ts == start,
        start < timestamp, !p.writes.contains_key((key,timestamp)),
        image.writes == p.writes.insert((key,timestamp),
            decision::commit_write(p.locks[key],start)),
        image.locks == p.locks.remove(key), image.data == p.data,
        forall|other: u64, ts: u64| p.writes.contains_key((other,ts)) ==>
            p.writes[(other,ts)].gc_fence.is_none()
            && (p.writes[(other,ts)].kind == Kind::Rollback ==>
                p.writes[(other,ts)].last_change == LastChange::Unknown),
        forall|ts: u64| p.writes.contains_key((key,ts))
            && p.writes[(key,ts)].kind != Kind::Rollback ==> ts < start,
    ensures reader::records_ok(image), reader::metadata_ok(image),
        retained_targets(image), prepared_metadata(image),
{
    let lock = p.locks[key];
    let write = decision::commit_write(lock,start);
    assert forall|other: u64, ts: u64| image.writes.contains_key((other,ts)) implies {
        let w = image.writes[(other,ts)];
        reader::is_data(w) || match w.last_change {
            LastChange::Unknown => true,
            LastChange::NotExist => reader::no_remaining_value(image,other,ts),
            LastChange::Exist { ts: target, estimated } => {
                &&& 0 < target < ts
                &&& 0 < estimated < ts
                &&& reader::no_data_between(image,other,target,ts)
                &&& image.writes.contains_key((other,target))
                &&& reader::is_data(image.writes[(other,target)])
            },
        }
    } by {
        let w = image.writes[(other,ts)];
        if other == key && ts == timestamp {
            if !reader::is_data(write) {
                assert(lock.kind == Kind::Lock);
                assert(change_valid(p,key,start,lock.last_change));
                change_frame(p,image,key,start,lock.last_change);
                assert(reader::no_data_between(image,key,start,timestamp));
                change_extend(image,key,start,timestamp,lock.last_change);
                match lock.last_change {
                    LastChange::Exist { ts: target, estimated } => {
                        assert(target <= start < timestamp);
                        assert(estimated <= start < timestamp);
                    },
                    _ => {},
                }
            }
        } else if !reader::is_data(w) {
            if w.kind == Kind::Rollback {
                assert(w.last_change == LastChange::Unknown);
            } else {
                assert(other != key || ts < start);
                assert(change_valid(p,other,ts,w.last_change));
                change_frame(p,image,other,ts,w.last_change);
            }
        }
    }
    assert(reader::metadata_ok(image));
    assert(retained_targets(image));
    assert forall|other: u64| image.locks.contains_key(other)
        && image.locks[other].kind == Kind::Lock implies
        change_valid(image,other,image.locks[other].start_ts,image.locks[other].last_change) by {
        assert(other != key);
        let l = p.locks[other];
        assert(change_valid(p,other,l.start_ts,l.last_change));
        change_frame(p,image,other,l.start_ts,l.last_change);
    }
    assert(prepared_metadata(image));
}

/// Unfold only the two actual edits, including the empty prefix. The resulting
/// field equations are sufficient for the separate lock and write image proofs.
proof fn commit_footprint(c: m::Config, s: m::State, p: Physical,
    start: u64, key: u64, timestamp: u64)
    requires c.dom().contains(start as int), p.locks[key].kind != Kind::Rollback,
    ensures {
        let mods = seq![Modify::PutWrite { key, ts: timestamp,
            write: decision::commit_write(p.locks[key],start) },Modify::DeleteLock { key }];
        &&& ghost_log::project_modifies(c,s,mods) == m::State {
            locks: s.locks.remove(key as int),
            installed: s.installed.insert((start as int,key as int)),
            commits: if key as int == c[start as int].primary {
                s.commits.insert(start as int,timestamp as int)
            } else { s.commits }, ..s }
        &&& storage::edits(p,mods) == Physical {
            locks: p.locks.remove(key),
            writes: p.writes.insert((key,timestamp),decision::commit_write(p.locks[key],start)),
            data: p.data }
    },
{
    let put = Modify::PutWrite { key, ts: timestamp,
        write: decision::commit_write(p.locks[key],start) };
    let unlock = Modify::DeleteLock { key };
    reveal_with_fuel(ghost_log::project_modifies,3);
    reveal_with_fuel(storage::edits,3);
    assert(seq![put,unlock].drop_last() == seq![put]);
    assert(seq![put].drop_last() == Seq::<Modify>::empty());
    assert(ghost_log::project_modifies(c,s,seq![put,unlock]) ==
        ghost_log::project_modify(c,ghost_log::project_modify(c,s,put),unlock));
    assert(storage::edits(p,seq![put,unlock]) ==
        storage::edit(storage::edit(p,put),unlock));
}

/// Existing committed records precede the lock owner. A rollback at its commit
/// ticket would instead equate that ticket with another begun transaction.
proof fn commit_slot_free(c: m::Config, s: m::State, p: Physical, values: Values,
    start: u64, key: u64, timestamp: u64)
    requires m::wf(c,s), m::lock_order(s), lock_image(c,s,p,values),
        write_image(c,s,p,values), p.locks.contains_key(key), p.locks[key].start_ts == start,
        s.tickets.dom().contains(start as int), s.tickets[start as int] == timestamp as int,
    ensures start < timestamp, !p.writes.contains_key((key,timestamp)),
{
    let t = start as int;
    assert(s.locks.dom().contains(key as int));
    assert(s.locks[key as int] == t);
    assert(start < timestamp);
    if p.writes.contains_key((key,timestamp)) {
        let w = p.writes[(key,timestamp)];
        if w.kind == Kind::Rollback {
            assert(w.start_ts == timestamp);
            assert(s.lower.dom().contains(timestamp as int));
            assert(s.tickets[t] != timestamp as int);
        } else {
            assert(s.installed.contains((w.start_ts as int,key as int)));
            assert(s.commits[w.start_ts as int] == timestamp as int);
            assert(s.commits[w.start_ts as int] < s.locks[key as int]);
        }
    }
}

proof fn commit_lock_image(c: m::Config, s: m::State, after: m::State,
    p: Physical, image: Physical, values: Values, start: u64, key: u64, timestamp: u64)
    requires floor_provenance(c,s), lock_image(c,s,p,values),
        p.locks.contains_key(key), p.locks[key].start_ts == start,
        after == (m::State { locks: s.locks.remove(key as int),
            installed: s.installed.insert((start as int,key as int)),
            commits: if key as int == c[start as int].primary {
                s.commits.insert(start as int,timestamp as int)
            } else { s.commits }, ..s }),
        after.commits.dom().contains(start as int),
        image.locks == p.locks.remove(key), image.data == p.data,
        image.writes == p.writes.insert((key,timestamp),decision::commit_write(p.locks[key],start)),
    ensures lock_image(c,after,image,values), floor_provenance(c,after),
{
    let t = start as int;
    assert(s.locks[key as int] == t);
    assert forall|owner: int| m::pending(after,owner)
        && !m::owns(after,owner,c[owner].primary) implies
        after.lower[owner] == c[owner].initial_floor by {
        assert(owner != t);
        assert(m::pending(s,owner));
        if m::owns(s,owner,c[owner].primary) {
            assert(c[owner].primary != key as int);
            assert(m::owns(after,owner,c[owner].primary));
        }
        assert(!m::owns(s,owner,c[owner].primary));
    }
    assert forall|other: int| after.locks.dom().contains(other) implies
        bounded(other) && image.locks.contains_key(other as u64) by {
        assert(s.locks.dom().contains(other));
        assert(other != key as int);
        assert(bounded(other));
        assert(other as u64 != key);
    }
    assert forall|other: u64| image.locks.contains_key(other) <==>
        after.locks.dom().contains(other as int) by {
        assert(p.locks.contains_key(other) <==> s.locks.dom().contains(other as int));
    }
    assert forall|other: u64| image.locks.contains_key(other) implies {
        let l = image.locks[other];
        let owner = l.start_ts as int;
        &&& after.locks[other as int] == owner
        &&& after.lower.dom().contains(owner)
        &&& bounded(c[owner].primary)
        &&& l.primary as int == c[owner].primary
        &&& kind_matches(c,values,owner,other as int,l.kind)
        &&& payload_present(image,values,owner,other as int,l.kind,l.short_value)
        &&& l.min_commit_ts as int <= after.lower[owner]
        &&& (other as int != c[owner].primary ==> l.min_commit_ts as int <= c[owner].initial_floor)
        &&& (other as int == c[owner].primary ==> after.lower[owner] ==
            if l.min_commit_ts as int > c[owner].initial_floor {
                l.min_commit_ts as int
            } else { c[owner].initial_floor })
        &&& (l.start_ts >> 18) as int + l.ttl as int <= u64::MAX
        &&& forall|ts: u64| image.writes.contains_key((other,ts)) ==>
            image.writes[(other,ts)].start_ts != l.start_ts
    } by {
        assert(other != key);
        assert(p.locks.contains_key(other));
        assert(image.locks[other] == p.locks[other]);
        assert forall|ts: u64| image.writes.contains_key((other,ts)) implies
            image.writes[(other,ts)].start_ts != image.locks[other].start_ts by {
            assert(p.writes.contains_key((other,ts)));
            assert(image.writes[(other,ts)] == p.writes[(other,ts)]);
        }
    }
}

proof fn commit_write_image(c: m::Config, s: m::State, after: m::State,
    p: Physical, image: Physical, values: Values, start: u64, key: u64, timestamp: u64)
    requires m::wf(c,s), lock_image(c,s,p,values), write_image(c,s,p,values),
        p.locks.contains_key(key), p.locks[key].start_ts == start,
        p.locks[key].kind != Kind::Rollback, !p.writes.contains_key((key,timestamp)),
        after == (m::State { locks: s.locks.remove(key as int),
            installed: s.installed.insert((start as int,key as int)),
            commits: if key as int == c[start as int].primary {
                s.commits.insert(start as int,timestamp as int)
            } else { s.commits }, ..s }),
        after.commits.dom().contains(start as int), after.commits[start as int] == timestamp as int,
        image.data == p.data,
        image.writes == p.writes.insert((key,timestamp),decision::commit_write(p.locks[key],start)),
    ensures write_image(c,after,image,values),
{
    let t = start as int;
    let k = key as int;
    let write = decision::commit_write(p.locks[key],start);
    assert(s.locks.dom().contains(k));
    assert(s.locks[k] == t);
    assert(!s.installed.contains((t,k)));
    if k == c[t].primary {
        if s.commits.dom().contains(t) {
            assert(s.installed.contains((t,k)));
            assert(false);
        }
    }
    assert forall|owner: int| s.commits.dom().contains(owner) implies
        after.commits[owner] == s.commits[owner] by {
        if k == c[t].primary {
            assert(owner != t);
        }
    }
    assert forall|pair: (int,int)| after.installed.contains(pair) implies {
        let owner = pair.0;
        let other = pair.1;
        &&& bounded(owner) && bounded(other) && bounded(after.commits[owner])
        &&& image.writes.contains_key((other as u64,after.commits[owner] as u64))
        &&& image.writes[(other as u64,after.commits[owner] as u64)].start_ts as int == owner
        &&& image.writes[(other as u64,after.commits[owner] as u64)].kind != Kind::Rollback
    } by {
        if pair != (t,k) {
            assert(s.installed.contains(pair));
            assert(s.commits.dom().contains(pair.0));
            assert(after.commits[pair.0] == s.commits[pair.0]);
            let slot = (pair.1 as u64,s.commits[pair.0] as u64);
            assert(p.writes.contains_key(slot));
            assert(slot != (key,timestamp));
            assert(image.writes[slot] == p.writes[slot]);
        }
    }
    assert forall|other: u64, ts: u64| image.writes.contains_key((other,ts)) implies {
        let w = image.writes[(other,ts)];
        let owner = w.start_ts as int;
        &&& after.lower.dom().contains(owner)
        &&& c[owner].keys.contains(other as int)
        &&& !w.overlapped
        &&& w.gc_fence.is_none()
        &&& if w.kind == Kind::Rollback {
            after.rollback.contains((owner,other as int)) && ts == w.start_ts
                && w.last_change == LastChange::Unknown
                && (other as int == c[owner].primary ==> after.aborted.contains(owner))
        } else {
            after.installed.contains((owner,other as int)) && after.commits[owner] == ts as int
                && kind_matches(c,values,owner,other as int,w.kind)
                && payload_present(image,values,owner,other as int,w.kind,w.short_value)
        }
    } by {
        let w = image.writes[(other,ts)];
        if other == key && ts == timestamp {
            assert(w == write);
            assert(s.lower.dom().contains(t));
            assert(c[t].keys.contains(k));
            assert(kind_matches(c,values,t,k,p.locks[key].kind));
            assert(payload_present(p,values,t,k,p.locks[key].kind,p.locks[key].short_value));
        } else {
            assert(p.writes.contains_key((other,ts)));
            assert(w == p.writes[(other,ts)]);
            if w.kind != Kind::Rollback {
                assert(s.installed.contains((w.start_ts as int,other as int)));
                assert(s.commits.dom().contains(w.start_ts as int));
                assert(after.commits[w.start_ts as int] == s.commits[w.start_ts as int]);
                assert(payload_present(p,values,w.start_ts as int,other as int,w.kind,w.short_value));
            }
        }
    }
    assert forall|owner: int| after.aborted.contains(owner) implies primary_fence(c,image,owner) by {
        assert(s.aborted.contains(owner));
        assert(primary_fence(c,p,owner));
        let ts = choose|ts: u64| #[trigger] p.writes.contains_key((c[owner].primary as u64,ts))
            && ((ts as int) > owner || ((ts as int) == owner
                && p.writes[(c[owner].primary as u64,ts)].kind == Kind::Rollback));
        let slot = (c[owner].primary as u64,ts);
        assert(p.writes.contains_key(slot));
        assert(slot != (key,timestamp));
        assert(image.writes.contains_key(slot));
        assert(image.writes[slot] == p.writes[slot]);
    }
}

/// Keep the exact physical-image proof separate from source-plan unfolding.
proof fn commit_nonempty_image(c: m::Config, s: m::State, p: Physical,
    values: Values, start: u64, key: u64, timestamp: u64, mods: Seq<Modify>)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        coupling::commit_authority(c,s,start as int,key as int,timestamp as int),
        m::inv(c,ghost_log::project_modifies(c,s,mods)),
        p.locks.contains_key(key), p.locks[key].start_ts == start,
        p.locks[key].kind != Kind::Rollback,
        mods == seq![Modify::PutWrite { key, ts: timestamp,
            write: decision::commit_write(p.locks[key],start) },Modify::DeleteLock { key }],
    ensures corresponds(c,ghost_log::project_modifies(c,s,mods),
        storage::edits(p,mods),values),
{
    let t = start as int;
    let after = ghost_log::project_modifies(c,s,mods);
    let image = storage::edits(p,mods);
        lock_owner(c,s,p,values,key,t);
        commit_footprint(c,s,p,start,key,timestamp);
        if key as int != c[t].primary {
            assert(s.commit_auth.dom().contains(t));
            assert(s.commit_auth[t] == timestamp as int);
            assert(s.commits.dom().contains(t));
            assert(s.commits[t] == timestamp as int);
        }
        assert(after.commits.dom().contains(t));
        assert(after.commits[t] == timestamp as int);
        assert(after.tickets.dom().contains(t));
        assert(after.tickets[t] == timestamp as int);
        assert(s.tickets.dom().contains(t));
        assert(s.tickets[t] == timestamp as int);
        commit_slot_free(c,s,p,values,start,key,timestamp);
        commit_metadata(c,s,p,values,start,key,timestamp);
        commit_lock_image(c,s,after,p,image,values,start,key,timestamp);
        commit_write_image(c,s,after,p,image,values,start,key,timestamp);
}

/// Exact PutWrite followed by DeleteLock, or the source's empty modification
/// sequence on an error/already-finished transaction. Payloads stay in place.
pub proof fn commit_preserves(c: m::Config, s: m::State, p: Physical, values: Values,
    start: u64, key: u64, timestamp: u64, mods: Seq<Modify>,
    result: Result<Option<ReleasedLock>,Error>) -> (action: m::Action)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        coupling::commit_authority(c,s,start as int,key as int,timestamp as int),
        (mods,result) == decision::commit_plan(p,Seq::empty(),start,key,timestamp),
    ensures m::enabled(c,s,action),
        ghost_log::project_modifies(c,s,mods) == m::apply(c,s,action),
        m::inv(c,ghost_log::project_modifies(c,s,mods)),
        corresponds(c,ghost_log::project_modifies(c,s,mods),storage::edits(p,mods),values),
{
    hide(m::inv);
    hide(corresponds);
    hide(reader::records_ok);
    hide(reader::metadata_ok);
    hide(decision::commit_plan);
    let action = coupling::commit_closes(c,s,p,values,start,key,timestamp,mods,result);
    if mods.len() != 0 {
        let lock = p.locks[key];
        assert(p.locks.contains_key(key) && lock.start_ts == start
            && lock.kind != Kind::Rollback
            && mods == seq![Modify::PutWrite { key, ts: timestamp,
                write: decision::commit_write(lock,start) },Modify::DeleteLock { key }]) by {
            reveal(decision::commit_plan);
            reveal(corresponds);
        }
        commit_nonempty_image(c,s,p,values,start,key,timestamp,mods);
    }
    else {
        assert(mods == Seq::<Modify>::empty());
        reveal_with_fuel(storage::edits,1);
        reveal_with_fuel(ghost_log::project_modifies,1);
    }
    action
}

} // verus!
