//! Source-result read closure over the retained decoded CF image.
//! Authorization is attached to caller-supplied IDs, not inferred from membership.
//! The physical scan below retains Delete as a selected writer even though the
//! source returns None, and proves LastChange shortcuts preserve that choice.
use vstd::prelude::*;
use crate::protocol::TiKV::{model as m, safety};
use super::storage::{Physical, Write, Kind, LastChange, Modify, last_write};
use super::types::{ValueEntry, Error, Mutation, MutationKind, TransactionProperties, OldValue};
use super::representation::*;
use super::{reader, prewrite, coupling};

verus! {

/// The client must have replayed authentic primary evidence before passing IDs.
/// Bypass is snapshot-specific; access additionally certifies a visible commit.
pub open spec fn reader_authority(s: m::State, snapshot: u64,
    bypass: Seq<u64>, access: Seq<u64>) -> bool {
    &&& forall|id: u64| bypass.contains(id) ==>
        s.abort_auth.contains(id as int) || s.bypass.contains((id as int,snapshot as int))
    &&& forall|id: u64| access.contains(id) ==>
        s.commit_auth.dom().contains(id as int) && s.commit_auth[id as int] <= snapshot as int
}

/// A returned Put has its actual decoded payload and, when requested, its own
/// commit timestamp. Omission changes only Put's payload to the empty identity.
/// A Delete is a real selected writer but, like writer zero, returns no entry.
pub open spec fn output_matches(s: m::State, values: Values, observation: m::Read,
    load_commit_ts: bool, omit: bool, value: Option<ValueEntry>) -> bool {
    if observation.writer == 0 { value.is_none() } else {
        values.dom().contains((observation.writer,observation.key)) &&
        match values[(observation.writer,observation.key)] {
            None => value.is_none(),
            Some(payload) => match value {
                None => false,
                Some(entry) => entry.value == (if omit { 0 } else { payload })
                    && entry.commit_ts == if load_commit_ts {
                        Some(s.commits[observation.writer] as u64)
                    } else { None },
            },
        }
    }
}

/// Retained all-classic images do not carry async overlap/GC invalidation fences.
pub open spec fn unfenced(p: Physical) -> bool {
    forall|key: u64, ts: u64| p.writes.contains_key((key,ts)) ==>
        p.writes[(key,ts)].gc_fence.is_none()
}

/// Physical maximum among both Put and Delete, independent of model versions.
pub open spec fn data_selection(p: Physical, key: u64, bound: u64,
    selected: Option<(Write,u64)>) -> bool {
    match selected {
        None => forall|ts: u64| ts <= bound && p.writes.contains_key((key,ts)) ==>
            !reader::is_data(p.writes[(key,ts)]),
        Some((w,ts)) => {
            &&& ts <= bound
            &&& p.writes.contains_key((key,ts)) && p.writes[(key,ts)] == w
            &&& reader::is_data(w)
            &&& forall|other: u64| other <= bound && p.writes.contains_key((key,other))
                && reader::is_data(p.writes[(key,other)]) ==> other <= ts
        },
    }
}

/// A decreasing adjacent CF_WRITE scan, deliberately not using LastChange.
pub open spec fn latest_data(p: Physical, key: u64, bound: u64) -> Option<(Write,u64)>
    decreases bound,
{
    match last_write(p,key,bound) {
        None => None,
        Some((ts,w)) => if reader::is_data(w) { Some((w,ts)) }
            else if ts == 0 || ts > bound { None }
            else { latest_data(p,key,(ts-1) as u64) },
    }
}

pub open spec fn selected_writer(selected: Option<(Write,u64)>) -> int {
    match selected { None => 0, Some((w,_)) => w.start_ts as int }
}

pub open spec fn selected_put(selected: Option<(Write,u64)>) -> Option<(Write,u64)> {
    match selected {
        Some((w,ts)) if w.kind == Kind::Put => Some((w,ts)),
        _ => None,
    }
}

pub proof fn latest_data_observation(p: Physical, key: u64, bound: u64)
    requires reader::records_ok(p),
    ensures data_selection(p,key,bound,latest_data(p,key,bound)),
    decreases bound,
{
    reader::last_write_observation(p,key,bound);
    reveal_with_fuel(latest_data,2);
    match last_write(p,key,bound) {
        None => {},
        Some((ts,w)) => {
            assert(ts > 0 && ts <= bound);
            if !reader::is_data(w) {
                latest_data_observation(p,key,(ts-1) as u64);
                assert forall|other: u64| other <= bound && p.writes.contains_key((key,other))
                    && reader::is_data(p.writes[(key,other)]) implies other < ts by {
                    assert(other <= ts);
                    if other == ts { assert(p.writes[(key,other)] == w); }
                }
                match latest_data(p,key,(ts-1) as u64) {
                    None => {
                        assert forall|other: u64| other <= bound
                            && p.writes.contains_key((key,other))
                            implies !reader::is_data(p.writes[(key,other)]) by {
                            if reader::is_data(p.writes[(key,other)]) {
                                assert(other <= (ts-1) as u64);
                            }
                        }
                    },
                    Some((chosen,commit)) => {
                        assert forall|other: u64| other <= bound
                            && p.writes.contains_key((key,other))
                            && reader::is_data(p.writes[(key,other)]) implies other <= commit by {
                            assert(other <= (ts-1) as u64);
                        }
                    },
                }
            }
        },
    }
}

proof fn selection_unique(p: Physical, key: u64, bound: u64,
    first: Option<(Write,u64)>, second: Option<(Write,u64)>)
    requires data_selection(p,key,bound,first), data_selection(p,key,bound,second),
    ensures first == second,
{
    match (first,second) {
        (Some((a,ta)),Some((b,tb))) => {
            assert(ta <= tb && tb <= ta);
            assert(a == p.writes[(key,ta)] && b == p.writes[(key,tb)]);
        },
        (Some((a,ta)),None) => { assert(!reader::is_data(p.writes[(key,ta)])); },
        (None,Some((b,tb))) => { assert(!reader::is_data(p.writes[(key,tb)])); },
        _ => {},
    }
}

/// Dropping the newest neutral record cannot drop the selected data record.
proof fn selection_below_neutral(p: Physical, key: u64, bound: u64,
    ts: u64, w: Write, selected: Option<(Write,u64)>)
    requires data_selection(p,key,bound,selected), 0 < ts <= bound,
        p.writes.contains_key((key,ts)), p.writes[(key,ts)] == w, !reader::is_data(w),
        forall|other: u64| other <= bound && p.writes.contains_key((key,other)) ==> other <= ts,
    ensures data_selection(p,key,(ts-1) as u64,selected),
{
    if let Some((chosen,commit)) = selected {
        assert(commit <= ts);
        if commit == ts { assert(chosen == w); }
        assert(commit < ts);
    }
}

/// NotExist excludes a surviving latest Put, not every data record: a latest
/// Delete is compatible with this concrete metadata predicate.
proof fn no_remaining_excludes_put(p: Physical, key: u64, bound: u64, cut: u64,
    selected: Option<(Write,u64)>)
    requires unfenced(p), data_selection(p,key,bound,selected), cut <= bound,
        selected.is_some() ==> selected.unwrap().1 <= cut,
        reader::no_remaining_value(p,key,cut),
    ensures selected_put(selected).is_none(),
{
    if let Some((w,ts)) = selected {
        if w.kind == Kind::Put {
            assert(w.gc_fence.is_none());
            assert(reader::fence_ok(w,cut));
            let later = choose|later: u64| ts < later && later <= cut
                && p.writes.contains_key((key,later))
                && reader::is_data(p.writes[(key,later)]);
            assert(later <= bound);
            assert(later <= ts);
        }
    }
}

/// The actual shortcut reader and the adjacent scan select the same Put, or
/// both report absence when the greatest data record is Delete (or absent).
/// This lemma proves the None case as well as positive payload provenance.
pub proof fn data_record_selection(p: Physical, key: u64, bound: u64, limit: u64,
    selected: Option<(Write,u64)>)
    requires reader::records_ok(p), reader::metadata_ok(p), unfenced(p),
        data_selection(p,key,bound,selected),
    ensures reader::data_record(p,key,bound,limit) == selected_put(selected),
    decreases bound,
{
    reader::last_write_observation(p,key,bound);
    reveal_with_fuel(reader::data_record,2);
    match last_write(p,key,bound) {
        None => {
            if let Some((w,ts)) = selected { assert(!p.writes.contains_key((key,ts))); }
        },
        Some((ts,w)) => {
            assert(ts > 0 && ts <= bound);
            assert(w.gc_fence.is_none());
            assert(reader::fence_ok(w,limit));
            if reader::is_data(w) {
                assert(data_selection(p,key,bound,Some((w,ts))));
                selection_unique(p,key,bound,selected,Some((w,ts)));
            } else {
                match w.last_change {
                    LastChange::NotExist => {
                        assert(reader::no_remaining_value(p,key,ts));
                        if let Some((chosen,commit)) = selected { assert(commit <= ts); }
                        no_remaining_excludes_put(p,key,bound,ts,selected);
                    },
                    LastChange::Exist { ts: target, estimated } if estimated >= reader::SEEK_BOUND => {
                        assert(0 < target < ts);
                        if p.writes.contains_key((key,target)) {
                            let pointed = p.writes[(key,target)];
                            assert(reader::is_data(pointed));
                            assert forall|other: u64| other <= bound
                                && p.writes.contains_key((key,other))
                                && reader::is_data(p.writes[(key,other)]) implies other <= target by {
                                assert(other <= ts);
                                if target < other {
                                    assert(!reader::is_data(p.writes[(key,other)]));
                                }
                            }
                            assert(data_selection(p,key,bound,Some((pointed,target))));
                            selection_unique(p,key,bound,selected,Some((pointed,target)));
                            assert(pointed.gc_fence.is_none());
                        } else {
                            assert(reader::no_remaining_value(p,key,ts));
                            if let Some((chosen,commit)) = selected { assert(commit <= ts); }
                            no_remaining_excludes_put(p,key,bound,ts,selected);
                        }
                    },
                    _ => {
                        selection_below_neutral(p,key,bound,ts,w,selected);
                        data_record_selection(p,key,(ts-1) as u64,limit,selected);
                    },
                }
            }
        },
    }
}

/// Reusable source-scan consequences for preserving prepared LastChange
/// metadata. An absent value still permits a selected Delete tombstone.
pub proof fn data_record_observation(p: Physical, key: u64, bound: u64, limit: u64)
    requires reader::records_ok(p), reader::metadata_ok(p), unfenced(p),
    ensures reader::put_witness(p,key,bound,limit,reader::data_record(p,key,bound,limit)),
        reader::data_record(p,key,bound,limit).is_none() ==>
            reader::no_remaining_value(p,key,bound),
{
    let selected = latest_data(p,key,bound);
    latest_data_observation(p,key,bound);
    data_record_selection(p,key,bound,limit,selected);
    if reader::data_record(p,key,bound,limit).is_none() {
        assert forall|ts: u64| ts <= bound && p.writes.contains_key((key,ts))
            && p.writes[(key,ts)].kind == Kind::Put implies
            !reader::fence_ok(p.writes[(key,ts)],bound)
                || exists|later: u64| ts < later && later <= bound
                    && p.writes.contains_key((key,later))
                    && reader::is_data(p.writes[(key,later)]) by {
            assert(reader::is_data(p.writes[(key,ts)]));
            match selected {
                None => { assert(!reader::is_data(p.writes[(key,ts)])); },
                Some((w,commit)) => {
                    assert(w.kind == Kind::Delete);
                    assert(ts <= commit);
                    if ts == commit { assert(p.writes[(key,ts)] == w); }
                    assert(ts < commit);
                    assert(ts < commit && commit <= bound
                        && p.writes.contains_key((key,commit))
                        && reader::is_data(p.writes[(key,commit)]));
                },
            }
        }
    } else {
        let (w,commit) = reader::data_record(p,key,bound,limit).unwrap();
        assert(selected == Some((w,commit)));
        assert(w.gc_fence.is_none());
        assert forall|ts: u64| commit < ts && ts <= bound
            && p.writes.contains_key((key,ts)) implies !reader::is_data(p.writes[(key,ts)]) by {
            if reader::is_data(p.writes[(key,ts)]) { assert(ts <= commit); }
        }
    }
}

/// Translate a concrete maximum into the independent model's installed guard.
/// No model latest/readability fact is supplied by the caller.
pub proof fn installed_selection(c: m::Config, s: m::State, p: Physical, values: Values,
    key: u64, snapshot: u64, selected: Option<(Write,u64)>)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        data_selection(p,key,snapshot,selected),
    ensures m::local_latest(c,s,m::Read {
        ts: snapshot as int, key: key as int, writer: selected_writer(selected) }),
        selected.is_some() ==> selected_writer(selected) > 0
            && values.dom().contains((selected_writer(selected),key as int))
            && s.commits[selected_writer(selected)] == selected.unwrap().1 as int,
{
    let writer = selected_writer(selected);
    if let Some((w,ts)) = selected {
        assert(reader::is_data(w));
        assert(w.kind != Kind::Rollback);
        assert(s.installed.contains((writer,key as int)));
        assert(s.commits.dom().contains(writer));
        assert(kind_matches(c,values,writer,key as int,w.kind));
        assert(c[writer].data_keys.contains(key as int));
        assert(w.start_ts > 0);
    }
    assert forall|t: int| s.installed.contains((t,key as int))
        && c[t].data_keys.contains(key as int) && s.commits[t] <= snapshot as int
        implies writer != 0 && s.commits[t] <= s.commits[writer] by {
        installed_record(c,s,p,values,t,key);
        let commit = s.commits[t] as u64;
        let w = p.writes[(key,commit)];
        assert(commit <= snapshot);
        assert(w.start_ts as int == t);
        assert(kind_matches(c,values,t,key as int,w.kind));
        assert(reader::is_data(w));
        match selected {
            None => { assert(!reader::is_data(p.writes[(key,commit)])); },
            Some((chosen,latest)) => { assert(commit <= latest); },
        }
    }
}

proof fn installed_output(c: m::Config, s: m::State, p: Physical, values: Values,
    key: u64, snapshot: u64, load_commit_ts: bool, omit: bool,
    selected: Option<(Write,u64)>)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        data_selection(p,key,snapshot,selected),
    ensures match selected_put(selected) {
        None => output_matches(s,values,m::Read { ts: snapshot as int, key: key as int,
            writer: selected_writer(selected) },load_commit_ts,omit,None),
        Some((w,ts)) => {
            let out = reader::value_result(p,key,w.start_ts,w.short_value,
                if load_commit_ts { Some(ts) } else { None },omit);
            out.is_ok() && output_matches(s,values,m::Read { ts: snapshot as int,
                key: key as int, writer: selected_writer(selected) },load_commit_ts,omit,out->Ok_0)
        },
    },
{
    installed_selection(c,s,p,values,key,snapshot,selected);
    if let Some((w,ts)) = selected {
        let writer = w.start_ts as int;
        assert(kind_matches(c,values,writer,key as int,w.kind));
        assert(payload_present(p,values,writer,key as int,w.kind,w.short_value));
        assert(writer as u64 == w.start_ts);
        assert((s.commits[writer] as u64) == ts);
        if w.kind == Kind::Put {
            assert(values[(writer,key as int)].is_some());
            match w.short_value {
                None => { assert(p.data.contains_key((key,w.start_ts))); },
                Some(value) => { assert(value == values[(writer,key as int)].unwrap()); },
            }
        } else { assert(values[(writer,key as int)].is_none()); }
    }
}

/// All concrete ways of bypassing a lock discharge the model's disjunction.
proof fn bypass_readable(c: m::Config, s: m::State, p: Physical, values: Values,
    key: u64, snapshot: u64, bypass: Seq<u64>, access: Seq<u64>, writer: int)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        reader_authority(s,snapshot,bypass,access),
        !p.locks.contains_key(key) || !reader::lock_conflicts(p.locks[key],snapshot,bypass),
    ensures m::readable(c,s,m::Read { ts: snapshot as int, key: key as int, writer }),
{
    if p.locks.contains_key(key) {
        let lock = p.locks[key];
        let owner = lock.start_ts as int;
        assert(s.locks[key as int] == owner);
        assert(lock.min_commit_ts as int <= s.lower[owner]);
        if lock.kind == Kind::Lock {
            assert(kind_matches(c,values,owner,key as int,lock.kind));
            assert(!c[owner].data_keys.contains(key as int));
        }
        if bypass.contains(lock.start_ts) {
            assert(s.abort_auth.contains(owner) || s.bypass.contains((owner,snapshot as int)));
        }
    } else { assert(!s.locks.dom().contains(key as int)); }
}

/// Couple the actual executable return value, preserving source branch order:
/// bypass wins over access; load_commit_ts disables committed-lock read-through.
pub proof fn read_closes(c: m::Config, s: m::State, p: Physical, values: Values,
    key: u64, read_ts: u64, bypass: Seq<u64>, access: Seq<u64>,
    load_commit_ts: bool, omit: bool, result: Result<Option<ValueEntry>,Error>)
    -> (closed: (m::Action,Option<m::Read>))
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        read_ts < u64::MAX, s.snapshots.contains(read_ts as int),
        reader_authority(s,read_ts,bypass,access),
        result == reader::get_result(p,key,read_ts,bypass,access,load_commit_ts,omit),
    ensures m::enabled(c,s,closed.0), m::inv(c,m::apply(c,s,closed.0)),
        match result {
            Err(_) => closed.0 == m::Action::Stutter && closed.1.is_none(),
            Ok(value) => closed.1.is_some() && {
                let observation = closed.1.unwrap();
                &&& observation.ts == read_ts as int && observation.key == key as int
                &&& closed.0 == m::Action::ReadKey { read: observation }
                    || closed.0 == m::Action::ReadThrough { read: observation }
                &&& m::latest(c,s,observation)
                &&& output_matches(s,values,observation,load_commit_ts,omit,value)
                &&& m::apply(c,s,closed.0) == m::State { reads: s.reads.insert(observation), ..s }
                &&& (p.locks.contains_key(key)
                    && reader::lock_conflicts(p.locks[key],read_ts,bypass)) ==>
                    closed.0 == m::Action::ReadThrough { read: observation } && !load_commit_ts
                &&& (!p.locks.contains_key(key)
                    || !reader::lock_conflicts(p.locks[key],read_ts,bypass)) ==>
                    closed.0 == m::Action::ReadKey { read: observation }
            },
        },
{
    if result.is_err() {
        safety::step_safe(c,s,m::Action::Stutter);
        (m::Action::Stutter,None)
    } else if p.locks.contains_key(key) && reader::lock_conflicts(p.locks[key],read_ts,bypass) {
        let lock = p.locks[key];
        let writer = lock.start_ts as int;
        assert(!load_commit_ts && access.contains(lock.start_ts));
        assert(lock.kind != Kind::Lock && lock.kind != Kind::Rollback);
        assert(s.commit_auth.dom().contains(writer));
        assert(s.commit_auth[writer] <= read_ts as int);
        assert(s.commits.dom().contains(writer) && s.commits[writer] == s.commit_auth[writer]);
        assert(kind_matches(c,values,writer,key as int,lock.kind));
        assert(c[writer].data_keys.contains(key as int));
        assert(payload_present(p,values,writer,key as int,lock.kind,lock.short_value));
        assert(writer > 0);
        assert(writer as u64 == lock.start_ts);
        let observation = m::Read { ts: read_ts as int, key: key as int, writer };
        let action = m::Action::ReadThrough { read: observation };
        lock_owner(c,s,p,values,key,writer);
        assert(m::enabled(c,s,action));
        if lock.kind == Kind::Put {
            assert(values[(writer,key as int)].is_some());
            match lock.short_value {
                None => { assert(p.data.contains_key((key,lock.start_ts))); },
                Some(value) => { assert(value == values[(writer,key as int)].unwrap()); },
            }
        } else { assert(lock.kind == Kind::Delete); }
        assert(output_matches(s,values,observation,load_commit_ts,omit,result->Ok_0));
        safety::read_through_correspondence(c,s,observation);
        safety::step_safe(c,s,action);
        (action,Some(observation))
    } else {
        let selected = latest_data(p,key,read_ts);
        latest_data_observation(p,key,read_ts);
        assert(unfenced(p));
        data_record_selection(p,key,read_ts,read_ts,selected);
        installed_selection(c,s,p,values,key,read_ts,selected);
        installed_output(c,s,p,values,key,read_ts,load_commit_ts,omit,selected);
        let observation = m::Read { ts: read_ts as int, key: key as int,
            writer: selected_writer(selected) };
        bypass_readable(c,s,p,values,key,read_ts,bypass,access,observation.writer);
        let action = m::Action::ReadKey { read: observation };
        assert(m::enabled(c,s,action));
        assert(output_matches(s,values,observation,load_commit_ts,omit,result->Ok_0));
        safety::read_correspondence(c,s,observation);
        safety::step_safe(c,s,action);
        (action,Some(observation))
    }
}

/// CheckNotExists's successful MAX-seek observation rules out a selected Put.
/// Its skipped-constraint path is admitted only with a proved empty write range.
proof fn successful_absence(c: m::Config, s: m::State, p: Physical, values: Values,
    props: TransactionProperties, mutation: Mutation, value: OldValue)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        mutation.kind == MutationKind::CheckNotExists,
        coupling::constraint_skip_justified(p,props,mutation),
        props.skip_constraint_check || prewrite::versions_conflict_free(p,mutation.key,props.start_ts),
        exists|prev: Option<(Write,u64)>| prewrite::success_observation(p,props,mutation,prev,value),
    ensures selected_put(latest_data(p,mutation.key,props.start_ts)).is_none(),
{
    let key = mutation.key;
    let bound = props.start_ts;
    let selected = latest_data(p,key,bound);
    latest_data_observation(p,key,bound);
    assert(unfenced(p));
    if props.skip_constraint_check {
        if let Some((w,ts)) = selected { assert(!p.writes.contains_key((key,ts))); }
    } else {
        let prev = choose|prev: Option<(Write,u64)>|
            prewrite::success_observation(p,props,mutation,prev,value);
        assert(prewrite::observed_constraint(p,props,mutation,prev));
        match prev {
            None => {
                if let Some((w,ts)) = selected { assert(!p.writes.contains_key((key,ts))); }
            },
            Some((w,ts)) => {
                assert(p.writes.contains_key((key,ts)) && p.writes[(key,ts)] == w);
                assert(0 < ts <= bound);
                assert(w.gc_fence.is_none());
                assert(w.kind != Kind::Put);
                if w.kind == Kind::Delete {
                    assert(data_selection(p,key,bound,Some((w,ts))));
                    selection_unique(p,key,bound,selected,Some((w,ts)));
                } else {
                    assert(!reader::is_data(w));
                    assert(reader::data_record(p,key,(ts-1) as u64,bound).is_none());
                    selection_below_neutral(p,key,bound,ts,w,selected);
                    data_record_selection(p,key,(ts-1) as u64,bound,selected);
                }
            },
        }
    }
}

/// Successful CheckNotExists records an absent read rather than disappearing as
/// an empty-batch Stutter. The immutable intent exclusion prevents a duplicate
/// own-lock retry from being misread as a successful constraint observation.
pub proof fn check_not_exists_closes(c: m::Config, s: m::State, p: Physical, values: Values,
    props: TransactionProperties, mutation: Mutation, mods: Seq<Modify>,
    result: Result<(u64,OldValue),Error>) -> (closed: (m::Action,Option<m::Read>))
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values),
        mutation.kind == MutationKind::CheckNotExists,
        coupling::prewrite_request(c,s,values,props,mutation),
        coupling::constraint_skip_justified(p,props,mutation),
        match result {
            Err(_) => mods.len() == 0,
            Ok((minimum,value)) => minimum == 0
                && prewrite::success_effect(p,Seq::empty(),mods,props,mutation,value),
        },
    ensures mods.len() == 0, m::enabled(c,s,closed.0), m::inv(c,m::apply(c,s,closed.0)),
        match result {
            Err(_) => closed.0 == m::Action::Stutter && closed.1.is_none(),
            Ok(_) => closed.1.is_some() && {
                let observation = closed.1.unwrap();
                &&& closed.0 == m::Action::ReadKey { read: observation }
                &&& observation.ts == props.start_ts as int && observation.key == mutation.key as int
                &&& m::latest(c,s,observation)
                &&& output_matches(s,values,observation,false,false,None)
                &&& m::apply(c,s,closed.0) == m::State { reads: s.reads.insert(observation), ..s }
            },
        },
{
    if result.is_err() {
        safety::step_safe(c,s,m::Action::Stutter);
        (m::Action::Stutter,None)
    } else {
        let t = props.start_ts as int;
        let k = mutation.key as int;
        let value = result->Ok_0.1;
        if p.locks.contains_key(mutation.key) {
            assert(p.locks[mutation.key].start_ts == props.start_ts);
            assert(s.locks[k] == t);
            assert(s.lower.dom().contains(t));
            assert(c[t].keys.contains(k));
            assert(!c[t].keys.contains(k));
        }
        assert(!p.locks.contains_key(mutation.key));
        assert(!s.locks.dom().contains(k));
        assert(mods == Seq::<Modify>::empty());
        assert(exists|prev: Option<(Write,u64)>|
            prewrite::success_observation(p,props,mutation,prev,value));
        successful_absence(c,s,p,values,props,mutation,value);
        let selected = latest_data(p,mutation.key,props.start_ts);
        latest_data_observation(p,mutation.key,props.start_ts);
        installed_selection(c,s,p,values,mutation.key,props.start_ts,selected);
        installed_output(c,s,p,values,mutation.key,props.start_ts,false,false,selected);
        let observation = m::Read { ts: t, key: k, writer: selected_writer(selected) };
        let action = m::Action::ReadKey { read: observation };
        assert(m::enabled(c,s,action));
        assert(output_matches(s,values,observation,false,false,None));
        safety::read_correspondence(c,s,observation);
        safety::step_safe(c,s,action);
        (action,Some(observation))
    }
}

} // verus!
