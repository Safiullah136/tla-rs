//! Read-only lifecycle bridge for key-mode GC. This deliberately does NOT
//! re-establish representation::corresponds: installed records and rollback
//! fences may have been retired. Fencing delayed prewrite/rollback/status RPCs
//! requires a separate host argument and is not a premise of local read safety.
use vstd::prelude::*;
use crate::protocol::TiKV::model as m;
use super::storage::{self, Physical, Write, Kind, LastChange, Modify, last_write};
use super::{gc, reader, read_coupling as reads, representation as repr, framing, decision};
use super::types::{ValueEntry, Error};
use super::ghost_log as log;

verus! {

/// Ownership, not read preservation: a CF_DEFAULT address belongs to at most
/// one committed Put, and not simultaneously to an active lock. These facts
/// follow from the independent classic-2PC representation below.
pub open spec fn payload_owners(p: Physical) -> bool {
    &&& forall|k: u64, a: u64, b: u64|
        p.writes.contains_key((k,a)) && p.writes.contains_key((k,b))
        && p.writes[(k,a)].kind == Kind::Put && p.writes[(k,b)].kind == Kind::Put
        && p.writes[(k,a)].start_ts == p.writes[(k,b)].start_ts ==> a == b
    &&& forall|k: u64, c: u64| p.locks.contains_key(k)
        && p.writes.contains_key((k,c)) && p.writes[(k,c)].kind == Kind::Put
        ==> p.locks[k].start_ts != p.writes[(k,c)].start_ts
}

/// The existing exact shortcut/PointGetter link is for the classic unfenced
/// image. Arbitrarily long histories, neutral records and collected LastChange
/// targets are allowed; retained_targets is NOT required here.
pub open spec fn valid_history(p: Physical) -> bool {
    reader::records_ok(p) && reader::metadata_ok(p) && reads::unfenced(p)
        && payload_owners(p)
}

pub proof fn represented_history(c: m::Config, s: m::State, p: Physical, values: repr::Values)
    requires repr::corresponds(c,s,p,values),
    ensures valid_history(p),
{
    assert forall|k: u64, a: u64, b: u64|
        p.writes.contains_key((k,a)) && p.writes.contains_key((k,b))
        && p.writes[(k,a)].kind == Kind::Put && p.writes[(k,b)].kind == Kind::Put
        && p.writes[(k,a)].start_ts == p.writes[(k,b)].start_ts implies a == b by {
        let start = p.writes[(k,a)].start_ts as int;
        assert(s.commits[start] == a as int);
        assert(s.commits[start] == b as int);
    }
}

pub open spec fn pivot(p: Physical, key: u64, safe: u64) -> Option<(Write,u64)> {
    reads::latest_data(p,key,safe)
}

/// A processed prefix of the immutable descending snapshot scan. The newest
/// data record at/below safe is retained, except a deferred Delete at EOF.
/// This is a source-edit image, NOT an assumed semantic preservation property.
pub open spec fn keep(p: Physical, key: u64, safe: u64, bound: u64,
    completed: bool, k: u64, c: u64) -> bool {
    p.writes.contains_key((k,c)) && (k != key || c > safe || c <= bound ||
        match pivot(p,key,safe) {
            Some((w,a)) => c == a && !(completed && w.kind == Kind::Delete),
            None => false,
        })
}

pub open spec fn retired_payload(p: Physical, key: u64, safe: u64, bound: u64,
    completed: bool, start: u64) -> bool {
    exists|c: u64| p.writes.contains_key((key,c))
        && p.writes[(key,c)].kind == Kind::Put
        && p.writes[(key,c)].short_value.is_none()
        && p.writes[(key,c)].start_ts == start
        && !keep(p,key,safe,bound,completed,key,c)
}

pub open spec fn image(p: Physical, key: u64, safe: u64, bound: u64,
    completed: bool) -> Physical {
    Physical {
        locks: p.locks,
        writes: Map::new(p.writes.dom().filter(|kc: (u64,u64)| keep(p,key,safe,bound,completed,kc.0,kc.1)),
            |kc: (u64,u64)| p.writes[kc]),
        data: Map::new(p.data.dom().filter(|ks: (u64,u64)|
            ks.0 != key || !retired_payload(p,key,safe,bound,completed,ks.1)),
            |ks: (u64,u64)| p.data[ks]),
    }
}

pub open spec fn phase_at(p: Physical, key: u64, safe: u64, bound: u64,
    state: gc::State) -> bool {
    match state {
        gc::State::Rewind(s) => s == safe && forall|c: u64|
            bound < c && c <= safe ==> !p.writes.contains_key((key,c)),
        gc::State::RemoveIdempotent => bound < safe && match pivot(p,key,safe) {
            None => true, Some((_,a)) => a <= bound,
        },
        gc::State::RemoveAll(deferred) => match pivot(p,key,safe) {
            None => false,
            Some((w,a)) => a > bound && deferred ==
                if w.kind == Kind::Delete { Some((a,w)) } else { None },
        },
    }
}

proof fn pivot_unique(p: Physical, key: u64, safe: u64, w: Write, c: u64)
    requires reader::records_ok(p), reads::data_selection(p,key,safe,Some((w,c))),
    ensures pivot(p,key,safe) == Some((w,c)),
{
    hide(reads::latest_data);
    hide(storage::last_write);
    reads::latest_data_observation(p,key,safe);
    match pivot(p,key,safe) {
        None => { assert(!reader::is_data(w)); },
        Some((other,d)) => {
            assert(c <= d && d <= c);
            assert(other == w);
        },
    }
}

proof fn initial_image(p: Physical, key: u64, safe: u64)
    ensures image(p,key,safe,u64::MAX,false) == p,
{
    assert(image(p,key,safe,u64::MAX,false).writes =~= p.writes);
    assert forall|start: u64| !retired_payload(p,key,safe,u64::MAX,false,start) by {}
    assert(image(p,key,safe,u64::MAX,false).data =~= p.data);
}

proof fn deletion_effect(p: Physical, key: u64, commit: u64, w: Write)
    ensures storage::edits(p,gc::deletion(key,commit,w)) == (Physical {
        locks: p.locks, writes: p.writes.remove((key,commit)),
        data: if w.kind == Kind::Put && w.short_value.is_none() {
            p.data.remove((key,w.start_ts)) } else { p.data },
    }),
{
    reveal_with_fuel(storage::edits,3);
    let first = seq![Modify::DeleteWrite { key, ts: commit }];
    assert(first.drop_last() =~= Seq::<Modify>::empty());
    if w.kind == Kind::Put && w.short_value.is_none() {
        assert(gc::deletion(key,commit,w).drop_last() =~= first);
    }
}

/// Extensional map proof shared by the ordinary step and the deferred EOF
/// deletion. Only one newly retired version is permitted by the premises.
proof fn image_delete(p: Physical, key: u64, safe: u64,
    old_bound: u64, old_done: bool, bound: u64, done: bool, commit: u64, w: Write)
    requires p.writes.contains_key((key,commit)), p.writes[(key,commit)] == w,
        keep(p,key,safe,old_bound,old_done,key,commit),
        forall|k: u64, c: u64| keep(p,key,safe,bound,done,k,c) ==
            (keep(p,key,safe,old_bound,old_done,k,c) && (k != key || c != commit)),
    ensures storage::edits(image(p,key,safe,old_bound,old_done),gc::deletion(key,commit,w))
        == image(p,key,safe,bound,done),
{
    let before = image(p,key,safe,old_bound,old_done);
    let after = image(p,key,safe,bound,done);
    deletion_effect(before,key,commit,w);
    assert(after.writes =~= before.writes.remove((key,commit)));
    assert forall|start: u64| retired_payload(p,key,safe,bound,done,start) ==
        (retired_payload(p,key,safe,old_bound,old_done,start)
            || (w.kind == Kind::Put && w.short_value.is_none() && w.start_ts == start)) by {
        if retired_payload(p,key,safe,bound,done,start) {
            let c = choose|c: u64| p.writes.contains_key((key,c))
                && p.writes[(key,c)].kind == Kind::Put
                && p.writes[(key,c)].short_value.is_none()
                && p.writes[(key,c)].start_ts == start
                && !keep(p,key,safe,bound,done,key,c);
            if c != commit {
                assert(!keep(p,key,safe,old_bound,old_done,key,c));
                assert(retired_payload(p,key,safe,old_bound,old_done,start));
            }
        }
        if retired_payload(p,key,safe,old_bound,old_done,start) {
            let c = choose|c: u64| p.writes.contains_key((key,c))
                && p.writes[(key,c)].kind == Kind::Put
                && p.writes[(key,c)].short_value.is_none()
                && p.writes[(key,c)].start_ts == start
                && !keep(p,key,safe,old_bound,old_done,key,c);
            assert(!keep(p,key,safe,bound,done,key,c));
            assert(retired_payload(p,key,safe,bound,done,start));
        }
        if w.kind == Kind::Put && w.short_value.is_none() && w.start_ts == start {
            assert(!keep(p,key,safe,bound,done,key,commit));
            assert(retired_payload(p,key,safe,bound,done,start));
        }
    }
    assert(after.data =~= if w.kind == Kind::Put && w.short_value.is_none() {
        before.data.remove((key,w.start_ts)) } else { before.data });
}

proof fn image_equal(p: Physical, key: u64, safe: u64,
    old_bound: u64, old_done: bool, bound: u64, done: bool)
    requires forall|k: u64, c: u64| keep(p,key,safe,bound,done,k,c)
        == keep(p,key,safe,old_bound,old_done,k,c),
    ensures image(p,key,safe,old_bound,old_done) == image(p,key,safe,bound,done),
{
    assert(image(p,key,safe,old_bound,old_done).writes
        =~= image(p,key,safe,bound,done).writes);
    assert forall|start: u64| retired_payload(p,key,safe,bound,done,start)
        == retired_payload(p,key,safe,old_bound,old_done,start) by {}
    assert(image(p,key,safe,old_bound,old_done).data
        =~= image(p,key,safe,bound,done).data);
}

// Keep the quantified scan invariant separate from extensional map updates.
proof fn scan_phase(p: Physical, key: u64, safe: u64, bound: u64,
    state: gc::State, commit: u64, w: Write)
    requires reader::records_ok(p), phase_at(p,key,safe,bound,state),
        reader::seek_matches(p,key,bound,Some((commit,w))),
    ensures 0 < commit <= bound,
        p.writes.contains_key((key,commit)), p.writes[(key,commit)] == w,
        keep(p,key,safe,bound,false,key,commit),
        phase_at(p,key,safe,(commit-1) as u64,gc::next_state(state,commit,w)),
{
    hide(reads::latest_data);
    hide(storage::last_write);
    hide(image);
    hide(storage::edits);
    reads::latest_data_observation(p,key,safe);
    assert(commit > 0);
    if commit <= safe && reader::is_data(w) {
        match state {
            gc::State::Rewind(_) | gc::State::RemoveIdempotent => {
                assert forall|d: u64| d <= safe && p.writes.contains_key((key,d))
                    && reader::is_data(p.writes[(key,d)]) implies d <= commit by {
                    if d > bound {
                        match state {
                            gc::State::Rewind(_) => { assert(!p.writes.contains_key((key,d))); },
                            _ => match pivot(p,key,safe) {
                                None => { assert(!reader::is_data(p.writes[(key,d)])); },
                                Some((_,a)) => { assert(d <= a <= bound); },
                            },
                        }
                    }
                }
                pivot_unique(p,key,safe,w,commit);
            },
            _ => {},
        }
    }
    assert(phase_at(p,key,safe,(commit-1) as u64,gc::next_state(state,commit,w)));
}

proof fn scan_keeps(p: Physical, key: u64, safe: u64, bound: u64,
    state: gc::State, commit: u64, w: Write)
    requires reader::records_ok(p), phase_at(p,key,safe,bound,state),
        reader::seek_matches(p,key,bound,Some((commit,w))), commit > 0,
        phase_at(p,key,safe,(commit-1) as u64,gc::next_state(state,commit,w)),
    ensures forall|k: u64, c: u64| keep(p,key,safe,(commit-1) as u64,false,k,c) ==
        (keep(p,key,safe,bound,false,k,c)
            && !(gc::removes(state,commit,w) && k == key && c == commit)),
{
    hide(reads::latest_data);
    hide(storage::last_write);
    hide(image);
    hide(storage::edits);
    reads::latest_data_observation(p,key,safe);
    assert forall|k: u64, c: u64| keep(p,key,safe,(commit-1) as u64,false,k,c) ==
        (keep(p,key,safe,bound,false,k,c)
            && !(gc::removes(state,commit,w) && k == key && c == commit)) by {
        if k == key && p.writes.contains_key((k,c)) && commit <= c && c <= bound {
            assert(c == commit);
        }
        if k == key && c == commit {
            assert(p.writes[(key,c)] == w);
            match state {
                gc::State::RemoveAll(_) => match pivot(p,key,safe) {
                    Some((_,a)) => { assert(a > bound >= commit); },
                    None => {},
                },
                gc::State::RemoveIdempotent => {
                    if reader::is_data(w) {
                        match pivot(p,key,safe) {
                            Some((_,a)) => { assert(a <= bound && a <= commit && a > (commit-1) as u64); },
                            None => {},
                        }
                    }
                },
                _ => {},
            }
        }
    }
}

proof fn scan_step(p: Physical, key: u64, safe: u64, bound: u64,
    state: gc::State, commit: u64, w: Write)
    requires reader::records_ok(p), phase_at(p,key,safe,bound,state),
        reader::seek_matches(p,key,bound,Some((commit,w))),
    ensures phase_at(p,key,safe,(commit-1) as u64,gc::next_state(state,commit,w)),
        storage::edits(image(p,key,safe,bound,false),
            if gc::removes(state,commit,w) { gc::deletion(key,commit,w) } else { Seq::empty() })
            == image(p,key,safe,(commit-1) as u64,false),
{
    hide(reads::latest_data);
    hide(storage::last_write);
    hide(reader::records_ok);
    hide(reader::seek_matches);
    hide(phase_at);
    hide(image);
    hide(keep);
    hide(retired_payload);
    hide(storage::edits);
    scan_phase(p,key,safe,bound,state,commit,w);
    scan_keeps(p,key,safe,bound,state,commit,w);
    if gc::removes(state,commit,w) {
        image_delete(p,key,safe,bound,false,(commit-1) as u64,false,commit,w);
    } else {
        image_equal(p,key,safe,bound,false,(commit-1) as u64,false);
        assert(storage::edits(image(p,key,safe,bound,false),Seq::empty())
            == image(p,key,safe,bound,false)) by { reveal(storage::edits); }
    }
}

proof fn scan_eof(p: Physical, key: u64, safe: u64, bound: u64, state: gc::State)
    requires reader::records_ok(p), phase_at(p,key,safe,bound,state),
        reader::seek_matches(p,key,bound,None),
    ensures storage::edits(image(p,key,safe,bound,false),match state {
        gc::State::RemoveAll(Some((c,w))) => gc::deletion(key,c,w),
        _ => Seq::empty(),
    }) == image(p,key,safe,0,true),
{
    reads::latest_data_observation(p,key,safe);
    match state {
        gc::State::RemoveAll(Some((c,w))) => {
            assert(pivot(p,key,safe) == Some((w,c)));
            assert forall|k: u64, d: u64| keep(p,key,safe,0,true,k,d) ==
                (keep(p,key,safe,bound,false,k,d) && (k != key || d != c)) by {
                if k == key && d <= bound { assert(!p.writes.contains_key((key,d))); }
            }
            image_delete(p,key,safe,bound,false,0,true,c,w);
        },
        _ => {
            if let Some((w,a)) = pivot(p,key,safe) {
                assert(a > bound);
                assert(w.kind == Kind::Put);
            }
            assert forall|k: u64, d: u64| keep(p,key,safe,0,true,k,d)
                == keep(p,key,safe,bound,false,k,d) by {
                if k == key && d <= bound { assert(!p.writes.contains_key((key,d))); }
            }
            image_equal(p,key,safe,bound,false,0,true);
        },
    }
}

/// Induction follows the actual byte cutoff, not a nondeterministic set of
/// permitted deletions. Both returned completion flags get the same image law.
proof fn execution_image_from(p: Physical, key: u64, safe: u64, bytes: usize,
    bound: u64, state: gc::State, size: nat) -> (stop: u64)
    requires reader::records_ok(p), phase_at(p,key,safe,bound,state),
    ensures ({ let run = gc::execution(p,key,bytes,bound,state,size);
        &&& stop <= bound
        &&& run.completed ==> stop == 0
        &&& storage::edits(image(p,key,safe,bound,false),run.modifies)
            == image(p,key,safe,stop,run.completed) }),
    decreases bound,
{
    reader::last_write_observation(p,key,bound);
    reveal_with_fuel(gc::execution,2);
    match last_write(p,key,bound) {
        None => { scan_eof(p,key,safe,bound,state); 0 },
        Some((c,w)) => {
            assert(0 < c <= bound);
            if size >= gc::MAX_TXN_WRITE_SIZE { bound } else {
                scan_step(p,key,safe,bound,state,c,w);
                let prefix = if gc::removes(state,c,w) { gc::deletion(key,c,w) } else { Seq::empty() };
                let next = gc::next_state(state,c,w);
                let next_size = size + if gc::removes(state,c,w) { gc::deletion_size(bytes,w) } else { 0 };
                let stop = execution_image_from(p,key,safe,bytes,(c-1) as u64,next,next_size);
                let rest = gc::execution(p,key,bytes,(c-1) as u64,next,next_size);
                framing::edits_concat(image(p,key,safe,bound,false),prefix,rest.modifies);
                stop
            }
        },
    }
}

pub proof fn execution_image(p: Physical, key: u64, safe: u64, bytes: usize,
    initial_size: nat) -> (stop: u64)
    requires reader::records_ok(p),
    ensures ({ let run = gc::execution(p,key,bytes,u64::MAX,gc::State::Rewind(safe),initial_size);
        &&& run.completed ==> stop == 0
        &&& storage::edits(p,run.modifies) == image(p,key,safe,stop,run.completed) }),
{
    initial_image(p,key,safe);
    execution_image_from(p,key,safe,bytes,u64::MAX,gc::State::Rewind(safe),initial_size)
}

/// A removed data witness can be replaced by the retained pivot. If that pivot
/// is the EOF-deferred Delete, no older surviving Put exists instead.
proof fn cover_removed(p: Physical, key: u64, safe: u64, bound: u64, done: bool,
    removed: u64, put: u64, upper: u64)
    requires reader::records_ok(p), done ==> bound == 0,
        p.writes.contains_key((key,removed)), reader::is_data(p.writes[(key,removed)]),
        !keep(p,key,safe,bound,done,key,removed),
        keep(p,key,safe,bound,done,key,put),
        p.writes[(key,put)].kind == Kind::Put, put < removed, safe <= upper,
    ensures exists|d: u64| put < d && d <= upper
        && image(p,key,safe,bound,done).writes.contains_key((key,d))
        && reader::is_data(image(p,key,safe,bound,done).writes[(key,d)]),
{
    reads::latest_data_observation(p,key,safe);
    assert(removed <= safe);
    match pivot(p,key,safe) {
        None => { assert(!reader::is_data(p.writes[(key,removed)])); },
        Some((w,a)) => {
            assert(removed <= a <= safe);
            if done && w.kind == Kind::Delete {
                assert(bound == 0);
                assert(put > 0);
                assert(!keep(p,key,safe,bound,done,key,put));
            } else {
                assert(keep(p,key,safe,bound,done,key,a));
                assert(image(p,key,safe,bound,done).writes.contains_key((key,a)));
                assert(image(p,key,safe,bound,done).writes[(key,a)] == w);
            }
        },
    }
}

proof fn no_value_preserved(p: Physical, key: u64, safe: u64, bound: u64,
    done: bool, k: u64, upper: u64)
    requires reader::records_ok(p), done ==> bound == 0,
        reader::no_remaining_value(p,k,upper),
        k != key || upper <= bound || safe <= upper,
    ensures reader::no_remaining_value(image(p,key,safe,bound,done),k,upper),
{
    let q = image(p,key,safe,bound,done);
    assert forall|put: u64| put <= upper && q.writes.contains_key((k,put))
        && q.writes[(k,put)].kind == Kind::Put implies
        !reader::fence_ok(q.writes[(k,put)],upper)
        || exists|d: u64| put < d && d <= upper && q.writes.contains_key((k,d))
            && reader::is_data(q.writes[(k,d)]) by {
        assert(p.writes.contains_key((k,put)));
        assert(p.writes[(k,put)] == q.writes[(k,put)]);
        if reader::fence_ok(q.writes[(k,put)],upper) {
            let d = choose|d: u64| put < d && d <= upper && p.writes.contains_key((k,d))
                && reader::is_data(p.writes[(k,d)]);
            if keep(p,key,safe,bound,done,k,d) {
                assert(q.writes.contains_key((k,d)) && reader::is_data(q.writes[(k,d)]));
            } else {
                assert(k == key && d > bound);
                assert(safe <= upper);
                cover_removed(p,key,safe,bound,done,d,put,upper);
            }
        }
    }
}

pub proof fn image_metadata(p: Physical, key: u64, safe: u64, bound: u64, done: bool)
    requires reader::records_ok(p), reader::metadata_ok(p), done ==> bound == 0,
    ensures reader::records_ok(image(p,key,safe,bound,done)),
        reader::metadata_ok(image(p,key,safe,bound,done)),
{
    let q = image(p,key,safe,bound,done);
    reads::latest_data_observation(p,key,safe);
    assert forall|k: u64, c: u64| q.writes.contains_key((k,c)) implies {
        let w = q.writes[(k,c)];
        reader::is_data(w) || match w.last_change {
            LastChange::Unknown => true,
            LastChange::NotExist => reader::no_remaining_value(q,k,c),
            LastChange::Exist { ts, estimated } => {
                &&& 0 < ts < c
                &&& 0 < estimated < c
                &&& reader::no_data_between(q,k,ts,c)
                &&& if q.writes.contains_key((k,ts)) { reader::is_data(q.writes[(k,ts)]) }
                    else { reader::no_remaining_value(q,k,c) }
            },
        }
    } by {
        let w = q.writes[(k,c)];
        assert(p.writes.contains_key((k,c)) && p.writes[(k,c)] == w);
        if !reader::is_data(w) {
            if k == key && c > bound && c <= safe {
                match pivot(p,key,safe) {
                    None => { assert(!keep(p,key,safe,bound,done,k,c)); },
                    Some((pw,a)) => { assert(c == a && w == pw && reader::is_data(w)); },
                }
            }
            assert(k != key || c <= bound || safe <= c);
            match w.last_change {
                LastChange::Unknown => {},
                LastChange::NotExist => no_value_preserved(p,key,safe,bound,done,k,c),
                LastChange::Exist { ts, estimated } => {
                    assert(reader::no_data_between(p,k,ts,c));
                    assert(reader::no_data_between(q,k,ts,c));
                    if !q.writes.contains_key((k,ts)) {
                        if !p.writes.contains_key((k,ts)) {
                            no_value_preserved(p,key,safe,bound,done,k,c);
                        } else {
                            assert(k == key && bound < ts <= safe && reader::is_data(p.writes[(k,ts)]));
                            assert(c > safe);
                            match pivot(p,key,safe) {
                                None => { assert(!reader::is_data(p.writes[(key,ts)])); },
                                Some((pw,a)) => {
                                    assert(ts <= a <= safe < c);
                                    if ts < a { assert(!reader::is_data(p.writes[(key,a)])); }
                                    assert(a == ts);
                                    assert(done && pw.kind == Kind::Delete && bound == 0);
                                    assert forall|put: u64| put <= c && q.writes.contains_key((key,put))
                                        implies q.writes[(key,put)].kind != Kind::Put by {
                                        if put <= safe {
                                            assert(put > 0);
                                            assert(!keep(p,key,safe,bound,done,key,put));
                                        } else {
                                            assert(ts < put <= c);
                                            assert(!reader::is_data(p.writes[(key,put)]));
                                        }
                                    }
                                    assert(reader::no_remaining_value(q,key,c));
                                },
                            }
                        }
                    }
                },
            }
        }
    }
}

pub proof fn image_owners(p: Physical, key: u64, safe: u64, bound: u64, done: bool)
    requires payload_owners(p), reads::unfenced(p),
    ensures payload_owners(image(p,key,safe,bound,done)),
        reads::unfenced(image(p,key,safe,bound,done)),
{
    let q = image(p,key,safe,bound,done);
    assert forall|k: u64, a: u64, b: u64|
        q.writes.contains_key((k,a)) && q.writes.contains_key((k,b))
        && q.writes[(k,a)].kind == Kind::Put && q.writes[(k,b)].kind == Kind::Put
        && q.writes[(k,a)].start_ts == q.writes[(k,b)].start_ts implies a == b by {
        assert(p.writes.contains_key((k,a)) && p.writes.contains_key((k,b)));
    }
}

/// Exact CF_DEFAULT preservation, including the absence/error case. A deleted
/// old Put cannot steal a retained Put's or an active lock's long payload.
proof fn payload_preserved(p: Physical, key: u64, safe: u64, bound: u64, done: bool,
    k: u64, start: u64)
    requires payload_owners(p),
        (p.locks.contains_key(k) && p.locks[k].start_ts == start)
        || (exists|c: u64| keep(p,key,safe,bound,done,k,c)
            && p.writes[(k,c)].kind == Kind::Put && p.writes[(k,c)].start_ts == start),
    ensures image(p,key,safe,bound,done).data.contains_key((k,start)) == p.data.contains_key((k,start)),
        p.data.contains_key((k,start)) ==> image(p,key,safe,bound,done).data[(k,start)] == p.data[(k,start)],
{
    if k == key && retired_payload(p,key,safe,bound,done,start) {
        let c = choose|c: u64| p.writes.contains_key((key,c))
            && p.writes[(key,c)].kind == Kind::Put
            && p.writes[(key,c)].short_value.is_none()
            && p.writes[(key,c)].start_ts == start
            && !keep(p,key,safe,bound,done,key,c);
        if p.locks.contains_key(k) && p.locks[k].start_ts == start {
            assert(p.locks[k].start_ts != p.writes[(k,c)].start_ts);
        } else {
            let d = choose|d: u64| keep(p,key,safe,bound,done,k,d)
                && p.writes[(k,d)].kind == Kind::Put && p.writes[(k,d)].start_ts == start;
            assert(c == d);
        }
        assert(false);
    }
}

// Pointwise source-image facts avoid expanding both Map::new filters in read
// selection and LastChange recursion.
proof fn image_write(p: Physical, key: u64, safe: u64, bound: u64, done: bool,
    k: u64, c: u64)
    ensures image(p,key,safe,bound,done).writes.contains_key((k,c))
        == keep(p,key,safe,bound,done,k,c),
        image(p,key,safe,bound,done).writes.contains_key((k,c)) ==>
            p.writes.contains_key((k,c))
            && image(p,key,safe,bound,done).writes[(k,c)] == p.writes[(k,c)],
{
    hide(reads::latest_data);
    hide(storage::last_write);
    hide(retired_payload);
}

proof fn image_locks(p: Physical, key: u64, safe: u64, bound: u64, done: bool)
    ensures image(p,key,safe,bound,done).locks == p.locks,
{
    hide(reads::latest_data);
    hide(storage::last_write);
    hide(keep);
    hide(retired_payload);
}

proof fn image_records(p: Physical, key: u64, safe: u64, bound: u64, done: bool)
    requires reader::records_ok(p),
    ensures reader::records_ok(image(p,key,safe,bound,done)),
{
    hide(image);
    hide(keep);
    hide(reads::latest_data);
    hide(storage::last_write);
    let q = image(p,key,safe,bound,done);
    image_locks(p,key,safe,bound,done);
    assert forall|k: u64, c: u64| q.writes.contains_key((k,c)) implies {
        let w = q.writes[(k,c)];
        &&& c > 0
        &&& w.start_ts > 0
        &&& if w.kind == Kind::Rollback { c == w.start_ts } else { c > w.start_ts }
    } by {
        image_write(p,key,safe,bound,done,k,c);
    }
}

proof fn image_selection_from(p: Physical, key: u64, safe: u64, bound: u64,
    done: bool, k: u64, snapshot: u64, before: Option<(Write,u64)>,
    after: Option<(Write,u64)>)
    requires reader::records_ok(p), done ==> bound == 0, safe <= snapshot,
        reads::data_selection(p,k,snapshot,before),
        reads::data_selection(image(p,key,safe,bound,done),k,snapshot,after),
    ensures reads::selected_put(before) == reads::selected_put(after),
{
    hide(image);
    hide(reads::latest_data);
    hide(storage::last_write);
    let q = image(p,key,safe,bound,done);
    reads::latest_data_observation(p,key,safe);
    match before {
        None => {
            if let Some((w,c)) = after {
                image_write(p,key,safe,bound,done,k,c);
                assert(p.writes.contains_key((k,c)) && reader::is_data(p.writes[(k,c)]));
            }
        },
        Some((w,c)) => {
            if k == key && c <= safe {
                assert(reads::data_selection(p,key,safe,Some((w,c)))) by {
                    assert forall|d: u64| d <= safe && p.writes.contains_key((key,d))
                        && reader::is_data(p.writes[(key,d)]) implies d <= c by {
                        assert(d <= snapshot);
                    }
                }
                pivot_unique(p,key,safe,w,c);
            }
            image_write(p,key,safe,bound,done,k,c);
            if keep(p,key,safe,bound,done,k,c) {
                match after {
                    None => { assert(!reader::is_data(q.writes[(k,c)])); },
                    Some((other,d)) => {
                        image_write(p,key,safe,bound,done,k,d);
                        assert(c <= d && d <= c && other == w);
                    },
                }
            } else {
                assert(k == key && c <= safe);
                assert(done && w.kind == Kind::Delete && bound == 0);
                if let Some((other,d)) = after {
                    image_write(p,key,safe,bound,done,k,d);
                    assert(d <= c <= safe && d > 0);
                    assert(!keep(p,key,safe,bound,done,k,d));
                }
            }
        },
    }
}

proof fn image_selection(p: Physical, key: u64, safe: u64, bound: u64, done: bool,
    k: u64, snapshot: u64)
    requires reader::records_ok(p), done ==> bound == 0, safe <= snapshot,
    ensures reads::selected_put(reads::latest_data(p,k,snapshot))
        == reads::selected_put(reads::latest_data(image(p,key,safe,bound,done),k,snapshot)),
{
    hide(image);
    hide(keep);
    hide(retired_payload);
    hide(reader::records_ok);
    hide(reads::data_selection);
    hide(reads::selected_put);
    hide(reads::latest_data);
    hide(storage::last_write);
    let q = image(p,key,safe,bound,done);
    image_records(p,key,safe,bound,done);
    reads::latest_data_observation(p,k,snapshot);
    reads::latest_data_observation(q,k,snapshot);
    image_selection_from(p,key,safe,bound,done,k,snapshot,
        reads::latest_data(p,k,snapshot),reads::latest_data(q,k,snapshot));
}

proof fn image_history(p: Physical, key: u64, safe: u64, bound: u64, done: bool)
    requires valid_history(p), done ==> bound == 0,
    ensures valid_history(image(p,key,safe,bound,done)),
{
    hide(valid_history);
    hide(reader::records_ok);
    hide(reader::metadata_ok);
    hide(payload_owners);
    hide(reads::unfenced);
    hide(image);
    hide(reads::latest_data);
    hide(storage::last_write);
    assert(reader::records_ok(p) && reader::metadata_ok(p)
        && payload_owners(p) && reads::unfenced(p)) by { reveal(valid_history); }
    image_metadata(p,key,safe,bound,done);
    image_owners(p,key,safe,bound,done);
    assert(valid_history(image(p,key,safe,bound,done))) by { reveal(valid_history); }
}

// LastChange recursion sees only opaque image invariants and the two adjacent
// scan observations, not the map filters or ownership quantifiers.
proof fn image_data_record(p: Physical, key: u64, safe: u64, bound: u64,
    done: bool, k: u64, snapshot: u64)
    requires reader::records_ok(p), reader::metadata_ok(p), reads::unfenced(p),
        reader::records_ok(image(p,key,safe,bound,done)),
        reader::metadata_ok(image(p,key,safe,bound,done)),
        reads::unfenced(image(p,key,safe,bound,done)),
        done ==> bound == 0, safe <= snapshot,
    ensures reader::data_record(p,k,snapshot,snapshot)
        == reader::data_record(image(p,key,safe,bound,done),k,snapshot,snapshot),
        reader::data_record(image(p,key,safe,bound,done),k,snapshot,snapshot).is_some() ==> {
            let (w,c) = reader::data_record(image(p,key,safe,bound,done),k,snapshot,snapshot).unwrap();
            &&& keep(p,key,safe,bound,done,k,c)
            &&& p.writes[(k,c)] == w && w.kind == Kind::Put
        },
{
    hide(reader::records_ok);
    hide(reader::metadata_ok);
    hide(reads::unfenced);
    hide(reads::latest_data);
    hide(reader::data_record);
    hide(storage::last_write);
    hide(image);
    hide(keep);
    hide(reads::data_selection);
    hide(reads::selected_put);
    let q = image(p,key,safe,bound,done);
    image_selection(p,key,safe,bound,done,k,snapshot);
    reads::latest_data_observation(p,k,snapshot);
    reads::latest_data_observation(q,k,snapshot);
    reads::data_record_selection(p,k,snapshot,snapshot,reads::latest_data(p,k,snapshot));
    reads::data_record_selection(q,k,snapshot,snapshot,reads::latest_data(q,k,snapshot));
    if let Some((w,c)) = reader::data_record(q,k,snapshot,snapshot) {
        assert(reads::latest_data(q,k,snapshot) == Some((w,c)) && w.kind == Kind::Put) by {
            reveal(reads::selected_put);
        }
        assert(q.writes.contains_key((k,c)) && q.writes[(k,c)] == w) by {
            reveal(reads::data_selection);
        }
        image_write(p,key,safe,bound,done,k,c);
    }
}

/// Modular exact-source theorem. data_record_selection is the existing proof
/// that the native LastChange/exact-get reader equals the adjacent data scan;
/// reader::get's contract links get_result to the actual PointGetter port.
pub proof fn image_get(p: Physical, key: u64, safe: u64, bound: u64, done: bool,
    k: u64, snapshot: u64, bypass: Seq<u64>, access: Seq<u64>, load: bool, omit: bool)
    requires valid_history(p), done ==> bound == 0, safe <= snapshot,
    ensures valid_history(image(p,key,safe,bound,done)),
        reader::get_result(image(p,key,safe,bound,done),k,snapshot,bypass,access,load,omit)
            == reader::get_result(p,k,snapshot,bypass,access,load,omit),
{
    hide(valid_history);
    hide(reader::records_ok);
    hide(reader::metadata_ok);
    hide(payload_owners);
    hide(reads::unfenced);
    hide(image);
    hide(keep);
    hide(retired_payload);
    hide(reads::latest_data);
    hide(storage::last_write);
    hide(reader::data_record);
    hide(reader::get_result);
    hide(reader::value_result);
    hide(reader::lock_conflicts);
    let q = image(p,key,safe,bound,done);
    image_history(p,key,safe,bound,done);
    image_locks(p,key,safe,bound,done);
    assert(reader::records_ok(p) && reader::metadata_ok(p) && reads::unfenced(p)
        && reader::records_ok(q) && reader::metadata_ok(q) && reads::unfenced(q)
        && payload_owners(p)) by { reveal(valid_history); }
    image_data_record(p,key,safe,bound,done,k,snapshot);
    if p.locks.contains_key(k) && reader::lock_conflicts(p.locks[k],snapshot,bypass) {
        payload_preserved(p,key,safe,bound,done,k,p.locks[k].start_ts);
    } else if let Some((w,c)) = reader::data_record(q,k,snapshot,snapshot) {
        assert(exists|d: u64| keep(p,key,safe,bound,done,k,d)
            && p.writes[(k,d)].kind == Kind::Put && p.writes[(k,d)].start_ts == w.start_ts);
        payload_preserved(p,key,safe,bound,done,k,w.start_ts);
    }
    assert(reader::get_result(q,k,snapshot,bypass,access,load,omit)
        == reader::get_result(p,k,snapshot,bypass,access,load,omit)) by {
        reveal(reader::get_result);
        reveal(reader::value_result);
    }
}

pub open spec fn collected(p: Physical, key: u64, safe: u64, bytes: usize,
    initial_size: nat) -> Physical {
    storage::edits(p,gc::execution(p,key,bytes,u64::MAX,gc::State::Rewind(safe),initial_size).modifies)
}

pub proof fn collect_preserves(p: Physical, key: u64, safe: u64, bytes: usize,
    initial_size: nat, k: u64, snapshot: u64, bypass: Seq<u64>, access: Seq<u64>, load: bool, omit: bool)
    requires valid_history(p), safe <= snapshot,
    ensures valid_history(collected(p,key,safe,bytes,initial_size)),
        reader::get_result(collected(p,key,safe,bytes,initial_size),k,snapshot,bypass,access,load,omit)
            == reader::get_result(p,k,snapshot,bypass,access,load,omit),
{
    let stop = execution_image(p,key,safe,bytes,initial_size);
    let run = gc::execution(p,key,bytes,u64::MAX,gc::State::Rewind(safe),initial_size);
    image_get(p,key,safe,stop,run.completed,k,snapshot,bypass,access,load,omit);
}

pub struct Pass {
    pub key: u64,
    pub safe: u64,
    pub encoded_key_len: usize,
    pub initial_size: nat,
}

pub open spec fn after_passes(p: Physical, passes: Seq<Pass>) -> Physical
    decreases passes.len(),
{
    if passes.len() == 0 { p } else {
        let prior = after_passes(p,passes.drop_last());
        let last = passes.last();
        collected(prior,last.key,last.safe,last.encoded_key_len,last.initial_size)
    }
}

/// Generic finite pass composition, including repeated incomplete passes,
/// different keys and increasing safe points. No retained-target invariant or
/// post-GC full transaction-lifecycle invariant is smuggled into the induction.
pub proof fn passes_preserve(p: Physical, passes: Seq<Pass>, k: u64, snapshot: u64,
    bypass: Seq<u64>, access: Seq<u64>, load: bool, omit: bool)
    requires valid_history(p), forall|i: int| 0 <= i < passes.len() ==> passes[i].safe <= snapshot,
    ensures valid_history(after_passes(p,passes)),
        reader::get_result(after_passes(p,passes),k,snapshot,bypass,access,load,omit)
            == reader::get_result(p,k,snapshot,bypass,access,load,omit),
    decreases passes.len(),
{
    if passes.len() > 0 {
        passes_preserve(p,passes.drop_last(),k,snapshot,bypass,access,load,omit);
        let prior = after_passes(p,passes.drop_last());
        let last = passes.last();
        collect_preserves(prior,last.key,last.safe,last.encoded_key_len,last.initial_size,
            k,snapshot,bypass,access,load,omit);
    }
}

/// A deliberately separate read relation: the reference epoch retains the
/// independent logical image, while the current physical image need not retain
/// its installed records, primary rollback fences, or LastChange targets.
pub open spec fn read_relation(c: m::Config, s: m::State, reference: Physical,
    current: Physical, values: repr::Values, safe: u64) -> bool {
    &&& repr::corresponds(c,s,reference,values)
    &&& valid_history(current)
    &&& forall|k: u64, snapshot: u64, bypass: Seq<u64>, access: Seq<u64>, load: bool, omit: bool|
        safe <= snapshot ==> reader::get_result(current,k,snapshot,bypass,access,load,omit)
            == reader::get_result(reference,k,snapshot,bypass,access,load,omit)
}

pub proof fn passes_read_relation(c: m::Config, s: m::State, reference: Physical,
    values: repr::Values, passes: Seq<Pass>, safe: u64)
    requires repr::corresponds(c,s,reference,values),
        forall|i: int| 0 <= i < passes.len() ==> passes[i].safe <= safe,
    ensures read_relation(c,s,reference,after_passes(reference,passes),values,safe),
{
    represented_history(c,s,reference,values);
    passes_preserve(reference,passes,0,safe,Seq::empty(),Seq::empty(),false,false);
    assert forall|k: u64, snapshot: u64, bypass: Seq<u64>, access: Seq<u64>, load: bool, omit: bool|
        safe <= snapshot implies reader::get_result(after_passes(reference,passes),k,snapshot,bypass,access,load,omit)
            == reader::get_result(reference,k,snapshot,bypass,access,load,omit) by {
        passes_preserve(reference,passes,k,snapshot,bypass,access,load,omit);
    }
}

/// Transfer the exact source result to the independent logical read theorem.
/// No desired model action, chosen writer, or latest predicate is a premise.
pub proof fn read_closes_after_gc(c: m::Config, s: m::State, reference: Physical,
    current: Physical, values: repr::Values, safe: u64, key: u64, snapshot: u64,
    bypass: Seq<u64>, access: Seq<u64>, load: bool, omit: bool,
    result: Result<Option<ValueEntry>,Error>) -> (closed: (m::Action,Option<m::Read>))
    requires m::config_ok(c), m::inv(c,s),
        read_relation(c,s,reference,current,values,safe), safe <= snapshot < u64::MAX,
        s.snapshots.contains(snapshot as int), reads::reader_authority(s,snapshot,bypass,access),
        result == reader::get_result(current,key,snapshot,bypass,access,load,omit),
    ensures m::enabled(c,s,closed.0), m::inv(c,m::apply(c,s,closed.0)),
        match result {
            Err(_) => closed.0 == m::Action::Stutter && closed.1.is_none(),
            Ok(value) => closed.1.is_some() && {
                let observation = closed.1.unwrap();
                &&& observation.ts == snapshot as int && observation.key == key as int
                &&& closed.0 == m::Action::ReadKey { read: observation }
                    || closed.0 == m::Action::ReadThrough { read: observation }
                &&& m::latest(c,s,observation)
                &&& reads::output_matches(s,values,observation,load,omit,value)
                &&& m::apply(c,s,closed.0) == m::State { reads: s.reads.insert(observation), ..s }
            },
        },
{
    reads::read_closes(c,s,reference,values,key,snapshot,bypass,access,load,omit,result)
}

// Derive the completed image's neutral suffix from source timestamps and the
// last Delete; no read-result or retained-target property is a premise.
proof fn completed_delete_image(p: Physical, key: u64, safe: u64,
    target: u64, commit: u64)
    requires reader::records_ok(p), target <= safe < commit,
        p.writes.contains_key((key,target)), p.writes[(key,target)].kind == Kind::Delete,
        forall|d: u64| p.writes.contains_key((key,d)) ==> d < commit,
        reader::no_data_between(p,key,target,commit),
    ensures image(p,key,safe,0,true).locks == p.locks,
        !image(p,key,safe,0,true).writes.contains_key((key,target)),
        forall|d: u64| image(p,key,safe,0,true).writes.contains_key((key,d))
            ==> d > safe && d < commit && !reader::is_data(image(p,key,safe,0,true).writes[(key,d)]),
{
    hide(image);
    hide(reads::latest_data);
    hide(storage::last_write);
    let q = image(p,key,safe,0,true);
    let tombstone = p.writes[(key,target)];
    assert(reads::data_selection(p,key,safe,Some((tombstone,target)))) by {
        assert forall|d: u64| d <= safe && p.writes.contains_key((key,d))
            && reader::is_data(p.writes[(key,d)]) implies d <= target by {
            if target < d { assert(!reader::is_data(p.writes[(key,d)])); }
        }
    }
    pivot_unique(p,key,safe,tombstone,target);
    image_locks(p,key,safe,0,true);
    image_write(p,key,safe,0,true,key,target);
    assert(!keep(p,key,safe,0,true,key,target));
    assert forall|d: u64| q.writes.contains_key((key,d))
        implies d > safe && d < commit && !reader::is_data(q.writes[(key,d)]) by {
        image_write(p,key,safe,0,true,key,d);
        assert(d > 0);
        if d <= safe { assert(!keep(p,key,safe,0,true,key,d)); }
        assert(target < d < commit);
        assert(!reader::is_data(p.writes[(key,d)]));
    }
}

proof fn live_commit_effect(p: Physical, key: u64, start: u64, commit: u64)
    requires p.locks.contains_key(key), p.locks[key].start_ts == start,
        p.locks[key].min_commit_ts <= commit,
    ensures ({
        let write = decision::commit_write(p.locks[key],start);
        let plan = decision::commit_plan(p,Seq::empty(),start,key,commit);
        &&& plan.1 == Ok(Some(decision::released(key,start,commit)))
        &&& plan.0 == seq![Modify::PutWrite { key, ts: commit, write },Modify::DeleteLock { key }]
        &&& storage::edits(p,plan.0) == (Physical {
            locks: p.locks.remove(key), writes: p.writes.insert((key,commit),write), data: p.data })
    }),
{
    hide(decision::commit_plan);
    hide(decision::effective_lock);
    hide(decision::lock_not_found_result);
    hide(reader::txn_record);
    hide(storage::last_write);
    hide(storage::pending_lock);
    hide(storage::edits);
    let empty = Seq::<Modify>::empty();
    assert(decision::effective_lock(p,empty,key) == Some(p.locks[key])) by {
        reveal(decision::effective_lock);
        reveal(storage::pending_lock);
    }
    let write = decision::commit_write(p.locks[key],start);
    let plan = decision::commit_plan(p,empty,start,key,commit);
    assert(plan.1 == Ok(Some(decision::released(key,start,commit)))
        && plan.0 == seq![Modify::PutWrite { key, ts: commit, write },Modify::DeleteLock { key }]) by {
        reveal(decision::commit_plan);
        assert(empty.push(Modify::PutWrite { key, ts: commit, write })
            .push(Modify::DeleteLock { key })
            =~= seq![Modify::PutWrite { key, ts: commit, write },Modify::DeleteLock { key }]);
    }
    assert(storage::edits(p,plan.0) == (Physical {
        locks: p.locks.remove(key), writes: p.writes.insert((key,commit),write), data: p.data })) by {
        reveal_with_fuel(storage::edits,3);
        assert(plan.0.drop_last() =~= seq![Modify::PutWrite { key, ts: commit, write }]);
        assert(plan.0.drop_last().drop_last() =~= Seq::<Modify>::empty());
    }
}

// A neutral write cannot acquire payload ownership. Prove these map facts
// independently of shortcut metadata and either recursive read algorithm.
proof fn neutral_commit_shape(q: Physical, key: u64, commit: u64, write: Write)
    requires reader::records_ok(q), payload_owners(q), reads::unfenced(q),
        write.kind == Kind::Lock, 0 < write.start_ts < commit, write.gc_fence.is_none(),
    ensures ({
        let after = Physical {
            locks: q.locks.remove(key), writes: q.writes.insert((key,commit),write), data: q.data };
        &&& reader::records_ok(after)
        &&& payload_owners(after)
        &&& reads::unfenced(after)
    }),
{
    hide(reader::records_ok);
    hide(payload_owners);
    hide(reads::unfenced);
    let after = Physical {
        locks: q.locks.remove(key), writes: q.writes.insert((key,commit),write), data: q.data };
    assert(reader::records_ok(after)) by {
        reveal(reader::records_ok);
        assert forall|k: u64, c: u64| after.writes.contains_key((k,c)) implies {
            let w = after.writes[(k,c)];
            &&& c > 0
            &&& w.start_ts > 0
            &&& if w.kind == Kind::Rollback { c == w.start_ts } else { c > w.start_ts }
        } by {
            if k == key && c == commit { assert(after.writes[(k,c)] == write); }
            else { assert(q.writes.contains_key((k,c)) && after.writes[(k,c)] == q.writes[(k,c)]); }
        }
    }
    assert(payload_owners(after)) by {
        reveal(payload_owners);
        assert forall|k: u64, a: u64, b: u64|
            after.writes.contains_key((k,a)) && after.writes.contains_key((k,b))
            && after.writes[(k,a)].kind == Kind::Put && after.writes[(k,b)].kind == Kind::Put
            && after.writes[(k,a)].start_ts == after.writes[(k,b)].start_ts implies a == b by {
            assert(k != key || a != commit);
            assert(k != key || b != commit);
            assert(q.writes.contains_key((k,a)) && q.writes.contains_key((k,b)));
        }
        assert forall|k: u64, c: u64| after.locks.contains_key(k)
            && after.writes.contains_key((k,c)) && after.writes[(k,c)].kind == Kind::Put
            implies after.locks[k].start_ts != after.writes[(k,c)].start_ts by {
            assert(k != key);
            assert(q.locks.contains_key(k) && q.writes.contains_key((k,c)));
        }
    }
    assert(reads::unfenced(after)) by {
        reveal(reads::unfenced);
        assert forall|k: u64, c: u64| after.writes.contains_key((k,c))
            implies after.writes[(k,c)].gc_fence.is_none() by {
            if k == key && c == commit { assert(after.writes[(k,c)] == write); }
            else { assert(q.writes.contains_key((k,c))); }
        }
    }
}

proof fn neutral_commit_metadata(q: Physical, key: u64, commit: u64, write: Write,
    target: u64, estimated: u64)
    requires reader::metadata_ok(q), !q.writes.contains_key((key,target)),
        forall|d: u64| q.writes.contains_key((key,d))
            ==> d < commit && !reader::is_data(q.writes[(key,d)]),
        write.kind == Kind::Lock,
        write.last_change == (LastChange::Exist { ts: target, estimated }),
        0 < target < commit, 0 < estimated < commit,
    ensures ({
        let after = Physical {
            locks: q.locks.remove(key), writes: q.writes.insert((key,commit),write), data: q.data };
        &&& reader::metadata_ok(after)
        &&& forall|d: u64| after.writes.contains_key((key,d))
            ==> !reader::is_data(after.writes[(key,d)])
    }),
{
    hide(reader::metadata_ok);
    hide(reader::no_remaining_value);
    hide(reader::no_data_between);
    let after = Physical {
        locks: q.locks.remove(key), writes: q.writes.insert((key,commit),write), data: q.data };
    assert forall|d: u64| after.writes.contains_key((key,d))
        implies !reader::is_data(after.writes[(key,d)]) by {
        if d == commit { assert(after.writes[(key,d)].kind == Kind::Lock); }
        else { assert(q.writes.contains_key((key,d))); }
    }
    assert(reader::metadata_ok(after)) by {
        reveal(reader::metadata_ok);
        assert forall|k: u64, c: u64| after.writes.contains_key((k,c)) implies {
            let w = after.writes[(k,c)];
            reader::is_data(w) || match w.last_change {
                LastChange::Unknown => true,
                LastChange::NotExist => reader::no_remaining_value(after,k,c),
                LastChange::Exist { ts, estimated } => {
                    &&& 0 < ts < c
                    &&& 0 < estimated < c
                    &&& reader::no_data_between(after,k,ts,c)
                    &&& if after.writes.contains_key((k,ts)) {
                        reader::is_data(after.writes[(k,ts)])
                    } else { reader::no_remaining_value(after,k,c) }
                },
            }
        } by {
            let w = after.writes[(k,c)];
            if k == key {
                assert(reader::no_remaining_value(after,key,c)) by {
                    reveal(reader::no_remaining_value);
                }
                if c == commit {
                    assert(w == write);
                    assert(!after.writes.contains_key((key,target)));
                    assert(reader::no_data_between(after,key,target,commit)) by {
                        reveal(reader::no_data_between);
                    }
                } else {
                    assert(q.writes.contains_key((key,c)) && w == q.writes[(key,c)]);
                    assert(c < commit);
                    match w.last_change {
                        LastChange::Exist { ts, estimated } => {
                            assert(ts < c < commit);
                            assert(0 < ts && 0 < estimated < c);
                            assert(!q.writes.contains_key((key,ts))) by {
                                if q.writes.contains_key((key,ts)) {
                                    assert(reader::is_data(q.writes[(key,ts)]));
                                }
                            }
                            assert(!after.writes.contains_key((key,ts)));
                            assert(reader::no_data_between(after,key,ts,c)) by {
                                reveal(reader::no_data_between);
                            }
                        },
                        _ => {},
                    }
                }
            } else {
                assert(q.writes.contains_key((k,c)) && w == q.writes[(k,c)]);
                assert forall|d: u64| q.writes.contains_key((k,d))
                    == after.writes.contains_key((k,d)) by {}
                assert forall|d: u64| q.writes.contains_key((k,d))
                    implies q.writes[(k,d)] == after.writes[(k,d)] by {}
                assert(reader::no_remaining_value(q,k,c)
                    == reader::no_remaining_value(after,k,c)) by {
                    reveal(reader::no_remaining_value);
                }
                match w.last_change {
                    LastChange::Exist { ts, .. } => {
                        assert(reader::no_data_between(q,k,ts,c)
                            == reader::no_data_between(after,k,ts,c)) by {
                            reveal(reader::no_data_between);
                        }
                    },
                    _ => {},
                }
            }
        }
    }
}

proof fn neutral_get(p: Physical, key: u64, snapshot: u64, bypass: Seq<u64>,
    access: Seq<u64>, load: bool, omit: bool)
    requires reader::records_ok(p), reader::metadata_ok(p), reads::unfenced(p),
        forall|d: u64| p.writes.contains_key((key,d)) ==> !reader::is_data(p.writes[(key,d)]),
        !p.locks.contains_key(key) || p.locks[key].kind == Kind::Lock,
    ensures reader::get_result(p,key,snapshot,bypass,access,load,omit) == Ok(None),
{
    hide(reader::records_ok);
    hide(reader::metadata_ok);
    hide(reads::unfenced);
    hide(reader::data_record);
    hide(storage::last_write);
    hide(reader::get_result);
    hide(reads::data_selection);
    assert(reads::data_selection(p,key,snapshot,None)) by { reveal(reads::data_selection); }
    reads::data_record_selection(p,key,snapshot,snapshot,None);
    assert(reader::get_result(p,key,snapshot,bypass,access,load,omit) == Ok(None)) by {
        reveal(reader::get_result);
    }
}

/// A focused live-lock continuation, NOT full transaction-lifecycle closure.
/// The lock is newer than the safe point and remains active through GC. A
/// fresh commit copies its original LastChange::Exist(Delete) unchanged, even
/// though completed GC collected that target. This covers both the direct-get
/// and adjacent-scan reader paths for arbitrary valid estimated distances.
///
/// The premises describe source timestamp/metadata/lock facts, not a desired
/// read result. The fresh commit is beyond this key's existing records, and
/// the Delete target is its last data version. Old-RPC fencing is irrelevant
/// to this still-active transaction and is deliberately not assumed.
pub proof fn commit_collected_delete_target(p: Physical, key: u64, safe: u64,
    bytes: usize, initial_size: nat, target: u64, estimated: u64, commit: u64,
    snapshot: u64, bypass: Seq<u64>, access: Seq<u64>, load: bool, omit: bool)
    requires valid_history(p),
        p.locks.contains_key(key), p.locks[key].kind == Kind::Lock,
        p.locks[key].last_change == (LastChange::Exist { ts: target, estimated }),
        0 < estimated <= p.locks[key].start_ts,
        p.writes.contains_key((key,target)), p.writes[(key,target)].kind == Kind::Delete,
        target <= safe < p.locks[key].start_ts < commit <= snapshot,
        p.locks[key].min_commit_ts <= commit,
        forall|d: u64| p.writes.contains_key((key,d)) ==> d < commit,
        reader::no_data_between(p,key,target,commit),
        gc::execution(p,key,bytes,u64::MAX,gc::State::Rewind(safe),initial_size).completed,
    ensures
        ({ let q = collected(p,key,safe,bytes,initial_size);
            let start = p.locks[key].start_ts;
            let plan = decision::commit_plan(q,Seq::empty(),start,key,commit);
            let after = storage::edits(q,plan.0);
            &&& q.locks.contains_key(key) && q.locks[key] == p.locks[key]
            &&& !q.writes.contains_key((key,target))
            &&& plan.1 == Ok(Some(decision::released(key,start,commit)))
            &&& plan.0 == seq![
                Modify::PutWrite { key, ts: commit, write: decision::commit_write(p.locks[key],start) },
                Modify::DeleteLock { key }]
            &&& valid_history(after)
            &&& !after.locks.contains_key(key)
            &&& after.writes.contains_key((key,commit))
            &&& after.writes[(key,commit)].last_change == (LastChange::Exist { ts: target, estimated })
            &&& !after.writes.contains_key((key,target))
            &&& reader::get_result(after,key,snapshot,bypass,access,load,omit) == Ok(None)
            &&& reader::get_result(after,key,snapshot,bypass,access,load,omit)
                == reader::get_result(p,key,snapshot,bypass,access,load,omit) }),
{
    hide(valid_history);
    hide(reader::records_ok);
    hide(reader::metadata_ok);
    hide(reader::no_data_between);
    hide(reader::no_remaining_value);
    hide(payload_owners);
    hide(reads::unfenced);
    hide(reads::latest_data);
    hide(reads::data_selection);
    hide(reader::data_record);
    hide(reader::get_result);
    hide(storage::last_write);
    hide(storage::edits);
    hide(gc::execution);
    hide(image);
    hide(keep);
    hide(retired_payload);
    hide(collected);
    hide(decision::commit_plan);
    hide(decision::commit_write);
    assert(reader::records_ok(p)) by { reveal(valid_history); }
    assert(target > 0) by { reveal(reader::records_ok); }
    let stop = execution_image(p,key,safe,bytes,initial_size);
    assert(stop == 0);
    let q = collected(p,key,safe,bytes,initial_size);
    assert(q == image(p,key,safe,0,true)) by { reveal(collected); }
    completed_delete_image(p,key,safe,target,commit);
    image_get(p,key,safe,0,true,key,snapshot,bypass,access,load,omit);
    assert(reader::records_ok(q) && reader::metadata_ok(q)
        && payload_owners(q) && reads::unfenced(q)) by { reveal(valid_history); }
    let lock = p.locks[key];
    let start = lock.start_ts;
    let write = decision::commit_write(lock,start);
    assert(write.kind == Kind::Lock && write.start_ts == start && write.gc_fence.is_none()
        && write.last_change == (LastChange::Exist { ts: target, estimated })) by {
        reveal(decision::commit_write);
    }
    live_commit_effect(q,key,start,commit);
    let plan = decision::commit_plan(q,Seq::empty(),start,key,commit);
    let after = storage::edits(q,plan.0);
    neutral_commit_shape(q,key,commit,write);
    neutral_commit_metadata(q,key,commit,write,target,estimated);
    assert(valid_history(after)) by { reveal(valid_history); }
    assert(reader::records_ok(after) && reader::metadata_ok(after) && reads::unfenced(after)) by {
        reveal(valid_history);
    }
    neutral_get(q,key,snapshot,bypass,access,load,omit);
    neutral_get(after,key,snapshot,bypass,access,load,omit);
}

proof fn deletion_stutters(c: m::Config, s: m::State, key: u64, commit: u64, write: Write)
    ensures log::project_modifies(c,s,gc::deletion(key,commit,write)) == s,
{
    hide(log::project_modifies);
    hide(log::project_modify);
    if write.kind == Kind::Put && write.short_value.is_none() {
        reveal_with_fuel(log::project_modifies,3);
        reveal_with_fuel(log::project_modify,1);
    } else {
        reveal_with_fuel(log::project_modifies,2);
        reveal_with_fuel(log::project_modify,1);
    }
}

/// Literal GC deletes physical records, never the retained logical decision.
pub proof fn projection_stutters(c: m::Config, s: m::State, p: Physical, key: u64,
    bytes: usize, bound: u64, state: gc::State, size: nat)
    ensures log::project_modifies(c,s,gc::execution(p,key,bytes,bound,state,size).modifies) == s,
    decreases bound,
{
    hide(gc::execution);
    hide(log::project_modifies);
    hide(log::project_modify);
    hide(last_write);
    hide(gc::deletion);
    reveal_with_fuel(gc::execution,1);
    match last_write(p,key,bound) {
        None => match state {
            gc::State::RemoveAll(Some((commit,write))) => {
                deletion_stutters(c,s,key,commit,write);
            },
            _ => { reveal_with_fuel(log::project_modifies,1); },
        },
        Some((commit,write)) => {
            if size >= gc::MAX_TXN_WRITE_SIZE || commit == 0 || commit > bound {
                reveal_with_fuel(log::project_modifies,1);
            } else {
                let remove = gc::removes(state,commit,write);
                let prefix = if remove { gc::deletion(key,commit,write) } else { Seq::empty() };
                let next = gc::next_state(state,commit,write);
                let next_size = size + if remove { gc::deletion_size(bytes,write) } else { 0 };
                projection_stutters(c,s,p,key,bytes,(commit-1) as u64,next,next_size);
                if remove { deletion_stutters(c,s,key,commit,write); }
                else { reveal_with_fuel(log::project_modifies,1); }
                super::batch_coupling::project_concat(c,s,prefix,
                    gc::execution(p,key,bytes,(commit-1) as u64,next,next_size).modifies);
            }
        },
    }
}

/// Compose a new actual GC suffix with an already collected read epoch.
pub proof fn relation_collect(c: m::Config, s: m::State, reference: Physical,
    current: Physical, values: repr::Values, old_safe: u64, key: u64, safe: u64,
    bytes: usize, size: nat, floor: u64)
    requires read_relation(c,s,reference,current,values,old_safe),
        old_safe <= floor, safe <= floor,
    ensures read_relation(c,s,reference,collected(current,key,safe,bytes,size),values,floor),
{
    hide(reader::get_result);
    let q = collected(current,key,safe,bytes,size);
    collect_preserves(current,key,safe,bytes,size,0,floor,Seq::empty(),Seq::empty(),false,false);
    assert forall|k: u64, snapshot: u64, bypass: Seq<u64>, access: Seq<u64>, load: bool, omit: bool|
        floor <= snapshot implies reader::get_result(q,k,snapshot,bypass,access,load,omit)
            == reader::get_result(reference,k,snapshot,bypass,access,load,omit) by {
        collect_preserves(current,key,safe,bytes,size,k,snapshot,bypass,access,load,omit);
    }
}

pub proof fn read_relation_frame(c: m::Config, s: m::State, n: m::State,
    reference: Physical, current: Physical, values: repr::Values, safe: u64)
    requires read_relation(c,s,reference,current,values,safe),
        n == (m::State { reads: n.reads, commit_auth: n.commit_auth,
            abort_auth: n.abort_auth, bypass: n.bypass, ..s }),
    ensures read_relation(c,n,reference,current,values,safe),
{
    hide(reader::get_result);
    super::certified::observation_frame(c,s,reference,values,n);
}

} // verus!
