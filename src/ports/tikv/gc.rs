//! Decoded key-mode GC, pinned actions/gc.rs:26-122. The snapshot is never
//! materialized or changed while the request-local deletion buffer is built.
//! The encoded key length is supplied by the byte-codec boundary, WITHOUT its
//! timestamp. Modify::size charges CF_WRITE's five-byte CF name, but not
//! CF_DEFAULT's empty CF name. This action makes no old-RPC retirement claim.
use vstd::prelude::*;
use super::storage::{Store, Physical, MvccTxn, Modify, Write, Kind, last_write};
use super::reader;

verus! {

pub const MAX_TXN_WRITE_SIZE: usize = 32768;

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub struct GcInfo {
    pub found_versions: usize,
    pub deleted_versions: usize,
    pub is_completed: bool,
    pub write_size: usize,
}

#[derive(Copy, Clone, PartialEq, Eq, Structural)]
pub enum State {
    Rewind(u64),
    RemoveIdempotent,
    RemoveAll(Option<(u64, Write)>),
}

pub struct Execution {
    pub modifies: Seq<Modify>,
    pub found: nat,
    pub deleted: nat,
    pub completed: bool,
    pub size: nat,
}

pub open spec fn deletion(key: u64, commit: u64, write: Write) -> Seq<Modify> {
    let first = seq![Modify::DeleteWrite { key, ts: commit }];
    if write.kind == Kind::Put && write.short_value.is_none() {
        first.push(Modify::DeleteValue { key, ts: write.start_ts })
    } else { first }
}

pub open spec fn deletion_size(encoded_key_len: usize, write: Write) -> nat {
    encoded_key_len as nat + 13
        + if write.kind == Kind::Put && write.short_value.is_none() {
            encoded_key_len as nat + 8
        } else { 0 }
}

pub open spec fn next_state(state: State, commit: u64, write: Write) -> State {
    match state {
        State::Rewind(safe) => if commit > safe { state }
            else { idempotent_state(commit, write) },
        State::RemoveIdempotent => idempotent_state(commit, write),
        State::RemoveAll(_) => state,
    }
}

pub open spec fn idempotent_state(commit: u64, write: Write) -> State {
    match write.kind {
        Kind::Put => State::RemoveAll(None),
        Kind::Delete => State::RemoveAll(Some((commit, write))),
        _ => State::RemoveIdempotent,
    }
}

pub open spec fn removes(state: State, commit: u64, write: Write) -> bool {
    match state {
        State::Rewind(safe) => commit <= safe && !reader::is_data(write),
        State::RemoveIdempotent => !reader::is_data(write),
        State::RemoveAll(_) => true,
    }
}

/// Mathematical scan length, not an executable snapshot copy. The only count
/// admission condition below is machine-integer representability.
pub open spec fn versions(p: Physical, key: u64, bound: u64) -> nat
    decreases bound,
{
    match last_write(p,key,bound) {
        None => 0,
        Some((commit,_)) => if commit == 0 || commit > bound { 1 }
            else { 1 + versions(p,key,(commit-1) as u64) },
    }
}

/// Literal native execution: next_write fetches and increments found before
/// checking the byte limit. EOF, unlike cutoff, flushes the deferred Delete.
pub open spec fn execution(p: Physical, key: u64, encoded_key_len: usize,
    bound: u64, state: State, size: nat) -> Execution
    decreases bound,
{
    match last_write(p,key,bound) {
        None => match state {
            State::RemoveAll(Some((commit,write))) => Execution {
                modifies: deletion(key,commit,write), found: 0, deleted: 1,
                completed: true, size: size + deletion_size(encoded_key_len,write),
            },
            _ => Execution { modifies: Seq::empty(), found: 0, deleted: 0,
                completed: true, size },
        },
        Some((commit,write)) => {
            if size >= MAX_TXN_WRITE_SIZE || commit == 0 || commit > bound {
                Execution { modifies: Seq::empty(), found: 1, deleted: 0,
                    completed: false, size }
            } else {
                let remove = removes(state,commit,write);
                let prefix = if remove { deletion(key,commit,write) } else { Seq::empty() };
                let rest = execution(p,key,encoded_key_len,(commit-1) as u64,
                    next_state(state,commit,write),
                    size + if remove { deletion_size(encoded_key_len,write) } else { 0 });
                Execution { modifies: prefix + rest.modifies, found: 1 + rest.found,
                    deleted: (if remove { 1nat } else { 0nat }) + rest.deleted,
                    completed: rest.completed, size: rest.size }
            }
        },
    }
}

pub open spec fn admitted(p: Physical, key: u64, encoded_key_len: usize,
    initial_write_size: usize) -> bool {
    &&& reader::records_ok(p)
    &&& versions(p,key,u64::MAX) < usize::MAX
    // One ordinary deletion may cross the limit; the final deferred Delete
    // may follow that deletion without another limit test.
    &&& initial_write_size as int + 3 * encoded_key_len as int + 32801 <= usize::MAX
}

fn delete_version(txn: &mut MvccTxn, key: u64, commit: u64, write: Write,
    encoded_key_len: usize, size: usize) -> (out: usize)
    requires size as int + deletion_size(encoded_key_len,write) <= usize::MAX,
    ensures
        out as nat == size as nat + deletion_size(encoded_key_len,write),
        final(txn).modifies@ == old(txn).modifies@ + deletion(key,commit,write),
        final(txn).trace@ == old(txn).trace@ + deletion(key,commit,write),
        final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
{
    let ghost before = txn.modifies@;
    let ghost trace = txn.trace@;
    txn.delete_write(key,commit);
    let mut size = size + encoded_key_len + 8 + 5;
    if write.kind == Kind::Put && write.short_value.is_none() {
        txn.delete_value(key,write.start_ts);
        size = size + encoded_key_len + 8;
    }
    proof {
        assert(txn.modifies@ =~= before + deletion(key,commit,write));
        assert(txn.trace@ =~= trace + deletion(key,commit,write));
    }
    size
}

fn step(txn: &mut MvccTxn, state: State, key: u64, commit: u64, write: Write,
    encoded_key_len: usize, size: usize) -> (out: (State, usize, usize))
    requires size < MAX_TXN_WRITE_SIZE,
        size as int + 2 * encoded_key_len as int + 21 <= usize::MAX,
    ensures out.0 == next_state(state,commit,write),
        out.1 as nat == size as nat + if removes(state,commit,write) {
            deletion_size(encoded_key_len,write) } else { 0 },
        out.2 == if removes(state,commit,write) { 1usize } else { 0usize },
        final(txn).modifies@ == old(txn).modifies@ + if removes(state,commit,write) {
            deletion(key,commit,write) } else { Seq::empty() },
        final(txn).trace@ == old(txn).trace@ + if removes(state,commit,write) {
            deletion(key,commit,write) } else { Seq::empty() },
        final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
{
    let mut state = state;
    if let State::Rewind(safe) = state {
        if commit > safe { return (state,size,0); }
        state = State::RemoveIdempotent;
    }
    match state {
        State::RemoveIdempotent => match write.kind {
            Kind::Put => (State::RemoveAll(None),size,0),
            Kind::Delete => (State::RemoveAll(Some((commit,write))),size,0),
            Kind::Lock | Kind::Rollback => {
                let size = delete_version(txn,key,commit,write,encoded_key_len,size);
                (state,size,1)
            },
        },
        State::RemoveAll(_) => {
            let size = delete_version(txn,key,commit,write,encoded_key_len,size);
            (state,size,1)
        },
        State::Rewind(_) => { assert(false); (state,size,0) },
    }
}

/// Unfold only the current EOF; the physical record choice stays opaque.
proof fn scan_eof(p: Physical, key: u64, encoded_key_len: usize,
    bound: u64, state: State, size: nat)
    requires last_write(p,key,bound) == None,
    ensures
        versions(p,key,bound) == 0,
        execution(p,key,encoded_key_len,bound,state,size) == match state {
            State::RemoveAll(Some((commit,write))) => Execution {
                modifies: deletion(key,commit,write), found: 0, deleted: 1,
                completed: true, size: size + deletion_size(encoded_key_len,write),
            },
            _ => Execution { modifies: Seq::empty(), found: 0, deleted: 0,
                completed: true, size },
        },
{
    hide(last_write);
    hide(versions);
    hide(execution);
    assert(versions(p,key,bound) == 0) by {
        reveal_with_fuel(versions,1);
    }
    assert(execution(p,key,encoded_key_len,bound,state,size) == match state {
        State::RemoveAll(Some((commit,write))) => Execution {
            modifies: deletion(key,commit,write), found: 0, deleted: 1,
            completed: true, size: size + deletion_size(encoded_key_len,write),
        },
        _ => Execution { modifies: Seq::empty(), found: 0, deleted: 0,
            completed: true, size },
    }) by {
        reveal_with_fuel(execution,1);
    }
}

/// A fetched record contributes to found even when the byte cutoff stops GC.
/// The tail remains an opaque execution, rather than unfolding another seek.
proof fn scan_head(p: Physical, key: u64, encoded_key_len: usize,
    bound: u64, state: State, size: nat, commit: u64, write: Write)
    requires last_write(p,key,bound) == Some((commit,write)),
        commit > 0, commit <= bound,
    ensures
        versions(p,key,bound) == 1 + versions(p,key,(commit-1) as u64),
        execution(p,key,encoded_key_len,bound,state,size) ==
            if size >= MAX_TXN_WRITE_SIZE {
                Execution { modifies: Seq::empty(), found: 1, deleted: 0,
                    completed: false, size }
            } else {
                let remove = removes(state,commit,write);
                let added = if remove { deletion(key,commit,write) } else { Seq::empty() };
                let rest = execution(p,key,encoded_key_len,(commit-1) as u64,
                    next_state(state,commit,write),
                    size + if remove { deletion_size(encoded_key_len,write) } else { 0 });
                Execution { modifies: added + rest.modifies, found: 1 + rest.found,
                    deleted: (if remove { 1nat } else { 0nat }) + rest.deleted,
                    completed: rest.completed, size: rest.size }
            },
{
    hide(last_write);
    hide(versions);
    hide(execution);
    assert(versions(p,key,bound) == 1 + versions(p,key,(commit-1) as u64)) by {
        reveal_with_fuel(versions,1);
    }
    assert(execution(p,key,encoded_key_len,bound,state,size) ==
        if size >= MAX_TXN_WRITE_SIZE {
            Execution { modifies: Seq::empty(), found: 1, deleted: 0,
                completed: false, size }
        } else {
            let remove = removes(state,commit,write);
            let added = if remove { deletion(key,commit,write) } else { Seq::empty() };
            let rest = execution(p,key,encoded_key_len,(commit-1) as u64,
                next_state(state,commit,write),
                size + if remove { deletion_size(encoded_key_len,write) } else { 0 });
            Execution { modifies: added + rest.modifies, found: 1 + rest.found,
                deleted: (if remove { 1nat } else { 0nat }) + rest.deleted,
                completed: rest.completed, size: rest.size }
        }) by {
        reveal_with_fuel(execution,1);
    }
}

/// The caller supplies the actual native encoded length and the current native
/// transaction byte count. Only the newly appended suffix belongs to this GC
/// action; applying an arbitrary pre-existing prefix is a separate obligation.
pub fn collect(txn: &mut MvccTxn, store: &Store, key: u64, safe_point: u64,
    encoded_key_len: usize, initial_write_size: usize) -> (out: GcInfo)
    requires admitted(store.view(),key,encoded_key_len,initial_write_size),
    ensures
        ({ let run = execution(store.view(),key,encoded_key_len,u64::MAX,
                State::Rewind(safe_point),initial_write_size as nat);
            &&& final(txn).modifies@ == old(txn).modifies@ + run.modifies
            &&& final(txn).trace@ == old(txn).trace@ + run.modifies
            &&& out.found_versions as nat == run.found
            &&& out.deleted_versions as nat == run.deleted
            &&& out.is_completed == run.completed
            &&& out.write_size as nat == run.size }),
        final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
{
    hide(execution);
    hide(versions);
    hide(last_write);
    hide(reader::records_ok);
    hide(admitted);
    proof {
        assert(reader::records_ok(store.view())) by { reveal(admitted); }
        assert(versions(store.view(),key,u64::MAX) < usize::MAX) by {
            reveal(admitted);
        }
        assert(initial_write_size as int + 3 * encoded_key_len as int + 32801
            <= usize::MAX) by { reveal(admitted); }
    }
    let ghost original = execution(store.view(),key,encoded_key_len,u64::MAX,
        State::Rewind(safe_point),initial_write_size as nat);
    let ghost prefix = txn.modifies@;
    let ghost trace = txn.trace@;
    let ghost mut appended: Seq<Modify> = Seq::empty();
    let mut cur_ts = u64::MAX;
    let mut state = State::Rewind(safe_point);
    let mut found = 0usize;
    let mut deleted = 0usize;
    let mut size = initial_write_size;
    loop
        invariant
            admitted(store.view(),key,encoded_key_len,initial_write_size),
            reader::records_ok(store.view()),
            versions(store.view(),key,u64::MAX) < usize::MAX,
            initial_write_size as int + 3 * encoded_key_len as int + 32801
                <= usize::MAX,
            original == execution(store.view(),key,encoded_key_len,u64::MAX,
                State::Rewind(safe_point),initial_write_size as nat),
            prefix == old(txn).modifies@,
            trace == old(txn).trace@,
            txn.modifies@ == prefix + appended,
            txn.trace@ == trace + appended,
            txn.start_ts == old(txn).start_ts,
            txn.concurrency_manager == old(txn).concurrency_manager,
            found as nat + versions(store.view(),key,cur_ts)
                == versions(store.view(),key,u64::MAX),
            deleted <= found,
            match state { State::RemoveAll(Some((_,w))) =>
                w.kind == Kind::Delete && deleted < found, _ => true },
            size as int <= initial_write_size as int + 32767 + 2 * encoded_key_len as int + 21,
            ({ let rest = execution(store.view(),key,encoded_key_len,cur_ts,state,size as nat);
                &&& original.modifies == appended + rest.modifies
                &&& original.found == found as nat + rest.found
                &&& original.deleted == deleted as nat + rest.deleted
                &&& original.completed == rest.completed
                &&& original.size == rest.size }),
        decreases cur_ts as int + 1,
    {
        let next = store.seek_write(key,cur_ts);
        match next {
            None => {
                proof {
                    scan_eof(store.view(),key,encoded_key_len,cur_ts,state,size as nat);
                }
                if let State::RemoveAll(Some((commit,write))) = state {
                    let ghost added = deletion(key,commit,write);
                    size = delete_version(txn,key,commit,write,encoded_key_len,size);
                    deleted = deleted + 1;
                    proof {
                        assert((prefix + appended) + added =~= prefix + (appended + added));
                        assert((trace + appended) + added =~= trace + (appended + added));
                        appended = appended + added;
                    }
                }
                return GcInfo { found_versions: found, deleted_versions: deleted,
                    is_completed: true, write_size: size };
            },
            Some((commit,write)) => {
                assert(commit > 0) by {
                    reveal(reader::records_ok);
                    assert(store.view().writes.contains_key((key,commit)));
                }
                assert(commit <= cur_ts);
                proof {
                    scan_head(store.view(),key,encoded_key_len,cur_ts,state,size as nat,
                        commit,write);
                }
                cur_ts = commit - 1;
                found = found + 1;
                if size >= MAX_TXN_WRITE_SIZE {
                    return GcInfo { found_versions: found, deleted_versions: deleted,
                        is_completed: false, write_size: size };
                }
                let ghost added = if removes(state,commit,write) {
                    deletion(key,commit,write) } else { Seq::empty() };
                let result = step(txn,state,key,commit,write,encoded_key_len,size);
                state = result.0;
                size = result.1;
                deleted = deleted + result.2;
                proof {
                    assert((prefix + appended) + added =~= prefix + (appended + added));
                    assert((trace + appended) + added =~= trace + (appended + added));
                    assert(appended + (added + execution(store.view(),key,encoded_key_len,
                        cur_ts,state,size as nat).modifies)
                        =~= (appended + added) + execution(store.view(),key,encoded_key_len,
                            cur_ts,state,size as nat).modifies);
                    appended = appended + added;
                }
            },
        }
    }
}

} // verus!
