//! Classic optimistic, generation-zero projection of pinned TiKV prewrite.
//!
//! The typed call boundary excludes pessimistic/shared locks, async commit, 1PC,
//! and pipelined DML throughout the execution, not assertions or read metadata.
//! Scalar decoded identities erase source clones, not source reads or writes.
//! A successful call only stages modifications. It neither applies them nor
//! decides an abstract transaction. CM updates survive discarding this buffer.
use vstd::prelude::*;
use super::storage::{Kind, LastChange, Lock, Modify, MvccTxn, Physical, Store, Write};
use super::types::{Assertion, AssertionLevel, ConflictReason, Error, Mutation,
    MutationKind, OldValue, TransactionProperties};
use super::reader::{get_old_value, get_write_with_commit_ts, next_last_change_info,
    records_ok, metadata_ok};

verus! {

pub open spec fn mutation_lock_kind(m: Mutation) -> Kind {
    match m.kind {
        MutationKind::Put | MutationKind::Insert => Kind::Put,
        MutationKind::Delete => Kind::Delete,
        _ => Kind::Lock,
    }
}

pub open spec fn has_value(m: Mutation) -> bool {
    matches!(m.kind, MutationKind::Put | MutationKind::Insert)
}

/// The supplied minimum is stored raw, including zero. LastChange is only
/// attached to value-neutral locks when the source feature is enabled.
pub open spec fn fresh_lock(p: TransactionProperties, m: Mutation, lc: LastChange) -> Lock {
    Lock {
        start_ts: p.start_ts, primary: p.primary, kind: mutation_lock_kind(m),
        min_commit_ts: p.min_commit_ts, ttl: p.lock_ttl,
        short_value: if has_value(m) && m.short { Some(m.value) } else { None },
        last_change: if p.last_change_enabled && matches!(m.kind, MutationKind::Lock) {
            lc
        } else { LastChange::Unknown },
        txn_size: p.txn_size, txn_source: p.txn_source,
    }
}

/// Source append order, rather than just equality of the eventual CF maps.
pub open spec fn fresh_mods(p: TransactionProperties, m: Mutation, lc: LastChange) -> Seq<Modify> {
    if matches!(m.kind, MutationKind::CheckNotExists) { Seq::empty() }
    else {
        let lock = Modify::PutLock { key: m.key, lock: fresh_lock(p, m, lc) };
        if has_value(m) && !m.short {
            seq![Modify::PutValue { key: m.key, ts: p.start_ts, value: m.value }, lock]
        } else { seq![lock] }
    }
}

/// Observations established by the actual MAX seek, without a model guard.
/// Equality is permitted for ordinary writes, but not a rollback/overlap fence.
pub open spec fn versions_conflict_free(s: Physical, key: u64, start: u64) -> bool {
    &&& forall|ts: u64| s.writes.contains_key((key, ts)) ==> ts <= start
    &&& s.writes.contains_key((key, start)) ==>
        s.writes[(key, start)].kind != Kind::Rollback && !s.writes[(key, start)].overlapped
}

/// Snapshot observation retained by the optimistic constraint check.
pub open spec fn latest_observation(s: Physical, key: u64, prev: Option<(Write, u64)>) -> bool {
    match prev {
        None => forall|ts: u64| !s.writes.contains_key((key, ts)),
        Some((w, ts)) => {
            &&& s.writes.contains_key((key, ts))
            &&& s.writes[(key, ts)] == w
            &&& forall|other: u64| s.writes.contains_key((key, other)) ==> other <= ts
        },
    }
}

/// Exact successful assertion reload output. This is a specification of reader
/// observations, not an executable replacement for the source assertion helper.
pub open spec fn assertion_reload(s: Physical, p: TransactionProperties, m: Mutation,
    prev: Option<(Write, u64)>, loaded: bool) -> (Option<(Write, u64)>, bool) {
    if m.assertion == Assertion::None || p.assertion_level == AssertionLevel::Off
        || (p.assertion_level != AssertionLevel::Strict && !loaded) {
        (None, false)
    } else {
        let candidate = match prev {
            Some((w, _)) => if loaded && match w.gc_fence { Some(ts) => ts != 0, None => false } {
                None
            } else { prev },
            None => None,
        };
        if !loaded || match candidate {
            Some((w, _)) => w.kind != Kind::Put && w.kind != Kind::Delete,
            None => false,
        } {
            let seek = match candidate { Some((_, ts)) => ts, None => u64::MAX };
            (super::reader::data_record(s, m.key, seek, p.start_ts), true)
        } else { (None, false) }
    }
}

pub open spec fn constraint_holds(s: Physical, should_not_exist: bool, write: Write,
    commit_ts: u64, key: u64, start: u64) -> bool {
    !should_not_exist || write.kind == Kind::Delete
        || (match write.gc_fence { Some(ts) => ts != 0, None => false })
        || (write.kind != Kind::Put && commit_ts > 0
            && super::reader::data_record(s, key, (commit_ts - 1) as u64, start).is_none())
}

pub open spec fn observed_constraint(s: Physical, p: TransactionProperties, m: Mutation,
    prev: Option<(Write, u64)>) -> bool {
    latest_observation(s, m.key, prev) && match prev {
        None => true,
        Some((w, ts)) => constraint_holds(s,
            matches!(m.kind, MutationKind::Insert | MutationKind::CheckNotExists),
            w, ts, m.key, p.start_ts),
    }
}

pub open spec fn assertion_holds(s: Physical, p: TransactionProperties, m: Mutation,
    prev: Option<(Write, u64)>, loaded: bool) -> bool {
    if m.assertion == Assertion::None || p.assertion_level == AssertionLevel::Off
        || (p.assertion_level != AssertionLevel::Strict && !loaded) {
        true
    } else {
        let reload = assertion_reload(s, p, m, prev, loaded);
        let candidate = if reload.1 { reload.0 } else {
            match prev {
                Some((w, _)) => if loaded && match w.gc_fence { Some(ts) => ts != 0, None => false } {
                    None
                } else { prev },
                None => None,
            }
        };
        match (m.assertion, candidate) {
            (Assertion::Exist, None) => false,
            (Assertion::Exist, Some((w, _))) => w.kind != Kind::Delete,
            (Assertion::NotExist, Some((w, _))) => w.kind != Kind::Put,
            _ => true,
        }
    }
}

/// Exact old-value variant, including deferred long-value timestamps rather
/// than a fabricated default-CF read. `prev` is the actual MAX-seek observation.
pub open spec fn fresh_old_value(s: Physical, p: TransactionProperties, m: Mutation,
    prev: Option<(Write, u64)>) -> OldValue {
    if !p.need_old_value || !matches!(m.kind, MutationKind::Put | MutationKind::Delete | MutationKind::Insert) {
        OldValue::Unspecified
    } else if matches!(m.kind, MutationKind::Insert) || p.skip_constraint_check {
        OldValue::None
    } else {
        let reload = assertion_reload(s, p, m, prev, true);
        let observed = if reload.1 { reload.0 } else { prev };
        super::reader::old_value_result(s, m.key, p.start_ts, true,
            match observed { Some((w, _)) => Some(w), None => None })
    }
}

pub open spec fn success_observation(s: Physical, p: TransactionProperties, m: Mutation,
    prev: Option<(Write, u64)>, value: OldValue) -> bool {
    &&& if p.skip_constraint_check { prev.is_none() } else { observed_constraint(s, p, m, prev) }
    &&& assertion_holds(s, p, m, prev, !p.skip_constraint_check)
    &&& value == fresh_old_value(s, p, m, prev)
}

/// Exact metadata produced by the physical MAX-seek constraint path.
pub open spec fn checked_change(s: Physical, p: TransactionProperties, key: u64) -> LastChange {
    match super::storage::last_write(s, key, u64::MAX) {
        None => LastChange::NotExist,
        Some((commit, write)) => super::reader::next_change_result(s, key, write, p.start_ts, commit),
    }
}

/// Successful assertion checks never mutate LastChange, even when they reload
/// the previous data version. Skipped constraints therefore retain Unknown.
pub open spec fn preparation_change(s: Physical, p: TransactionProperties, key: u64) -> LastChange {
    if p.skip_constraint_check { LastChange::Unknown } else { checked_change(s, p, key) }
}

pub open spec fn success_effect(s: Physical, before: Seq<Modify>, after: Seq<Modify>,
    p: TransactionProperties, m: Mutation, value: OldValue) -> bool {
    if s.locks.contains_key(m.key) {
        &&& s.locks[m.key].start_ts == p.start_ts
        &&& after == before
        &&& value == OldValue::Unspecified
    } else {
        &&& p.skip_constraint_check || versions_conflict_free(s, m.key, p.start_ts)
        &&& p.skip_constraint_check || exists|prev: Option<(Write, u64)>|
            observed_constraint(s, p, m, prev)
        &&& after == before + fresh_mods(p, m, preparation_change(s, p, m.key))
        &&& exists|prev: Option<(Write, u64)>| success_observation(s, p, m, prev, value)
        &&& (!p.need_old_value || matches!(m.kind, MutationKind::Lock))
            ==> value == OldValue::Unspecified
        &&& p.need_old_value && matches!(m.kind, MutationKind::Put | MutationKind::Delete | MutationKind::Insert)
            && (matches!(m.kind, MutationKind::Insert) || p.skip_constraint_check)
            ==> value == OldValue::None
        &&& matches!(m.kind, MutationKind::CheckNotExists) ==> value == OldValue::Unspecified
    }
}

#[derive(Copy, Clone)]
struct PrewriteMutation {
    mutation: Mutation,
    props: TransactionProperties,
    last_change: LastChange,
}

impl PrewriteMutation {
    /// actions/prewrite.rs:381-419. The classic gate makes classification infallible.
    fn from_mutation(mutation: Mutation, props: TransactionProperties) -> (out: Self)
        ensures out.mutation == mutation, out.props == props,
            out.last_change == LastChange::Unknown,
    {
        Self { mutation, props, last_change: LastChange::Unknown }
    }

    fn should_not_exist(&self) -> (out: bool)
        ensures out == matches!(self.mutation.kind, MutationKind::Insert | MutationKind::CheckNotExists),
    {
        matches!(self.mutation.kind, MutationKind::Insert | MutationKind::CheckNotExists)
    }

    /// actions/prewrite.rs:435-560. A same-start classic lock is a duplicate;
    /// the pessimistic TTL/minimum merging branch is not part of this gate.
    fn check_lock(&mut self, lock: Lock) -> (out: Result<(), Error>)
        ensures final(self).mutation == old(self).mutation, final(self).props == old(self).props,
            out.is_ok() == (lock.start_ts == final(self).props.start_ts),
    {
        if lock.start_ts != self.props.start_ts {
            return Err(Error::KeyIsLocked { key: self.mutation.key, lock });
        }
        self.last_change = lock.last_change;
        Ok(())
    }

    /// actions/prewrite.rs:563-648. Only the excluded pessimistic branch loops;
    /// optimistic execution consumes exactly the first MAX-seek candidate.
    fn check_for_newer_version(&mut self, store: &Store) -> (out: Result<Option<(Write, u64)>, Error>)
        requires records_ok(store.view()), metadata_ok(store.view()),
        ensures final(self).mutation == old(self).mutation, final(self).props == old(self).props,
            out.is_ok() ==> versions_conflict_free(store.view(), final(self).mutation.key, final(self).props.start_ts),
            out.is_ok() ==> final(self).last_change == checked_change(store.view(), final(self).props, final(self).mutation.key),
            match out {
                Ok(prev) => observed_constraint(store.view(), final(self).props, final(self).mutation, prev),
                Err(_) => true,
            },
    {
        match store.seek_write(self.mutation.key, u64::MAX) {
            Some((commit_ts, write)) => {
                if commit_ts == self.props.start_ts && (write.kind == Kind::Rollback || write.overlapped) {
                    return Err(self.write_conflict_error(write, commit_ts, ConflictReason::SelfRolledBack));
                }
                // Preserve this read-producing helper BEFORE the newer-version test.
                self.last_change = next_last_change_info(store, self.mutation.key, write,
                    self.props.start_ts, commit_ts);
                if commit_ts > self.props.start_ts {
                    return Err(self.write_conflict_error(write, commit_ts, ConflictReason::Optimistic));
                }
                check_data_constraint(store, self.should_not_exist(), write, commit_ts,
                    self.mutation.key, self.props.start_ts)?;
                proof {
                    assert forall|ts: u64| store.view().writes.contains_key((self.mutation.key, ts))
                        implies ts <= self.props.start_ts by {
                        assert(ts <= u64::MAX);
                    }
                    if store.view().writes.contains_key((self.mutation.key, self.props.start_ts)) {
                        assert(self.props.start_ts <= commit_ts);
                    }
                }
                Ok(Some((write, commit_ts)))
            },
            None => {
                self.last_change = LastChange::NotExist;
                Ok(None)
            },
        }
    }

    /// actions/prewrite.rs:772-787. Keep the reason and both conflict timestamps.
    fn write_conflict_error(&self, write: Write, commit_ts: u64, reason: ConflictReason) -> Error {
        Error::WriteConflict { key: self.mutation.key, start_ts: self.props.start_ts,
            primary: self.props.primary, conflict_start_ts: write.start_ts,
            conflict_commit_ts: commit_ts, reason }
    }

    /// actions/prewrite.rs:789-879. The returned reload flag is significant:
    /// treating a fenced previous write as absent does not itself reload it.
    fn check_assertion(&mut self, store: &Store, previous: Option<(Write, u64)>,
        loaded: bool) -> (out: Result<(Option<(Write, u64)>, bool), Error>)
        requires records_ok(store.view()), metadata_ok(store.view()),
        ensures final(self).mutation == old(self).mutation, final(self).props == old(self).props,
            out.is_ok() ==> final(self).last_change == old(self).last_change,
            match out {
                Ok(reload) => reload == assertion_reload(store.view(), final(self).props, final(self).mutation, previous, loaded)
                    && assertion_holds(store.view(), final(self).props, final(self).mutation, previous, loaded),
                Err(_) => true,
            },
    {
        if self.mutation.assertion == Assertion::None || self.props.assertion_level == AssertionLevel::Off {
            return Ok((None, false));
        }
        if self.props.assertion_level != AssertionLevel::Strict && !loaded {
            return Ok((None, false));
        }
        let mut write = previous;
        if loaded {
            if let Some((w, _)) = write {
                if nonzero_fence(w) { write = None; }
            }
        }
        let need_reload = !loaded || match write {
            Some((w, _)) => w.kind != Kind::Put && w.kind != Kind::Delete,
            None => false,
        };
        let mut reloaded_write = None;
        if need_reload {
            let reload_ts = match write { Some((_, ts)) => ts, None => u64::MAX };
            reloaded_write = get_write_with_commit_ts(store, self.mutation.key, reload_ts, self.props.start_ts);
            write = reloaded_write;
        }
        let failure = match (self.mutation.assertion, write) {
            (Assertion::Exist, None) => Some(self.assertion_failed_error(0, 0)),
            (Assertion::Exist, Some((w, ts))) => {
                if w.kind == Kind::Delete { Some(self.assertion_failed_error(w.start_ts, ts)) } else { None }
            },
            (Assertion::NotExist, Some((w, ts))) => {
                if w.kind == Kind::Put { Some(self.assertion_failed_error(w.start_ts, ts)) } else { None }
            },
            _ => None,
        };
        if let Some(error) = failure {
            if self.props.skip_constraint_check {
                // Conflict/existence failure supersedes the assertion failure.
                self.check_for_newer_version(store)?;
            }
            return Err(error);
        }
        Ok((reloaded_write, need_reload))
    }

    /// actions/prewrite.rs:882-895.
    fn assertion_failed_error(&self, existing_start_ts: u64, existing_commit_ts: u64) -> Error {
        Error::AssertionFailed { key: self.mutation.key, start_ts: self.props.start_ts,
            assertion: self.mutation.assertion, existing_start_ts, existing_commit_ts }
    }

    /// actions/prewrite.rs:650-770. No fallible classic operation occurs after
    /// the first append. Long CF_DEFAULT data precedes CF_LOCK installation.
    fn write_lock(self, txn: &mut MvccTxn) -> (out: u64)
        requires !matches!(self.mutation.kind, MutationKind::CheckNotExists),
            old(txn).start_ts == self.props.start_ts,
        ensures out == 0, final(txn).start_ts == old(txn).start_ts,
            final(txn).concurrency_manager == old(txn).concurrency_manager,
            old(txn).trace@ == old(txn).modifies@ ==> final(txn).trace@ == final(txn).modifies@,
            final(txn).modifies@ == old(txn).modifies@ + fresh_mods(self.props, self.mutation, self.last_change),
    {
        let kind = match self.mutation.kind {
            MutationKind::Put | MutationKind::Insert => Kind::Put,
            MutationKind::Delete => Kind::Delete,
            _ => Kind::Lock,
        };
        let mut lock = Lock { start_ts: self.props.start_ts, primary: self.props.primary,
            kind, min_commit_ts: self.props.min_commit_ts, ttl: self.props.lock_ttl,
            short_value: None, last_change: LastChange::Unknown,
            txn_size: self.props.txn_size, txn_source: self.props.txn_source };
        if self.props.last_change_enabled && kind == Kind::Lock {
            lock.last_change = self.last_change;
        }
        if matches!(self.mutation.kind, MutationKind::Put | MutationKind::Insert) {
            if self.mutation.short { lock.short_value = Some(self.mutation.value); }
            else { txn.put_value(self.mutation.key, self.props.start_ts, self.mutation.value); }
        }
        txn.put_lock(self.mutation.key, lock);
        0
    }
}

fn nonzero_fence(write: Write) -> (out: bool)
    ensures out == match write.gc_fence { Some(ts) => ts != 0, None => false },
{
    match write.gc_fence { Some(ts) => ts != 0, None => false }
}

/// actions/check_data_constraint.rs:15-50. The predecessor seek does not skip
/// GC fences or convert an existing Put's error to a generic failure.
fn check_data_constraint(store: &Store, should_not_exist: bool, write: Write,
    commit_ts: u64, key: u64, start: u64) -> (out: Result<(), Error>)
    requires records_ok(store.view()), metadata_ok(store.view()), commit_ts > 0,
    ensures out.is_ok() == constraint_holds(store.view(), should_not_exist, write, commit_ts, key, start),
{
    if !should_not_exist || write.kind == Kind::Delete || nonzero_fence(write) { return Ok(()); }
    let existing = if write.kind == Kind::Put { Some(write.start_ts) }
        else {
            // TimeStamp::prev asserts positivity; records_ok on the actual
            // physical MAX-seek candidate establishes the same premise.
            let prev = commit_ts - 1;
            match get_write_with_commit_ts(store, key, prev, start) {
                Some((w, _)) => Some(w.start_ts), None => None,
            }
        };
    match existing {
        Some(existing_start_ts) => Err(Error::AlreadyExist { key, existing_start_ts }),
        None => Ok(()),
    }
}

/// actions/prewrite.rs:36-56. Generation zero and the classic mode are encoded
/// in the available input types, rather than checked by a model predicate.
pub fn prewrite(txn: &mut MvccTxn, store: &Store, props: TransactionProperties,
    mutation: Mutation) -> (out: Result<(u64, OldValue), Error>)
    requires old(txn).start_ts == props.start_ts,
        records_ok(store.view()), metadata_ok(store.view()),
    ensures final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
        old(txn).trace@ == old(txn).modifies@ ==> final(txn).trace@ == final(txn).modifies@,
        match out {
            Err(_) => final(txn).modifies@ == old(txn).modifies@,
            Ok((minimum, value)) => minimum == 0 && success_effect(store.view(),
                old(txn).modifies@, final(txn).modifies@, props, mutation, value),
        },
{
    prewrite_with_generation(txn, store, props, mutation)
}

/// actions/prewrite.rs:58-285, specialized to generation=0. Constraint skipping
/// remains an explicit request input; atomic coupling must supply the actual
/// empty-range premise. Errors do not roll back earlier shared CM updates.
pub fn prewrite_with_generation(txn: &mut MvccTxn, store: &Store,
    props: TransactionProperties, input: Mutation) -> (out: Result<(u64, OldValue), Error>)
    requires old(txn).start_ts == props.start_ts,
        records_ok(store.view()), metadata_ok(store.view()),
    ensures final(txn).start_ts == old(txn).start_ts,
        final(txn).concurrency_manager == old(txn).concurrency_manager,
        old(txn).trace@ == old(txn).modifies@ ==> final(txn).trace@ == final(txn).modifies@,
        match out {
            Err(_) => final(txn).modifies@ == old(txn).modifies@,
            Ok((minimum, value)) => minimum == 0 && success_effect(store.view(),
                old(txn).modifies@, final(txn).modifies@, props, input, value),
        },
{
    let ghost before = txn.modifies@;
    let mut mutation = PrewriteMutation::from_mutation(input, props);
    if mutation.should_not_exist() { txn.concurrency_manager.update_max_ts(props.start_ts)?; }
    match store.get_lock(input.key) {
        Some(lock) => {
            mutation.check_lock(lock)?;
            return Ok((0, OldValue::Unspecified));
        },
        None => {},
    }
    let (mut prev_write, mut prev_write_loaded) = if !props.skip_constraint_check {
        (mutation.check_for_newer_version(store)?, true)
    } else { (None, false) };
    let ghost observed_prev = prev_write;
    proof {
        if !props.skip_constraint_check {
            assert(observed_constraint(store.view(), props, input, observed_prev));
            assert(exists|prev: Option<(Write, u64)>| observed_constraint(store.view(), props, input, prev));
        }
    }
    let (reloaded, did_reload) = mutation.check_assertion(store, prev_write, prev_write_loaded)?;
    proof {
        assert(mutation.last_change == preparation_change(store.view(), props, input.key));
    }
    if did_reload { prev_write = reloaded; prev_write_loaded = true; }
    if input.kind == MutationKind::CheckNotExists {
        txn.concurrency_manager.update_max_ts(props.start_ts)?;
        proof {
            assert(before == before + fresh_mods(props, input, preparation_change(store.view(), props, input.key)));
            assert(success_observation(store.view(), props, input, observed_prev, OldValue::Unspecified));
        }
        return Ok((0, OldValue::Unspecified));
    }
    let old_value = if props.need_old_value
        && matches!(input.kind, MutationKind::Put | MutationKind::Delete | MutationKind::Insert) {
        if input.kind == MutationKind::Insert || props.skip_constraint_check { OldValue::None }
        else {
            let prev = match prev_write { Some((w, _)) => Some(w), None => None };
            get_old_value(store, input.key, props.start_ts, prev_write_loaded, prev)
        }
    } else { OldValue::Unspecified };
    let ghost lc = mutation.last_change;
    let minimum = mutation.write_lock(txn);
    proof {
        assert(txn.modifies@ == before + fresh_mods(props, input, lc));
        assert(lc == preparation_change(store.view(), props, input.key));
        assert(success_observation(store.view(), props, input, observed_prev, old_value));
    }
    Ok((minimum, old_value))
}

} // verus!
