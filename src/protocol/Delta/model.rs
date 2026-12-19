//! [DL0] The Delta Lake commit protocol, abstract (docs/ghost-log/delta-rs/roadmap.md §3; spec.md).
//!
//! A table is a log of atomic versions: `log[v]` is the commit that made version v. Writers commit optimistically:
//! a transaction reads the table at some version, prepares its actions, and appends them as the next version if
//! no commit since its read conflicts with it. The conflict rules are the reference implementation's (Spark's
//! `ConflictChecker`, delta-io/delta `6a62fd86`, spark/.../ConflictChecker.scala:326-357, 1183-1290), stated over
//! abstract files and predicates. They are the protocol's rules, not its guarantee: serializability is a theorem
//! about this model (safety.rs), not a guard in it. Spark counts every Add and Remove of a winning commit,
//! whatever its `dataChange`. The one difference: the read-vs-remove rule counts only Removes with `dataChange`, as
//! delta-rs does since #3982 (the user's decision, fixes.md). The remove-vs-remove rule counts every Remove, which
//! delta-rs does only with D3's fix (findings.md D3, upstream's #4943).
//!
//! Abstractions.
//! - A file is an `int`: its reconciliation key (`path`, deletion vector). Data files are written before the
//!   commit, so a transaction's added files are fresh.
//! - A read predicate is its extension: the set of files whose statistics it matches.
//! - Metadata and Protocol actions are opaque values; a writer supports a set of protocol values.
//! - The isolation level is the effective one, after Spark's downgrade of no-data-change transactions
//!   (OPTIMIZE) to snapshot isolation.
//! - Transaction identifiers (`txn` actions) are the app ids a commit updates.
use vstd::prelude::*;

verus! {

pub enum Iso {
    Serializable,
    WriteSerializable,
    SnapshotIsolation,
}

/// What a transaction intends to commit, and what it read.
pub struct Txn {
    /// The version it read; -1 when the table did not exist (a creator).
    pub read: int,
    /// The files its read predicate matches.
    pub pred: Set<int>,
    /// It read the whole table (a MERGE without a predicate).
    pub whole: bool,
    /// File -> `dataChange`.
    pub adds: Map<int, bool>,
    pub removes: Map<int, bool>,
    pub meta: Option<int>,
    pub proto: Option<int>,
    /// The app ids of its `txn` actions.
    pub app: Set<int>,
    pub iso: Iso,
    /// The protocol values its writer supports.
    pub supports: Set<int>,
    /// Its commit's `commitInfo.isBlindAppend` claim. Spark computes it; delta-rs takes it from the application's
    /// commit metadata, and leaves it unset (not blind) otherwise. Readers trust it, so it must be true when made.
    pub blind: bool,
}

/// One version of the log.
pub struct Commit {
    pub txn: int,
    pub adds: Map<int, bool>,
    pub removes: Map<int, bool>,
    pub meta: Option<int>,
    pub proto: Option<int>,
    pub app: Set<int>,
    /// `commitInfo.isBlindAppend`.
    pub blind: bool,
}

pub enum Phase {
    Prepared,
    Committed(int),
    Failed,
}

/// What a writer tells its application about a transaction.
pub enum Outcome {
    Committed(int),
    Conflict,
    /// Any other error: the writer does not know.
    Unknown,
}

pub struct State {
    pub log: Seq<Commit>,
    pub txns: Map<int, Txn>,
    pub phase: Map<int, Phase>,
    pub told: Map<int, Outcome>,
}

// ---------------------------------------------------------------- the table at a version

/// The live files of the table made by the first `n` versions.
pub open spec fn live(log: Seq<Commit>, n: int) -> Set<int>
    decreases n,
{
    if n <= 0 || n > log.len() {
        Set::empty()
    } else {
        live(log, n - 1).difference(log[n - 1].removes.dom()).union(log[n - 1].adds.dom())
    }
}

/// The metadata in force after the first `n` versions.
pub open spec fn meta_at(log: Seq<Commit>, n: int) -> Option<int>
    decreases n,
{
    if n <= 0 || n > log.len() {
        None
    } else if log[n - 1].meta is Some {
        log[n - 1].meta
    } else {
        meta_at(log, n - 1)
    }
}

/// The protocol in force after the first `n` versions.
pub open spec fn proto_at(log: Seq<Commit>, n: int) -> Option<int>
    decreases n,
{
    if n <= 0 || n > log.len() {
        None
    } else if log[n - 1].proto is Some {
        log[n - 1].proto
    } else {
        proto_at(log, n - 1)
    }
}

// ---------------------------------------------------------------- transactions

pub open spec fn data_change(m: Map<int, bool>) -> Set<int> {
    m.dom().filter(|f: int| m[f])
}

/// The files a transaction read: the live files at its read version that its predicate matches, or all of them.
pub open spec fn reads(log: Seq<Commit>, t: Txn) -> Set<int> {
    if t.whole {
        live(log, t.read + 1)
    } else {
        live(log, t.read + 1).intersect(t.pred)
    }
}

/// Spark's definition of a blind append: it read nothing and only adds data.
pub open spec fn is_blind(t: Txn) -> bool {
    !t.whole && t.pred.is_empty() && t.removes.dom().is_empty() && t.meta is None && t.proto is None
        && data_change(t.adds) == t.adds.dom()
}

pub open spec fn commit_of(id: int, t: Txn) -> Commit {
    Commit {
        txn: id,
        adds: t.adds,
        removes: t.removes,
        meta: t.meta,
        proto: t.proto,
        app: t.app,
        blind: t.blind,
    }
}

/// The files of a winning commit that a transaction must not have missed (Spark's `changedDataAddedFiles` and
/// `blindAppendAddedFiles`: every Add of the commit, split by its `isBlindAppend`).
pub open spec fn added_to_check(t: Txn, w: Commit) -> Set<int> {
    match t.iso {
        Iso::SnapshotIsolation => Set::empty(),
        Iso::WriteSerializable => if t.meta is None && w.blind {
            Set::empty()
        } else {
            w.adds.dom()
        },
        Iso::Serializable => w.adds.dom(),
    }
}

/// The six checks of `ConflictChecker::check_conflicts`: does winning commit `w` conflict with `t`?
pub open spec fn conflict(log: Seq<Commit>, t: Txn, w: Commit) -> bool {
    // check_protocol_compatibility
    (w.proto is Some && (t.proto is Some || !t.supports.contains(w.proto->0)))
    // check_no_metadata_updates
    || w.meta is Some
    // check_for_added_files_that_should_have_been_read_by_current_txn
    || (exists|f: int| #[trigger] added_to_check(t, w).contains(f) && (t.whole || t.pred.contains(f)))
    // check_for_deleted_files_against_current_txn_read_files: Removes with `dataChange` only. Spark counts every Remove;
    // delta-rs (#3982) skips those without data change, which rewrite files without changing their content (an
    // OPTIMIZE), so the rows a transaction read are still there. The user chose this rule (2026-11-04, fixes.md);
    // serializability then holds at the level of content (spec.md §4).
    || (exists|f: int| #[trigger] data_change(w.removes).contains(f) && (t.whole || reads(log, t).contains(f)))
    // check_for_deleted_files_against_current_txn_deleted_files (every Remove, as Spark)
    || (exists|f: int| #[trigger] w.removes.contains_key(f) && t.removes.contains_key(f))
    // check_for_updated_application_transaction_ids_that_current_txn_depends_on
    || (exists|a: int| #[trigger] w.app.contains(a) && t.app.contains(a))
}

/// No commit after `t`'s read conflicts with it.
pub open spec fn no_conflict(log: Seq<Commit>, t: Txn) -> bool {
    forall|i: int| t.read + 1 <= i < log.len() ==> !conflict(log, t, #[trigger] log[i])
}

/// A file id is fresh: no commit and no other transaction has added it.
pub open spec fn fresh(s: State, f: int) -> bool {
    (forall|i: int| 0 <= i < s.log.len() ==> !(#[trigger] s.log[i]).adds.contains_key(f))
    && (forall|u: int| s.txns.contains_key(u) ==> !(#[trigger] s.txns[u]).adds.contains_key(f))
}

/// The conditions on a transaction when it is prepared.
pub open spec fn txn_ok(s: State, t: Txn) -> bool {
    &&& -1 <= t.read < s.log.len()
    &&& (t.read == -1 ==> s.log.len() == 0)
    // its data files are new
    &&& (forall|f: int| #[trigger] t.adds.contains_key(f) ==> fresh(s, f))
    // it removes files it read, and never adds and removes the same key (PROTOCOL.md: one reconciling action)
    &&& (forall|f: int| #[trigger] t.removes.contains_key(f) ==> reads(s.log, t).contains(f))
    &&& t.adds.dom().disjoint(t.removes.dom())
    // a creator defines the table
    &&& (t.read == -1 ==> t.meta is Some && t.proto is Some)
    // ProtocolChecker::can_write_to at the read version
    &&& (t.read >= 0 ==> proto_at(s.log, t.read + 1) is Some && t.supports.contains(
        proto_at(s.log, t.read + 1)->0,
    ))
    &&& (t.proto is Some ==> t.supports.contains(t.proto->0))
    // snapshot isolation only for transactions that change no data (Spark's downgrade)
    &&& (t.iso == Iso::SnapshotIsolation ==> data_change(t.adds).is_empty() && data_change(
        t.removes,
    ).is_empty())
    // a blind-append claim is true
    &&& (t.blind ==> is_blind(t))
}

// ---------------------------------------------------------------- actions

pub open spec fn init(s: State) -> bool {
    &&& s.log.len() == 0
    &&& s.txns.dom().is_empty()
    &&& s.phase.dom().is_empty()
    &&& s.told.dom().is_empty()
}

/// An application prepares transaction `id`.
pub open spec fn prepare(s: State, s_: State, id: int, t: Txn) -> bool {
    &&& !s.txns.contains_key(id)
    &&& txn_ok(s, t)
    &&& s_ == State { txns: s.txns.insert(id, t), phase: s.phase.insert(id, Phase::Prepared), ..s }
}

/// Transaction `id` becomes the next version: the put-if-absent of `log[len]` succeeded.
pub open spec fn commit(s: State, s_: State, id: int) -> bool {
    &&& s.txns.contains_key(id)
    &&& s.phase[id] == Phase::Prepared
    &&& no_conflict(s.log, s.txns[id])
    &&& s_ == State {
        log: s.log.push(commit_of(id, s.txns[id])),
        phase: s.phase.insert(id, Phase::Committed(s.log.len() as int)),
        ..s
    }
}

/// Transaction `id` gives up (a conflict, or any other reason: aborting is always allowed).
pub open spec fn fail(s: State, s_: State, id: int) -> bool {
    &&& s.txns.contains_key(id)
    &&& s.phase[id] == Phase::Prepared
    &&& s_ == State { phase: s.phase.insert(id, Phase::Failed), ..s }
}

/// The writer tells its application what happened to `id`, once.
pub open spec fn respond(s: State, s_: State, id: int, o: Outcome) -> bool {
    &&& s.txns.contains_key(id)
    &&& !s.told.contains_key(id)
    &&& match o {
        Outcome::Committed(v) => s.phase[id] == Phase::Committed(v),
        Outcome::Conflict => s.phase[id] == Phase::Failed,
        Outcome::Unknown => true,
    }
    &&& s_ == State { told: s.told.insert(id, o), ..s }
}

pub open spec fn next(s: State, s_: State) -> bool {
    ||| exists|id: int, t: Txn| #[trigger] prepare(s, s_, id, t)
    ||| exists|id: int| #[trigger] commit(s, s_, id)
    ||| exists|id: int| #[trigger] fail(s, s_, id)
    ||| exists|id: int, o: Outcome| #[trigger] respond(s, s_, id, o)
}

} // verus!
