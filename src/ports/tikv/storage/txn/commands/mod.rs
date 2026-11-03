//! Port of TiKV `src/storage/txn/commands/mod.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

// #[PerformanceCriticalPath]
//! Commands used in the transaction system
#[macro_use]
mod macros;
// [T1b] the remaining gated commands
pub(crate) mod check_txn_status;
pub(crate) mod cleanup;
pub(crate) mod check_secondary_locks; // [T3b-3]
pub(crate) mod resolve_lock;
pub(crate) mod resolve_lock_lite;
pub(crate) mod resolve_lock_readphase;
pub(crate) mod rollback;
pub(crate) mod acquire_pessimistic_lock; // [T4b]
pub(crate) mod pessimistic_rollback; // [T4b]
mod pessimistic_rollback_read_phase; // [T4b]
pub(crate) mod txn_heart_beat; // [HB-1]
pub(crate) mod acquire_pessimistic_lock_resumed; // [PL-6]
// [port, T9-mod] pub(crate) mod atomic_store;  (not ported; its items come from the shims)
// [port, T9-mod] pub(crate) mod check_txn_status;  (not ported; its items come from the shims)
// [port, T9-mod] pub(crate) mod cleanup;  (not ported; its items come from the shims)
pub(crate) mod commit;
// [port, T9-mod] pub(crate) mod compare_and_swap;  (not ported; its items come from the shims)
// [port, T9-mod] pub(crate) mod flashback_to_version;  (not ported; its items come from the shims)
// [port, T9-mod] pub(crate) mod flashback_to_version_read_phase;  (not ported; its items come from the shims)
// [port, T9-mod] pub(crate) mod flush;  (not ported; its items come from the shims)
// [port, T9-mod] pub(crate) mod mvcc_by_key;  (not ported; its items come from the shims)
// [port, T9-mod] pub(crate) mod mvcc_by_start_ts;  (not ported; its items come from the shims)
// [port, T9-mod] pub(crate) mod pause;  (not ported; its items come from the shims)
// [port, T9-mod] pub(crate) mod pessimistic_rollback;  (not ported; its items come from the shims)
// [port, T9-mod] mod pessimistic_rollback_read_phase;  (not ported; its items come from the shims)
pub(crate) mod prewrite;
// [port, T9-mod] pub(crate) mod resolve_lock;  (not ported; its items come from the shims)
// [port, T9-mod] pub(crate) mod resolve_lock_lite;  (not ported; its items come from the shims)
// [port, T9-mod] pub(crate) mod resolve_lock_readphase;  (not ported; its items come from the shims)
// [port, T9-mod] pub(crate) mod rollback;  (not ported; its items come from the shims)

use vstd::prelude::*;
use std::{
    fmt::{self, Debug, Display, Formatter},
    iter,
    marker::PhantomData,
    ops::{Deref, DerefMut},
    sync::Arc,
};

pub use commit::Commit;
pub use check_txn_status::CheckTxnStatus; // [T1b]
pub use cleanup::Cleanup; // [T1b]
pub use check_secondary_locks::CheckSecondaryLocks; // [T3b-3]
pub use acquire_pessimistic_lock::AcquirePessimisticLock; // [T4b]
pub use pessimistic_rollback::PessimisticRollback; // [T4b]
pub use pessimistic_rollback_read_phase::PessimisticRollbackReadPhase; // [T4b]
pub use txn_heart_beat::TxnHeartBeat; // [HB-1]
pub use acquire_pessimistic_lock_resumed::AcquirePessimisticLockResumed; // [PL-6]
pub use resolve_lock::{RESOLVE_LOCK_BATCH_SIZE, ResolveLock}; // [T1b]
pub use resolve_lock_lite::ResolveLockLite; // [T1b]
pub use resolve_lock_readphase::ResolveLockReadPhase; // [T1b]
pub use rollback::Rollback; // [T1b]
use crate::ports::tikv::shims::concurrency_manager::{ConcurrencyManager, KeyHandleGuard};
use crate::ports::tikv::shims::kvproto::kvrpcpb::*;
pub use prewrite::{Prewrite, PrewritePessimistic, one_pc_commit};
use crate::ports::tikv::shims::tikv_util::{Either, deadline::Deadline, memory::HeapSize};
use crate::ports::tikv::shims::tracker::RequestType;
use crate::ports::tikv::txn_types::{Key, TimeStamp, Value, Write};

use crate::ports::tikv::storage::{
    Result as StorageResult, Snapshot, Statistics,
    kv::WriteData,
    lock_manager::{
        self, LockManager, LockWaitToken, WaitTimeout,
        lock_wait_context::LockWaitContextSharedState,
    },
    metrics,
    mvcc::{Lock as MvccLock, MvccReader, ReleasedLock, SnapshotReader},
    txn::{ProcessResult, Result, latch, txn_status_cache::TxnStatusCache},
    types::{
        MvccInfo, PessimisticLockParameters, PessimisticLockResults, PrewriteResult,
        SecondaryLocksStatus, StorageCallbackType, TxnStatus,
    },
};

/// Store Transaction scheduler commands.
///
/// Learn more about our transaction system at
/// [Deep Dive TiKV: Distributed Transactions](https://tikv.org/docs/deep-dive/distributed-transaction/introduction/)
///
/// These are typically scheduled and used through the
/// [`Storage`](crate::ports::tikv::storage::Storage) with functions like
/// [`prewrite`](prewrite::Prewrite) trait and are executed asynchronously.
verus! { // [port, T2-3c] the command enum in the verifier's view (the host's steps match on it)
pub enum Command {
    Prewrite(Prewrite),
    PrewritePessimistic(PrewritePessimistic),
    Commit(Commit),
    Cleanup(Cleanup),
    Rollback(Rollback),
    CheckTxnStatus(CheckTxnStatus),
    ResolveLockReadPhase(ResolveLockReadPhase),
    ResolveLock(ResolveLock),
    ResolveLockLite(ResolveLockLite),
    CheckSecondaryLocks(CheckSecondaryLocks), // [T3b-3]
    AcquirePessimisticLock(AcquirePessimisticLock), // [T4b]
    PessimisticRollback(PessimisticRollback), // [T4b]
    PessimisticRollbackReadPhase(PessimisticRollbackReadPhase), // [T4b]
    TxnHeartBeat(TxnHeartBeat), // [HB-1]
    AcquirePessimisticLockResumed(AcquirePessimisticLockResumed), // [PL-6]
}
} // verus!

/// A `Command` with its return type, reified as the generic parameter `T`.
///
/// Incoming grpc requests (like `CommitRequest`, `PrewriteRequest`) are
/// converted to this type via a series of transformations. That process is
/// described below using `CommitRequest` as an example:
/// 1. A `CommitRequest` is handled by the `future_commit` method in kv.rs,
/// where it needs to be transformed to a `TypedCommand` before being passed to
/// the `storage.sched_txn_command` method.
/// 2. The `From<CommitRequest>` impl for `TypedCommand` gets chosen, and its
/// generic parameter indicates that the result type for this instance of
/// `TypedCommand` is going to be `TxnStatus` - one of the variants of the
/// `StorageCallback` enum.
/// 3. In the above `from` method, the details of the
/// commit request are captured by creating an instance of the struct
/// `storage::txn::commands::commit::Command` via its `new` method.
/// 4. This struct is wrapped in a variant of the enum
/// `storage::txn::commands::Command`. This enum exists to facilitate generic
/// operations over different commands. 5. Finally, the `Command` enum variant
/// for `Commit` is converted to the `TypedCommand` using the `From<Command>`
/// impl for `TypedCommand`.
///
/// For other requests, see the corresponding `future_` method, the `From` trait
/// implementation and so on.
pub struct TypedCommand<T> {
    pub cmd: Command,

    /// Track the type of the command's return value.
    _pd: PhantomData<T>,
}

impl<T: StorageCallbackType> From<Command> for TypedCommand<T> {
    fn from(cmd: Command) -> TypedCommand<T> {
        TypedCommand {
            cmd,
            _pd: PhantomData,
        }
    }
}

impl<T> From<TypedCommand<T>> for Command {
    fn from(t: TypedCommand<T>) -> Command {
        t.cmd
    }
}

impl From<PrewriteRequest> for TypedCommand<PrewriteResult> {
    fn from(mut req: PrewriteRequest) -> Self {
        let for_update_ts = req.get_for_update_ts();
        let secondary_keys = if req.get_use_async_commit() {
            Some(req.get_secondaries().into())
        } else {
            None
        };
        if for_update_ts == 0 {
            Prewrite::new(
                req.take_mutations().into_iter().map(Into::into).collect(),
                req.take_primary_lock(),
                req.get_start_version().into(),
                req.get_lock_ttl(),
                req.get_skip_constraint_check(),
                req.get_txn_size(),
                req.get_min_commit_ts().into(),
                req.get_max_commit_ts().into(),
                secondary_keys,
                req.get_try_one_pc(),
                req.get_assertion_level(),
                req.take_context(),
            )
        } else {
            let pessimistic_actions = req.take_pessimistic_actions();
            let mutations = req
                .take_mutations()
                .into_iter()
                .map(Into::into)
                .zip(pessimistic_actions)
                .collect();
            PrewritePessimistic::new(
                mutations,
                req.take_primary_lock(),
                req.get_start_version().into(),
                req.get_lock_ttl(),
                for_update_ts.into(),
                req.get_txn_size(),
                req.get_min_commit_ts().into(),
                req.get_max_commit_ts().into(),
                secondary_keys,
                req.get_try_one_pc(),
                req.get_assertion_level(),
                req.take_for_update_ts_constraints().into(),
                req.take_context(),
            )
        }
    }
}

impl From<CommitRequest> for TypedCommand<TxnStatus> {
    fn from(mut req: CommitRequest) -> Self {
        let keys = req.get_keys().iter().map(|x| Key::from_raw(x)).collect();

        Commit::new(
            keys,
            req.get_start_version().into(),
            req.get_commit_version().into(),
            req.take_context(),
        )
    }
}

/// Represents for a scheduler command, when should the response sent to the
/// client. For most cases, the response should be sent after the result being
/// successfully applied to the storage (if needed). But in some special cases,
/// some optimizations allows the response to be returned at an earlier phase.
///
/// Note that this doesn't affect latch releasing. The latch and the memory lock
/// (if any) are always released after applying, regardless of when the response
/// is sent.
verus! { // [port, T-slice] the write result and the response policy

#[derive(Clone, Copy, Debug, PartialEq, Structural)] // [port, T-slice, T9-derive] `Structural`: `==` is the specification's
pub enum ResponsePolicy {
    /// Return the response to the client when the command has finished
    /// applying.
    OnApplied,
    /// Return the response after finishing Raft committing.
    OnCommitted,
    /// Return the response after finishing raft proposing.
    OnProposed,
}

pub struct WriteResult {
    pub ctx: Context,
    pub to_be_write: WriteData,
    pub rows: usize,
    pub pr: ProcessResult,
    pub lock_info: Vec<WriteResultLockInfo>,
    pub released_locks: ReleasedLocks,
    pub new_acquired_locks: Vec<LockInfo>,
    pub lock_guards: Vec<KeyHandleGuard>,
    pub response_policy: ResponsePolicy,
    /// The txn status that can be inferred by the successful writing. This will
    /// be used to update the cache.
    ///
    /// Currently only commit_ts of committed transactions will be collected.
    /// Rolled-back transactions may also be collected in the future.
    pub known_txn_status: Vec<(TimeStamp, TimeStamp)>,
}

impl WriteResult {
    pub fn new(
        ctx: Context,
        to_be_write: WriteData,
        rows: usize,
        pr: ProcessResult,
        lock_info: Vec<WriteResultLockInfo>,
        released_locks: ReleasedLocks,
        new_acquired_locks: Vec<LockInfo>,
        lock_guards: Vec<KeyHandleGuard>,
        response_policy: ResponsePolicy,
        known_txn_status: Vec<(TimeStamp, TimeStamp)>,
    ) -> (r: Self)
        ensures r == (WriteResult { ctx, to_be_write, rows, pr, lock_info, released_locks, new_acquired_locks, lock_guards,
            response_policy, known_txn_status })
    {
        Self {
            ctx,
            to_be_write,
            rows,
            pr,
            lock_info,
            released_locks,
            new_acquired_locks,
            lock_guards,
            response_policy,
            known_txn_status,
        }
    }
}

} // verus!

#[derive(Debug)]
pub struct WriteResultLockInfo {
    pub lock_digest: lock_manager::LockDigest,
    pub key: Key,
    pub should_not_exist: bool,
    pub lock_info_pb: LockInfo,
    pub parameters: PessimisticLockParameters,
    pub hash_for_latch: u64,
    /// Whether the pending request is trying to acquire a shared lock.
    pub is_shared_lock_request: bool,
    /// If a request is woken up after waiting for some lock, and it encounters
    /// another lock again after resuming, this field will carry the token
    /// that was already allocated before.
    pub lock_wait_token: LockWaitToken,
    /// For resumed pessimistic lock requests, this is needed to check if it's
    /// canceled outside.
    pub req_states: Option<Arc<LockWaitContextSharedState>>,
}

impl WriteResultLockInfo {
    pub fn new(
        lock_info_pb: LockInfo,
        parameters: PessimisticLockParameters,
        key: Key,
        should_not_exist: bool,
        is_shared_lock_request: bool,
    ) -> Self {
        let lock = lock_manager::LockDigest {
            ts: lock_info_pb.get_lock_version().into(),
            hash: key.gen_hash(),
        };
        let hash_for_latch = latch::Lock::hash(&key);
        Self {
            lock_digest: lock,
            key,
            should_not_exist,
            lock_info_pb,
            parameters,
            hash_for_latch,
            is_shared_lock_request,
            lock_wait_token: LockWaitToken(None),
            req_states: None,
        }
    }
}

verus! { // [port, T-slice] the released locks a write command collects

// [port, T-slice, T9-vis] the field is `pub` so that the specifications can read it; [port, T9-derive] `Default`
// hand-written below (the derive has no specification)
#[derive(Debug)]
pub struct ReleasedLocks(pub Vec<ReleasedLock>);

impl ReleasedLocks {
    #[verifier::external_body] // [port, T-slice] `Self::default()`: the derived default, an empty vector
    pub fn new() -> (r: Self)
        ensures r.0@.len() == 0
    {
        Self::default()
    }

    pub fn push(&mut self, lock: Option<ReleasedLock>)
        ensures self.0@ == if lock is Some { old(self).0@.push(lock.unwrap()) } else { old(self).0@ }
    {
        if let Some(lock) = lock {
            self.0.push(lock);
        }
    }

    pub fn is_empty(&self) -> (r: bool)
        ensures r == (self.0@.len() == 0)
    {
        self.0.is_empty()
    }

    pub fn clear(&mut self)
        ensures self.0@.len() == 0
    {
        self.0.clear()
    }

    #[verifier::external] // [port, T-slice] an `impl Iterator` (the scheduler consumes it)
    pub fn into_iter(self) -> impl Iterator<Item = ReleasedLock> {
        self.0.into_iter()
    }
}

} // verus!

// [port, T-slice, T9-derive] the derive's expansion
impl Default for ReleasedLocks {
    fn default() -> Self {
        ReleasedLocks(Vec::new())
    }
}

type LockWritesVals = (
    Option<MvccLock>,
    Vec<(TimeStamp, Write)>,
    Vec<(TimeStamp, Value)>,
);

fn find_mvcc_infos_by_key<S: Snapshot>(
    reader: &mut MvccReader<S>,
    key: &Key,
    mut ts: TimeStamp,
) -> Result<LockWritesVals> {
    let mut writes = vec![];
    let mut values = vec![];
    let lock = reader.load_lock(key)?.and_then(|lock| match lock {
        Either::Left(lock) => Some(lock),
        // For SharedLocks, we return the first lock for debug purposes.
        // This function is only used for collecting MVCC info for debugging.
        Either::Right(mut shared_locks) => {
            let first_ts = shared_locks.iter_ts().next().cloned();
            first_ts.and_then(|ts| shared_locks.get_lock(&ts).ok().flatten().cloned())
        }
    });
    loop {
        let opt = reader.seek_write(key, ts)?;
        match opt {
            Some((commit_ts, write)) => {
                writes.push((commit_ts, write));
                if commit_ts.is_zero() {
                    break;
                }
                ts = commit_ts.prev();
            }
            None => break,
        };
    }
    for (ts, v) in reader.scan_values_in_default(key)? {
        values.push((ts, v));
    }
    Ok((lock, writes, values))
}

pub trait CommandExt: Display {
    fn tag(&self) -> metrics::CommandKind;

    fn request_type(&self) -> RequestType {
        RequestType::Unknown
    }

    fn get_ctx(&self) -> &Context;

    fn get_ctx_mut(&mut self) -> &mut Context;

    fn deadline(&self) -> Deadline;

    fn incr_cmd_metric(&self);

    fn ts(&self) -> TimeStamp {
        TimeStamp::zero()
    }

    fn readonly(&self) -> bool {
        false
    }

    fn is_sys_cmd(&self) -> bool {
        false
    }

    fn can_be_pipelined(&self) -> bool {
        false
    }

    fn write_bytes(&self) -> usize;

    fn gen_lock(&self) -> latch::Lock;
}

verus! { // [port, T-slice] the write context and the reader wrapper

pub struct RawExt {
    pub ts: TimeStamp,
    pub key_guard: KeyHandleGuard,
}

/// [T-slice] The facts of a write context a command's gate reads (the `&mut` statistics are not among them).
pub struct ContextFacts {
    pub extra_op: ExtraOp,
    pub async_apply_prewrite: bool,
}

pub struct WriteContext<'a, L: LockManager> {
    pub lock_mgr: &'a L,
    pub concurrency_manager: ConcurrencyManager,
    pub extra_op: ExtraOp,
    pub statistics: &'a mut Statistics,
    pub async_apply_prewrite: bool,
    pub raw_ext: Option<RawExt>,
    // use for apiv2
    pub txn_status_cache: Arc<TxnStatusCache>,
}

impl<'a, L: LockManager> WriteContext<'a, L> {
    pub open spec fn facts(&self) -> ContextFacts {
        ContextFacts { extra_op: self.extra_op, async_apply_prewrite: self.async_apply_prewrite }
    }
}

// [port, T-slice, T9-vis] the fields are `pub` so that the specifications can read them, and so that the verified
// commands reach the reader as a field (the verifier has no `DerefMut` coercion)
pub struct ReaderWithStats<'a, S: Snapshot> {
    pub reader: SnapshotReader<S>,
    pub statistics: &'a mut Statistics,
}

impl<'a, S: Snapshot> ReaderWithStats<'a, S> {
    fn new(reader: SnapshotReader<S>, statistics: &'a mut Statistics) -> (r: Self)
        ensures r.reader == reader
    {
        Self { reader, statistics }
    }
}

} // verus!

#[verifier::external] // [port, T-slice] the deref coercion (the verified commands name the field)
impl<S: Snapshot> Deref for ReaderWithStats<'_, S> {
    type Target = SnapshotReader<S>;

    fn deref(&self) -> &Self::Target {
        &self.reader
    }
}

#[verifier::external] // [port, T-slice] the deref coercion (the verified commands name the field)
impl<S: Snapshot> DerefMut for ReaderWithStats<'_, S> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.reader
    }
}

#[verifier::external] // [port, T-slice] folds the reader's statistics into the command's on drop (host accounting)
impl<S: Snapshot> Drop for ReaderWithStats<'_, S> {
    fn drop(&mut self) {
        self.statistics.add(&self.reader.take_statistics())
    }
}

impl Command {
    // These two are for backward compatibility, after some other refactors are done
    // we can remove Command totally and use `&dyn CommandExt` instead
    fn command_ext(&self) -> &dyn CommandExt {
        match &self {
            Command::Prewrite(t) => t,
            Command::PrewritePessimistic(t) => t,
            Command::Commit(t) => t,
            Command::Cleanup(t) => t,
            Command::Rollback(t) => t,
            Command::CheckTxnStatus(t) => t,
            Command::ResolveLockReadPhase(t) => t,
            Command::ResolveLock(t) => t,
            Command::ResolveLockLite(t) => t,
            Command::CheckSecondaryLocks(t) => t, // [T3b-3]
            Command::AcquirePessimisticLock(t) => t, // [T4b]
            Command::PessimisticRollback(t) => t, // [T4b]
            Command::PessimisticRollbackReadPhase(t) => t, // [T4b]
            Command::TxnHeartBeat(t) => t, // [HB-1]
            Command::AcquirePessimisticLockResumed(t) => t, // [PL-6]
        }
    }

    fn command_ext_mut(&mut self) -> &mut dyn CommandExt {
        match self {
            Command::Prewrite(t) => t,
            Command::PrewritePessimistic(t) => t,
            Command::Commit(t) => t,
            Command::Cleanup(t) => t,
            Command::Rollback(t) => t,
            Command::CheckTxnStatus(t) => t,
            Command::ResolveLockReadPhase(t) => t,
            Command::ResolveLock(t) => t,
            Command::ResolveLockLite(t) => t,
            Command::CheckSecondaryLocks(t) => t, // [T3b-3]
            Command::AcquirePessimisticLock(t) => t, // [T4b]
            Command::PessimisticRollback(t) => t, // [T4b]
            Command::PessimisticRollbackReadPhase(t) => t, // [T4b]
            Command::TxnHeartBeat(t) => t, // [HB-1]
            Command::AcquirePessimisticLockResumed(t) => t, // [PL-6]
        }
    }

    pub(super) fn process_read<S: Snapshot>(
        self,
        snapshot: S,
        statistics: &mut Statistics,
    ) -> Result<ProcessResult> {
        match self {
            Command::ResolveLockReadPhase(t) => t.process_read(snapshot, statistics),
            Command::PessimisticRollbackReadPhase(t) => t.process_read(snapshot, statistics), // [T4b]
            _ => panic!("unsupported read command"),
        }
    }

    pub(crate) fn process_write<S: Snapshot, L: LockManager>(
        self,
        snapshot: S,
        context: WriteContext<'_, L>,
    ) -> Result<WriteResult> {
        match self {
            Command::Prewrite(t) => t.process_write(snapshot, context),
            Command::PrewritePessimistic(t) => t.process_write(snapshot, context),
            Command::Commit(t) => t.process_write(snapshot, context),
            Command::Cleanup(t) => t.process_write(snapshot, context),
            Command::Rollback(t) => t.process_write(snapshot, context),
            Command::CheckTxnStatus(t) => t.process_write(snapshot, context),
            Command::ResolveLock(t) => t.process_write(snapshot, context),
            Command::ResolveLockLite(t) => t.process_write(snapshot, context),
            Command::CheckSecondaryLocks(t) => t.process_write(snapshot, context), // [T3b-3]
            Command::AcquirePessimisticLock(t) => t.process_write(snapshot, context), // [T4b]
            Command::PessimisticRollback(t) => t.process_write(snapshot, context), // [T4b]
            Command::TxnHeartBeat(t) => t.process_write(snapshot, context), // [HB-1]
            Command::AcquirePessimisticLockResumed(t) => t.process_write(snapshot, context), // [PL-6]
            _ => panic!("unsupported write command"),
        }
    }

    pub fn readonly(&self) -> bool {
        self.command_ext().readonly()
    }

    pub fn incr_cmd_metric(&self) {
        self.command_ext().incr_cmd_metric()
    }

    pub fn priority(&self) -> CommandPri {
        if self.command_ext().is_sys_cmd() {
            return CommandPri::High;
        }
        self.command_ext().get_ctx().get_priority()
    }

    pub fn resource_control_ctx(&self) -> &ResourceControlContext {
        self.command_ext().get_ctx().get_resource_control_context()
    }

    pub fn group_name(&self) -> String {
        self.resource_control_ctx()
            .get_resource_group_name()
            .to_owned()
    }

    pub fn need_flow_control(&self) -> bool {
        !self.readonly() && self.priority() != CommandPri::High
    }

    pub fn tag(&self) -> metrics::CommandKind {
        self.command_ext().tag()
    }

    pub fn request_type(&self) -> RequestType {
        self.command_ext().request_type()
    }

    pub fn ts(&self) -> TimeStamp {
        self.command_ext().ts()
    }

    pub fn write_bytes(&self) -> usize {
        self.command_ext().write_bytes()
    }

    pub fn gen_lock(&self) -> latch::Lock {
        self.command_ext().gen_lock()
    }

    pub fn can_be_pipelined(&self) -> bool {
        self.command_ext().can_be_pipelined()
    }

    pub fn ctx(&self) -> &Context {
        self.command_ext().get_ctx()
    }

    pub fn ctx_mut(&mut self) -> &mut Context {
        self.command_ext_mut().get_ctx_mut()
    }

    pub fn deadline(&self) -> Deadline {
        self.command_ext().deadline()
    }
}

impl Display for Command {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        self.command_ext().fmt(f)
    }
}

impl Debug for Command {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        self.command_ext().fmt(f)
    }
}

impl HeapSize for Command {
    fn approximate_heap_size(&self) -> usize {
        std::mem::size_of::<Self>()
            + match self {
                Command::Prewrite(t) => t.approximate_heap_size(),
                Command::PrewritePessimistic(t) => t.approximate_heap_size(),
                Command::Commit(t) => t.approximate_heap_size(),
                Command::Cleanup(t) => t.approximate_heap_size(),
                Command::Rollback(t) => t.approximate_heap_size(),
                Command::CheckTxnStatus(t) => t.approximate_heap_size(),
                Command::ResolveLockReadPhase(t) => t.approximate_heap_size(),
                Command::ResolveLock(t) => t.approximate_heap_size(),
                Command::ResolveLockLite(t) => t.approximate_heap_size(),
                Command::CheckSecondaryLocks(t) => t.approximate_heap_size(), // [T3b-3]
                Command::AcquirePessimisticLock(t) => t.approximate_heap_size(), // [T4b]
                Command::PessimisticRollback(t) => t.approximate_heap_size(), // [T4b]
                Command::PessimisticRollbackReadPhase(t) => t.approximate_heap_size(), // [T4b]
                Command::TxnHeartBeat(t) => t.approximate_heap_size(), // [HB-1]
                Command::AcquirePessimisticLockResumed(t) => t.approximate_heap_size(), // [PL-6]
            }
    }
}

/// Commands that do not need to modify the database during execution will
/// implement this trait.
pub trait ReadCommand<S: Snapshot>: CommandExt {
    fn process_read(self, snapshot: S, statistics: &mut Statistics) -> Result<ProcessResult>;
}

/// Commands that need to modify the database during execution will implement
/// this trait.
verus! { // [port, T-slice] a write command's contract: its gate and its certificate (roadmap §3.4)

pub trait WriteCommand<S: Snapshot, L: LockManager>: CommandExt {
    /// [T-slice] The gate on the request and the snapshot it decides over (`gate.md`): what the command's
    /// certificate assumes. Commands outside the slice are not verified (`false`: nothing is claimed of them).
    open spec fn gate(&self, snapshot: S, ctx: ContextFacts) -> bool { false }

    /// [T-slice] The certificate of the result (roadmap §3.4): what the batch writes and the reply says, in the
    /// terms of the Couple (`surface/couple.rs`).
    open spec fn cert(&self, snapshot: S, r: Result<WriteResult>) -> bool { true }

    fn process_write(self, snapshot: S, context: WriteContext<'_, L>) -> (r: Result<WriteResult>)
        requires self.gate(snapshot, context.facts()),
        ensures self.cert(snapshot, r);
}

} // verus!

#[cfg(test)]
pub mod test_util {
    use std::sync::Arc;

    use causal_ts::CausalTsProviderImpl;
    use crate::ports::tikv::shims::kvproto::kvrpcpb::ApiVersion;
    use crate::ports::tikv::txn_types::Mutation;

    use super::*;
    use crate::ports::tikv::storage::{
        Engine, MockLockManager,
        mvcc::{Error as MvccError, ErrorInner as MvccErrorInner},
        txn::{Error, ErrorInner, Result},
    };

    // Some utils for tests that may be used in multiple source code files.

    pub fn prewrite_command<E: Engine>(
        engine: &mut E,
        cm: ConcurrencyManager,
        statistics: &mut Statistics,
        cmd: TypedCommand<PrewriteResult>,
    ) -> Result<PrewriteResult> {
        let snap = engine.snapshot(Default::default())?;
        let context = WriteContext {
            lock_mgr: &MockLockManager::new(),
            concurrency_manager: cm,
            extra_op: ExtraOp::Noop,
            statistics,
            async_apply_prewrite: false,
            raw_ext: None,
            txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
        };
        let ret = cmd.cmd.process_write(snap, context)?;
        let res = match ret.pr {
            ProcessResult::PrewriteResult {
                result: PrewriteResult { locks, .. },
            } if !locks.is_empty() => {
                let info = LockInfo::default();
                return Err(Error::from(ErrorInner::Mvcc(MvccError::from(
                    MvccErrorInner::KeyIsLocked(info),
                ))));
            }
            ProcessResult::PrewriteResult { result } => result,
            _ => unreachable!(),
        };
        let ctx = Context::default();
        if !ret.to_be_write.modifies.is_empty() {
            engine.write(&ctx, ret.to_be_write).unwrap();
        }
        Ok(res)
    }

    pub fn prewrite<E: Engine>(
        engine: &mut E,
        statistics: &mut Statistics,
        mutations: Vec<Mutation>,
        primary: Vec<u8>,
        start_ts: u64,
        one_pc_max_commit_ts: Option<u64>,
    ) -> Result<PrewriteResult> {
        let cm = ConcurrencyManager::new(start_ts.into());
        prewrite_with_cm(
            engine,
            cm,
            statistics,
            mutations,
            primary,
            start_ts,
            one_pc_max_commit_ts,
        )
    }

    pub fn prewrite_with_cm<E: Engine>(
        engine: &mut E,
        cm: ConcurrencyManager,
        statistics: &mut Statistics,
        mutations: Vec<Mutation>,
        primary: Vec<u8>,
        start_ts: u64,
        one_pc_max_commit_ts: Option<u64>,
    ) -> Result<PrewriteResult> {
        let cmd = if let Some(max_commit_ts) = one_pc_max_commit_ts {
            Prewrite::with_1pc(
                mutations,
                primary,
                TimeStamp::from(start_ts),
                max_commit_ts.into(),
            )
        } else {
            Prewrite::with_defaults(mutations, primary, TimeStamp::from(start_ts))
        };
        prewrite_command(engine, cm, statistics, cmd)
    }

    pub fn pessimistic_prewrite<E: Engine>(
        engine: &mut E,
        statistics: &mut Statistics,
        mutations: Vec<(Mutation, PrewriteRequestPessimisticAction)>,
        primary: Vec<u8>,
        start_ts: u64,
        for_update_ts: u64,
        one_pc_max_commit_ts: Option<u64>,
    ) -> Result<PrewriteResult> {
        let cm = ConcurrencyManager::new(start_ts.into());
        pessimistic_prewrite_with_cm(
            engine,
            cm,
            statistics,
            mutations,
            primary,
            start_ts,
            for_update_ts,
            one_pc_max_commit_ts,
        )
    }

    pub fn pessimistic_prewrite_with_cm<E: Engine>(
        engine: &mut E,
        cm: ConcurrencyManager,
        statistics: &mut Statistics,
        mutations: Vec<(Mutation, PrewriteRequestPessimisticAction)>,
        primary: Vec<u8>,
        start_ts: u64,
        for_update_ts: u64,
        one_pc_max_commit_ts: Option<u64>,
    ) -> Result<PrewriteResult> {
        let cmd = if let Some(max_commit_ts) = one_pc_max_commit_ts {
            PrewritePessimistic::with_1pc(
                mutations,
                primary,
                start_ts.into(),
                for_update_ts.into(),
                max_commit_ts.into(),
            )
        } else {
            PrewritePessimistic::with_defaults(
                mutations,
                primary,
                start_ts.into(),
                for_update_ts.into(),
            )
        };
        prewrite_command(engine, cm, statistics, cmd)
    }

    pub fn pessimistic_prewrite_check_for_update_ts<E: Engine>(
        engine: &mut E,
        statistics: &mut Statistics,
        mutations: Vec<(Mutation, PrewriteRequestPessimisticAction)>,
        primary: Vec<u8>,
        start_ts: u64,
        for_update_ts: u64,
        for_update_ts_constraints: impl IntoIterator<Item = (usize, u64)>,
    ) -> Result<PrewriteResult> {
        let cmd = PrewritePessimistic::with_for_update_ts_constraints(
            mutations,
            primary,
            start_ts.into(),
            for_update_ts.into(),
            for_update_ts_constraints
                .into_iter()
                .map(|(size, ts)| (size, TimeStamp::from(ts))),
        );
        let cm = ConcurrencyManager::new(start_ts.into());
        prewrite_command(engine, cm, statistics, cmd)
    }

    pub fn commit<E: Engine>(
        engine: &mut E,
        statistics: &mut Statistics,
        keys: Vec<Key>,
        lock_ts: u64,
        commit_ts: u64,
    ) -> Result<()> {
        let ctx = Context::default();
        let snap = engine.snapshot(Default::default())?;
        let concurrency_manager = ConcurrencyManager::new(lock_ts.into());
        let cmd = Commit::new(
            keys,
            TimeStamp::from(lock_ts),
            TimeStamp::from(commit_ts),
            ctx,
        );

        let context = WriteContext {
            lock_mgr: &MockLockManager::new(),
            concurrency_manager,
            extra_op: ExtraOp::Noop,
            statistics,
            async_apply_prewrite: false,
            raw_ext: None,
            txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
        };

        let ret = cmd.cmd.process_write(snap, context)?;
        let ctx = Context::default();
        engine.write(&ctx, ret.to_be_write).unwrap();
        Ok(())
    }

    pub fn rollback<E: Engine>(
        engine: &mut E,
        statistics: &mut Statistics,
        keys: Vec<Key>,
        start_ts: u64,
    ) -> Result<()> {
        let ctx = Context::default();
        let snap = engine.snapshot(Default::default())?;
        let concurrency_manager = ConcurrencyManager::new(start_ts.into());
        let cmd = Rollback::new(keys, TimeStamp::from(start_ts), ctx);
        let context = WriteContext {
            lock_mgr: &MockLockManager::new(),
            concurrency_manager,
            extra_op: ExtraOp::Noop,
            statistics,
            async_apply_prewrite: false,
            raw_ext: None,
            txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
        };

        let ret = cmd.cmd.process_write(snap, context)?;
        let ctx = Context::default();
        engine.write(&ctx, ret.to_be_write).unwrap();
        Ok(())
    }

    pub fn pessimistic_lock<E: Engine>(
        engine: &mut E,
        statistics: &mut Statistics,
        keys: Vec<(&[u8], bool)>,
        primary: Vec<u8>,
        start_ts: u64,
        for_update_ts: u64,
        return_values: bool,
    ) -> PessimisticLockResults {
        let ctx = Context::default();
        let snap = engine.snapshot(Default::default()).unwrap();
        let concurrency_manager = ConcurrencyManager::new(start_ts.into());
        let cmd = AcquirePessimisticLock::new(
            keys.into_iter()
                .map(|key| (Key::from_raw(key.0), key.1, false))
                .collect(),
            primary,
            TimeStamp::from(start_ts),
            0,
            false,
            TimeStamp::from(for_update_ts),
            None,
            return_values,
            TimeStamp::zero(),
            false,
            false,
            false,
            ctx,
        );
        let context = WriteContext {
            lock_mgr: &MockLockManager::new(),
            concurrency_manager,
            extra_op: ExtraOp::Noop,
            statistics,
            async_apply_prewrite: false,
            raw_ext: None,
            txn_status_cache: Arc::new(TxnStatusCache::new_for_test()),
        };

        let ret = cmd.cmd.process_write(snap, context).unwrap();
        let ctx = Context::default();
        engine.write(&ctx, ret.to_be_write).unwrap();
        match ret.pr {
            ProcessResult::PessimisticLockRes { res } => res.unwrap(),
            _ => unreachable!(),
        }
    }

    pub fn gen_ts_provider(api_version: ApiVersion) -> Option<Arc<CausalTsProviderImpl>> {
        if api_version == ApiVersion::V2 {
            let test_provider: causal_ts::CausalTsProviderImpl =
                causal_ts::tests::TestProvider::default().into();
            Some(Arc::new(test_provider))
        } else {
            None
        }
    }
}
