//! [DL1] Port of delta-rs `crates/core/src/kernel/transaction/mod.rs` (lines 171-223, 302-313, 538-545, 626-720, 778-1047) at the pin of third_party/delta-rs.lock.
//! Edits are marked `[port, T..]` and registered in docs/ghost-log/delta-rs/port-audit.md.

// [port] The module's declarations and imports (delta-rs `kernel/transaction/mod.rs:1-120`, not carried: they name
// the module tree and crates of delta-rs; these are the port's), and the items the carried code names from the rest of
// the module: `CommitMetrics` (137-143), `TableReference` (251-300, host; T4: the verified code reads `EagerSnapshot`),
// and `CommitData`'s methods (450-536, host: JSON and commit-info normalization).
use std::collections::HashMap;
use std::future::IntoFuture;
use std::pin::Pin;
use std::sync::Arc;

use crate::ports::deltars::shims::{bytes, object_store, serde_json, tracing};
use bytes::Bytes;
use serde_json::Value;
use tracing::*;

use crate::ports::deltars::errors::{DeltaResult, DeltaTableError};
use crate::ports::deltars::kernel::snapshot::snapshot_version; // [port, diff-2]
use crate::ports::deltars::coupling::store::{StoreView, owner, absent, mine_at, lemma_landed, lemma_not_landed, lemma_grows_absent, lemma_grows_trans}; // [port, diff-2]
use crate::ports::deltars::coupling::history::{abs_log, decode, table_props, table_proto, views_eq}; // [port, diff-2]
use crate::ports::deltars::coupling::landing::*; // [port, diff-2]
use crate::ports::deltars::coupling::writer::{WLog, wl_coupled, wl_done, wl_put, wl_finish, lemma_wl_push, lemma_wl_grow, wconsts, lemma_wl_fresh}; // [port, DL7-2], [DL8-3]
use crate::ports::deltars::coupling::store::{SAns, SAnswer}; // [DL8-3]
use crate::ports::deltars::kernel::snapshot::{snap_h, crs_h}; // [port, diff-2]
use crate::ports::deltars::table::config::tp_iso; // [port, diff-2]
use crate::protocol::Delta::model; // [port, diff-2]
use crate::ports::deltars::coupling::compose::{WriterRun, writer_ok}; // [port, diff-2]
use crate::ports::deltars::errors::definitive; // [port, diff-2]
use crate::ports::deltars::logstore::CommitStrategy; // [port, diff-2]
use crate::ports::deltars::kernel::{
    Action, Add, CommitInfo, EagerSnapshot, IsolationLevel, Metadata, Protocol, TableFeature, Transaction, Version,
};
use crate::ports::deltars::logstore::{CommitOrBytes, CommitResponse, FileSystemCommitter, LogStoreRef, PayloadKind};
use crate::ports::deltars::protocol::DeltaOperation;
use crate::ports::deltars::shims::delta_kernel::table_properties::TableProperties;
use crate::ports::deltars::shims::object_store::Error as ObjectStoreError;
use crate::ports::deltars::shims::DynError;
use self::conflict_checker::{ConflictChecker, TransactionInfo, WinningCommitSummary};
use vstd::prelude::*;

pub use self::conflict_checker::CommitConflictError;
pub use self::protocol::INSTANCE as PROTOCOL;

pub mod conflict_checker;
pub mod protocol;
pub mod state;


/// `futures::future::BoxFuture`.
pub type BoxFuture<'a, T> = Pin<Box<dyn std::future::Future<Output = T> + Send + 'a>>;

/// delta-rs `mod.rs:251-300` (host).
pub trait TableReference: Send + Sync {
    fn config(&self) -> &TableProperties;
    fn protocol(&self) -> &Protocol;
    fn metadata(&self) -> &Metadata;
    fn eager_snapshot(&self) -> &EagerSnapshot;
}

impl TableReference for EagerSnapshot {
    fn protocol(&self) -> &Protocol {
        EagerSnapshot::protocol(self)
    }
    fn metadata(&self) -> &Metadata {
        EagerSnapshot::metadata(self)
    }
    fn config(&self) -> &TableProperties {
        self.table_properties()
    }
    fn eager_snapshot(&self) -> &EagerSnapshot {
        self
    }
}

verus! {

// [DL8] The commit loop's `.await?` exits (`WinningCommitSummary::try_new`, `EagerSnapshot::update`) return the
// callee's error with no proof block: the receipts the writer's log names stay answered as the receive record grows.
// (A `broadcast use` inside `commit_with_retries`, a nested function, did not reach those exits.)
broadcast use crate::ports::deltars::coupling::writer::lemma_answered_prefix;

/// delta-rs `mod.rs:119-120`.
const DELTA_LOG_FOLDER: &'static str = "_delta_log"; // `&str` (Verus needs the lifetime)
pub(crate) const DEFAULT_RETRIES: usize = 15;

/// [fix D1] Whether two commits are the same transaction's: the `txnId` of their commitInfo (host: JSON).
#[verifier::external_body]
pub fn own_entry(a: &Bytes, b: &Bytes) -> (r: bool)
    ensures
        r == (crate::ports::deltars::coupling::store::owner(*a) == crate::ports::deltars::coupling::store::owner(*b)),
{
    unimplemented!("host: JSON")
}

/// [port, diff-2] What a writer tells its application (step 3c): a success names its version, a commit-conflict
/// verdict (`definitive`) is a conflict, any other error says nothing.
pub open spec fn report_of(r: DeltaResult<PostCommit>) -> model::Outcome {
    match r {
        Ok(pc) => model::Outcome::Committed(pc.version_spec() as int),
        Err(e) => if definitive(e) { model::Outcome::Conflict } else { model::Outcome::Unknown },
    }
}

impl PostCommit {
    /// [port, diff-2] The version committed (`PostCommit` has private fields, so specifications name it through this).
    pub closed spec fn version_spec(&self) -> Version {
        self.version
    }
}

/// delta-rs `mod.rs:137-143`.
#[derive(Default, Debug, PartialEq, Clone)]
pub struct CommitMetrics {
    pub num_retries: u64,
}

impl CommitData {
    /// delta-rs `mod.rs:452-489` (host: commit-info normalization; `CommitInfo` first, app transactions appended).
    #[verifier::external_body]
    pub fn new(
        actions: Vec<Action>,
        operation: DeltaOperation,
        app_metadata: HashMap<String, Value>,
        app_transactions: Vec<Transaction>,
    ) -> Self {
        unimplemented!("host: CommitData::new")
    }

    /// delta-rs `mod.rs:492-500` (host: JSON).
    #[verifier::external_body]
    pub fn get_bytes(&self) -> Result<Bytes, TransactionError> {
        unimplemented!("host: JSON")
    }

    /// delta-rs `mod.rs:504-536` (host: JSON; rewrites `operationMetrics.num_retries` in the commitInfo line, so the
    /// transaction id stays). Its errors are not a commit-conflict verdict.
    #[verifier::external_body]
    pub fn update_retry_count_in_bytes(bytes: &Bytes, num_retries: u64) -> (r: Result<Bytes, TransactionError>)
        ensures
            r matches Ok(nb) ==> crate::ports::deltars::coupling::store::owner(nb) == crate::ports::deltars::coupling::store::owner(*bytes),
            r matches Ok(nb) ==> crate::ports::deltars::coupling::history::views_eq(
                crate::ports::deltars::coupling::history::decode(nb), crate::ports::deltars::coupling::history::decode(*bytes)),
            r matches Err(e) ==> !(e is CommitConflict) && !(e is MaxCommitAttempts),
    {
        unimplemented!("host: JSON")
    }
}

#[derive(Debug)] // [port, T8] `thiserror::Error`: Display below, after `verus!`
pub enum TransactionError {
    /// Version already exists
    VersionAlreadyExists(Version),

    /// Error returned when reading the delta log object failed.
    SerializeLogJson {
        /// Commit log record JSON serialization error.
        json_err: serde_json::error::Error,
    },

    /// Error returned when reading the delta log object failed.
    ObjectStore {
        /// Storage error details when reading the delta log object failed.
        source: ObjectStoreError, // [port, T8] `#[from]`: From below
    },

    /// Error returned when a commit conflict occurred
    CommitConflict(CommitConflictError), // [port, T8] `#[from]`: From below

    /// Error returned when maximum number of commit trioals is exceeded
    MaxCommitAttempts(i32),

    /// The transaction includes Remove action with data change but Delta table is append-only
    DeltaTableAppendOnly,

    /// Error returned when unsupported table features are required
    UnsupportedTableFeatures(Vec<TableFeature>),

    /// Error returned when table features are required but not specified
    TableFeaturesRequired(TableFeature),

    /// The transaction failed to commit due to an error in an implementation-specific layer.
    /// Currently used by DynamoDb-backed S3 log store when database operations fail.
    LogStoreError {
        /// Detailed message for the commit failure.
        msg: String,
        /// underlying error in the log store transactional layer.
        source: DynError, // [port, DT1]
    },
}

// [port, T8] the `From` impls of the dropped `#[from]` attributes, with their conversion spec
impl From<ObjectStoreError> for TransactionError {
    fn from(source: ObjectStoreError) -> Self {
        TransactionError::ObjectStore { source }
    }
}

impl vstd::std_specs::convert::FromSpecImpl<ObjectStoreError> for TransactionError {
    open spec fn obeys_from_spec() -> bool {
        true
    }

    open spec fn from_spec(source: ObjectStoreError) -> Self {
        TransactionError::ObjectStore { source }
    }
}

impl From<CommitConflictError> for TransactionError {
    fn from(e: CommitConflictError) -> Self {
        TransactionError::CommitConflict(e)
    }
}

impl vstd::std_specs::convert::FromSpecImpl<CommitConflictError> for TransactionError {
    open spec fn obeys_from_spec() -> bool {
        true
    }

    open spec fn from_spec(e: CommitConflictError) -> Self {
        TransactionError::CommitConflict(e)
    }
}
#[derive(Debug)]
pub struct CommitData {
    /// The actions
    pub actions: Vec<Action>,
    /// The Operation
    pub operation: DeltaOperation,
    /// The Metadata
    pub app_metadata: HashMap<String, Value>,
    /// Application specific transaction
    pub app_transactions: Vec<Transaction>,
}

#[derive(Clone, Debug, Copy)]
/// Properties for post commit hook.
pub struct PostCommitHookProperties {
    create_checkpoint: bool,
    /// Override the EnableExpiredLogCleanUp setting, if None config setting is used
    cleanup_expired_logs: Option<bool>,
}

pub struct CommitBuilder {
    actions: Vec<Action>,
    app_metadata: HashMap<String, Value>,
    app_transaction: Vec<Transaction>,
    max_retries: usize,
    post_commit_hook: Option<PostCommitHookProperties>,
    read_files: Option<Arc<[Add]>>,
}

impl Default for CommitBuilder {
    fn default() -> Self {
        CommitBuilder {
            actions: Vec::new(),
            app_metadata: HashMap::new(),
            app_transaction: Vec::new(),
            max_retries: DEFAULT_RETRIES,
            post_commit_hook: None,
            read_files: None,
        }
    }
}

impl<'a> CommitBuilder {
    /// Actions to be included in the commit
    pub fn with_actions(mut self, actions: Vec<Action>) -> Self {
        self.actions = actions;
        self
    }

    /// Metadata for the operation performed like metrics, user, and notebook
    pub fn with_app_metadata(mut self, app_metadata: HashMap<String, Value>) -> Self {
        self.app_metadata = app_metadata;
        self
    }

    /// Maximum number of times to retry the transaction before failing to commit
    pub fn with_max_retries(mut self, max_retries: usize) -> Self {
        self.max_retries = max_retries;
        self
    }

    /// Specify all the post commit hook properties
    pub fn with_post_commit_hook(mut self, post_commit_hook: PostCommitHookProperties) -> Self {
        self.post_commit_hook = Some(post_commit_hook);
        self
    }

    /// Files read by the transaction, checked against files removed by concurrent commits.
    ///
    /// If not set, all files matching the operation's read predicate are treated as read, or all
    /// files in the table if there is none. Concurrently added files are still checked against
    /// the read predicate. Files not listed are not checked, so an incomplete list can let a
    /// conflicting commit through.
    pub fn with_read_files(mut self, read_files: Arc<[Add]>) -> Self { // [port, T4] `impl Into<Arc<[Add]>>`
        self.read_files = Some(read_files.into());
        self
    }

    /// Prepare a Commit operation using the configured builder
    ///
    /// `log_store` is the store the commit is written through. Inside an operation this is the
    /// operation-scoped store; a standalone commit writes through the table's store directly.
    pub fn build(
        self,
        table_data: Option<&'a EagerSnapshot>, // [port, T4] `dyn TableReference`
        log_store: LogStoreRef,
        operation: DeltaOperation,
    ) -> PreCommit<'a> {
        let data = CommitData::new(
            self.actions,
            operation,
            self.app_metadata,
            self.app_transaction,
        );
        PreCommit {
            log_store,
            table_data,
            max_retries: self.max_retries,
            data,
            post_commit_hook: self.post_commit_hook,
            read_files: self.read_files,
        }
    }
}

/// Represents a commit that has not yet started but all details are finalized
pub struct PreCommit<'a> {
    log_store: LogStoreRef,
    table_data: Option<&'a EagerSnapshot>, // [port, T4] `dyn TableReference`
    data: CommitData,
    max_retries: usize,
    post_commit_hook: Option<PostCommitHookProperties>,
    read_files: Option<Arc<[Add]>>,
}

pub struct PreparedCommit<'a> {
    commit_or_bytes: CommitOrBytes,
    committer: Arc<FileSystemCommitter>, // [port, T4] `dyn Committer`
    log_store: LogStoreRef,
    data: CommitData,
    table_data: Option<&'a EagerSnapshot>, // [port, T4] `dyn TableReference`
    max_retries: usize,
    post_commit: Option<PostCommitHookProperties>,
    read_files: Option<Arc<[Add]>>,
}

impl PreparedCommit<'_> {
    /// The temporary commit file created
    pub fn commit_or_bytes(&self) -> &CommitOrBytes {
        &self.commit_or_bytes
    }
}

impl<'a> PreparedCommit<'a> { // [port, diff-2] the configuration gate
    pub closed spec fn gate_ok(&self) -> bool {
        &&& self.max_retries < usize::MAX - 1
        &&& self.committer.strategy_spec() == CommitStrategy::ConditionalPut
        &&& self.commit_or_bytes is LogBytes
    }

    /// [port, diff-2] The transaction id the commit carries.
    pub closed spec fn txn_owner(&self) -> int {
        owner(self.commit_or_bytes->LogBytes_0)
    }

    /// [port, diff-2] What the commit's preparation guarantees (host, gate class 2): its read snapshot replays the
    /// store's versions up to the read version, and its actions were built from that snapshot (`prepared_ok`).
    pub closed spec fn prepared(&self, h: Seq<Bytes>) -> bool {
        &&& (self.table_data matches Some(td) ==> snapshot_version(td) < h.len() && snap_h(td) == h.take(snapshot_version(td) + 1))
        &&& prepared_ok(txn_in_of(self.table_data, &self.data, &self.read_files, h), h)
        // the commit's bytes are its actions' JSON (`CommitData::get_bytes`)
        &&& views_eq(decode(self.commit_or_bytes->LogBytes_0), self.data.actions@)
    }

    /// [port, diff-2] The writer's guarantee for its version k (steps 3b, 3c): if the versions below satisfy the
    /// rely, version k is a landed commit of the spec transaction (`lands`): `txn_ok`'s conditions at k and the
    /// landing obligation `no_conflict`. A creator read no table (r0 = -1) and lands only at version 0.
    /// [port, diff-2] The transaction's fixed inputs, given the history (step 3b).
    pub closed spec fn txn_in(&self, h: Seq<Bytes>) -> TxnIn {
        txn_in_of(self.table_data, &self.data, &self.read_files, h)
    }

    pub closed spec fn lands_at(&self, h: Seq<Bytes>, k: int) -> bool {
        lands(txn_in_of(self.table_data, &self.data, &self.read_files, h), h.take(k), h[k])
    }
}

impl<'a> PreparedCommit<'a> { // [port, DT2] `impl IntoFuture`: the impl is host glue after `verus!`
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, diff-2]
    pub async fn into_future_body(self, sv: &mut StoreView, wl: &mut WLog) -> (r: DeltaResult<PostCommit>) // [port, DT2] `fn into_future(self) -> Self::IntoFuture {`; [port, diff-2] `sv`; [port, DL7-2] `wl`
        requires
            wl_coupled(*old(wl), self.txn_in(old(sv).h@@), *old(sv)), // [port, DL7-2] the writer's log, bound to this transaction
            self.gate_ok(), // [port, diff-2] gate (port-audit.md §5)
            self.txn_owner() == old(sv).me@,
            absent(old(sv).h@@, old(sv).me@),
            self.prepared(old(sv).h@@),
            old(sv).puts@@.len() == 0,
        ensures
            final(sv).me@ == old(sv).me@,
            // P2: a success names the transaction's one version; a conflict verdict means it is in none
            r matches Ok(pc) ==> mine_at(final(sv).h@@, final(sv).me@, pc.version_spec() as int),
            r matches Err(e) ==> (definitive(e) ==> absent(final(sv).h@@, final(sv).me@)),
            // the guarantee: the writer's version, whatever it reports, is a landed spec commit
            forall|k: int| 0 <= k < final(sv).h@@.len() && owner(#[trigger] final(sv).h@@[k]) == final(sv).me@ ==> self.lands_at(final(sv).h@@, k),
            // IOMatch (step 3c): every put it issued carries the guarantee; at most the last can land; after a
            // conflict verdict none can (a delayed put included); a success is the last put's version
            puts_ok(self.txn_in(old(sv).h@@), *final(sv)),
            forall|i: int| #![trigger final(sv).puts@@[i]] 0 <= i < final(sv).puts@@.len() - 1 ==> put_lost(*final(sv), i),
            r matches Err(e) ==> (definitive(e) ==> puts_lost(*final(sv))),
            r matches Ok(pc) ==> final(sv).puts@@.len() > 0 && final(sv).puts@@.last().0.len() == pc.version_spec(),
            // the same, as the composition reads it (coupling/compose.rs)
            writer_ok(WriterRun { me: old(sv).me@, k: self.txn_in(old(sv).h@@), sv: *final(sv), report: report_of(r) }),
            // [port, DL7-2] the writer's log: every put certified and recorded before it was handed to the store; it
            // told what the loop reports
            wl_done(*final(wl), self.txn_in(old(sv).h@@), *final(sv), report_of(r)),
            final(wl).log@.consts() == old(wl).log@.consts(), old(wl).log@@.is_prefix_of(final(wl).log@@),
    {
        let this = self;
        let ghost K = this.txn_in(old(sv).h@@); // [port, DL7-2]

        { // [port, DT2] `Box::pin(async move {`
            let commit_or_bytes = this.commit_or_bytes;
            let committer = this.committer;
            let log_store = this.log_store;
            let data = this.data;
            let post_commit = this.post_commit;
            let max_retries = this.max_retries;
            let read_files = this.read_files;

            // The version of the most recent commit attempt. Every non-success exit aborts that
            // attempt so that temporary commit files and staged commit entries do not leak.
            let mut attempted_version: Version = 0;

            #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, diff-2]
            async fn commit_with_retries<'a>( // [port, DT2] `let result: DeltaResult<PostCommit> = async {`
                table_data: Option<&'a EagerSnapshot>,
                committer: &Arc<FileSystemCommitter>,
                commit_or_bytes: &CommitOrBytes,
                log_store: LogStoreRef,
                data: CommitData,
                post_commit: Option<PostCommitHookProperties>,
                max_retries: usize,
                read_files: Option<Arc<[Add]>>,
                attempted_version: &mut Version,
                sv: &mut StoreView, // [port, diff-2]
                wl: &mut WLog, // [port, DL7-2] the writer's ghost log
            ) -> (r: DeltaResult<PostCommit>)
                requires
                    wl_coupled(*old(wl), txn_in_of(table_data, &data, &read_files, old(sv).h@@), *old(sv)), // [port, DL7-2]
                    max_retries < usize::MAX - 1, // [port, diff-2]
                    committer.strategy_spec() == CommitStrategy::ConditionalPut,
                    commit_or_bytes is LogBytes,
                    owner(commit_or_bytes->LogBytes_0) == old(sv).me@,
                    absent(old(sv).h@@, old(sv).me@),
                    views_eq(decode(commit_or_bytes->LogBytes_0), data.actions@),
                    old(sv).puts@@.len() == 0,
                    table_data matches Some(td) ==> snapshot_version(td) < old(sv).h@@.len()
                        && snap_h(td) == old(sv).h@@.take(snapshot_version(td) + 1),
                    prepared_ok(txn_in_of(table_data, &data, &read_files, old(sv).h@@), old(sv).h@@),
                ensures
                    final(sv).me@ == old(sv).me@,
                    r matches Ok(pc) ==> mine_at(final(sv).h@@, final(sv).me@, pc.version_spec() as int),
                    r matches Err(e) ==> (definitive(e) ==> absent(final(sv).h@@, final(sv).me@)),
                    forall|k: int| 0 <= k < final(sv).h@@.len() && owner(#[trigger] final(sv).h@@[k]) == final(sv).me@ ==>
                        lands(txn_in_of(table_data, &data, &read_files, final(sv).h@@), final(sv).h@@.take(k), final(sv).h@@[k]),
                    puts_ok(txn_in_of(table_data, &data, &read_files, old(sv).h@@), *final(sv)),
                    forall|i: int| #![trigger final(sv).puts@@[i]] 0 <= i < final(sv).puts@@.len() - 1 ==> put_lost(*final(sv), i),
                    r matches Err(e) ==> (definitive(e) ==> puts_lost(*final(sv))),
                    r matches Ok(pc) ==> final(sv).puts@@.len() > 0 && final(sv).puts@@.last().0.len() == pc.version_spec(),
                    // [port, DL7-2] the writer's log follows the loop
                    wl_coupled(*final(wl), txn_in_of(table_data, &data, &read_files, old(sv).h@@), *final(sv)),
                    final(wl).log@.consts() == old(wl).log@.consts(), old(wl).log@@.is_prefix_of(final(wl).log@@),
            {
                let mut attempt_number: usize = 1;
                // [port, diff-2] the loop's fixed inputs (step 3b)
                let ghost K = txn_in_of(table_data, &data, &read_files, old(sv).h@@);

                // Handle the case where table doesn't exist yet (initial table creation)
                let read_snapshot: EagerSnapshot = if let Some(table_data) = table_data { // [port, DT2] `this.table_data`
                    table_data.eager_snapshot().clone()
                } else {
                    debug!("committing initial table version 0");
                    let ghost sv0 = *sv; // [port, diff-2]
                    let ghost b0 = commit_or_bytes->LogBytes_0; // [port, diff-2]
                    proof { lemma_lands(K, sv.h@@, 0, b0); } // [port, diff-2] the guarantee, before the put
                    let ghost wl0 = *wl; // [port, DL7-2]
                    wl_put(wl, Ghost(K), Ghost(*sv), Ghost(0), Ghost(b0)); // [port, DL7-2] certified and recorded, before the put
                    match committer.commit(0, commit_or_bytes.clone(), sv, &*wl).await { // [port, diff-2] `sv`
                        Ok(CommitResponse::Committed) => {
                            proof { // [port, diff-2]
                                lemma_landed(sv0, *sv, 0, b0);
                                lemma_mine_lands(K, sv0, *sv, 0, b0);
                                lemma_puts_push(K, sv0, *sv, 0, b0); lemma_wl_push(*wl, wl0, K, sv0, *sv, 0, b0);
                                lemma_txn_in_of_stable(table_data, &data, &read_files, old(sv).h@@, sv.h@@);
                            }
                            return Ok(PostCommit {
                                version: 0,
                                data,
                                create_checkpoint: false,
                                cleanup_expired_logs: None,
                                log_store,
                                table_data: None,
                                metrics: CommitMetrics { num_retries: 0 },
                            });
                        }
                        Ok(CommitResponse::Conflict { .. })
                        | Err(TransactionError::VersionAlreadyExists(_)) => {
                            // [fix D1] Version 0 may be this transaction's own: a create-only PUT that landed
                            // and was retried by the object store's client.
                            let ghost sv1 = *sv; // [port, diff-2]
                            proof { lemma_mine_lands(K, sv0, sv1, 0, b0); lemma_puts_push(K, sv0, sv1, 0, b0); lemma_wl_push(*wl, wl0, K, sv0, sv1, 0, b0); } // [port, diff-2]
                            let entry = match log_store.read_commit_entry(0, sv).await {
                                Ok(entry) => entry,
                                Err(e) => {
                                    proof { // [port, diff-2] the put may have landed: the guarantee holds of it
                                        lemma_mine_lands_grow(K, sv1, *sv);
                                        lemma_puts_grow(K, sv1, *sv); lemma_wl_grow(*wl, K, sv1, *sv);
                                        lemma_prefix_trans(old(sv).h@@, sv1.h@@, sv.h@@);
                                        lemma_txn_in_of_stable(table_data, &data, &read_files, old(sv).h@@, sv.h@@);
                                    }
                                    return Err(e);
                                }
                            };
                            proof { // [port, diff-2]
                                lemma_grows_trans(sv0, sv1, *sv, Some((0, b0)));
                                lemma_mine_lands_grow(K, sv1, *sv);
                                lemma_puts_grow(K, sv1, *sv); lemma_wl_grow(*wl, K, sv1, *sv);
                                lemma_prefix_trans(old(sv).h@@, sv1.h@@, sv.h@@);
                                lemma_txn_in_of_stable(table_data, &data, &read_files, old(sv).h@@, sv.h@@);
                            }
                            if let (Some(entry), CommitOrBytes::LogBytes(own)) = (&entry, commit_or_bytes) {
                                if own_entry(entry, own) {
                                    proof { lemma_landed(sv0, *sv, 0, b0); } // [port, diff-2]
                                    return Ok(PostCommit {
                                        version: 0,
                                        data,
                                        create_checkpoint: false,
                                        cleanup_expired_logs: None,
                                        log_store,
                                        table_data: None,
                                        metrics: CommitMetrics { num_retries: 0 },
                                    });
                                }
                            }
                            // [fix D2] Another writer created the table. Its version 0 carries Metadata, so the
                            // conflict rules against version 0 (Spark's `checkNoMetadataUpdates`) fail this
                            // transaction; it is not committed on top of that table unchecked.
                            proof { // [port, diff-2]
                                lemma_not_landed(sv0, *sv, 0, commit_or_bytes->LogBytes_0);
                                assert(put_lost(*sv, 0));
                            }
                            return Err(TransactionError::CommitConflict(CommitConflictError::MetadataChanged).into());
                        }
                        Err(e) => {
                            proof { // [port, diff-2] the put may have landed: the guarantee holds of it
                                lemma_mine_lands(K, sv0, *sv, 0, b0);
                                lemma_puts_push(K, sv0, *sv, 0, b0); lemma_wl_push(*wl, wl0, K, sv0, *sv, 0, b0);
                                lemma_txn_in_of_stable(table_data, &data, &read_files, old(sv).h@@, sv.h@@);
                            }
                            return Err(e.into())
                        }
                    }
                };

                let mut read_snapshot = read_snapshot;
                proof { // [port, diff-2]
                    assert(old(sv).h@@.is_prefix_of(sv.h@@));
                    lemma_grow(K, old(sv).h@@, sv.h@@, K.r0 + 1);
                }

                let commit_span = info_span!(
                    "commit_with_retries",
                    base_version = read_snapshot.version(),
                    max_retries = max_retries,
                    attempt = field::Empty,
                    target_version = field::Empty,
                    conflicts_checked = 0
                );

                { // [port, DT2] `async {`
                    let total_retries = max_retries + 1;
                    while attempt_number <= total_retries
                        invariant // [port, diff-2]
                            1 <= attempt_number,
                            total_retries == max_retries + 1,
                            max_retries < usize::MAX - 1,
                            committer.strategy_spec() == CommitStrategy::ConditionalPut,
                            commit_or_bytes is LogBytes,
                            owner(commit_or_bytes->LogBytes_0) == sv.me@,
                            sv.me@ == old(sv).me@,
                            absent(sv.h@@, sv.me@),
                            // step 3b
                            K == txn_in_of(table_data, &data, &read_files, old(sv).h@@),
                            K.r0 < old(sv).h@@.len(),
                            K.r0 >= 0,
                            views_eq(decode(commit_or_bytes->LogBytes_0), data.actions@),
                            puts_ok(K, *sv),
                            wl_coupled(*wl, K, *sv), wl.log@.consts() == old(wl).log@.consts(), old(wl).log@@.is_prefix_of(wl.log@@), // [port, DL7-2]
                            puts_lost(*sv),
                            old(sv).h@@.is_prefix_of(sv.h@@),
                            prepared_ok(K, sv.h@@),
                            K.iso == tp_iso(table_props(sv.h@@.take(K.r0 + 1))),
                            K.r0 <= snapshot_version(&read_snapshot) < sv.h@@.len(),
                            snap_h(&read_snapshot) == sv.h@@.take(snapshot_version(&read_snapshot) + 1),
                            forall|k: int| K.r0 < k <= snapshot_version(&read_snapshot) ==> #[trigger] checked(K, sv.h@@, k),
                        decreases total_retries + 1 - attempt_number,
                    {
                        Span::current().record("attempt", attempt_number);
                        let latest_version = log_store
                            .get_latest_version(read_snapshot.version(), sv) // [port, A26] the view, for the record
                            .await?;

                        if latest_version > read_snapshot.version() {
                            // If max_retries are set to 0, do not try to use the conflict checker to resolve the conflict
                            // and throw immediately
                            if max_retries == 0 {
                                warn!(
                                    base_version = read_snapshot.version(),
                                    latest_version = latest_version,
                                    "table updated but max_retries is 0, failing immediately"
                                );
                                return Err(TransactionError::MaxCommitAttempts(
                                    max_retries as i32,
                                )
                                .into());
                            }
                            warn!(
                                base_version = read_snapshot.version(),
                                latest_version = latest_version,
                                versions_behind = latest_version - read_snapshot.version(),
                                "table updated during transaction, checking for conflicts"
                            );
                            let mut steps = latest_version - read_snapshot.version();
                            let mut conflicts_checked = 0;
                            let ghost initial_steps = steps; // [port, diff-2]

                            // Need to check for conflicts with each version between the read_snapshot and
                            // the latest!
                            while steps != 0
                                invariant // [port, diff-2]
                                    steps <= latest_version - snapshot_version(&read_snapshot),
                                    snapshot_version(&read_snapshot) < latest_version < u64::MAX,
                                    initial_steps < 0x7fff_ffff,
                                    conflicts_checked + steps == initial_steps,
                                    sv.me@ == old(sv).me@,
                                    absent(sv.h@@, sv.me@),
                                    // step 3b
                                    K == txn_in_of(table_data, &data, &read_files, old(sv).h@@),
                                    K.r0 < old(sv).h@@.len(),
                                    K.r0 >= 0,
                                    views_eq(decode(commit_or_bytes->LogBytes_0), data.actions@),
                                    puts_ok(K, *sv),
                                    wl_coupled(*wl, K, *sv), wl.log@.consts() == old(wl).log@.consts(), old(wl).log@@.is_prefix_of(wl.log@@), // [port, DL7-2]
                            wl_coupled(*wl, K, *sv), wl.log@.consts() == old(wl).log@.consts(), old(wl).log@@.is_prefix_of(wl.log@@), // [port, DL7-2]
                                    puts_lost(*sv),
                                    old(sv).h@@.is_prefix_of(sv.h@@),
                                    prepared_ok(K, sv.h@@),
                                    K.iso == tp_iso(table_props(sv.h@@.take(K.r0 + 1))),
                                    K.r0 <= snapshot_version(&read_snapshot),
                                    latest_version - steps < sv.h@@.len(),
                                    snap_h(&read_snapshot) == sv.h@@.take(snapshot_version(&read_snapshot) + 1),
                                    forall|k: int| K.r0 < k <= latest_version - steps ==> #[trigger] checked(K, sv.h@@, k),
                                decreases steps,
                            {
                                conflicts_checked += 1;
                                let ghost sv_pre = *sv; // [port, diff-2]
                                let ghost s = snapshot_version(&read_snapshot) as int; // [port, diff-2]
                                let ghost k = (latest_version - steps) as int + 1; // [port, diff-2]
                                let summary = WinningCommitSummary::try_new(
                                    log_store.as_ref(),
                                    latest_version - steps,
                                    (latest_version - steps) + 1,
                                    sv, // [port, diff-2]
                                )
                                .await?;
                                proof { // [port, diff-2]
                                    lemma_grows_absent(sv_pre, *sv);
                                    lemma_puts_grow(K, sv_pre, *sv); lemma_wl_grow(*wl, K, sv_pre, *sv);
                                    lemma_grow(K, sv_pre.h@@, sv.h@@, k);
                                    lemma_take_prefix(sv_pre.h@@, sv.h@@, s + 1);
                                    lemma_prefix_trans(old(sv).h@@, sv_pre.h@@, sv.h@@);
                                    lemma_snapshot_bounds(K, sv.h@@, s);
                                }
                                let conflict_read_set = read_snapshot
                                    .snapshot()
                                    .conflict_read_set(log_store.as_ref())
                                    .await?;
                                let transaction_info = TransactionInfo::try_new(
                                    conflict_read_set,
                                    data.operation.read_predicate(),
                                    &data.actions,
                                    data.operation.read_whole_table(),
                                )?
                                .with_read_files(read_files.as_deref());
                                proof { transaction_info.lemma_read_files_spec(); } // [port, diff-2]
                                let conflict_checker = ConflictChecker::new(
                                    transaction_info,
                                    summary,
                                    Some(&data.operation),
                                );

                                match conflict_checker.check_conflicts() {
                                    Ok(_) => {
                                        proof { // [port, diff-2] version k passed: `checked`
                                            if decode(sv.h@@[k]).len() > 0 {
                                                assert(conflict_checker.check_in().iso == K.iso);
                                                assert(conflict_checker.check_in() == check_at(K, sv.h@@, s, k));
                                            }
                                            assert(check_ok_at(K, sv.h@@, s, k));
                                        }
                                    }
                                    Err(err) => {
                                        error!(
                                            conflicts_checked = conflicts_checked,
                                            error = %err,
                                            "conflict detected, aborting transaction"
                                        );
                                        return Err(TransactionError::CommitConflict(err).into());
                                    }
                                }
                                steps -= 1;
                            }
                            Span::current().record("conflicts_checked", conflicts_checked);
                            debug!(
                                conflicts_checked = conflicts_checked,
                                "all conflicts resolved, updating snapshot"
                            );
                            // Update snapshot to latest version after successful conflict check
                            let ghost sv_pre = *sv; // [port, diff-2]
                            read_snapshot
                                .update(&log_store, Some(latest_version), sv) // [port, diff-2] `sv`
                                .await?;
                            proof { // [port, diff-2]
                                lemma_grows_absent(sv_pre, *sv);
                                lemma_puts_grow(K, sv_pre, *sv); lemma_wl_grow(*wl, K, sv_pre, *sv);
                                lemma_grow(K, sv_pre.h@@, sv.h@@, latest_version as int + 1);
                                lemma_prefix_trans(old(sv).h@@, sv_pre.h@@, sv.h@@);
                            }
                        }
                        let version: Version = latest_version + 1;
                        *attempted_version = version; // [port, DT2] `attempted_version = version;`
                        Span::current().record("target_version", version);

                        // Calculate current retry count (attempt 1 = 0 retries, attempt 2 = 1 retry, etc.)
                        let current_retries = (attempt_number - 1) as u64;

                        // Update operationMetrics.numRetries in the serialized bytes
                        let updated_commit_or_bytes = match &commit_or_bytes {
                            CommitOrBytes::LogBytes(bytes) => {
                                let updated_bytes = if current_retries > 0 {
                                    CommitData::update_retry_count_in_bytes(bytes, current_retries)?
                                } else {
                                    bytes.clone()
                                };
                                CommitOrBytes::LogBytes(updated_bytes)
                            }
                            CommitOrBytes::TmpCommit(_path) => {
                                // For TmpCommit stores, keep original behavior for now
                                // (these stores write to tmp file first, then rename)
                                commit_or_bytes.clone()
                            }
                        };

                        let ghost sv0 = *sv; // [port, diff-2]
                        let ghost attempt_bytes = updated_commit_or_bytes->LogBytes_0; // [port, diff-2]
                        proof { lemma_lands(K, sv.h@@, version as int, attempt_bytes); } // [port, diff-2] the guarantee, before the put
                        let ghost wl0 = *wl; // [port, DL7-2]
                        wl_put(wl, Ghost(K), Ghost(*sv), Ghost(version as int), Ghost(attempt_bytes)); // [port, DL7-2] certified and recorded, before the put
                        match committer.commit(version, updated_commit_or_bytes, sv, &*wl).await { // [port, diff-2] `sv`
                            Ok(CommitResponse::Committed) => {
                                proof { // [port, diff-2]
                                    lemma_landed(sv0, *sv, version as int, attempt_bytes);
                                    lemma_mine_lands(K, sv0, *sv, version as int, attempt_bytes);
                                    lemma_puts_push(K, sv0, *sv, version as int, attempt_bytes); lemma_wl_push(*wl, wl0, K, sv0, *sv, version as int, attempt_bytes);
                                    lemma_prefix_trans(old(sv).h@@, sv0.h@@, sv.h@@);
                                    lemma_txn_in_of_stable(table_data, &data, &read_files, old(sv).h@@, sv.h@@);
                                }
                                info!(
                                    version = version,
                                    num_retries = attempt_number - 1,
                                    "transaction committed successfully"
                                );
                                return Ok(PostCommit {
                                    version,
                                    data,
                                    create_checkpoint: match post_commit { // [port, T3] `.map(..).unwrap_or_default()`
                                        Some(v) => v.create_checkpoint,
                                        None => false,
                                    },
                                    cleanup_expired_logs: match post_commit { // [port, T3] `.map(..).unwrap_or_default()`
                                        Some(v) => v.cleanup_expired_logs,
                                        None => None,
                                    },
                                    log_store,
                                    table_data: Some(Box::new(read_snapshot)),
                                    metrics: CommitMetrics {
                                        num_retries: (attempt_number - 1) as u64,
                                    },
                                });
                            }
                            Ok(CommitResponse::Conflict { .. })
                            | Err(TransactionError::VersionAlreadyExists(_)) => {
                                // [fix D1] The version may be this transaction's own commit: a create-only PUT that
                                // landed and was retried by the object store's client. Read it back.
                                let ghost sv1 = *sv; // [port, diff-2]
                                proof { // [port, diff-2]
                                    lemma_mine_lands(K, sv0, sv1, version as int, attempt_bytes);
                                    lemma_puts_push(K, sv0, sv1, version as int, attempt_bytes); lemma_wl_push(*wl, wl0, K, sv0, sv1, version as int, attempt_bytes);
                                }
                                let entry = match log_store.read_commit_entry(version, sv).await {
                                    Ok(entry) => entry,
                                    Err(e) => {
                                        proof { // [port, diff-2] the put may have landed: the guarantee holds of it
                                            lemma_mine_lands_grow(K, sv1, *sv);
                                            lemma_puts_grow(K, sv1, *sv); lemma_wl_grow(*wl, K, sv1, *sv);
                                            lemma_prefix_trans(old(sv).h@@, sv0.h@@, sv1.h@@);
                                            lemma_prefix_trans(old(sv).h@@, sv1.h@@, sv.h@@);
                                            lemma_txn_in_of_stable(table_data, &data, &read_files, old(sv).h@@, sv.h@@);
                                        }
                                        return Err(e);
                                    }
                                };
                                proof { // [port, diff-2]
                                    lemma_grows_trans(sv0, sv1, *sv, Some((version as int, attempt_bytes)));
                                    lemma_mine_lands_grow(K, sv1, *sv);
                                    lemma_puts_grow(K, sv1, *sv); lemma_wl_grow(*wl, K, sv1, *sv);
                                }
                                if let (Some(entry), CommitOrBytes::LogBytes(own)) = (&entry, commit_or_bytes) {
                                    if own_entry(entry, own) {
                                        proof { // [port, diff-2]
                                            lemma_landed(sv0, *sv, version as int, attempt_bytes);
                                            lemma_prefix_trans(old(sv).h@@, sv0.h@@, sv.h@@);
                                            lemma_txn_in_of_stable(table_data, &data, &read_files, old(sv).h@@, sv.h@@);
                                        }
                                            return Ok(PostCommit { // [fix D1] as the `Committed` arm
                                                version,
                                                data,
                                                create_checkpoint: match post_commit {
                                                    Some(v) => v.create_checkpoint,
                                                    None => false,
                                                },
                                                cleanup_expired_logs: match post_commit {
                                                    Some(v) => v.cleanup_expired_logs,
                                                    None => None,
                                                },
                                                log_store,
                                                table_data: Some(Box::new(read_snapshot)),
                                                metrics: CommitMetrics {
                                                    num_retries: (attempt_number - 1) as u64,
                                                },
                                            });
                                    }
                                }
                                proof { // [port, diff-2]
                                    lemma_not_landed(sv0, *sv, version as int, attempt_bytes);
                                    assert(put_lost(*sv, sv.puts@@.len() - 1));
                                    lemma_grow(K, sv0.h@@, sv.h@@, version as int);
                                    lemma_take_prefix(sv0.h@@, sv.h@@, snapshot_version(&read_snapshot) as int + 1);
                                    lemma_prefix_trans(old(sv).h@@, sv0.h@@, sv.h@@);
                                }
                                warn!(
                                    version = version,
                                    attempt = attempt_number,
                                    "version already exists, will retry"
                                );
                                // If the version already exists, loop through again and re-check
                                // conflicts
                                attempt_number += 1;
                            }
                            Err(err) => {
                                error!(
                                    version = version,
                                    error = %err,
                                    "commit failed, aborting"
                                );
                                proof { // [port, diff-2] the put may have landed: the guarantee holds of it
                                    lemma_mine_lands(K, sv0, *sv, version as int, attempt_bytes);
                                    lemma_puts_push(K, sv0, *sv, version as int, attempt_bytes); lemma_wl_push(*wl, wl0, K, sv0, *sv, version as int, attempt_bytes);
                                    lemma_prefix_trans(old(sv).h@@, sv0.h@@, sv.h@@);
                                    lemma_txn_in_of_stable(table_data, &data, &read_files, old(sv).h@@, sv.h@@);
                                }
                                return Err(err.into());
                            }
                        }
                    }

                    error!(
                        max_retries = max_retries,
                        "exceeded maximum commit attempts"
                    );
                    Err(TransactionError::MaxCommitAttempts(max_retries as i32).into())
                } // [port, DT2] `.instrument(commit_span).await`
            }
            let result: DeltaResult<PostCommit> = commit_with_retries( // [port, DT2] the block's captures, passed
                this.table_data,
                &committer,
                &commit_or_bytes,
                log_store,
                data,
                post_commit,
                max_retries,
                read_files,
                &mut attempted_version,
                sv, // [port, diff-2]
                wl, // [port, DL7-2]
            )
            .await;
            wl_finish(wl, Ghost(K), Ghost(*sv), Ghost(report_of(result))); // [port, DL7-2] the writer learns the history it ends with, and tells

            match result {
                Ok(post_commit) => Ok(post_commit),
                Err(err) => {
                    if let Err(abort_err) =
                        committer.abort(attempted_version, commit_or_bytes).await
                    {
                        warn!(error = %abort_err, "failed to abort commit attempt");
                    }
                    Err(err)
                }
            }
        } // [port, DT2] `})`
    }
}

impl<'a> PreparedCommit<'a> { // [DL8-3, A24] the real entry
    /// [DL8-3] The host's obligation at the real entry (gate class 2, port-audit.md §4): the commit is configured as
    /// the port covers it (`gate_ok`, port-audit.md §5), it was prepared against the store's history `h0` (its read
    /// snapshot replays `h0` up to the read version, its actions were built from that snapshot, its bytes are their
    /// JSON: `prepared`), and no version of `h0` carries its transaction id (`CommitData::new` draws a fresh one;
    /// D1's fix, host part).
    pub closed spec fn entry_ok(&self, h0: Seq<Bytes>) -> bool {
        &&& self.gate_ok()
        &&& absent(h0, self.txn_owner())
        &&& self.prepared(h0)
    }

    /// [DL8-3, A24] The real entry (`IntoFuture::into_future`'s body). It makes the writer's view of the store and its
    /// records (`StoreView::new`, empty) and the writer's ghost log (`WLog::new`, empty, bound to writer `i` and this
    /// transaction), lets the history the transaction was prepared against cross as the store's first answer (the
    /// host read that snapshot before the commit), and runs the commit loop. The glue's one obligation is `entry_ok`
    /// of the ghost history it names; the result is `into_future_body`'s theorem from that history, with the final
    /// view and log returned as ghost values.
    /// (The ghost arguments are plain `Ghost` values: a `Ghost(x)` pattern in an async fn's header is an internal
    /// Verus error.)
    pub async fn into_future_entry(self, h0: Ghost<Seq<Bytes>>, i: Ghost<int>)
        -> (out: (DeltaResult<PostCommit>, Ghost<StoreView>, Ghost<WLog>))
        requires
            self.entry_ok(h0@),
        ensures
            out.1@.me@ == self.txn_owner(),
            out.2@.log@.consts() == wconsts(i@, self.txn_owner(), self.txn_in(h0@)),
            writer_ok(WriterRun { me: self.txn_owner(), k: self.txn_in(h0@), sv: out.1@, report: report_of(out.0) }),
            wl_done(out.2@, self.txn_in(h0@), out.1@, report_of(out.0)),
            // [contract-framework 8.6] IOMatch at the step, against the log, in the library's forms: over this commit the
            // puts are the log's sends (equal) and every receipt of the log reads an answer of the store (among)
            crate::ports::deltars::coupling::writer::io_step(out.2@, out.1@),
            // [A26] the application channel: what crossed to the caller is the result returned, read as the log reads it
            out.2@.told@@ == seq![report_of(out.0)],
    {
        let ghost h0 = h0@;
        let ghost i = i@;
        let ghost me = self.txn_owner();
        let ghost K = self.txn_in(h0);
        let mut sv = StoreView::new(Ghost(h0), Ghost(me));
        proof {
            let s0 = sv;
            let x = SAns { answer: SAnswer::Snapshot, known: h0 };
            sv.recvd.borrow_mut().cross(seq![x]); // the snapshot's history crosses as the store's first answer
            crate::protocol::ghost_log_io::lemma_crossed_one(s0.recvd@@, sv.recvd@@, x);
        }
        let mut wl = WLog::new(Ghost(wconsts(i, me, K)));
        proof { lemma_wl_fresh(wl, K, sv); }
        let r = self.into_future_body(&mut sv, &mut wl).await;
        proof { crate::ports::deltars::coupling::writer::lemma_io_step(wl, sv); } // [8.6]
        (r, Ghost(sv), Ghost(wl))
    }
}

/// Represents items for the post commit hook
pub struct PostCommit {
    /// The winning version number of the commit
    pub version: Version,
    /// The data that was committed to the log store
    pub data: CommitData,
    create_checkpoint: bool,
    cleanup_expired_logs: Option<bool>,
    log_store: LogStoreRef,
    table_data: Option<Box<EagerSnapshot>>, // [port, T4] `dyn TableReference`
    metrics: CommitMetrics,
}

// [port, DT2] the `IntoFuture` impl of `PreparedCommit` (host glue, not verified): its body is the real entry
// `into_future_entry` [DL8-3]. Its ghost arguments are erased; the host's obligation on them is `entry_ok` (the
// history the commit was prepared against, and this transaction's fresh id), and the writer's index is free.
// Compiled in ordinary builds only: in a verification build, rustc's `Send` check of the boxed future reaches into the
// async fn before Verus's erasure is set up (an internal Verus error).
#[cfg(not(verus_keep_ghost))]
#[verifier::external]
impl<'a> IntoFuture for PreparedCommit<'a> {
    type Output = DeltaResult<PostCommit>;
    type IntoFuture = BoxFuture<'a, Self::Output>;

    fn into_future(self) -> Self::IntoFuture {
        Box::pin(async move { self.into_future_entry(Ghost::assume_new(), Ghost::assume_new()).await.0 }) // [DL8-3]
    }
}

} // verus! [port, T8]

// [port, T8] `thiserror::Error` for `TransactionError`
impl std::fmt::Display for TransactionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        std::fmt::Debug::fmt(self, f)
    }
}

impl std::error::Error for TransactionError {}
