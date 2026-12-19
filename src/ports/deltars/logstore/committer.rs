//! [DL1] Port of delta-rs `crates/core/src/logstore/committer.rs` (lines 1-182) at the pin of third_party/delta-rs.lock.
//! Edits are marked `[port, T..]` and registered in docs/ghost-log/delta-rs/port-audit.md.

//! Commit authority for a [`LogStore`](super::LogStore).
//!
//! A [`Committer`] ratifies one version of the Delta log. The commit loop in
//! [`CommitBuilder`](crate::kernel::transaction::CommitBuilder) prepares the payload, asks the
//! committer to commit it, and owns the retry and conflict-resolution loop. A committer must not
//! retry on its own: for an operation-scoped store a retry against stale state would be wrong.
//!
//! The trait mirrors `delta_kernel::committer::Committer`.

use std::sync::{Arc, OnceLock};

use crate::ports::deltars::shims::{object_store, tracing}; // [port, T1] the external crates are the shims
use vstd::prelude::*; // [port]

use object_store::{Attributes, Error as ObjectStoreError, DynObjectStore as ObjectStore, PutOptions, TagSet}; // [port, T4]
use tracing::*;

use super::CommitOrBytes;
use super::storage::utils::commit_uri_from_version;
use crate::ports::deltars::DeltaTableError; // [port, T9-import]
use crate::ports::deltars::kernel::Version; // [port, T9-import]
use crate::ports::deltars::kernel::transaction::TransactionError; // [port, T9-import]
use crate::ports::deltars::coupling::store::{StoreView, owner, grows_except}; // [port, diff-2]

verus! { // [port, T8]

/// How a caller must prepare the payload it hands to [`Committer::commit`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PayloadKind {
    /// The committer accepts the serialized commit as bytes and writes them atomically.
    Bytes,
    /// The committer expects a temporary file under `_delta_log/` and moves it into place.
    TmpCommit,
}

/// Outcome of one commit attempt.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommitResponse {
    /// The version was ratified.
    Committed,
    /// Another writer already ratified this version. The caller checks for conflicts and retries.
    Conflict {
        /// The version that already exists.
        version: Version,
    },
}

} // verus! [port, T4] Verus has no `async fn` in a trait: the trait is outside, its one impl is inherent below

/// Ratifies commit versions for a Delta table.
///
/// Implementations must be atomic per version: exactly one caller can commit a given version,
/// every other caller receives [`CommitResponse::Conflict`]. Implementations must not retry.
pub trait Committer: Send + Sync { // [port, T4] `#[async_trait]` dropped
    /// Commit `payload` as `version`. Returns [`CommitResponse::Conflict`] when the version
    /// already exists.
    async fn commit(
        &self,
        version: Version,
        payload: CommitOrBytes,
    ) -> Result<CommitResponse, TransactionError>;

    /// Release the resources of a commit attempt that did not succeed, for example a temporary
    /// commit file. Never called for an attempt that returned [`CommitResponse::Conflict`] while
    /// the caller still retries with the same payload.
    async fn abort(&self, version: Version, payload: CommitOrBytes)
    -> Result<(), TransactionError>;

    /// How the caller must prepare the payload.
    fn payload_kind(&self) -> PayloadKind;
}

verus! { // [port, T8]

/// How a [`FileSystemCommitter`] writes the commit file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CommitStrategy {
    /// Put the commit bytes with a create-only (put-if-absent) request.
    ConditionalPut,
    /// Rename a temporary commit file into place with rename-if-not-exists.
    TmpCommit,
}

impl CommitStrategy {
    /// The payload the strategy needs.
    pub fn payload_kind(self) -> PayloadKind {
        match self {
            CommitStrategy::ConditionalPut => PayloadKind::Bytes,
            CommitStrategy::TmpCommit => PayloadKind::TmpCommit,
        }
    }
}

#[verifier::external_body] // [port, T6] a `static OnceLock`
fn put_options() -> (r: &'static PutOptions) // [port, diff-2]
    ensures
        r.mode is Create,
{
    static PUT_OPTS: OnceLock<PutOptions> = OnceLock::new();
    PUT_OPTS.get_or_init(|| PutOptions {
        mode: object_store::PutMode::Create,
        tags: TagSet::default(),
        attributes: Attributes::default(),
        extensions: Default::default(),
    })
}

/// [`Committer`] that ratifies versions through the atomic primitives of an [`ObjectStore`]
/// rooted at the table root. This is the commit authority of every store that is not managed by
/// a catalog.
#[derive(Debug, Clone)]
pub struct FileSystemCommitter {
    store: Arc<ObjectStore>, // [port, T4] `dyn ObjectStore`
    strategy: CommitStrategy,
}

impl FileSystemCommitter {
    /// [port, diff-2] The strategy, as a spec value.
    pub closed spec fn strategy_spec(&self) -> CommitStrategy {
        self.strategy
    }

    /// Create a committer over `store`, which must be rooted at the table root.
    pub fn new(store: Arc<ObjectStore>, strategy: CommitStrategy) -> Self { // [port, T4] `dyn ObjectStore`
        Self { store, strategy }
    }

    /// The strategy this committer uses.
    pub fn strategy(&self) -> CommitStrategy {
        self.strategy
    }
}

#[verifier::external_body] // [port, T8] `format!`
fn payload_mismatch(expected: PayloadKind, strategy: CommitStrategy) -> TransactionError {
    let msg = format!(
        "commit payload does not match the committer: {strategy:?} requires a {expected:?} payload"
    );
    TransactionError::LogStoreError {
        source: crate::ports::deltars::shims::DynError::new(DeltaTableError::Generic(msg.clone())), // [port, DT1]
        msg,
    }
}

impl FileSystemCommitter { // [port, T4] `impl Committer for FileSystemCommitter`
    #[verifier::deprecated_postcondition_mut_ref_style(false)] // [port, diff-2]
    pub async fn commit(
        &self,
        version: Version,
        payload: CommitOrBytes,
        sv: &mut StoreView, // [port, diff-2]
        wl: &crate::ports::deltars::coupling::writer::WLog, // [port, DL7-2] the writer's ghost log (was the transaction, [SB-4]): the put is its last record
    ) -> (r: Result<CommitResponse, TransactionError>) // [port, diff-2]
        requires
            self.strategy_spec() == CommitStrategy::ConditionalPut,
            payload is LogBytes,
            owner(payload->LogBytes_0) == old(sv).me@,
            version as int <= old(sv).h@@.len(),
            // [DL7-2] the send rule: the request stands in the writer's log as its last segment's send. The segment was
            // certified as the writer's action before the record ([SB-4]'s guarantee `lands` is what certified it)
            crate::ports::deltars::coupling::writer::put_recorded(*wl, version as int, payload->LogBytes_0),
        ensures
            grows_except(*old(sv), *final(sv), Some((version as int, payload->LogBytes_0))),
            crate::ports::deltars::coupling::store::rx_grows(*old(sv), *final(sv)), // [DL8] the store's answer crossed the receive record
            r matches Ok(CommitResponse::Committed) ==> version < final(sv).h@@.len() && final(sv).h@@[version as int] == payload->LogBytes_0,
            r matches Ok(CommitResponse::Conflict { .. }) ==> version < final(sv).h@@.len(),
            r matches Err(e) ==> !(e is CommitConflict) && !(e is MaxCommitAttempts) && !(e is VersionAlreadyExists),
    {
        match (self.strategy, payload) {
            (CommitStrategy::ConditionalPut, CommitOrBytes::LogBytes(bytes)) => {
                match self
                    .store
                    .put_opts(
                        &commit_uri_from_version(Some(version)),
                        bytes.into(),
                        put_options().clone(),
                        sv, // [port, diff-2]
                        wl, // [port, DL7-2]
                    )
                    .await
                {
                    Ok(_) => Ok(CommitResponse::Committed),
                    Err(ObjectStoreError::AlreadyExists { .. }) => {
                        warn!(version, "commit entry already exists");
                        Ok(CommitResponse::Conflict { version })
                    }
                    Err(err) => Err(TransactionError::from(err)),
                }
            }
            (CommitStrategy::TmpCommit, CommitOrBytes::TmpCommit(tmp_commit)) => {
                match super::write_commit_entry(self.store.as_ref(), version, &tmp_commit).await {
                    Ok(()) => Ok(CommitResponse::Committed),
                    Err(TransactionError::VersionAlreadyExists(version)) => {
                        Ok(CommitResponse::Conflict { version })
                    }
                    Err(err) => Err(err),
                }
            }
            (strategy, _) => Err(payload_mismatch(strategy.payload_kind(), strategy)),
        }
    }

    pub async fn abort( // [port, T4] `pub`
        &self,
        version: Version,
        payload: CommitOrBytes,
    ) -> Result<(), TransactionError> {
        match payload {
            CommitOrBytes::LogBytes(_) => Ok(()),
            CommitOrBytes::TmpCommit(tmp_commit) => {
                super::abort_commit_entry(self.store.as_ref(), version, &tmp_commit).await
            }
        }
    }

    pub fn payload_kind(&self) -> PayloadKind { // [port, T4] `pub`
        self.strategy.payload_kind()
    }
}

} // verus! [port, T8]
