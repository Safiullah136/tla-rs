//! [DL1] delta-rs `crate::logstore`: the log store handle (`LogStoreRef = Arc<dyn LogStore>`, T4: the host), the
//! commit payload (`CommitOrBytes`, `mod.rs:318-323`), `get_actions` and `commit_uri_from_version` (trusted), and the
//! ported `committer` module.
use std::sync::Arc;
use crate::ports::deltars::errors::{DeltaResult, DeltaTableError};
use crate::ports::deltars::kernel::{Action, Version};
use crate::ports::deltars::shims::bytes::Bytes;
use crate::ports::deltars::shims::object_store::path::Path;
use crate::ports::deltars::shims::object_store::DynObjectStore;
use vstd::prelude::*;

pub mod committer;

pub use committer::{CommitResponse, Committer, CommitStrategy, FileSystemCommitter, PayloadKind};

/// The log store (`dyn LogStore`; T4). Host.
#[derive(Debug)]
pub struct LogStoreHandle(());

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLogStoreHandle(LogStoreHandle);

pub type LogStoreRef = Arc<LogStoreHandle>;

pub type ObjectStoreRef = Arc<DynObjectStore>;

/// delta-rs `logstore/mod.rs:318-323`.
#[derive(Debug)]
pub enum CommitOrBytes {
    TmpCommit(Path),
    LogBytes(Bytes),
}

impl Clone for CommitOrBytes {
    /// The derived `Clone`, with its meaning (T6).
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
    {
        match self {
            CommitOrBytes::TmpCommit(p) => CommitOrBytes::TmpCommit(p.clone()),
            CommitOrBytes::LogBytes(b) => CommitOrBytes::LogBytes(b.clone()),
        }
    }
}

impl LogStoreHandle {
    /// `LogStore::get_latest_version`: listing (host contract, roadmap §2).
    #[verifier::external_body]
    ///
    /// Contract: a version between `current_version` and the true latest. Gate (port-audit.md §5): versions stay below
    /// `u64::MAX`, and the log grows by fewer than 2^31 versions while one commit retries.
    pub async fn get_latest_version(&self, current_version: Version) -> (r: DeltaResult<Version>)
        ensures
            r matches Ok(v) ==> current_version <= v < u64::MAX && v - current_version < 0x7fff_ffff,
    {
        unimplemented!("host: listing")
    }

    /// `LogStore::read_commit_entry`: the bytes of a version (host, gate class 2). Its errors are never a commit-conflict
    /// verdict (`definitive`).
    #[verifier::external_body]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub async fn read_commit_entry(&self, version: Version, sv: &mut crate::ports::deltars::coupling::store::StoreView) -> (r: DeltaResult<Option<Bytes>>)
        ensures
            crate::ports::deltars::coupling::store::grows_except(*old(sv), *final(sv), None),
            r matches Ok(Some(b)) ==> version < final(sv).h@@.len() && final(sv).h@@[version as int] == b,
            version < old(sv).h@@.len() ==> !(r matches Ok(None)),
            r matches Err(e) ==> !crate::ports::deltars::errors::definitive(e),
    {
        unimplemented!("host: object store")
    }

    /// `LogStore::object_store`.
    #[verifier::external_body]
    pub fn object_store(&self) -> ObjectStoreRef {
        unimplemented!("host: object store")
    }

    /// `LogStore::committer`: the default log store's (`default_logstore.rs:67-72`; T4).
    #[verifier::external_body]
    pub fn committer(&self) -> Arc<FileSystemCommitter> {
        unimplemented!("host: log store")
    }
}

/// delta-rs `logstore/mod.rs:903`: rename a temporary commit file into place with rename-if-not-exists (the
/// `TmpCommit` strategy; the default log store does not use it). Host.
#[verifier::external_body]
pub async fn write_commit_entry(storage: &DynObjectStore, version: Version, tmp_commit: &Path) -> Result<(), crate::ports::deltars::kernel::transaction::TransactionError> {
    unimplemented!("host: object store")
}

/// delta-rs `logstore/mod.rs:931`: delete a temporary commit file. Host.
#[verifier::external_body]
pub async fn abort_commit_entry(storage: &DynObjectStore, version: Version, tmp_commit: &Path) -> Result<(), crate::ports::deltars::kernel::transaction::TransactionError> {
    unimplemented!("host: object store")
}

/// delta-rs `logstore/mod.rs:714`: decode a commit entry (trusted: JSON). Its errors are not a commit-conflict verdict.
#[verifier::external_body]
pub fn get_actions(version: Version, commit_log_bytes: &Bytes) -> (r: Result<Vec<Action>, DeltaTableError>)
    ensures
        r matches Ok(v) ==> v@ == crate::ports::deltars::coupling::history::decode(*commit_log_bytes),
        r matches Err(e) ==> !crate::ports::deltars::errors::definitive(e),
{
    unimplemented!("host: JSON")
}

} // verus!

pub mod storage {
    pub mod utils {
        use crate::ports::deltars::kernel::Version;
        use crate::ports::deltars::shims::object_store::path::Path;
        use vstd::prelude::*;

        verus! {

        /// delta-rs `logstore/storage/utils.rs:19`: `_delta_log/<version:020>.json` (trusted: formatting).
        #[verifier::external_body]
        pub fn commit_uri_from_version(version: Option<Version>) -> (r: Path)
            ensures
                version matches Some(v) ==> crate::ports::deltars::shims::object_store::uri_version(r) == Some(v as int),
        {
            unimplemented!("host: path formatting")
        }

        } // verus!
    }
}
