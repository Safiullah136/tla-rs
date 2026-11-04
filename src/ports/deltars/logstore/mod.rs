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
#[derive(Debug, Clone)]
pub enum CommitOrBytes {
    TmpCommit(Path),
    LogBytes(Bytes),
}

impl LogStoreHandle {
    /// `LogStore::get_latest_version`: listing (host contract, roadmap §2).
    #[verifier::external_body]
    pub async fn get_latest_version(&self, current_version: Version) -> DeltaResult<Version> {
        unimplemented!("host: listing")
    }

    /// `LogStore::read_commit_entry`.
    #[verifier::external_body]
    pub async fn read_commit_entry(&self, version: Version) -> DeltaResult<Option<Bytes>> {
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

/// delta-rs `logstore/mod.rs:714`: decode a commit entry (trusted: JSON).
#[verifier::external_body]
pub fn get_actions(version: Version, commit_log_bytes: &Bytes) -> Result<Vec<Action>, DeltaTableError> {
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
        pub fn commit_uri_from_version(version: Option<Version>) -> Path {
            unimplemented!("host: path formatting")
        }

        } // verus!
    }
}
