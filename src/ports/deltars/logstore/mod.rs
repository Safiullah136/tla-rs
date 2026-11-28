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
    /// `LogStore::get_latest_version`: listing. [A26] A receive wrapper, as `read_commit_entry`: it forwards to the
    /// host's log store (`host_get_latest_version`, trusted, gate class 2) and the receive record gains the answer.
    /// The listing tells nothing of the history: the writer's view and its puts are as they were.
    ///
    /// Contract: a version between `current_version` and the true latest. Gate (port-audit.md §5): versions stay below
    /// `u64::MAX`, and the log grows by fewer than 2^31 versions while one commit retries.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub async fn get_latest_version(&self, current_version: Version, sv: &mut crate::ports::deltars::coupling::store::StoreView) -> (r: DeltaResult<Version>)
        ensures
            r matches Ok(v) ==> current_version <= v < u64::MAX && v - current_version < 0x7fff_ffff,
            final(sv).h == old(sv).h, final(sv).me == old(sv).me, final(sv).puts == old(sv).puts,
            crate::protocol::ghost_log_io::recvd_gains(old(sv).recvd@@, final(sv).recvd@@, seq![crate::ports::deltars::coupling::store::SAns {
                answer: crate::ports::deltars::coupling::store::SAnswer::List { from: current_version as int, got: list_got(r) }, known: final(sv).h@@ }]),
            crate::ports::deltars::coupling::store::grows_except(*old(sv), *final(sv), None),
            crate::ports::deltars::coupling::store::rx_grows(*old(sv), *final(sv)),
    {
        let r = host_get_latest_version(self, current_version).await; // [A26, port] was the trusted body `unimplemented!`
        proof {
            let s1 = *sv;
            let x = crate::ports::deltars::coupling::store::SAns { answer: crate::ports::deltars::coupling::store::SAnswer::List { from: current_version as int, got: list_got(r) }, known: sv.h@@ };
            sv.recvd.borrow_mut().cross(seq![x]); // [A26] the answer crosses
            crate::protocol::ghost_log_io::lemma_crossed_one(s1.recvd@@, sv.recvd@@, x);
            crate::ports::deltars::coupling::store::lemma_rx_cross(s1, *sv, x);
        }
        r
    }

    /// `LogStore::read_commit_entry`: the bytes of a version. Its errors are never a commit-conflict verdict
    /// (`definitive`). [DL8, A24] The receive wrapper: it forwards to the host's log store (`host_read_commit_entry`,
    /// trusted, gate class 2) and the receive record gains the answer, with the history the writer then knows.
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub async fn read_commit_entry(&self, version: Version, sv: &mut crate::ports::deltars::coupling::store::StoreView) -> (r: DeltaResult<Option<Bytes>>)
        ensures
            crate::ports::deltars::coupling::store::grows_except(*old(sv), *final(sv), None),
            r matches Ok(Some(b)) ==> version < final(sv).h@@.len() && final(sv).h@@[version as int] == b,
            version < old(sv).h@@.len() ==> !(r matches Ok(None)),
            r matches Err(e) ==> !crate::ports::deltars::errors::definitive(e),
            crate::protocol::ghost_log_io::recvd_gains(old(sv).recvd@@, final(sv).recvd@@, seq![crate::ports::deltars::coupling::store::SAns {
                answer: crate::ports::deltars::coupling::store::SAnswer::Read { v: version as int, got: read_got(r) }, known: final(sv).h@@ }]),
            crate::ports::deltars::coupling::store::rx_grows(*old(sv), *final(sv)),
    {
        let r = host_read_commit_entry(self, version, sv).await; // [DL8, port] was the trusted body `unimplemented!`
        proof {
            let s1 = *sv;
            let x = crate::ports::deltars::coupling::store::SAns { answer: crate::ports::deltars::coupling::store::SAnswer::Read { v: version as int, got: read_got(r) }, known: sv.h@@ };
            sv.recvd.borrow_mut().cross(seq![x]); // [DL8] the answer crosses
            crate::protocol::ghost_log_io::lemma_crossed_one(s1.recvd@@, sv.recvd@@, x);
            crate::ports::deltars::coupling::store::lemma_rx_cross(s1, *sv, x);
        }
        r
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

/// [DL8] The bytes a read answered with, if any.
pub open spec fn read_got(r: DeltaResult<Option<Bytes>>) -> Option<Bytes> {
    match r { Ok(Some(b)) => Some(b), _ => None }
}

/// [A26] What a listing answered: the version, or none.
pub open spec fn list_got(r: DeltaResult<Version>) -> Option<int> {
    match r { Ok(v) => Some(v as int), _ => None }
}

/// [A26, port] The host's log store: `LogStore::get_latest_version`, the listing (gate class 2). Trusted; it touches
/// no record (`get_latest_version`, the wrapper, extends the receive record).
#[verifier::external_body]
pub async fn host_get_latest_version(store: &LogStoreHandle, current_version: Version) -> (r: DeltaResult<Version>)
    ensures
        r matches Ok(v) ==> current_version <= v < u64::MAX && v - current_version < 0x7fff_ffff,
{
    unimplemented!("host: listing")
}

/// [DL8, port] The host's log store: `LogStore::read_commit_entry`, the bytes of a version (gate class 2). Trusted;
/// its contract is the answer and what it tells of the history; it touches neither record (`read_commit_entry`, the
/// wrapper, extends the receive record).
#[verifier::external_body]
#[verifier::deprecated_postcondition_mut_ref_style(false)]
pub async fn host_read_commit_entry(store: &LogStoreHandle, version: Version, sv: &mut crate::ports::deltars::coupling::store::StoreView) -> (r: DeltaResult<Option<Bytes>>)
    ensures
        crate::ports::deltars::coupling::store::grows_except(*old(sv), *final(sv), None),
        final(sv).recvd == old(sv).recvd,
        r matches Ok(Some(b)) ==> version < final(sv).h@@.len() && final(sv).h@@[version as int] == b,
        version < old(sv).h@@.len() ==> !(r matches Ok(None)),
        r matches Err(e) ==> !crate::ports::deltars::errors::definitive(e),
{
    unimplemented!("host: object store")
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
