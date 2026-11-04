//! [DL1] delta-rs `kernel/snapshot`: the snapshot the commit path reads (`EagerSnapshot`, `Snapshot`,
//! `ConflictReadSet`, `LogDataHandler`). Host: snapshot replay is delta-kernel's (roadmap §2). Every function here is
//! trusted; DL2 gives them their contract (the snapshot at version v is the replay of versions 0..v).
use std::marker::PhantomData;
use crate::ports::deltars::kernel::{Add, Metadata, Protocol, Version};
use crate::ports::deltars::logstore::LogStoreHandle;
use crate::ports::deltars::shims::delta_kernel::table_properties::TableProperties;
use crate::ports::deltars::errors::DeltaResult;
use vstd::prelude::*;

#[derive(Debug, Clone)]
pub struct EagerSnapshot(());

#[derive(Debug)]
pub struct Snapshot(());

pub struct ConflictReadSet<'a>(PhantomData<&'a ()>);

pub struct LogDataHandler<'a>(PhantomData<&'a ()>);

/// An Arrow schema (`arrow_schema::SchemaRef`).
#[derive(Debug, Clone)]
pub struct ArrowSchemaRef(());

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExEagerSnapshot(EagerSnapshot);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExSnapshot(Snapshot);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExConflictReadSet<'a>(ConflictReadSet<'a>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExLogDataHandler<'a>(LogDataHandler<'a>);

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExArrowSchemaRef(ArrowSchemaRef);

pub assume_specification[ <EagerSnapshot as Clone>::clone ](s: &EagerSnapshot) -> (r: EagerSnapshot)
    ensures
        r == *s;

/// The version a snapshot is at (host view, DL1).
pub uninterp spec fn snapshot_version(s: &EagerSnapshot) -> Version;

/// The live files a conflict read set exposes, as `Add`s (host view, DL2).
pub uninterp spec fn crs_files<'a>(c: &ConflictReadSet<'a>) -> Seq<Add>;

/// The files a log-data handle exposes (host view, DL2).
pub uninterp spec fn ldh_files<'a>(l: &LogDataHandler<'a>) -> Seq<Add>;

/// The protocol in force at a conflict read set's snapshot, and at a log-data handle's (host view, DL2).
pub uninterp spec fn crs_protocol<'a>(c: &ConflictReadSet<'a>) -> Protocol;

pub uninterp spec fn ldh_protocol<'a>(l: &LogDataHandler<'a>) -> Protocol;

impl EagerSnapshot {
    /// `TableReference::eager_snapshot` for the one implementation the verified code sees (T4).
    pub fn eager_snapshot(&self) -> &EagerSnapshot {
        self
    }

    #[verifier::external_body]
    pub fn version(&self) -> (r: Version)
        ensures
            r == snapshot_version(self),
    {
        unimplemented!("host: snapshot")
    }

    #[verifier::external_body]
    pub fn snapshot(&self) -> &Snapshot {
        unimplemented!("host: snapshot")
    }

    #[verifier::external_body]
    pub fn protocol(&self) -> &Protocol {
        unimplemented!("host: snapshot")
    }

    #[verifier::external_body]
    pub fn metadata(&self) -> &Metadata {
        unimplemented!("host: snapshot")
    }

    #[verifier::external_body]
    pub fn table_properties(&self) -> &TableProperties {
        unimplemented!("host: snapshot")
    }

    /// `EagerSnapshot::try_new`: the snapshot at `version` (the latest if `None`).
    #[verifier::external_body]
    pub async fn try_new(log_store: &LogStoreHandle, version: Option<Version>) -> (r: DeltaResult<Self>)
        ensures
            r matches Ok(s) ==> (version matches Some(v) ==> snapshot_version(&s) == v),
    {
        unimplemented!("host: snapshot replay")
    }

    /// `EagerSnapshot::update`: advance to `version`.
    #[verifier::external_body]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub async fn update(&mut self, log_store: &LogStoreHandle, version: Option<Version>) -> (r: DeltaResult<()>)
        ensures
            r is Ok ==> (version matches Some(v) ==> snapshot_version(final(self)) == v),
    {
        unimplemented!("host: snapshot replay")
    }
}

impl Snapshot {
    /// `Snapshot::conflict_read_set`: the files and properties a conflict check reads.
    #[verifier::external_body]
    pub async fn conflict_read_set(&self, log_store: &LogStoreHandle) -> DeltaResult<ConflictReadSet<'_>> {
        unimplemented!("host: snapshot")
    }
}

impl<'a> ConflictReadSet<'a> {
    #[verifier::external_body]
    pub fn log_data(&self) -> (r: LogDataHandler<'_>)
        ensures
            ldh_files(&r) == crs_files(self),
            ldh_protocol(&r) == crs_protocol(self),
    {
        unimplemented!("host: snapshot")
    }
}

impl<'a> LogDataHandler<'a> {
    #[verifier::external_body]
    pub fn read_schema(&self) -> ArrowSchemaRef {
        unimplemented!("host: snapshot")
    }

    #[verifier::external_body]
    pub fn metadata(&self) -> &Metadata {
        unimplemented!("host: snapshot")
    }

    #[verifier::external_body]
    pub fn table_properties(&self) -> &TableProperties {
        unimplemented!("host: snapshot")
    }

    #[verifier::external_body]
    pub fn protocol(&self) -> (r: &Protocol)
        ensures
            *r == ldh_protocol(self),
    {
        unimplemented!("host: snapshot")
    }

    /// `self.into_iter().map(|f| f.to_add())`: every live file of the snapshot, as an `Add` (T11).
    #[verifier::external_body]
    pub fn file_adds(&self) -> (r: Vec<Add>)
        ensures
            r@ == ldh_files(self),
    {
        unimplemented!("host: snapshot")
    }
}

} // verus!
