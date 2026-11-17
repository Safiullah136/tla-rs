//! [DL1] delta-rs `kernel/snapshot`: the snapshot the commit path reads (`EagerSnapshot`, `Snapshot`,
//! `ConflictReadSet`, `LogDataHandler`). Host: snapshot replay is delta-kernel's (roadmap §2). Every function here is
//! trusted; DL2 gives them their contract (the snapshot at version v is the replay of versions 0..v): each object
//! exposes the history prefix it replays (`snap_h`, `crs_h`, ...), and its files, protocol and table properties are
//! the replay's (`coupling/history.rs`: `table_files`, `table_proto`, `table_props`).
use std::marker::PhantomData;
use crate::ports::deltars::kernel::{Add, Metadata, Protocol, Version};
use crate::ports::deltars::logstore::LogStoreHandle;
use crate::ports::deltars::shims::delta_kernel::table_properties::TableProperties;
use crate::ports::deltars::errors::DeltaResult;
use crate::ports::deltars::coupling::history::{table_files, table_proto, table_props};
use crate::ports::deltars::coupling::store::{grows_except, StoreView};
use crate::ports::deltars::shims::bytes::Bytes;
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

/// The history prefix each snapshot object replays (host views, DL2 step 3b).
pub uninterp spec fn snap_h(s: &EagerSnapshot) -> Seq<Bytes>;

pub uninterp spec fn snapshot_h(s: &Snapshot) -> Seq<Bytes>;

pub uninterp spec fn crs_h<'a>(c: &ConflictReadSet<'a>) -> Seq<Bytes>;

pub uninterp spec fn ldh_h<'a>(l: &LogDataHandler<'a>) -> Seq<Bytes>;

/// The live files a conflict read set exposes, as `Add`s.
pub open spec fn crs_files<'a>(c: &ConflictReadSet<'a>) -> Seq<Add> {
    table_files(crs_h(c))
}

/// The files a log-data handle exposes.
pub open spec fn ldh_files<'a>(l: &LogDataHandler<'a>) -> Seq<Add> {
    table_files(ldh_h(l))
}

/// The protocol in force at a conflict read set's snapshot, and at a log-data handle's.
pub open spec fn crs_protocol<'a>(c: &ConflictReadSet<'a>) -> Protocol {
    table_proto(crs_h(c))
}

pub open spec fn ldh_protocol<'a>(l: &LogDataHandler<'a>) -> Protocol {
    table_proto(ldh_h(l))
}

impl EagerSnapshot {
    /// `TableReference::eager_snapshot` for the one implementation the verified code sees (T4).
    pub fn eager_snapshot(&self) -> (r: &EagerSnapshot)
        ensures
            *r == *self,
    {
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
    pub fn snapshot(&self) -> (r: &Snapshot)
        ensures
            snapshot_h(r) == snap_h(self),
    {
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

    /// `EagerSnapshot::try_new`: the snapshot at `version` (the latest if `None`), replaying the store's versions.
    #[verifier::external_body]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub async fn try_new(log_store: &LogStoreHandle, version: Option<Version>, sv: &mut StoreView) -> (r: DeltaResult<Self>)
        ensures
            grows_except(*old(sv), *final(sv), None),
            r matches Ok(s) ==> (version matches Some(v) ==> snapshot_version(&s) == v
                && v < final(sv).h@@.len() && snap_h(&s) == final(sv).h@@.take(v + 1)),
            r matches Err(e) ==> !crate::ports::deltars::errors::definitive(e),
    {
        unimplemented!("host: snapshot replay")
    }

    /// `EagerSnapshot::update`: advance to `version`, replaying the store's versions up to it.
    #[verifier::external_body]
    #[verifier::deprecated_postcondition_mut_ref_style(false)]
    pub async fn update(&mut self, log_store: &LogStoreHandle, version: Option<Version>, sv: &mut StoreView) -> (r: DeltaResult<()>)
        ensures
            grows_except(*old(sv), *final(sv), None),
            r is Ok ==> (version matches Some(v) ==> snapshot_version(final(self)) == v
                && v < final(sv).h@@.len() && snap_h(final(self)) == final(sv).h@@.take(v + 1)),
            r matches Err(e) ==> !crate::ports::deltars::errors::definitive(e),
    {
        unimplemented!("host: snapshot replay")
    }
}

impl Snapshot {
    /// `Snapshot::conflict_read_set`: the files and properties a conflict check reads.
    #[verifier::external_body]
    pub async fn conflict_read_set(&self, log_store: &LogStoreHandle) -> (r: DeltaResult<ConflictReadSet<'_>>)
        ensures
            r matches Ok(c) ==> crs_h(&c) == snapshot_h(self),
            r matches Err(e) ==> !crate::ports::deltars::errors::definitive(e),
    {
        unimplemented!("host: snapshot")
    }
}

impl<'a> ConflictReadSet<'a> {
    #[verifier::external_body]
    pub fn log_data(&self) -> (r: LogDataHandler<'_>)
        ensures
            ldh_h(&r) == crs_h(self),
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
    pub fn table_properties(&self) -> (r: &TableProperties)
        ensures
            *r == table_props(ldh_h(self)),
    {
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
