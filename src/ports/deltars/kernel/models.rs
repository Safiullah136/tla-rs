//! [DL1] delta-rs `kernel/models/{mod.rs,actions.rs}`: the `Action` enum (`mod.rs:18-28`) and the action structs
//! it carries (`actions.rs`: `Add` 1015-1062, `Remove` 1064-1112, `AddCDCFile` 1115-1137, `Transaction` 1139-1150,
//! `CommitInfo` 1176-1227, `DomainMetadata` 1229-1236), serde attributes dropped. Deletion-vector descriptors and
//! JSON values are opaque.
use std::collections::HashMap;
use crate::ports::deltars::kernel::{IsolationLevel, Metadata, Protocol, Version};
use crate::ports::deltars::shims::serde_json;
use vstd::prelude::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeletionVectorDescriptor(());

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExDeletionVectorDescriptor(DeletionVectorDescriptor);

#[derive(Debug)]
pub enum Action {
    Metadata(Metadata),
    Protocol(Protocol),
    Add(Add),
    Remove(Remove),
    Cdc(AddCDCFile),
    Txn(Transaction),
    CommitInfo(CommitInfo),
    DomainMetadata(DomainMetadata),
}

#[derive(Debug, Default)]
pub struct Add {
    pub path: String,
    pub partition_values: HashMap<String, Option<String>>,
    pub size: i64,
    pub modification_time: i64,
    pub data_change: bool,
    pub stats: Option<String>,
    pub tags: Option<HashMap<String, Option<String>>>,
    pub deletion_vector: Option<DeletionVectorDescriptor>,
    pub base_row_id: Option<i64>,
    pub default_row_commit_version: Option<i64>,
    pub clustering_provider: Option<String>,
}

#[derive(Debug, Default)]
pub struct Remove {
    pub path: String,
    pub data_change: bool,
    pub deletion_timestamp: Option<i64>,
    pub extended_file_metadata: Option<bool>,
    pub partition_values: Option<HashMap<String, Option<String>>>,
    pub size: Option<i64>,
    pub tags: Option<HashMap<String, Option<String>>>,
    pub deletion_vector: Option<DeletionVectorDescriptor>,
    pub base_row_id: Option<i64>,
    pub default_row_commit_version: Option<i64>,
}

#[derive(Debug, Default)]
pub struct AddCDCFile {
    pub path: String,
    pub size: i64,
    pub partition_values: HashMap<String, Option<String>>,
    pub data_change: bool,
    pub tags: Option<HashMap<String, Option<String>>>,
}

#[derive(Debug, Default)]
pub struct Transaction {
    pub app_id: String,
    pub version: i64,
    pub last_updated: Option<i64>,
}

#[derive(Debug, Default)]
pub struct CommitInfo {
    pub timestamp: Option<i64>,
    pub in_commit_timestamp: Option<i64>,
    pub user_id: Option<String>,
    pub user_name: Option<String>,
    pub operation: Option<String>,
    pub operation_parameters: Option<HashMap<String, serde_json::Value>>,
    pub read_version: Option<Version>,
    pub isolation_level: Option<IsolationLevel>,
    pub is_blind_append: Option<bool>,
    pub engine_info: Option<String>,
    pub info: HashMap<String, serde_json::Value>,
    pub user_metadata: Option<String>,
}

#[derive(Debug, Default)]
pub struct DomainMetadata {
    pub domain: String,
    pub configuration: String,
    pub removed: bool,
}


impl Clone for Action {
    /// The derived `Clone` (field-wise), with its meaning (T6: Verus gives a derived non-`Copy` clone no specification).
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
    {
        match self {
            Action::Metadata(x) => Action::Metadata(x.clone()),
            Action::Protocol(x) => Action::Protocol(x.clone()),
            Action::Add(x) => Action::Add(x.clone()),
            Action::Remove(x) => Action::Remove(x.clone()),
            Action::Cdc(x) => Action::Cdc(x.clone()),
            Action::Txn(x) => Action::Txn(x.clone()),
            Action::CommitInfo(x) => Action::CommitInfo(x.clone()),
            Action::DomainMetadata(x) => Action::DomainMetadata(x.clone()),
        }
    }
}

impl Clone for Add {
    /// The derived `Clone` (field-wise), with its meaning (T6: Verus gives a derived non-`Copy` clone no specification).
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
    {
        clone_fields_add(self)
    }
}

impl Clone for Remove {
    /// The derived `Clone` (field-wise), with its meaning (T6: Verus gives a derived non-`Copy` clone no specification).
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
    {
        clone_fields_remove(self)
    }
}

impl Clone for AddCDCFile {
    /// The derived `Clone` (field-wise), with its meaning (T6: Verus gives a derived non-`Copy` clone no specification).
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
    {
        clone_fields_addcdcfile(self)
    }
}

impl Clone for Transaction {
    /// The derived `Clone` (field-wise), with its meaning (T6: Verus gives a derived non-`Copy` clone no specification).
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
    {
        clone_fields_transaction(self)
    }
}

impl Clone for CommitInfo {
    /// The derived `Clone` (field-wise), with its meaning (T6: Verus gives a derived non-`Copy` clone no specification).
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
    {
        clone_fields_commitinfo(self)
    }
}

impl Clone for DomainMetadata {
    /// The derived `Clone` (field-wise), with its meaning (T6: Verus gives a derived non-`Copy` clone no specification).
    #[verifier::external_body]
    fn clone(&self) -> (r: Self)
        ensures
            r == *self,
    {
        clone_fields_domainmetadata(self)
    }
}

} // verus!

// The field-wise clones behind the `Clone` impls above (what `#[derive(Clone)]` generates).
fn clone_fields_add(a: &Add) -> Add {
    Add { path: a.path.clone(), partition_values: a.partition_values.clone(), size: a.size, modification_time: a.modification_time, data_change: a.data_change, stats: a.stats.clone(), tags: a.tags.clone(), deletion_vector: a.deletion_vector.clone(), base_row_id: a.base_row_id, default_row_commit_version: a.default_row_commit_version, clustering_provider: a.clustering_provider.clone() }
}
fn clone_fields_remove(r: &Remove) -> Remove {
    Remove { path: r.path.clone(), data_change: r.data_change, deletion_timestamp: r.deletion_timestamp, extended_file_metadata: r.extended_file_metadata, partition_values: r.partition_values.clone(), size: r.size, tags: r.tags.clone(), deletion_vector: r.deletion_vector.clone(), base_row_id: r.base_row_id, default_row_commit_version: r.default_row_commit_version }
}
fn clone_fields_addcdcfile(c: &AddCDCFile) -> AddCDCFile {
    AddCDCFile { path: c.path.clone(), size: c.size, partition_values: c.partition_values.clone(), data_change: c.data_change, tags: c.tags.clone() }
}
fn clone_fields_transaction(t: &Transaction) -> Transaction {
    Transaction { app_id: t.app_id.clone(), version: t.version, last_updated: t.last_updated }
}
fn clone_fields_commitinfo(c: &CommitInfo) -> CommitInfo {
    CommitInfo { timestamp: c.timestamp, in_commit_timestamp: c.in_commit_timestamp, user_id: c.user_id.clone(), user_name: c.user_name.clone(), operation: c.operation.clone(), operation_parameters: c.operation_parameters.clone(), read_version: c.read_version, isolation_level: c.isolation_level, is_blind_append: c.is_blind_append, engine_info: c.engine_info.clone(), info: c.info.clone(), user_metadata: c.user_metadata.clone() }
}
fn clone_fields_domainmetadata(d: &DomainMetadata) -> DomainMetadata {
    DomainMetadata { domain: d.domain.clone(), configuration: d.configuration.clone(), removed: d.removed }
}
