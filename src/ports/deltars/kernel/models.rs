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

#[derive(Debug, Clone)]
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

#[derive(Debug, Clone, Default)]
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

#[derive(Debug, Clone, Default)]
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

#[derive(Debug, Clone, Default)]
pub struct AddCDCFile {
    pub path: String,
    pub size: i64,
    pub partition_values: HashMap<String, Option<String>>,
    pub data_change: bool,
    pub tags: Option<HashMap<String, Option<String>>>,
}

#[derive(Debug, Clone, Default)]
pub struct Transaction {
    pub app_id: String,
    pub version: i64,
    pub last_updated: Option<i64>,
}

#[derive(Debug, Clone, Default)]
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

#[derive(Debug, Clone, Default)]
pub struct DomainMetadata {
    pub domain: String,
    pub configuration: String,
    pub removed: bool,
}

} // verus!
