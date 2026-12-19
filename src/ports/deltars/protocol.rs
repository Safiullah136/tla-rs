//! [DL1] delta-rs `crate::protocol` (`protocol/mod.rs`): `DeltaOperation` (232-400) and `SaveMode` (519-528), with
//! the three methods the commit path calls copied verbatim (`changes_data` 452-475, `read_predicate` 489-499,
//! `read_whole_table` 501-508). Field types the commit path never looks into are opaque; serde attributes dropped.
use std::collections::HashMap;
use crate::ports::deltars::kernel::{Metadata, Protocol, Version};
use vstd::prelude::*;

#[derive(Debug, Clone)]
pub struct StructField(());
#[derive(Debug, Clone)]
pub struct Url(());
#[derive(Debug, Clone)]
pub struct Constraint(());
#[derive(Debug, Clone)]
pub struct TableFeatures(());
#[derive(Debug, Clone)]
pub struct MergePredicate(());
#[derive(Debug, Clone)]
pub struct OutputMode(());
#[derive(Debug, Clone)]
pub struct TableMetadataUpdate(());

verus! {

#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExStructField(StructField);
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExUrl(Url);
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExConstraint(Constraint);
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTableFeatures(TableFeatures);
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExMergePredicate(MergePredicate);
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExOutputMode(OutputMode);
#[verifier::external_type_specification]
#[verifier::external_body]
pub struct ExTableMetadataUpdate(TableMetadataUpdate);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SaveMode {
    Append,
    Overwrite,
    ErrorIfExists,
    Ignore,
}

#[derive(Debug, Clone)]
pub enum DeltaOperation {
    AddColumn { fields: Vec<StructField> },
    Create { mode: SaveMode, location: Url, protocol: Protocol, metadata: Metadata },
    Convert { num_files: i64, partition_by: Vec<String>, collect_stats: bool },
    Write { mode: SaveMode, partition_by: Option<Vec<String>>, predicate: Option<String> },
    Delete { predicate: Option<String> },
    Update { predicate: Option<String> },
    AddConstraint { constraints: Vec<Constraint> },
    AddFeature { name: Vec<TableFeatures> },
    DropConstraint { name: String },
    Merge {
        predicate: Option<String>,
        merge_predicate: Option<String>,
        matched_predicates: Vec<MergePredicate>,
        not_matched_predicates: Vec<MergePredicate>,
        not_matched_by_source_predicates: Vec<MergePredicate>,
    },
    StreamingUpdate { output_mode: OutputMode, query_id: String, epoch_id: i64 },
    SetTableProperties { properties: HashMap<String, String> },
    Optimize { predicate: Option<String>, target_size: i64 },
    FileSystemCheck {},
    Restore { version: Option<Version>, datetime: Option<i64> },
    VacuumStart { retention_check_enabled: bool, specified_retention_millis: Option<i64>, default_retention_millis: i64 },
    VacuumEnd { status: String },
    UpdateFieldMetadata { fields: Vec<StructField> },
    UpdateTableMetadata { metadata_update: TableMetadataUpdate },
    DropColumnNotNull { column: StructField },
}

impl DeltaOperation {

    /// Denotes if the operation changes the data contained in the table
    pub fn changes_data(&self) -> bool {
        match self {
            Self::Optimize { .. }
            | Self::UpdateFieldMetadata { .. }
            | Self::UpdateTableMetadata { .. }
            | Self::DropColumnNotNull { .. }
            | Self::SetTableProperties { .. }
            | Self::AddColumn { .. }
            | Self::AddFeature { .. }
            | Self::VacuumStart { .. }
            | Self::VacuumEnd { .. }
            | Self::AddConstraint { .. }
            | Self::DropConstraint { .. } => false,
            Self::Create { .. }
            | Self::Convert { .. }
            | Self::FileSystemCheck {}
            | Self::StreamingUpdate { .. }
            | Self::Write { .. }
            | Self::Delete { .. }
            | Self::Merge { .. }
            | Self::Update { .. }
            | Self::Restore { .. } => true,
        }
    }


    /// [DL2] What `read_predicate` returns.
    pub open spec fn read_predicate_spec(&self) -> Option<String> {
        match self {
            Self::Write { predicate, .. } => *predicate,
            Self::Delete { predicate, .. } => *predicate,
            Self::Update { predicate, .. } => *predicate,
            Self::Merge { predicate, .. } => *predicate,
            _ => None,
        }
    }

    /// [DL2] What `read_whole_table` returns.
    pub open spec fn read_whole_table_spec(&self) -> bool {
        match self {
            Self::Merge { predicate, .. } => predicate is None,
            _ => false,
        }
    }

    /// Get predicate expression applied when the operation reads data from the table.
    pub fn read_predicate(&self) -> (r: Option<String>)
        ensures
            r == self.read_predicate_spec(),
    {
        match self {
            // TODO add more operations
            Self::Write { predicate, .. } => predicate.clone(),
            Self::Delete { predicate, .. } => predicate.clone(),
            Self::Update { predicate, .. } => predicate.clone(),
            Self::Merge { predicate, .. } => predicate.clone(),
            _ => None,
        }
    }


    /// Denotes if the operation reads the entire table
    pub fn read_whole_table(&self) -> (r: bool)
        ensures
            r == self.read_whole_table_spec(),
    {
        match self {
            // Predicate is none -> Merge operation had to join full source and target
            Self::Merge { predicate, .. } if predicate.is_none() => true,
            _ => false,
        }
    }
}

} // verus!
