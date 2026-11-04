//! [DL1] Port of delta-rs `crates/core/src/kernel/transaction/protocol.rs` (lines 1-351) at the pin of third_party/delta-rs.lock.
//! Edits are marked `[port, T..]` and registered in docs/ghost-log/delta-rs/port-audit.md.

use std::collections::HashSet;
use std::sync::LazyLock;

// [port] trusted (gate class 1b): the protocol checker is outside `verus!`; its result is the spec's `supports`
use crate::ports::deltars::shims::{delta_kernel, tracing}; // [port, T1] the external crates are the shims

use delta_kernel::table_features::TableFeature;

use super::{TableReference, TransactionError};
#[cfg(feature = "nanosecond-timestamps")]
use crate::kernel::contains_timestamp_nanos;
use crate::ports::deltars::kernel::{ // [port, T9-import]
    Action, EagerSnapshot, Protocol, ProtocolExt as _, Schema, contains_timestampntz,
    contains_variant,
};
use crate::ports::deltars::protocol::DeltaOperation; // [port, T9-import]
use crate::ports::deltars::table::config::TablePropertiesExt as _; // [port, T9-import]

use tracing::log::*;

static READER_V2: LazyLock<HashSet<TableFeature>> =
    LazyLock::new(|| HashSet::from_iter([TableFeature::ColumnMapping]));
static READER_V3: LazyLock<HashSet<TableFeature>> =
    LazyLock::new(|| HashSet::from_iter([TableFeature::DeletionVectors]));
#[cfg(all())] // [port, DT0] feature "datafusion" on
static WRITER_V2: LazyLock<HashSet<TableFeature>> =
    LazyLock::new(|| HashSet::from_iter([TableFeature::AppendOnly, TableFeature::Invariants]));
// Invariants cannot work in the default builds where datafusion is not present currently, this
// feature configuration ensures that the writer doesn't pretend otherwise
#[cfg(any())] // [port, DT0] feature "datafusion" on
static WRITER_V2: LazyLock<HashSet<TableFeature>> =
    LazyLock::new(|| HashSet::from_iter([TableFeature::AppendOnly]));
static WRITER_V3: LazyLock<HashSet<TableFeature>> = LazyLock::new(|| {
    HashSet::from_iter([
        TableFeature::AppendOnly,
        TableFeature::Invariants,
        TableFeature::CheckConstraints,
    ])
});
static WRITER_V4: LazyLock<HashSet<TableFeature>> = LazyLock::new(|| {
    HashSet::from_iter([
        TableFeature::AppendOnly,
        TableFeature::Invariants,
        TableFeature::CheckConstraints,
        TableFeature::ChangeDataFeed,
        TableFeature::GeneratedColumns,
    ])
});
static WRITER_V5: LazyLock<HashSet<TableFeature>> = LazyLock::new(|| {
    HashSet::from_iter([
        TableFeature::AppendOnly,
        TableFeature::Invariants,
        TableFeature::CheckConstraints,
        TableFeature::ChangeDataFeed,
        TableFeature::GeneratedColumns,
        TableFeature::ColumnMapping,
    ])
});
static WRITER_V6: LazyLock<HashSet<TableFeature>> = LazyLock::new(|| {
    HashSet::from_iter([
        TableFeature::AppendOnly,
        TableFeature::Invariants,
        TableFeature::CheckConstraints,
        TableFeature::ChangeDataFeed,
        TableFeature::GeneratedColumns,
        TableFeature::ColumnMapping,
        TableFeature::IdentityColumns,
    ])
});

pub struct ProtocolChecker {
    reader_features: HashSet<TableFeature>,
    writer_features: HashSet<TableFeature>,
}

impl ProtocolChecker {
    /// Create a new protocol checker.
    pub fn new(
        reader_features: HashSet<TableFeature>,
        writer_features: HashSet<TableFeature>,
    ) -> Self {
        Self {
            reader_features,
            writer_features,
        }
    }

    pub fn default_reader_version(&self) -> i32 {
        1
    }

    pub fn default_writer_version(&self) -> i32 {
        2
    }

    /// Check append-only at the high level (operation level)
    pub fn check_append_only(&self, snapshot: &EagerSnapshot) -> Result<(), TransactionError> {
        if snapshot.table_properties().append_only() {
            return Err(TransactionError::DeltaTableAppendOnly);
        }
        Ok(())
    }

    fn check_can_write_feature(
        &self,
        snapshot: &EagerSnapshot,
        contains_feature: bool,
        feature: TableFeature,
    ) -> Result<(), TransactionError> {
        let required_features: Option<&[TableFeature]> =
            match snapshot.protocol().min_writer_version() {
                0..=6 => None,
                _ => snapshot.protocol().writer_features(),
            };

        if let Some(table_features) = required_features {
            if !table_features.contains(&feature) && contains_feature {
                return Err(TransactionError::TableFeaturesRequired(feature));
            }
        } else if contains_feature {
            return Err(TransactionError::TableFeaturesRequired(feature));
        }
        Ok(())
    }

    /// Check can write_timestamp_ntz
    pub fn check_can_write_timestamp_ntz(
        &self,
        snapshot: &EagerSnapshot,
        schema: &Schema,
    ) -> Result<(), TransactionError> {
        trace!(
            "checking if snapshot v{} can write timestampntz",
            snapshot.version()
        );
        self.check_can_write_feature(
            snapshot,
            contains_timestampntz(schema.fields()),
            TableFeature::TimestampWithoutTimezone,
        )
    }

    #[cfg(feature = "nanosecond-timestamps")]
    /// Check can write_timestamp_nanos.
    /// Requires both timestampNanos and timestampNtz features.
    pub fn check_can_write_timestamp_nanos(
        &self,
        snapshot: &EagerSnapshot,
        schema: &Schema,
    ) -> Result<(), TransactionError> {
        trace!(
            "checking if snapshot v{} can write timestampnanos",
            snapshot.version()
        );
        let contains_nanos = contains_timestamp_nanos(schema.fields());
        self.check_can_write_feature(snapshot, contains_nanos, TableFeature::TimestampNanos)?;
        self.check_can_write_feature(
            snapshot,
            contains_nanos,
            TableFeature::TimestampWithoutTimezone,
        )
    }

    /// Check can write variant
    pub fn check_can_write_variant(
        &self,
        snapshot: &EagerSnapshot,
        schema: &Schema,
    ) -> Result<(), TransactionError> {
        trace!(
            "checking if snapshot v{} can write variant",
            snapshot.version()
        );
        let contains_variant = contains_variant(schema.fields());
        let required_features: Option<&[TableFeature]> =
            match snapshot.protocol().min_writer_version() {
                0..=6 => None,
                _ => snapshot.protocol().writer_features(),
            };

        let has_variant_feature = |features: &[TableFeature]| {
            features.contains(&TableFeature::VariantType)
                || features.contains(&TableFeature::VariantTypePreview)
        };

        if let Some(table_features) = required_features {
            if !has_variant_feature(table_features) && contains_variant {
                return Err(TransactionError::TableFeaturesRequired(
                    TableFeature::VariantType,
                ));
            }
        } else if contains_variant {
            return Err(TransactionError::TableFeaturesRequired(
                TableFeature::VariantType,
            ));
        }

        Ok(())
    }

    /// Check if delta-rs can read form the given delta table.
    pub fn can_read_from(&self, snapshot: &dyn TableReference) -> Result<(), TransactionError> {
        self.can_read_from_protocol(snapshot.protocol())
    }

    pub fn can_read_from_protocol(&self, protocol: &Protocol) -> Result<(), TransactionError> {
        trace!(
            "validating that min reader version {} can be read",
            protocol.min_reader_version()
        );

        let required_features: Option<HashSet<TableFeature>> = match protocol.min_reader_version() {
            0 | 1 => None,
            2 => Some(READER_V2.clone()),
            3 => protocol
                .reader_features_set()
                .or_else(|| Some(READER_V3.clone())),
            _ => protocol.reader_features_set(),
        };
        trace!("my reader features: {:?}", self.reader_features);
        trace!("desired reader features: {required_features:?}");
        if let Some(features) = required_features {
            let mut diff = features.difference(&self.reader_features).peekable();
            if diff.peek().is_some() {
                return Err(TransactionError::UnsupportedTableFeatures(
                    diff.cloned().collect(),
                ));
            }
        };
        Ok(())
    }

    /// Check if delta-rs can write to the given delta table.
    pub fn can_write_to(&self, snapshot: &dyn TableReference) -> Result<(), TransactionError> {
        // NOTE: writers must always support all required reader features
        self.can_read_from(snapshot)?;
        let min_writer_version = snapshot.protocol().min_writer_version();

        let required_features: Option<HashSet<TableFeature>> = match min_writer_version {
            0 | 1 => None,
            2 => Some(WRITER_V2.clone()),
            3 => Some(WRITER_V3.clone()),
            4 => Some(WRITER_V4.clone()),
            5 => Some(WRITER_V5.clone()),
            6 => Some(WRITER_V6.clone()),
            _ => snapshot.protocol().writer_features_set(),
        };

        trace!("my writer features: {:?}", self.writer_features);
        trace!("required writer features: {required_features:?}");

        if let Some(features) = required_features {
            let mut diff = features.difference(&self.writer_features).peekable();
            if diff.peek().is_some() {
                return Err(TransactionError::UnsupportedTableFeatures(
                    diff.cloned().collect(),
                ));
            }
        };
        Ok(())
    }

    pub fn can_commit(
        &self,
        snapshot: &dyn TableReference,
        actions: &[Action],
        operation: &DeltaOperation,
    ) -> Result<(), TransactionError> {
        self.can_write_to(snapshot)?;

        // https://github.com/delta-io/delta/blob/master/PROTOCOL.md#append-only-tables
        let append_only_enabled = if snapshot.protocol().min_writer_version() < 2 {
            false
        } else if snapshot.protocol().min_writer_version() < 7 {
            snapshot.config().append_only()
        } else {
            snapshot
                .protocol()
                .writer_features()
                .ok_or(TransactionError::TableFeaturesRequired(
                    TableFeature::AppendOnly,
                ))?
                .contains(&TableFeature::AppendOnly)
                && snapshot.config().append_only()
        };
        if append_only_enabled {
            match operation {
                DeltaOperation::Restore { .. } | DeltaOperation::FileSystemCheck { .. } => {}
                _ => {
                    actions.iter().try_for_each(|action| match action {
                        Action::Remove(remove) if remove.data_change => {
                            Err(TransactionError::DeltaTableAppendOnly)
                        }
                        _ => Ok(()),
                    })?;
                }
            }
        }

        Ok(())
    }
}

/// The global protocol checker instance to validate table versions and features.
///
/// This instance is used by default in all transaction operations, since feature
/// support is not configurable but rather decided at compile time.
///
/// As we implement new features, we need to update this instance accordingly.
/// resulting version support is determined by the supported table feature set.
pub static INSTANCE: LazyLock<ProtocolChecker> = LazyLock::new(|| {
    let mut reader_features = HashSet::new();
    reader_features.insert(TableFeature::TimestampWithoutTimezone);
    reader_features.insert(TableFeature::DeletionVectors);
    reader_features.insert(TableFeature::VariantType);
    reader_features.insert(TableFeature::VariantTypePreview);
    reader_features.insert(TableFeature::V2Checkpoint);
    reader_features.insert(TableFeature::CatalogManaged);
    reader_features.insert(TableFeature::VacuumProtocolCheck);
    #[cfg(feature = "nanosecond-timestamps")]
    reader_features.insert(TableFeature::TimestampNanos);
    #[cfg(all())] // [port, DT0] feature "datafusion" on
    {
        reader_features.insert(TableFeature::ColumnMapping);
    }

    let mut writer_features = HashSet::new();
    writer_features.insert(TableFeature::AppendOnly);
    writer_features.insert(TableFeature::TimestampWithoutTimezone);
    #[cfg(feature = "nanosecond-timestamps")]
    writer_features.insert(TableFeature::TimestampNanos);
    writer_features.insert(TableFeature::VariantType);
    writer_features.insert(TableFeature::VariantTypePreview);
    writer_features.insert(TableFeature::V2Checkpoint);
    #[cfg(all())] // [port, DT0] feature "datafusion" on
    {
        writer_features.insert(TableFeature::ChangeDataFeed);
        writer_features.insert(TableFeature::Invariants);
        writer_features.insert(TableFeature::CheckConstraints);
        writer_features.insert(TableFeature::GeneratedColumns);
        writer_features.insert(TableFeature::ColumnMapping);
    }
    writer_features.insert(TableFeature::DeletionVectors);
    // writer_features.insert(TableFeature::IdentityColumns);
    // `checkpointProtection` is a writer-only feature which constrains checkpoint
    // creation and metadata cleanup, neither of which this crate performs when
    // writing. delta-rs only ever appends data, so it can safely claim support
    // (see https://github.com/delta-io/delta-rs/issues/4462). There is no named
    // kernel variant yet, so use the Unknown representation.
    writer_features.insert(TableFeature::Unknown("checkpointProtection".to_owned()));

    ProtocolChecker::new(reader_features, writer_features)
});
