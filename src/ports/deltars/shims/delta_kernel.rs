//! [DL1] delta_kernel (buoyant_kernel 0.28.1): the table features, isolation levels, table properties and the
//! Protocol and Metadata actions, as the ported files use them. `TableFeature` and `Protocol` are copies of the
//! kernel's definitions (`table_features/mod.rs:105-203`, `actions/mod.rs:568-583, 819-841`); `Metadata` is opaque.

pub mod table_features {
    use vstd::prelude::*;

    verus! {

    /// buoyant_kernel `table_features/mod.rs:105-203` (serde and strum attributes dropped; `TimestampNanos` is under
    /// the `nanosecond-timestamps` feature, which the port does not enable).
    #[derive(Debug, Clone, PartialEq, Eq, Hash)]
    pub enum TableFeature {
        AppendOnly,
        Invariants,
        CheckConstraints,
        ChangeDataFeed,
        GeneratedColumns,
        IdentityColumns,
        InCommitTimestamp,
        RowTracking,
        DomainMetadata,
        IcebergCompatV1,
        IcebergCompatV2,
        IcebergCompatV3,
        ClusteredTable,
        MaterializePartitionColumns,
        AllowColumnDefaults,
        CatalogManaged,
        CatalogOwnedPreview,
        ColumnMapping,
        DeletionVectors,
        TimestampWithoutTimezone,
        TypeWidening,
        TypeWideningPreview,
        V2Checkpoint,
        VacuumProtocolCheck,
        VariantType,
        VariantTypePreview,
        VariantShredding,
        VariantShreddingPreview,
        AdaptiveMetadataPreview,
        GeospatialType,
        Unknown(String),
    }

    /// `TableFeature` obeys vstd's hash-table key model (derived `Hash` and `Eq`; trusted, T7).
    pub broadcast proof fn axiom_table_feature_obeys_key_model()
        ensures
            #[trigger] vstd::std_specs::hash::obeys_key_model::<TableFeature>(),
    {
        admit();
    }

    } // verus!

    impl std::fmt::Display for TableFeature {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(f, "{self:?}")
        }
    }
}

pub mod table_properties {
    use vstd::prelude::*;

    verus! {

    /// buoyant_kernel `table_properties/mod.rs:326`: `Serializable` is the default.
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub enum IsolationLevel {
        Serializable,
        WriteSerializable,
        SnapshotIsolation,
    }

    impl Default for IsolationLevel {
        fn default() -> Self {
            IsolationLevel::Serializable
        }
    }

    /// The table properties the ported files read (`delta.isolationLevel`, `delta.appendOnly`).
    #[derive(Debug, Clone)]
    pub struct TableProperties {
        pub isolation_level: Option<IsolationLevel>,
        pub append_only: Option<bool>,
    }

    } // verus!
}

pub mod actions {
    use super::table_features::TableFeature;
    use vstd::prelude::*;

    #[derive(Debug, Clone)]
    pub struct Metadata(Vec<String>);

    impl Metadata {
        /// delta-kernel `Metadata::partition_columns`.
        pub fn partition_columns(&self) -> &[String] {
            &self.0
        }
    }

    verus! {

    #[verifier::external_type_specification]
    #[verifier::external_body]
    pub struct ExMetadata(Metadata);

    pub assume_specification[ Metadata::partition_columns ](m: &Metadata) -> &[String];

    pub assume_specification[ <Metadata as Clone>::clone ](m: &Metadata) -> (r: Metadata)
        ensures
            r == *m;

    /// buoyant_kernel `actions/mod.rs:568-583` (serde attributes dropped).
    #[derive(Debug)]
    pub struct Protocol {
        pub(crate) min_reader_version: i32,
        pub(crate) min_writer_version: i32,
        pub(crate) reader_features: Option<Vec<TableFeature>>,
        pub(crate) writer_features: Option<Vec<TableFeature>>,
    }

    impl Clone for Protocol {
        /// The derived `Clone`, with its meaning (T6).
        #[verifier::external_body]
        fn clone(&self) -> (r: Self)
            ensures
                r == *self,
        {
            Protocol {
                min_reader_version: self.min_reader_version,
                min_writer_version: self.min_writer_version,
                reader_features: self.reader_features.clone(),
                writer_features: self.writer_features.clone(),
            }
        }
    }

    impl Protocol {
        /// buoyant_kernel `actions/mod.rs:819-841`.
        pub fn min_reader_version(&self) -> i32 {
            self.min_reader_version
        }

        pub fn min_writer_version(&self) -> i32 {
            self.min_writer_version
        }

        pub fn reader_features(&self) -> Option<&[TableFeature]> {
            match &self.reader_features {
                Some(v) => Some(v.as_slice()),
                None => None,
            } // [port, T9] `self.reader_features.as_deref()`
        }

        pub fn writer_features(&self) -> Option<&[TableFeature]> {
            match &self.writer_features {
                Some(v) => Some(v.as_slice()),
                None => None,
            } // [port, T9] `self.writer_features.as_deref()`
        }
    }

    } // verus!
}
