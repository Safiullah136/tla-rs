//! [DL1] delta_kernel (buoyant_kernel 0.28.1): the table features, isolation levels, table properties and the
//! Protocol and Metadata actions, as the ported files use them. `TableFeature` and `Protocol` are copies of the
//! kernel's definitions (`table_features/mod.rs:105-203`, `actions/mod.rs:568-583, 819-841`); `Metadata` is opaque.

pub mod table_features {
    use vstd::prelude::*;

    verus! {

    /// buoyant_kernel `table_features/mod.rs:105-203` (serde and strum attributes dropped; `TimestampNanos` is under
    /// the `nanosecond-timestamps` feature, which the port does not enable).
    #[derive(Debug, PartialEq, Eq, Hash)]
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

    impl Clone for TableFeature {
        /// The derived `Clone`, written out, with its meaning (T6).
        #[verifier::external_body]
        fn clone(&self) -> (r: Self)
            ensures
                r == *self,
        {
            match self {
                TableFeature::AppendOnly => TableFeature::AppendOnly,
                TableFeature::Invariants => TableFeature::Invariants,
                TableFeature::CheckConstraints => TableFeature::CheckConstraints,
                TableFeature::ChangeDataFeed => TableFeature::ChangeDataFeed,
                TableFeature::GeneratedColumns => TableFeature::GeneratedColumns,
                TableFeature::IdentityColumns => TableFeature::IdentityColumns,
                TableFeature::InCommitTimestamp => TableFeature::InCommitTimestamp,
                TableFeature::RowTracking => TableFeature::RowTracking,
                TableFeature::DomainMetadata => TableFeature::DomainMetadata,
                TableFeature::IcebergCompatV1 => TableFeature::IcebergCompatV1,
                TableFeature::IcebergCompatV2 => TableFeature::IcebergCompatV2,
                TableFeature::IcebergCompatV3 => TableFeature::IcebergCompatV3,
                TableFeature::ClusteredTable => TableFeature::ClusteredTable,
                TableFeature::MaterializePartitionColumns => TableFeature::MaterializePartitionColumns,
                TableFeature::AllowColumnDefaults => TableFeature::AllowColumnDefaults,
                TableFeature::CatalogManaged => TableFeature::CatalogManaged,
                TableFeature::CatalogOwnedPreview => TableFeature::CatalogOwnedPreview,
                TableFeature::ColumnMapping => TableFeature::ColumnMapping,
                TableFeature::DeletionVectors => TableFeature::DeletionVectors,
                TableFeature::TimestampWithoutTimezone => TableFeature::TimestampWithoutTimezone,
                TableFeature::TypeWidening => TableFeature::TypeWidening,
                TableFeature::TypeWideningPreview => TableFeature::TypeWideningPreview,
                TableFeature::V2Checkpoint => TableFeature::V2Checkpoint,
                TableFeature::VacuumProtocolCheck => TableFeature::VacuumProtocolCheck,
                TableFeature::VariantType => TableFeature::VariantType,
                TableFeature::VariantTypePreview => TableFeature::VariantTypePreview,
                TableFeature::VariantShredding => TableFeature::VariantShredding,
                TableFeature::VariantShreddingPreview => TableFeature::VariantShreddingPreview,
                TableFeature::AdaptiveMetadataPreview => TableFeature::AdaptiveMetadataPreview,
                TableFeature::GeospatialType => TableFeature::GeospatialType,
                TableFeature::Unknown(x) => TableFeature::Unknown(x.clone()),
            }
        }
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
        pub min_reader_version: i32, // private in delta-kernel; `pub` in the shim so that its accessors carry specifications
        pub min_writer_version: i32,
        pub reader_features: Option<Vec<TableFeature>>,
        pub writer_features: Option<Vec<TableFeature>>,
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
        pub fn min_reader_version(&self) -> (r: i32)
            ensures
                r == self.min_reader_version,
        {
            self.min_reader_version
        }

        pub fn min_writer_version(&self) -> (r: i32)
            ensures
                r == self.min_writer_version,
        {
            self.min_writer_version
        }

        pub fn reader_features(&self) -> (r: Option<&[TableFeature]>)
            ensures
                r is Some == self.reader_features is Some,
                r matches Some(f) ==> f@ == self.reader_features->0@,
        {
            match &self.reader_features {
                Some(v) => Some(v.as_slice()),
                None => None,
            } // [port, T9] `self.reader_features.as_deref()`
        }

        pub fn writer_features(&self) -> (r: Option<&[TableFeature]>)
            ensures
                r is Some == self.writer_features is Some,
                r matches Some(f) ==> f@ == self.writer_features->0@,
        {
            match &self.writer_features {
                Some(v) => Some(v.as_slice()),
                None => None,
            } // [port, T9] `self.writer_features.as_deref()`
        }

        /// delta-rs `ProtocolExt::reader_features_set` (`kernel/models/actions.rs:223-226`), inherent so that it carries its
        /// specification; the trait method of `kernel/protocol_ext.rs` is the same code (T3).
        pub fn reader_features_set(&self) -> (r: Option<std::collections::HashSet<TableFeature>>)
            ensures
                r is Some == self.reader_features is Some,
                r matches Some(h) ==> h@ == fset(self.reader_features),
        {
            match self.reader_features() {
                Some(features) => Some(crate::ports::deltars::kernel::protocol_ext::feature_set(features)),
                None => None,
            }
        }

        /// delta-rs `ProtocolExt::writer_features_set` (`kernel/models/actions.rs:228-231`).
        pub fn writer_features_set(&self) -> (r: Option<std::collections::HashSet<TableFeature>>)
            ensures
                r is Some == self.writer_features is Some,
                r matches Some(h) ==> h@ == fset(self.writer_features),
        {
            match self.writer_features() {
                Some(features) => Some(crate::ports::deltars::kernel::protocol_ext::feature_set(features)),
                None => None,
            }
        }
    }

    /// The feature set a protocol lists (none listed: empty).
    pub open spec fn fset(f: Option<Vec<TableFeature>>) -> Set<TableFeature> {
        match f {
            Some(v) => v@.to_set(),
            None => Set::empty(),
        }
    }

    /// `p` asks no more of a client than `q`: versions and listed features (what `check_protocol_compatibility` compares).
    pub open spec fn proto_le(p: Protocol, q: Protocol) -> bool {
        &&& p.min_reader_version <= q.min_reader_version
        &&& p.min_writer_version <= q.min_writer_version
        &&& fset(p.reader_features).subset_of(fset(q.reader_features))
        &&& fset(p.writer_features).subset_of(fset(q.writer_features))
    }

    } // verus!
}
