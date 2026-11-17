//! [DL1] delta-rs `crate::kernel`: the action types (`models.rs`, a slice of `kernel/models`), the snapshot types
//! the commit path reads (`snapshot.rs`, host), `ProtocolExt`, and the ported `transaction` module.
use std::collections::HashSet;
use vstd::prelude::*;

pub mod models;
pub mod snapshot;
pub mod transaction;

pub use crate::ports::deltars::shims::delta_kernel::actions::{Metadata, Protocol};
pub use crate::ports::deltars::shims::delta_kernel::table_features::TableFeature;
pub use crate::ports::deltars::shims::delta_kernel::table_properties::IsolationLevel;
pub use models::*;
pub use snapshot::*;

/// `delta_kernel::Version`.
pub type Version = u64;

pub mod protocol_ext;
pub use protocol_ext::*;

/// delta-rs `kernel/schema`: the schema and the two type scans the protocol checker calls (host).
pub struct Schema(Vec<StructFieldRef>);

pub struct StructFieldRef(());

impl Schema {
    pub fn fields(&self) -> std::slice::Iter<'_, StructFieldRef> {
        self.0.iter()
    }
}

pub fn contains_timestampntz<'a>(fields: impl Iterator<Item = &'a StructFieldRef>) -> bool {
    unimplemented!("host: schema")
}

pub fn contains_variant<'a>(fields: impl Iterator<Item = &'a StructFieldRef>) -> bool {
    unimplemented!("host: schema")
}
