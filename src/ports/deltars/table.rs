//! [DL1] delta-rs `crate::table::config` (`table/config.rs:216, 247, 254-256, 296-298`): the two table properties the
//! commit path reads, as delta-rs defines them over delta-kernel's `TableProperties`.
pub mod config {
    use crate::ports::deltars::shims::delta_kernel::table_properties::{IsolationLevel, TableProperties};
    use vstd::prelude::*;

    verus! {

    pub trait TablePropertiesExt {
        fn append_only(&self) -> bool;
        fn isolation_level(&self) -> IsolationLevel;
    }

    impl TablePropertiesExt for TableProperties {
        fn append_only(&self) -> bool {
            self.append_only.unwrap_or(false)
        }

        fn isolation_level(&self) -> IsolationLevel {
            match self.isolation_level {
                Some(l) => l,
                None => IsolationLevel::Serializable,
            } // [port, T9] `self.isolation_level.unwrap_or_default()`
        }
    }

    } // verus!
}
