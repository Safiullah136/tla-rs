//! [DL1] delta-rs `crate::table::config` (`table/config.rs:216, 247, 254-256, 296-298`): the two table properties the
//! commit path reads, as delta-rs defines them over delta-kernel's `TableProperties`.
pub mod config {
    use crate::ports::deltars::shims::delta_kernel::table_properties::{IsolationLevel, TableProperties};
    use vstd::prelude::*;

    verus! {

    /// [port, diff-2] `delta.isolationLevel`, Serializable by default.
    pub open spec fn tp_iso(tp: TableProperties) -> IsolationLevel {
        match tp.isolation_level {
            Some(l) => l,
            None => IsolationLevel::Serializable,
        }
    }

    pub trait TablePropertiesExt {
        spec fn iso_spec(&self) -> IsolationLevel; // [port, diff-2]
        fn append_only(&self) -> bool;
        fn isolation_level(&self) -> (r: IsolationLevel)
            ensures
                r == self.iso_spec(); // [port, diff-2]
    }

    impl TablePropertiesExt for TableProperties {
        open spec fn iso_spec(&self) -> IsolationLevel { // [port, diff-2]
            tp_iso(*self)
        }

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
