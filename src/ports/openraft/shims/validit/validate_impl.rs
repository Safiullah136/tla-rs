//! Port of validit 0.2.6 `src/validate_impl.rs` (pinned: third_party/openraft.lock).
//! Seeded verbatim by scripts/port_seed_openraft.py (import re-anchoring and
//! dropping proc-macro attributes only); every further edit is logged in
//! docs/ghost-log/openraft/port-audit.md. Measure against the original with
//! scripts/port_diff_openraft.sh.

use std::error::Error;

use crate::ports::openraft::shims::validit::Validate;

impl<T: Validate> Validate for &T {
    fn validate(&self) -> Result<(), Box<dyn Error>> {
        (*self).validate()
    }
}

/// Dummy impl Validate for primitive types
macro_rules! impl_validate {
    ($typ: ty) => {
        impl Validate for $typ {
            fn validate(&self) -> Result<(), Box<dyn Error>> {
                Ok(())
            }
        }
    };
}

impl_validate!(());
impl_validate!(bool);
impl_validate!(usize);
impl_validate!(isize);
impl_validate!(u8);
impl_validate!(u16);
impl_validate!(u32);
impl_validate!(u64);
impl_validate!(i8);
impl_validate!(i16);
impl_validate!(i32);
impl_validate!(i64);
impl_validate!(&str);
impl_validate!(String);
