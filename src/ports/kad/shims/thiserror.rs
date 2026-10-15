//! `thiserror`: the `Error` derive is dropped at seeding (T9-derive); this name exists in the macro
//! namespace only, so `use thiserror::Error;` resolves without clashing with a type named `Error`.
macro_rules! __kad_error_derive { () => {}; }
pub(crate) use __kad_error_derive as Error;
