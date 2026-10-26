//! [D6] The port's own module file: timely `src/dataflow/operators/generic/mod.rs` without
//! `operator` (the `Operator` trait's library of operator shapes, not ported).

pub mod builder_rc;
pub mod builder_raw;
mod handles;
mod operator_info;

pub use self::handles::{InputHandleCore, OutputBuilder, OutputBuilderSession, Session};

pub use self::operator_info::OperatorInfo;
