//! [D6] The port's own module file: the slice of timely `src/dataflow/mod.rs` the capability
//! discipline reaches (roadmap D6). `channels` and `operators` hold ported files; `Scope`,
//! `OperatorSlot` and `Stream` (timely's `scope.rs` / `stream.rs`, the dataflow-construction API)
//! are not ported and come from `shims::dataflow` (T30).

pub use crate::ports::timely::shims::dataflow::{Scope, OperatorSlot, Stream};

pub mod operators;
pub mod channels;
