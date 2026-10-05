//! [O1] Shim mod.rs for openraft `batch/` (port's own): the `Batch` trait the
//! type config names is seeded verbatim; the inline batch implementation is not
//! reached by the tier.
mod batch_trait;

pub use batch_trait::Batch;
