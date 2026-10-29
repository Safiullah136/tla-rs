//! [O1] Shim mod.rs for openraft `base/` (port's own; T1/T9). The original
//! declares range maps the protocol tier never reaches and re-exports the
//! `openraft_rt` marker traits; only what the tier touches is kept.
pub(crate) mod finalized;
pub(crate) mod shared_id_generator;

pub use crate::ports::openraft::shims::openraft_rt::BoxAsyncOnceMut;
pub use crate::ports::openraft::shims::openraft_rt::BoxFuture;
pub use crate::ports::openraft::shims::openraft_rt::BoxStream;
pub use crate::ports::openraft::shims::openraft_rt::OptionalSend;
pub use crate::ports::openraft::shims::openraft_rt::OptionalSync;
pub use serde_able::OptionalSerde;

// The `cfg(not(feature = "serde"))` arm of the original, verbatim.
mod serde_able {
    pub trait OptionalSerde {}
    impl<T> OptionalSerde for T {}
}

pub trait OptionalFeatures: OptionalSend + OptionalSync + OptionalSerde {}

impl<T> OptionalFeatures for T where T: OptionalSend + OptionalSync + OptionalSerde {}
