//! [D6] The port's own module file: the slice of timely `src/dataflow/operators/mod.rs` the
//! capability discipline reaches (`generic`, `capability`); the operator library (`core`, `vec`)
//! is not ported.

pub mod generic;

mod capability;
pub use self::capability::{ActivateCapability, Capability, CapabilityTrait, InputCapability, CapabilitySet, DowngradeError};
