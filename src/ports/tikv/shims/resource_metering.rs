//! Shim for `resource_metering` (T9-import): the read-key counter the point getter bumps; a no-op.
use vstd::prelude::*;
verus! {
pub fn record_read_keys(_count: u32) {}
} // verus!

// [T2-3] the items the scheduler imports: a tag factory (never used: the resource-metering future wrapper is in the
// host's steps), the byte recorders (no-ops)
#[derive(Default, Clone)]
pub struct ResourceTagFactory;
pub trait FutureExt {}
pub fn record_logical_read_bytes(_b: u64) {}
pub fn record_logical_write_bytes(_b: u64) {}
pub fn record_network_in_bytes(_b: u64) {}
pub fn record_network_out_bytes(_b: u64) {} // [T3b-3] `check_secondary_locks`'s reply size
