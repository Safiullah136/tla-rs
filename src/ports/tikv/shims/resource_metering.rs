//! Shim for `resource_metering` (T9-import): the read-key counter the point getter bumps; a no-op.
pub fn record_read_keys(_count: u32) {}
