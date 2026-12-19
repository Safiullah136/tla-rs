//! [port, own] quinn-proto `src/range_set/mod.rs` without the array range set (used for ACK ranges, outside the
//! stream core) and without the tests.
mod btree_range_set;

pub(crate) use btree_range_set::RangeSet;
// [port, Q2] the specification of a range set, for the core's contracts
pub(crate) use btree_range_set::{lemma_has_remove, rs_cov, rs_has, rs_set, rs_wf};
