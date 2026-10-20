//! TiKV `src/storage`: the ported part is `mvcc/` (the write buffer `MvccTxn`, the readers); `kv.rs` is
//! the storage interface the ported code reads through (TiKV's `src/storage/kv` re-exporting `tikv_kv`),
//! the host trait of docs/ghost-log/tikv/roadmap.md §3.6 (b).

pub mod mvcc;
pub mod kv;

use crate::ports::tikv::shims::kvproto::kvrpcpb::IsolationLevel;

// [port, T9-subset] from TiKV `src/storage/mod.rs:3506-3508`: the one function of the storage root the
// readers call.
// checks whether the current isolation level needs to check related locks.
pub fn need_check_locks(iso_level: IsolationLevel) -> bool {
    matches!(iso_level, IsolationLevel::Si | IsolationLevel::RcCheckTs)
}
