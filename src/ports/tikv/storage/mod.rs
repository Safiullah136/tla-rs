//! TiKV `src/storage/mod.rs`, the subset the ported transaction layer names (T9-subset,
//! docs/ghost-log/tikv/port-audit.md §2): the module tree, the root re-exports the ported files reach as
//! `crate::storage::X`, `Result`, `need_check_locks`. The `Storage` struct itself (the gRPC-facing front, async)
//! is the host of roadmap §3.6 and is not here.
pub mod errors;
pub mod kv;
pub mod lock_manager;
pub mod metrics;
pub mod mvcc;
pub mod txn;
pub mod types; // [port, T-slice, T9-vis] the verifier names `MvccInfo` from the audit surface

// [port, T9-subset] the root's imports the ported files name by path (`crate::storage::Context`, ...)
pub(crate) use crate::ports::tikv::shims::kvproto::kvrpcpb::{Context, IsolationLevel};
pub(crate) use self::metrics::CommandKind;

pub use self::{
    errors::{Error, ErrorHeaderKind, ErrorInner, get_error_kind_from_header, get_tag_from_header},
    kv::{CfStatistics, Cursor, CursorBuilder, FlowStatistics, Iterator, ScanMode, Snapshot, Statistics},
    txn::{Latches, Lock as LatchLock, ProcessResult},
    types::{
        PessimisticLockKeyResult, PessimisticLockResults, PrewriteResult, SecondaryLocksStatus,
        StorageCallback, TxnStatus,
    },
};

use vstd::prelude::*;
pub type Result<T> = std::result::Result<T, Error>;
pub type Callback<T> = Box<dyn FnOnce(Result<T>) + Send>;

// [port, T9-subset] from TiKV `src/storage/mod.rs:3506-3508`: the one function of the storage root the
// readers call.
// checks whether the current isolation level needs to check related locks.
verus! { // [T-slice]
pub fn need_check_locks(iso_level: IsolationLevel) -> (r: bool)
    ensures r == (iso_level == IsolationLevel::Si || iso_level == IsolationLevel::RcCheckTs)
{
    matches!(iso_level, IsolationLevel::Si | IsolationLevel::RcCheckTs)
}

/// [T2-3, T9-subset] `get_priority_tag` of TiKV's `src/storage/mod.rs` (the storage root is a hand-written subset), verbatim
/// ([T2-3b] inside `verus!`: `schedule_command` calls it).
pub fn get_priority_tag(priority: crate::ports::tikv::shims::kvproto::kvrpcpb::CommandPri) -> metrics::CommandPriority {
    use crate::ports::tikv::shims::kvproto::kvrpcpb::CommandPri;
    match priority {
        CommandPri::Low => metrics::CommandPriority::low,
        CommandPri::Normal => metrics::CommandPriority::normal,
        CommandPri::High => metrics::CommandPriority::high,
    }
}
} // verus!
