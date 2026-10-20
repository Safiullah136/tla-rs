//! Port of TiKV `src/storage/txn/actions/mod.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// Copyright 2020 TiKV Project Authors. Licensed under Apache-2.0.

//! This file contains the "actions" we perform on a
//! [`crate::ports::tikv::storage::mvcc::MvccTxn`] and related tests. "Actions" here means a
//! group of more basic operations, eg.
//! [`crate::ports::tikv::storage::mvcc::MvccReader::load_lock`],
//! [`crate::ports::tikv::storage::mvcc::MvccTxn::put_write`], which are methods on
//! [`crate::ports::tikv::storage::mvcc::MvccTxn`], for archiving a certain target.

// [port, T9-mod] pub mod acquire_pessimistic_lock;  (not ported; its items come from the shims)
pub mod check_data_constraint;
// [port, T9-mod] pub mod check_txn_status;  (not ported; its items come from the shims)
// [port, T9-mod] pub mod cleanup;  (not ported; its items come from the shims)
pub mod commit;
pub mod common;
// [port, T9-mod] pub mod flashback_to_version;  (not ported; its items come from the shims)
// [port, T9-mod] pub mod gc;  (not ported; its items come from the shims)
pub mod prewrite;
#[cfg(test)] // [port, T9-cfg] TiKV's shared test helpers; not carried
pub mod tests;
