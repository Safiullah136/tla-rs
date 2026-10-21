//! Port of TiKV `src/storage/txn/task.rs` (pinned: third_party/tikv.lock, v8.5.8).
//! Seeded verbatim by scripts/port_seed_tikv.py (import re-anchoring, dropping the thiserror
//! derive and the declarations of unported modules only); every further edit is logged in
//! docs/ghost-log/tikv/port-audit.md.

// [port, T2, T9-exclude] An item subset of the original (scripts/port_seed_tikv.py ITEM_SUBSETS): the task as the scheduler's sync parts see it; `allocate` (the memory quota) is the host's.
// Not carried (2 items, 45 lines): Task::allocate, mod tests.

// Copyright 2024 TiKV Project Authors. Licensed under Apache-2.0.

use std::sync::Arc;

use crate::ports::tikv::shims::kvproto::kvrpcpb::ExtraOp;
use crate::ports::tikv::storage::kv::Snapshot;
use crate::ports::tikv::shims::tikv_util::memory::{HeapSize, MemoryQuota, OwnedAllocated};
use crate::ports::tikv::shims::tracker::{TrackerToken, get_tls_tracker_token};

use crate::ports::tikv::storage::{
    kv::Statistics,
    lock_manager::LockManager,
    metrics::*,
    txn::{
        ProcessResult,
        commands::{Command, WriteContext, WriteResult},
    },
};

#[derive(Debug)]
// [port, T2-3, T9-vis] `pub(super)` → `pub` on the task and its accessors: the driver (`surface/drivers.rs`, the host's
// steps) runs the tasks the pool holds
pub struct Task {
    cid: u64,
    tracker_token: TrackerToken,
    cmd: Option<Command>,
    extra_op: ExtraOp,
    /// The owned_quota is allocated when Task is created, and freed when Task
    /// is dropped.
    owned_quota: Option<OwnedAllocated>,
}

impl Task {
    /// Creates a task without considering memory count. This is just a
    /// temporary solution for the re-schedule command task generations, it
    /// would be deprecated after the re-schedule command and callback
    /// processing are refactored. Do NOT use this function in other places.
    pub fn force_create(cid: u64, cmd: Command) -> Self {
        let tracker_token = get_tls_tracker_token();
        Task {
            cid,
            tracker_token,
            cmd: Some(cmd),
            extra_op: ExtraOp::Noop,
            owned_quota: None,
        }
    }

    pub fn cid(&self) -> u64 {
        self.cid
    }

    pub fn tracker_token(&self) -> TrackerToken {
        self.tracker_token
    }

    pub fn cmd(&self) -> &Command {
        self.cmd.as_ref().unwrap()
    }

    pub fn cmd_mut(&mut self) -> &mut Command {
        self.cmd.as_mut().unwrap()
    }

    pub fn extra_op(&self) -> ExtraOp {
        self.extra_op
    }

    /// extra_op is set after getting snapshot and before the command is
    /// processed.
    pub fn set_extra_op(&mut self, extra_op: ExtraOp) {
        self.extra_op = extra_op
    }

    pub fn process_write<S: Snapshot, L: LockManager>(
        mut self,
        snapshot: S,
        context: WriteContext<'_, L>,
    ) -> super::Result<WriteResult> {
        let cmd = self.cmd.take().unwrap();
        cmd.process_write(snapshot, context)
    }

    pub fn process_read<S: Snapshot>(
        mut self,
        snapshot: S,
        statistics: &mut Statistics,
    ) -> super::Result<ProcessResult> {
        let cmd = self.cmd.take().unwrap();
        cmd.process_read(snapshot, statistics)
    }
}
