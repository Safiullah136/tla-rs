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
use vstd::prelude::*;

use crate::ports::tikv::storage::{
    kv::Statistics,
    lock_manager::LockManager,
    metrics::*,
    txn::{
        ProcessResult,
        commands::{Command, WriteContext, WriteResult},
    },
};

verus! { // [port, T2-3b] the task as the scheduler's sync parts see it

// [port, T2-3, T9-vis] `pub(super)` → `pub` on the task and its accessors: the driver (`surface/drivers.rs`, the host's
// steps) runs the tasks the pool holds; [T2-3b] `pub(crate)` fields and accessors: the specifications read the fields
pub struct Task {
    pub cid: u64, // [port, T2-4b, T9-vis] `pub`: read by the fine invariant's public specifications
    pub tracker_token: TrackerToken, // [port, T2-4b, T9-vis] every field `pub`: a datatype with a less visible field is opaque to public specifications
    pub cmd: Option<Command>, // [port, T2-4b, T9-vis]
    pub extra_op: ExtraOp, // [port, T2-4b, T9-vis]
    /// The owned_quota is allocated when Task is created, and freed when Task
    /// is dropped.
    pub owned_quota: Option<OwnedAllocated>, // [port, T2-4b, T9-vis]
}

impl Task {
    /// [T2-3b] the task's cid and whether its command is still in it (taken by `process_write` / `process_read`)
    pub open spec fn spec_cid(&self) -> u64 { self.cid }
    pub open spec fn has_cmd(&self) -> bool { self.cmd is Some }
    pub open spec fn spec_cmd(&self) -> Command { self.cmd.unwrap() }

    /// Creates a task without considering memory count. This is just a
    /// temporary solution for the re-schedule command task generations, it
    /// would be deprecated after the re-schedule command and callback
    /// processing are refactored. Do NOT use this function in other places.
    #[verifier::external_body] // [port, T2-3b] the TLS tracker token (host metrics)
    pub(crate) fn force_create(cid: u64, cmd: Command) -> (r: Self)
        ensures r.cid == cid, r.cmd == Some(cmd), r.extra_op == ExtraOp::Noop,
    {
        let tracker_token = get_tls_tracker_token();
        Task {
            cid,
            tracker_token,
            cmd: Some(cmd),
            extra_op: ExtraOp::Noop,
            owned_quota: None,
        }
    }

    pub(crate) fn cid(&self) -> (r: u64) // [port, T2-3a, T9-vis] crate-visible, named return
        ensures r == self.cid,
    {
        self.cid
    }

    #[verifier::external_body] // [port, T2-3b] the task's accessors (verified bodies follow in T2-3b)
    pub(crate) fn tracker_token(&self) -> TrackerToken {
        self.tracker_token
    }

    pub(crate) fn cmd(&self) -> (r: &Command)
        requires self.has_cmd(),
        ensures *r == self.cmd.unwrap(),
    {
        // [port, T2-3b, T3] `self.cmd.as_ref().unwrap()` as a match (the verifier's `Option::as_ref` leaves the pattern opaque)
        match &self.cmd { Some(c) => c, None => unreachable_no_cmd() }
    }

    /// [T2-3c] The command, out of the task (the host's effect step runs it; `process_write` takes it the same way).
    pub(crate) fn into_cmd(self) -> (r: Command)
        requires self.has_cmd(),
        ensures r == self.spec_cmd(),
    {
        let Task { cmd, .. } = self;
        match cmd { Some(c) => c, None => unreachable_no_cmd_val() }
    }

    #[verifier::external_body] // [port, T2-3b] the task's accessors (verified bodies follow in T2-3b)
    pub(crate) fn cmd_mut(&mut self) -> &mut Command {
        self.cmd.as_mut().unwrap()
    }

    pub(crate) fn extra_op(&self) -> (r: ExtraOp)
        ensures r == self.extra_op,
    {
        self.extra_op
    }

    /// extra_op is set after getting snapshot and before the command is
    /// processed.
    pub(crate) fn set_extra_op(&mut self, extra_op: ExtraOp) // [port, T2-3a, T9-vis] crate-visible
        ensures *self == (Task { extra_op, ..*old(self) }),
    {
        self.extra_op = extra_op
    }

    #[verifier::external_body] // [port, T2-3b] the task's accessors (verified bodies follow in T2-3b)
    pub(crate) fn process_write<S: Snapshot, L: LockManager>(
        mut self,
        snapshot: S,
        context: WriteContext<'_, L>,
    ) -> super::Result<WriteResult> {
        let cmd = self.cmd.take().unwrap();
        cmd.process_write(snapshot, context)
    }

    #[verifier::external_body] // [port, T2-3b] the task's accessors (verified bodies follow in T2-3b)
    pub(crate) fn process_read<S: Snapshot>(
        mut self,
        snapshot: S,
        statistics: &mut Statistics,
    ) -> super::Result<ProcessResult> {
        let cmd = self.cmd.take().unwrap();
        cmd.process_read(snapshot, statistics)
    }
}

/// [port, T2-3c, T9-call] the `unwrap` of a taken command, by value: unreachable (`into_cmd` requires it present)
#[verifier::external_body]
fn unreachable_no_cmd_val() -> (r: Command)
    requires false,
{
    unreachable!("the task's command was taken")
}

/// [port, T2-3b, T9-call] the `unwrap` of a taken command: unreachable (`cmd()` requires the command present)
#[verifier::external_body]
fn unreachable_no_cmd() -> (r: &'static Command)
    requires false,
{
    unreachable!("the task's command was taken")
}

} // verus!

// [port, T2-3b, T9-syntax] `#[derive(Debug)]` outside `verus!`
impl std::fmt::Debug for Task {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Task").field("cid", &self.cid).field("cmd", &self.cmd).finish()
    }
}
