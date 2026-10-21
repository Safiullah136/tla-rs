//! TiKV `src/storage/txn/sched_pool.rs`, the one function the prewrite action calls (T9-subset): whether a
//! cluster feature is enabled. Upstream reads a thread-local copy of PD's feature gate (the cluster version);
//! here it is a process-wide switch, a **host parameter** (default: off, as TiKV's `FeatureGate::default()`;
//! `LAST_CHANGE_TS` only adds a hint to lock records). Listed in surface/trusted.txt when the file enters `verus!`.
use std::sync::atomic::{AtomicBool, Ordering};
use vstd::prelude::*;

use crate::ports::tikv::shims::pd_client::Feature;
use crate::ports::tikv::surface::host_types::features_enabled;

static FEATURES_ENABLED: AtomicBool = AtomicBool::new(false);

verus! {
/// [T-slice] A host parameter (`gate.md` H1): the switch's value, `features_enabled()`.
#[verifier::external_body]
pub fn tls_can_enable(_feature: Feature) -> (r: bool)
    ensures r == features_enabled()
{
    FEATURES_ENABLED.load(Ordering::Relaxed)
}
} // verus!

/// The harness's switch (upstream: `set_tls_feature_gate`).
pub fn set_features_enabled(on: bool) {
    FEATURES_ENABLED.store(on, Ordering::Relaxed)
}

/// [T1b, T9-subset] `tls_collect_keyread_histogram_vec`: a metric (a no-op here).
pub fn tls_collect_keyread_histogram_vec(_cmd: &str, _count: f64) {}

// [T2-3, T9-subset] The worker pool as the scheduler's sync parts see it. Upstream `SchedPool::spawn` runs a future
// on a yatp pool; here a spawned future is queued, and the host (the driver, roadmap §3.6 (a)) polls the queue when
// its step says so (`poll_spawned`): a future that is pending stays queued (the deadline timer, `fail_fast_or_check_deadline`).
// `execute`'s task (the snapshot, the processing, the effect: the host's steps) is queued as a `Task` (`enqueue` /
// `next_ready`), from where the driver runs it against the store contract.
use std::collections::VecDeque;
use std::future::Future;
use std::pin::Pin;
use crate::ports::tikv::shims::tikv_util::deadline::Deadline;
use std::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};
use crate::ports::tikv::shims::kvproto::kvrpcpb::CommandPri;
use crate::ports::tikv::shims::kvproto::pdpb::QueryKind;
use crate::ports::tikv::shims::resource_control::TaskMetadata;
use crate::ports::tikv::storage::kv::Statistics;
use super::task::Task;

#[derive(Debug)]
pub struct Full;
pub struct SchedPool {
    ready: VecDeque<Task>,
    spawned: VecDeque<Pin<Box<dyn Future<Output = ()> + Send>>>,
    /// [T2-3b] the parked commands the host may time out (`fail_fast_or_check_deadline`'s hook): cid and deadline
    parked: Vec<(u64, Deadline)>,
}
impl SchedPool {
    pub fn new_for_port() -> Self { SchedPool { ready: VecDeque::new(), spawned: VecDeque::new(), parked: Vec::new() } }
    /// Upstream's signature: the future is queued (not run).
    pub fn spawn(&mut self, _request_source: &str, _metadata: TaskMetadata<'_>, _priority_level: CommandPri,
        f: impl Future<Output = ()> + Send + 'static, _write_bytes: u64) -> Result<(), Full> {
        self.spawned.push_back(Box::pin(f));
        Ok(())
    }
    /// The task `execute` hands to the pool (the port's hook): queued for the host's step.
    pub fn enqueue(&mut self, task: Task) { self.ready.push_back(task); }
    /// The next task the host runs.
    pub fn next_ready(&mut self) -> Option<Task> { self.ready.pop_front() }
    pub fn ready_len(&self) -> usize { self.ready.len() }
    /// A parked command, noted for the host's deadline event.
    pub fn note_parked(&mut self, cid: u64, deadline: Deadline) { self.parked.push((cid, deadline)); }
    pub fn parked(&self) -> &[(u64, Deadline)] { &self.parked }
    /// Polls every queued future once (no wake-ups: a pending future is re-queued).
    pub fn poll_spawned(&mut self) {
        fn noop_raw() -> RawWaker {
            fn clone(_: *const ()) -> RawWaker { noop_raw() }
            fn noop(_: *const ()) {}
            static VT: RawWakerVTable = RawWakerVTable::new(clone, noop, noop, noop);
            RawWaker::new(std::ptr::null(), &VT)
        }
        let waker = unsafe { Waker::from_raw(noop_raw()) };
        let mut cx = Context::from_waker(&waker);
        let mut q = std::mem::take(&mut self.spawned);
        let mut keep = VecDeque::new();
        while let Some(mut f) = q.pop_front() {
            if let Poll::Pending = f.as_mut().poll(&mut cx) { keep.push_back(f); }
        }
        self.spawned.append(&mut keep);
    }
}
/// The per-thread query and scan statistics: no-ops (metrics are not part of the port).
pub fn tls_collect_query(_region_id: u64, _kind: QueryKind) {}
pub fn tls_collect_scan_details(_cmd: &'static str, _stats: &Statistics) {}
