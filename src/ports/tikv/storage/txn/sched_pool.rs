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

/// The futures the sync parts spawn (`fail_fast_or_check_deadline`'s hook does not; `on_acquired_locks_finished`
/// may, on a path the gate excludes): opaque to the verifier, polled when the host says so.
pub struct SpawnedFutures(VecDeque<Pin<Box<dyn Future<Output = ()> + Send>>>);
impl SpawnedFutures {
    pub fn new() -> Self { SpawnedFutures(VecDeque::new()) }
    pub fn push(&mut self, f: Pin<Box<dyn Future<Output = ()> + Send>>) { self.0.push_back(f); }
    /// Polls every queued future once (no wake-ups: a pending future is re-queued).
    pub fn poll_once(&mut self) {
        fn noop_raw() -> RawWaker {
            fn clone(_: *const ()) -> RawWaker { noop_raw() }
            fn noop(_: *const ()) {}
            static VT: RawWakerVTable = RawWakerVTable::new(clone, noop, noop, noop);
            RawWaker::new(std::ptr::null(), &VT)
        }
        let waker = unsafe { Waker::from_raw(noop_raw()) };
        let mut cx = Context::from_waker(&waker);
        let mut q = std::mem::take(&mut self.0);
        let mut keep = VecDeque::new();
        while let Some(mut f) = q.pop_front() {
            if let Poll::Pending = f.as_mut().poll(&mut cx) { keep.push_back(f); }
        }
        self.0.append(&mut keep);
    }
}
#[derive(Debug)]
pub struct Full;

verus! { // [T2-3b] the pool as the scheduler's sync parts see it: the ready tasks and the parked commands are plain
         // queues (the futures are opaque)
pub assume_specification[ SpawnedFutures::new ]() -> SpawnedFutures;

pub struct SchedPool {
    pub ready: VecDeque<Task>,
    pub spawned: SpawnedFutures,
    /// [T2-3b] the parked commands the host may time out (`fail_fast_or_check_deadline`'s hook): cid and deadline
    pub parked: Vec<(u64, Deadline)>,
}
impl SchedPool {
    pub fn new_for_port() -> (r: SchedPool)
        ensures r.ready@.len() == 0, r.parked@.len() == 0,
    {
        SchedPool { ready: VecDeque::new(), spawned: SpawnedFutures::new(), parked: Vec::new() }
    }
    /// The task `execute` hands to the pool (the port's hook): queued for the host's step.
    pub fn enqueue(&mut self, task: Task)
        ensures self.ready@ == old(self).ready@.push(task), self.parked == old(self).parked,
    {
        self.ready.push_back(task);
    }
    /// The next task the host runs.
    pub fn next_ready(&mut self) -> (r: Option<Task>)
        ensures
            self.parked == old(self).parked,
            old(self).ready@.len() == 0 ==> r is None && self.ready@ == old(self).ready@,
            old(self).ready@.len() > 0 ==> r == Some(old(self).ready@[0]) && self.ready@ == old(self).ready@.drop_first(),
    {
        self.ready.pop_front()
    }
    pub fn ready_len(&self) -> (r: usize)
        ensures r == self.ready@.len(),
    {
        self.ready.len()
    }
    /// A parked command, noted for the host's deadline event.
    pub fn note_parked(&mut self, cid: u64, deadline: Deadline)
        ensures self.ready == old(self).ready, self.parked@ == old(self).parked@.push((cid, deadline)),
    {
        self.parked.push((cid, deadline));
    }
    /// Polls every queued future once.
    #[verifier::external_body]
    pub fn poll_spawned(&mut self)
        ensures self.ready == old(self).ready, self.parked == old(self).parked,
    {
        self.spawned.poll_once();
    }
}
} // verus!

impl SchedPool {
    /// Upstream's signature: the future is queued (not run). (Outside `verus!`: the `Future` bound.)
    pub fn spawn(&mut self, _request_source: &str, _metadata: TaskMetadata<'_>, _priority_level: CommandPri,
        f: impl Future<Output = ()> + Send + 'static, _write_bytes: u64) -> Result<(), Full> {
        self.spawned.push(Box::pin(f));
        Ok(())
    }
}
/// The per-thread query and scan statistics: no-ops (metrics are not part of the port).
pub fn tls_collect_query(_region_id: u64, _kind: QueryKind) {}
pub fn tls_collect_scan_details(_cmd: &'static str, _stats: &Statistics) {}
