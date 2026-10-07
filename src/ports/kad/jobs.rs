//! Port of rust-libp2p `protocols/kad/src/jobs.rs` (pinned: third_party/libp2p-kad.lock).
//! Seeded verbatim by scripts/port_seed_kad.py (import re-anchoring and dropping proc-macro
//! attributes only); every further edit is logged in docs/ghost-log/libp2p/port-audit.md.

// Copyright 2019 Parity Technologies (UK) Ltd.
//
// Permission is hereby granted, free of charge, to any person obtaining a
// copy of this software and associated documentation files (the "Software"),
// to deal in the Software without restriction, including without limitation
// the rights to use, copy, modify, merge, publish, distribute, sublicense,
// and/or sell copies of the Software, and to permit persons to whom the
// Software is furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in
// all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS
// OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
// FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
// DEALINGS IN THE SOFTWARE.

//! Periodic (background) jobs.
//!
//! ## Record Persistence & Expiry
//!
//! To ensure persistence of records in the DHT, a Kademlia node
//! must periodically (re-)publish and (re-)replicate its records:
//!
//!   1. (Re-)publishing: The original publisher or provider of a record must regularly re-publish
//!      in order to prolong the expiration.
//!
//!   2. (Re-)replication: Every node storing a replica of a record must regularly re-replicate it
//!      to the closest nodes to the key in order to ensure the record is present at these nodes.
//!
//! Re-publishing primarily ensures persistence of the record beyond its
//! initial TTL, for as long as the publisher stores (or provides) the record,
//! whilst (re-)replication primarily ensures persistence for the duration
//! of the TTL in the light of topology changes. Consequently, replication
//! intervals should be shorter than publication intervals and
//! publication intervals should be shorter than the TTL.
//!
//! This module implements two periodic jobs:
//!
//!   * [`PutRecordJob`]: For (re-)publication and (re-)replication of regular (value-)records.
//!
//!   * [`AddProviderJob`]: For (re-)publication of provider records. Provider records currently
//!     have no separate replication mechanism.
//!
//! A periodic job is driven like a `Future` or `Stream` by `poll`ing it.
//! Once a job starts running it emits records to send to the `k` closest
//! nodes to the key, where `k` is the replication factor.
//!
//! Furthermore, these jobs perform double-duty by removing expired records
//! from the `RecordStore` on every run. Expired records are never emitted
//! by the jobs.
//!
//! > **Note**: The current implementation takes a snapshot of the records
//! > to replicate from the `RecordStore` when it starts and thus, to account
//! > for the worst case, it temporarily requires additional memory proportional
//! > to the size of all stored records. As a job runs, the records are moved
//! > out of the job to the consumer, where they can be dropped after being sent.

use std::{
    collections::HashSet,
    pin::Pin,
    task::{Context, Poll},
    time::Duration,
    vec,
};

use crate::ports::kad::shims::futures::prelude::*;
use crate::ports::kad::shims::futures_timer::Delay;
use crate::ports::kad::shims::libp2p_identity::PeerId;
use crate::ports::kad::shims::web_time::Instant;

use crate::ports::kad::record::{self, ProviderRecord, Record, store::RecordStore};
use crate::ports::kad::shims::futures_timer::delay_fired; // [port, K2]
use crate::ports::kad::shims::std_specs::abort; // [port, K2]
use crate::ports::kad::shims::web_time::{dur_ticks, instant_add_ok, ticks}; // [port, K2]
use vstd::prelude::*; // [port, K2]
use vstd::std_specs::iter::IteratorSpec; // [port, K3-7] the snapshot iterator's contract

verus! { // [port, K2] the jobs are verified for their exec obligations

broadcast use crate::ports::kad::shims::web_time::axiom_instant_add; // [port, K2]

/// The maximum number of queries towards which background jobs
/// are allowed to start new queries on an invocation of
/// `Behaviour::poll`.
pub(crate) const JOBS_MAX_QUERIES: usize = 100;
/// The maximum number of new queries started by a background job
/// per invocation of `Behaviour::poll`.
pub(crate) const JOBS_MAX_NEW_QUERIES: usize = 10;
/// A background job run periodically.
#[derive(Debug)]
struct PeriodicJob<T> {
    interval: Duration,
    state: PeriodicJobState<T>,
}

impl<T> PeriodicJob<T> {
    #[cfg(test)]
    fn is_running(&self) -> bool {
        match self.state {
            PeriodicJobState::Running(..) => true,
            PeriodicJobState::Waiting(..) => false,
        }
    }

    /// Cuts short the remaining delay, if the job is currently waiting
    /// for the delay to expire.
    #[cfg(test)]
    fn asap(&mut self) {
        if let PeriodicJobState::Waiting(delay, deadline) = &mut self.state {
            let new_deadline = Instant::now().checked_sub(Duration::from_secs(1)).unwrap();
            *deadline = new_deadline;
            delay.reset(Duration::from_secs(1));
        }
    }

    /// Returns `true` if the job is currently not running but ready
    /// to be run, `false` otherwise.
    #[verifier::external_body] // [port, K2] polls the timer (KG6); trusted under this contract
    fn check_ready(&mut self, cx: &mut Context<'_>, now: Instant) -> (r: bool)
        ensures
            *self == *old(self),
            match old(self).state {
                PeriodicJobState::Waiting(delay, deadline) => r == (ticks(now) >= ticks(deadline) || delay_fired(delay)),
                PeriodicJobState::Running(_) => !r,
            },
    {
        // [port, T3-edition] let chain (edition 2024) -> nested `if`, same evaluation order
        if let PeriodicJobState::Waiting(delay, deadline) = &mut self.state {
            if now >= *deadline || !Future::poll(Pin::new(delay), cx).is_pending() {
            return true;
            }
        }
        false
    }
}

/// The state of a background job run periodically.
#[derive(Debug)]
enum PeriodicJobState<T> {
    Running(T),
    Waiting(Delay, Instant),
}

//////////////////////////////////////////////////////////////////////////////
// PutRecordJob

/// Periodic job for replicating / publishing records.
pub(crate) struct PutRecordJob {
    local_id: PeerId,
    next_publish: Option<Instant>,
    publish_interval: Option<Duration>,
    record_ttl: Option<Duration>,
    skipped: HashSet<record::Key>,
    inner: PeriodicJob<vec::IntoIter<Record>>,
}

pub(crate) use crate::ports::kad::shims::web_time::clock_reading; // [port, K2]

/// [port, K2] An optional duration that is bounded when present.
pub(crate) open spec fn bounded_opt(d: Option<Duration>) -> bool {
    match d { Some(x) => crate::ports::kad::shims::web_time::bounded_dur(x), None => true }
}

impl<T> PeriodicJob<T> {
    /// [port, K2] The job's interval is bounded and positive.
    pub(crate) closed spec fn wf(&self) -> bool {
        crate::ports::kad::shims::web_time::bounded_dur(self.interval) && dur_ticks(self.interval) > 0
    }
}

impl PutRecordJob {
    /// [port, K2] The job's durations are bounded and its interval positive.
    pub(crate) closed spec fn wf(&self) -> bool {
        self.inner.wf() && bounded_opt(self.publish_interval) && bounded_opt(self.record_ttl)
    }

    /// Creates a new periodic job for replicating and re-publishing
    /// locally stored records.
    pub(crate) fn new(
        local_id: PeerId,
        replicate_interval: Duration,
        publish_interval: Option<Duration>,
        record_ttl: Option<Duration>,
    ) -> (r: Self)
        requires // [port, K2] contract
            crate::ports::kad::shims::web_time::bounded_dur(replicate_interval),
            dur_ticks(replicate_interval) > 0,
            bounded_opt(publish_interval), bounded_opt(record_ttl),
        ensures r.wf(),
    {
        let now = Instant::now();
        let deadline = now + replicate_interval;
        let delay = Delay::new(replicate_interval);
        // [port, K2, T3] `publish_interval.map(|i| now + i)` -> the same as a `match`
        let next_publish = match publish_interval { Some(i) => Some(now + i), None => None };
        Self {
            local_id,
            next_publish,
            publish_interval,
            record_ttl,
            skipped: HashSet::new(),
            inner: PeriodicJob {
                interval: replicate_interval,
                state: PeriodicJobState::Waiting(delay, deadline),
            },
        }
    }

    /// Adds the key of a record that is ignored on the current or
    /// next run of the job.
    pub(crate) fn skip(&mut self, key: record::Key)
        ensures self.wf() == old(self).wf(), // [port, K3-7] contract
    {
        self.skipped.insert(key);
    }

    /// Checks whether the job is currently running.
    #[cfg(test)]
    pub(crate) fn is_running(&self) -> bool {
        self.inner.is_running()
    }

    /// Cuts short the remaining delay, if the job is currently waiting
    /// for the delay to expire.
    ///
    /// The job is guaranteed to run on the next invocation of `poll`.
    #[cfg(test)]
    pub(crate) fn asap(&mut self, publish: bool) {
        if publish {
            self.next_publish = Some(Instant::now().checked_sub(Duration::from_secs(1)).unwrap())
        }
        self.inner.asap()
    }

    /// Polls the job for records to replicate.
    ///
    /// Must be called in the context of a task. When `NotReady` is returned,
    /// the current task is registered to be notified when the job is ready
    /// to be run.
    #[verifier::exec_allows_no_decreases_clause] // [port, K2] a generic iterator has no measure
    pub(crate) fn poll<T>(
        &mut self,
        cx: &mut Context<'_>,
        store: &mut T,
        now: Instant,
    ) -> (r: Poll<Record>)
    where
        T: RecordStore,
        requires old(self).wf(), clock_reading(now), // [port, K2] contract
        ensures self.wf(),
            // [port, K3-7] contract: the records it removed from the store, each because its snapshot copy had expired
            store.providers_view() == old(store).providers_view(), store.owner_rank() == old(store).owner_rank(),
            exists|rm: Seq<Record>| #[trigger] job_removed(old(store).records_view(), store.records_view(), rm, now),
    {
        if self.inner.check_ready(cx, now) {
            // [port, K2, T3] `self.next_publish.is_some_and(|t_pub| now >= t_pub)` -> the same as a `match`
            let publish = match self.next_publish { Some(t_pub) => now >= t_pub, None => false };
            // [port, K2, T3] `store.records().filter_map(|r| { .. }).collect::<Vec<_>>().into_iter()`
            // -> the same filter as a loop over the same iterator, collected into the same vector
            let mut collected: Vec<Record> = Vec::new();
            let mut records_iter = store.records();
            while let Some(r) = records_iter.next()
                invariant self.wf(), clock_reading(now), // [port, K2] loop invariant
            {
                    let is_publisher = r.publisher.as_ref() == Some(&self.local_id);
                    if self.skipped.contains(&r.key) || (!publish && is_publisher) {
                    } else {
                        let mut record = r.into_owned();
                        if publish && is_publisher {
                            // [port, K2, T3] `.or_else(|| self.record_ttl.map(|ttl| now + ttl))` -> a `match`
                            record.expires = match record.expires {
                                Some(t) => Some(t),
                                None => match self.record_ttl { Some(ttl) => Some(now + ttl), None => None },
                            };
                        }
                        collected.push(record);
                    }
            }
            let records = collected.into_iter();

            // Schedule the next publishing run.
            if publish {
                // [port, K2, T3] `self.publish_interval.map(|i| now + i)` -> the same as a `match`
                self.next_publish = match self.publish_interval { Some(i) => Some(now + i), None => None };
            }

            self.skipped.clear();

            self.inner.state = PeriodicJobState::Running(records);
        }

        let ghost pre = *self; // [port, K2] `self` is borrowed by the loop below
        let ghost mut rm: Seq<Record> = Seq::empty(); // [port, K3-7, I] the snapshot copies removed
        proof { assert(job_removed(old(store).records_view(), store.records_view(), rm, now)); }
        if let PeriodicJobState::Running(records) = &mut self.inner.state {
            // [port, K2, T3] `for r in records` (an iterator held by `&mut`) -> `while let`
            #[verifier::loop_isolation(false)]
            while let Some(r) = records.next()
                invariant pre.wf(), clock_reading(now), // [port, K2] loop invariant
                    // [port, K3-7]
                    store.providers_view() == old(store).providers_view(), store.owner_rank() == old(store).owner_rank(),
                    job_removed(old(store).records_view(), store.records_view(), rm, now),
            {
                if r.is_expired(now) {
                    store.remove(&r.key);
                    proof { assert(rm.push(r).drop_last() =~= rm); rm = rm.push(r); }
                } else {
                    return Poll::Ready(r);
                }
            }

            // Wait for the next run.
            let deadline = now + self.inner.interval;
            let delay = Delay::new(self.inner.interval);
            self.inner.state = PeriodicJobState::Waiting(delay, deadline);
            // [port, K2] `assert!(..)` -> `abort` (requires false): the verifier must show it holds
            if self.inner.check_ready(cx, now) { abort("assertion failed: !self.inner.check_ready(cx, now)"); }
        }

        Poll::Pending
    }
}

//////////////////////////////////////////////////////////////////////////////
// AddProviderJob

/// Periodic job for replicating provider records.
pub(crate) struct AddProviderJob {
    inner: PeriodicJob<vec::IntoIter<ProviderRecord>>,
}

impl AddProviderJob {
    /// [port, K2] The job's interval is bounded and positive.
    pub(crate) closed spec fn wf(&self) -> bool { self.inner.wf() }

    /// [port, K3-7] The snapshot the job holds: copies of the node's own provider records, which never expire.
    #[verifier::prophetic]
    pub(crate) closed spec fn own_snapshot(&self) -> bool {
        match self.inner.state {
            PeriodicJobState::Running(it) => forall|i: int| 0 <= i < it.remaining().len()
                ==> (#[trigger] it.remaining()[i]).expires is None,
            PeriodicJobState::Waiting(..) => true,
        }
    }

    /// Creates a new periodic job for provider announcements.
    pub(crate) fn new(interval: Duration) -> (r: Self)
        requires // [port, K2] contract
            crate::ports::kad::shims::web_time::bounded_dur(interval), dur_ticks(interval) > 0,
        ensures r.wf(), r.own_snapshot(), // [port, K3-7]
    {
        let now = Instant::now();
        Self {
            inner: PeriodicJob {
                interval,
                state: {
                    let deadline = now + interval;
                    PeriodicJobState::Waiting(Delay::new(interval), deadline)
                },
            },
        }
    }

    /// Checks whether the job is currently running.
    #[cfg(test)]
    pub(crate) fn is_running(&self) -> bool {
        self.inner.is_running()
    }

    /// Cuts short the remaining delay, if the job is currently waiting
    /// for the delay to expire.
    ///
    /// The job is guaranteed to run on the next invocation of `poll`.
    #[cfg(test)]
    pub(crate) fn asap(&mut self) {
        self.inner.asap()
    }

    /// Polls the job for provider records to replicate.
    ///
    /// Must be called in the context of a task. When `NotReady` is returned,
    /// the current task is registered to be notified when the job is ready
    /// to be run.
    #[verifier::exec_allows_no_decreases_clause] // [port, K2] a generic iterator has no measure
    pub(crate) fn poll<T>(
        &mut self,
        cx: &mut Context<'_>,
        store: &mut T,
        now: Instant,
    ) -> (r: Poll<ProviderRecord>)
    where
        T: RecordStore,
        requires old(self).wf(), clock_reading(now), // [port, K2] contract
            old(self).own_snapshot(), // [port, K3-7] the node's own provider records never expire (`own_ok`)
            forall|k: crate::protocol::Kademlia::types::Key| #[trigger] old(store).providers_view().contains_key((k, old(store).owner_rank()))
                ==> old(store).providers_view()[(k, old(store).owner_rank())].expires is None,
        ensures self.wf(),
            // [port, K3-7] contract: no snapshot copy expires, so the store stays; a copy handed back never expires
            self.own_snapshot(),
            store.records_view() == old(store).records_view(), store.providers_view() == old(store).providers_view(),
            store.owner_rank() == old(store).owner_rank(),
            r matches Poll::Ready(p) ==> p.expires is None,
    {
        if self.inner.check_ready(cx, now) {
            // [port, K3-7, T9-call] `store.provided().map(|r| r.into_owned()).collect::<Vec<_>>()` -> `provided_owned_k3`
            // (KG5: the node's own provider records), replacing K2's loop over the same iterator (T3)
            let collected: Vec<ProviderRecord> = provided_owned_k3(store);
            let records = collected.into_iter();
            proof {
                assert forall|i: int| 0 <= i < records.remaining().len() implies (#[trigger] records.remaining()[i]).expires is None by {
                    assert(records.remaining()[i] == collected@[i]);
                }
            }
            self.inner.state = PeriodicJobState::Running(records);
        }

        let ghost pre = *self; // [port, K2] `self` is borrowed by the loop below
        if let PeriodicJobState::Running(keys) = &mut self.inner.state {
            // [port, K2, T3] `for r in keys` (an iterator held by `&mut`) -> `while let`
            #[verifier::loop_isolation(false)]
            while let Some(r) = keys.next()
                invariant pre.wf(), clock_reading(now), // [port, K2] loop invariant
                    // [port, K3-7]
                    forall|i: int| 0 <= i < (*keys).remaining().len() ==> (#[trigger] (*keys).remaining()[i]).expires is None,
                    store.records_view() == old(store).records_view(), store.providers_view() == old(store).providers_view(),
                    store.owner_rank() == old(store).owner_rank(),
            {
                if r.is_expired(now) {
                    store.remove_provider(&r.key, &r.provider)
                } else {
                    return Poll::Ready(r);
                }
            }

            let deadline = now + self.inner.interval;
            let delay = Delay::new(self.inner.interval);
            self.inner.state = PeriodicJobState::Waiting(delay, deadline);
            // [port, K2] `assert!(..)` -> `abort` (requires false): the verifier must show it holds
            if self.inner.check_ready(cx, now) { abort("assertion failed: !self.inner.check_ready(cx, now)"); }
        }

        Poll::Pending
    }
}

/// [port, K3-7] Gate of a code violation (KG31, KAD-04 case A; failure-log #32): when a record job removes the key of a
/// snapshot copy `copy` it found expired at `now`, the record the (spec's) store `st` holds under that key has expired too.
/// The code tests the copy, not the store: a record stored under the key after the snapshot (a new `put_record`, an
/// inbound PUT) is removed while it is live.
pub proof fn axiom_job_removes_expired(copy: Record,
    st: Map<crate::protocol::Kademlia::types::Key, crate::protocol::Kademlia::types::Record>, now: Instant)
    requires crate::ports::kad::record::expired_at(copy.expires, now),
        st.contains_key(crate::ports::kad::view::key_view(copy.key)),
    ensures !crate::protocol::Kademlia::types::live(st[crate::ports::kad::view::key_view(copy.key)].expires,
        crate::ports::kad::view::time_of(now)),
{ admit(); }

/// [port, K3-7] Gate of a code violation (KG32, KAD-04 case B; failure-log #33): the key of a provider record a provider
/// job hands out is still provided by the node (`providers_view` holds the node's record under it). The code hands out
/// the snapshot copy: a key the application stopped providing after the snapshot is announced again.
pub proof fn axiom_job_provider_current(p: ProviderRecord,
    pv: Map<(crate::protocol::Kademlia::types::Key, crate::protocol::Kademlia::types::PeerId), ProviderRecord>,
    owner: crate::protocol::Kademlia::types::PeerId)
    ensures pv.contains_key((crate::ports::kad::view::key_view(p.key), owner)),
{ admit(); }

/// [port, K3-7] Gate of a code violation (KG33, KAD-04 case D; failure-log #34): a record a record job hands out is the
/// record stored under its key, with a deadline no later (`query_record_source`, with the stored record's provenance
/// `g`). The code hands out the snapshot copy: a record replaced or removed after the snapshot is published again.
pub proof fn axiom_job_record_current(r: Record, v: crate::protocol::Kademlia::node::Node,
    g: Map<crate::protocol::Kademlia::types::Key, (Option<nat>, nat)>)
    ensures crate::protocol::Kademlia::node::query_record_source(v,
        crate::ports::kad::view::record_view(r, g[crate::ports::kad::view::key_view(r.key)])),
{ admit(); }

/// [port, K3-7] A job's removals: the store `n` is `o` without the keys of the snapshot copies `rm`, each of which had
/// expired at `now`.
pub(crate) open spec fn job_removed(o: Map<crate::protocol::Kademlia::types::Key, Record>,
    n: Map<crate::protocol::Kademlia::types::Key, Record>, rm: Seq<Record>, now: Instant) -> bool {
    &&& n == remove_recs(o, rm)
    &&& forall|i: int| 0 <= i < rm.len() ==> crate::ports::kad::record::expired_at((#[trigger] rm[i]).expires, now)
}

/// [port, K3-7] `o` without the keys of `rm`, removed in order.
pub(crate) open spec fn remove_recs(o: Map<crate::protocol::Kademlia::types::Key, Record>, rm: Seq<Record>)
    -> Map<crate::protocol::Kademlia::types::Key, Record>
    decreases rm.len(),
{
    if rm.len() == 0 { o } else { remove_recs(o, rm.drop_last()).remove(crate::ports::kad::view::key_view(rm.last().key)) }
}

/// [port, K3-7, T9-call] `store.provided().map(|r| r.into_owned()).collect::<Vec<_>>()`: the node's own provider records
/// (KG5: `provided` yields the stored provider records whose provider is the store's owner).
#[verifier::external_body]
fn provided_owned_k3<T: RecordStore>(store: &T) -> (r: Vec<ProviderRecord>)
    ensures
        forall|i: int| 0 <= i < r@.len() ==> store.providers_view().contains_key(
                (crate::ports::kad::view::key_view((#[trigger] r@[i]).key), store.owner_rank()))
            && store.providers_view()[(crate::ports::kad::view::key_view(r@[i].key), store.owner_rank())] == r@[i],
{
    store.provided().map(|r| r.into_owned()).collect::<Vec<_>>()
}
} // verus! [port, K2]

#[cfg(test)]
mod tests {
    use crate::ports::kad::shims::futures::{executor::block_on, future::poll_fn};
    use quickcheck::*;
    use crate::ports::kad::shims::rand::RngExt;

    use super::*;
    use crate::ports::kad::record::store::MemoryStore;

    fn rand_put_record_job() -> PutRecordJob {
        let mut rng = crate::ports::kad::shims::rand::rng();
        let id = PeerId::random();
        let replicate_interval = Duration::from_secs(rng.random_range(1..60));
        let publish_interval = Some(replicate_interval * rng.random_range(1..10));
        let record_ttl = Some(Duration::from_secs(rng.random_range(1..600)));
        PutRecordJob::new(id, replicate_interval, publish_interval, record_ttl)
    }

    fn rand_add_provider_job() -> AddProviderJob {
        let mut rng = crate::ports::kad::shims::rand::rng();
        let interval = Duration::from_secs(rng.random_range(1..60));
        AddProviderJob::new(interval)
    }

    #[test]
    fn new_job_not_running() {
        let job = rand_put_record_job();
        assert!(!job.is_running());
        let job = rand_add_provider_job();
        assert!(!job.is_running());
    }

    #[test]
    fn run_put_record_job() {
        fn prop(records: Vec<Record>) {
            let mut job = rand_put_record_job();
            // Fill a record store.
            let mut store = MemoryStore::new(job.local_id);
            for r in records {
                let _ = store.put(r);
            }

            block_on(poll_fn(|ctx| {
                let now = Instant::now() + job.inner.interval;
                // All (non-expired) records in the store must be yielded by the job.
                for r in store.records().map(|r| r.into_owned()).collect::<Vec<_>>() {
                    if !r.is_expired(now) {
                        assert_eq!(job.poll(ctx, &mut store, now), Poll::Ready(r));
                        assert!(job.is_running());
                    }
                }
                assert_eq!(job.poll(ctx, &mut store, now), Poll::Pending);
                assert!(!job.is_running());
                Poll::Ready(())
            }));
        }

        quickcheck(prop as fn(_))
    }

    #[test]
    fn run_add_provider_job() {
        fn prop(records: Vec<ProviderRecord>) {
            let mut job = rand_add_provider_job();
            let id = PeerId::random();
            // Fill a record store.
            let mut store = MemoryStore::new(id);
            for mut r in records {
                r.provider = id;
                let _ = store.add_provider(r);
            }

            block_on(poll_fn(|ctx| {
                let now = Instant::now() + job.inner.interval;
                // All (non-expired) records in the store must be yielded by the job.
                for r in store.provided().map(|r| r.into_owned()).collect::<Vec<_>>() {
                    if !r.is_expired(now) {
                        assert_eq!(job.poll(ctx, &mut store, now), Poll::Ready(r));
                        assert!(job.is_running());
                    }
                }
                assert_eq!(job.poll(ctx, &mut store, now), Poll::Pending);
                assert!(!job.is_running());
                Poll::Ready(())
            }));
        }

        quickcheck(prop as fn(_))
    }
}
