//! Port of openraft `openraft/src/replication/inflight_append_queue.rs` (pinned: third_party/openraft.lock), brought
//! into the tier by the F-O3 fix (branch `openraft-fix`). The queue itself (`Arc<Mutex<VecDeque<..>>>`) is host
//! state; what is verified is the computation one answer performs on the queue, `drain_acked_queue`, which the
//! `drain_acked` method applies under the lock. `drain_acked` is the fixed function (upstream credits the sending
//! time of the last request the acknowledgement covers; here, only the answered front request's); `push` and
//! `drain_conflicted` are upstream's.

use std::collections::VecDeque;
use std::sync::Arc;
use std::sync::Mutex;

use crate::ports::openraft::coupling::quorum::p_ge;
use crate::ports::openraft::coupling::quorum::p_gt;
use crate::ports::openraft::replication::inflight_append::InflightAppend;
use crate::ports::openraft::type_config::alias::InstantOf;
use crate::ports::openraft::type_config::alias::LogIdOf;
use vstd::prelude::*;

verus! {

/// A queue tracking in-flight AppendEntries requests for measuring replication latency.
///
/// When an AppendEntries request is sent, its metadata is pushed to this queue.
/// When a response arrives with a matching log id, all requests up to and including
/// that log id are drained. [fix, F-O3] The sending time returned is the answered request's, the front one.
#[verifier::external_body]
pub(crate) struct InflightAppendQueue
{
    queue: Arc<Mutex<VecDeque<InflightAppend>>>,
}

/// Host: another handle to the same queue (upstream's `derive(Clone)`, written out: T16).
#[verifier::external]
impl Clone for InflightAppendQueue
{
    fn clone(&self) -> Self {
        Self { queue: self.queue.clone() }
    }
}

/// [fix, F-O3] How many requests from the front an acknowledgement of `matching` covers: the leading run whose
/// `last_log_id` is at or below `matching`.
pub(crate) open spec fn acked_prefix(q: Seq<InflightAppend>, matching: Option<LogIdOf>) -> int
    decreases q.len(),
{
    if q.len() == 0 || !p_ge(matching, q[0].last_log_id) { 0int } else { 1 + acked_prefix(q.skip(1), matching) }
}

/// `acked_prefix` is the length of the covered run: every request before it is covered, the one at it (if any) is not.
pub(crate) proof fn lemma_acked_prefix(q: Seq<InflightAppend>, matching: Option<LogIdOf>, k: int)
    requires
        0 <= k <= q.len(),
        forall|i: int| 0 <= i < k ==> p_ge(matching, #[trigger] q[i].last_log_id),
        k < q.len() ==> !p_ge(matching, q[k].last_log_id),
    ensures acked_prefix(q, matching) == k,
    decreases k,
{
    if k == 0 {
    } else {
        assert(p_ge(matching, q[0].last_log_id));
        let q1 = q.skip(1);
        assert forall|i: int| 0 <= i < k - 1 implies p_ge(matching, #[trigger] q1[i].last_log_id) by { assert(q1[i] == q[i + 1]); }
        if k - 1 < q1.len() { assert(q1[k - 1] == q[k]); }
        lemma_acked_prefix(q1, matching, k - 1);
    }
}

/// [fix, F-O3] Among the first `n >= 1` requests, the earliest one whose `last_log_id` is the greatest so far: a later
/// request ending at the same log id does not replace it.
pub(crate) open spec fn earliest_end(q: Seq<InflightAppend>, n: int) -> int
    decreases n,
{
    if n <= 1 { 0int } else {
        let j = earliest_end(q, n - 1);
        if p_gt(q[n - 1].last_log_id, q[j].last_log_id) { n - 1 } else { j }
    }
}

/// [fix, F-O3] The sending time an acknowledgement of `matching` credits: a request the answer reaches into without
/// covering (a partial success) is the answered one; otherwise the earliest covered request ending at the covered
/// run's last log id.
pub(crate) open spec fn credited(q: Seq<InflightAppend>, matching: Option<LogIdOf>) -> Option<InstantOf> {
    let k = acked_prefix(q, matching);
    if k < q.len() && p_gt(matching, q[k].prev_log_id) { Some(q[k].sending_time) }
    else if k > 0 { Some(q[earliest_end(q, k)].sending_time) }
    else { None }
}

/// [fix, F-O3] What one answer does to the queue, verified (the body of `drain_acked`, under its lock). The answer
/// covers the leading run of requests whose range ends at or below `matching` (the follower holds their entries):
/// those are dropped. The credited sending time is the answered request's: the earliest covered request that ends at
/// the run's last log id, or the request the answer reaches into. A later request the run also covers and that ends
/// at the same log id (an entry-less request sent after a commit) is dropped but not credited: the follower has not
/// answered it. Upstream credited the last request popped, which let a ReadIndex read be answered by an answer to an
/// RPC sent before the read (F-O3, findings.md).
pub(crate) fn drain_acked_queue(q: &mut VecDeque<InflightAppend>, matching: &Option<LogIdOf>) -> (r: Option<InstantOf>)
    ensures
        q@ == old(q)@.skip(acked_prefix(old(q)@, *matching)),
        r == credited(old(q)@, *matching),
{
    proof { crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id(); }
    let ghost q0 = q@;
    let n = q.len();
    let mut last: Option<InstantOf> = None;
    let mut last_end: Option<LogIdOf> = None;
    let mut k: usize = 0;
    loop
        invariant
            q0 == old(q)@, k <= n, n == q0.len(),
            <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
            q@ == q0.skip(k as int),
            forall|i: int| 0 <= i < k ==> p_ge(*matching, #[trigger] q0[i].last_log_id),
            k == 0 ==> last is None,
            k > 0 ==> last == Some(q0[earliest_end(q0, k as int)].sending_time) && last_end == q0[earliest_end(q0, k as int)].last_log_id,
        decreases n - k,
    {
        let (covered, partial) = match q.front() {
            Some(first) => (*matching >= first.last_log_id, *matching > first.prev_log_id),
            None => {
                proof { lemma_acked_prefix(q0, *matching, k as int); }
                return last;
            }
        };
        proof { assert(q@[0] == q0[k as int]); }
        if !covered {
            proof { lemma_acked_prefix(q0, *matching, k as int); }
            if partial {
                // the answer reaches into this request: it is the answered one
                let first_time = match q.front() { Some(first) => first.sending_time, None => { return last; } };
                return Some(first_time);
            }
            return last;
        }
        // A later request ending at the same log id (an entry-less request after a commit) is covered by this
        // answer but was not answered by it: keep the earlier sending time.
        let (end, time) = match q.front() { Some(first) => (first.last_log_id, first.sending_time), None => { return last; } };
        if last.is_none() || end > last_end {
            last = Some(time);
            last_end = end;
        }
        q.pop_front();
        k = k + 1;
        proof { assert(q@ =~= q0.skip(k as int)); }
    }
}

/// [fix, F-O3] A stream's in-flight queue: its requests in sending order, each range non-reversed and starting where
/// the previous one ended (`get_log_id_range` builds `[prev, last]` from the payload's `prev`, which `update_sent`
/// advances to the sent `last`).
pub(crate) open spec fn consecutive(q: Seq<InflightAppend>) -> bool {
    &&& forall|i: int| 0 <= i < q.len() ==> p_ge(#[trigger] q[i].last_log_id, q[i].prev_log_id)
    &&& forall|i: int| 0 < i < q.len() ==> #[trigger] q[i].prev_log_id == q[i - 1].last_log_id
}

/// In a stream's queue every request ends at or after the front's end.
pub(crate) proof fn lemma_ends_grow(q: Seq<InflightAppend>, i: int)
    requires
        crate::ports::openraft::shims::verus_glue::total_order::<Option<LogIdOf>>(),
        consecutive(q), 0 <= i < q.len(),
    ensures p_ge(q[i].last_log_id, q[0].last_log_id),
    decreases i,
{
    crate::ports::openraft::coupling::quorum::lemma_order(q[i].last_log_id, q[i].last_log_id, q[i].last_log_id);
    if i > 0 {
        lemma_ends_grow(q, i - 1);
        assert(p_ge(q[i].last_log_id, q[i].prev_log_id));
        crate::ports::openraft::coupling::quorum::lemma_order(q[i].last_log_id, q[i - 1].last_log_id, q[0].last_log_id);
    }
}

/// [fix, F-O3] Under the stream's transport contract, one answer per request in request order (`NetStreamAppend`), an
/// answer is the front request's: a success carries its last log id, a partial success a position inside its range.
/// For such an answer the credited time is the front request's sending time, never a later request's.
pub(crate) proof fn lemma_credits_answered(q: Seq<InflightAppend>, matching: Option<LogIdOf>)
    requires
        q.len() > 0,
        consecutive(q),
        matching == q[0].last_log_id || (p_gt(matching, q[0].prev_log_id) && !p_ge(matching, q[0].last_log_id)),
    ensures credited(q, matching) == Some(q[0].sending_time),
{
    crate::ports::openraft::shims::verus_glue::lemma_total_order_log_id();
    crate::ports::openraft::coupling::quorum::lemma_order(matching, matching, matching);
    let k = acked_prefix(q, matching);
    lemma_acked_prefix_bounds(q, matching);
    if matching == q[0].last_log_id {
        // every covered request ends at or below the front's end, so none ends strictly after it
        lemma_earliest_end_front(q, matching, k);
        if k < q.len() {
            // the request after the run starts where the run's last request ended, at the front's end: not inside
            assert(k > 0);
            lemma_ends_grow(q, k - 1);
            assert(q[k].prev_log_id == q[k - 1].last_log_id);
            crate::ports::openraft::coupling::quorum::lemma_order(matching, q[k - 1].last_log_id, q[k - 1].last_log_id);
            assert(!p_gt(matching, q[k].prev_log_id));
        }
    } else {
        assert(k == 0);
    }
}

/// The covered run lies inside the queue, and each request in it ends at or below `matching`.
pub(crate) proof fn lemma_acked_prefix_bounds(q: Seq<InflightAppend>, matching: Option<LogIdOf>)
    ensures
        0 <= acked_prefix(q, matching) <= q.len(),
        forall|i: int| 0 <= i < acked_prefix(q, matching) ==> p_ge(matching, #[trigger] q[i].last_log_id),
        acked_prefix(q, matching) < q.len() ==> !p_ge(matching, q[acked_prefix(q, matching)].last_log_id),
    decreases q.len(),
{
    if q.len() > 0 && p_ge(matching, q[0].last_log_id) {
        let q1 = q.skip(1);
        lemma_acked_prefix_bounds(q1, matching);
        assert forall|i: int| 0 <= i < acked_prefix(q, matching) implies p_ge(matching, #[trigger] q[i].last_log_id) by {
            if i > 0 { assert(q[i] == q1[i - 1]); }
        }
        if acked_prefix(q, matching) < q.len() { assert(q[acked_prefix(q, matching)] == q1[acked_prefix(q1, matching)]); }
    }
}

/// When every covered request ends at or below the front's end, the earliest request ending at the run's end is the
/// front.
pub(crate) proof fn lemma_earliest_end_front(q: Seq<InflightAppend>, matching: Option<LogIdOf>, n: int)
    requires
        crate::ports::openraft::shims::verus_glue::total_order::<Option<LogIdOf>>(),
        q.len() > 0, matching == q[0].last_log_id,
        0 <= n <= q.len(),
        forall|i: int| 0 <= i < n ==> p_ge(matching, #[trigger] q[i].last_log_id),
    ensures n > 0 ==> earliest_end(q, n) == 0,
    decreases n,
{
    if n > 1 {
        lemma_earliest_end_front(q, matching, n - 1);
        crate::ports::openraft::coupling::quorum::lemma_order(q[n - 1].last_log_id, q[0].last_log_id, q[0].last_log_id);
        assert(p_ge(matching, q[n - 1].last_log_id));
    }
}

impl InflightAppendQueue
{
    /// Host: the queue's constructor.
    #[verifier::external_body]
    pub(crate) fn new() -> Self {
        Self {
            queue: Arc::new(Mutex::new(VecDeque::with_capacity(32))),
        }
    }

    /// Host: records a new in-flight AppendEntries request (upstream's).
    #[verifier::external_body]
    pub(crate) fn push(&self, prev_log_id: Option<LogIdOf>, last_log_id: Option<LogIdOf>) {
        let mut q = self.queue.lock().unwrap();
        let inflight = InflightAppend::new(prev_log_id, last_log_id);
        q.push_back(inflight)
    }

    /// Host: removes stale requests through the first request at or containing a conflict point and returns that
    /// request's sending time (upstream's, unchanged).
    #[verifier::external_body]
    pub(crate) fn drain_conflicted(&self, conflict_log_id: &LogIdOf) -> Option<InstantOf> {
        let mut q = self.queue.lock().unwrap();

        while let Some(first) = q.front() {
            let starts_at_conflict = first.prev_log_id.as_ref() == Some(conflict_log_id);
            let ends_at_or_before_conflict = first.last_log_id.as_ref() <= Some(conflict_log_id);
            let is_stale = !starts_at_conflict && ends_at_or_before_conflict;
            if is_stale {
                q.pop_front();
                continue;
            }

            let contains_conflict = first.prev_log_id.as_ref() < Some(conflict_log_id);
            let matches_conflict = starts_at_conflict || contains_conflict;
            if matches_conflict {
                let sending_time = first.sending_time;
                q.pop_front();
                return Some(sending_time);
            }

            break;
        }

        None
    }

    /// [fix, F-O3] Removes all requests with `last_log_id <= matching` and returns the sending time of the answered
    /// request, the front one, if the acknowledgement reaches into its range. The computation is `drain_acked_queue`,
    /// verified; this method only takes the lock.
    #[verifier::external_body]
    pub(crate) fn drain_acked(&self, matching: &Option<LogIdOf>) -> Option<InstantOf> {
        let mut q = self.queue.lock().unwrap();
        drain_acked_queue(&mut q, matching)
    }
}

} // verus!
