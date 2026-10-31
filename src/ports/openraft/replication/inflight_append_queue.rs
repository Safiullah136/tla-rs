//! Port of openraft `openraft/src/replication/inflight_append_queue.rs` (pinned: third_party/openraft.lock), brought
//! into the tier by the F-O3 fix (branch `openraft-fix`). The queue itself (`Arc<Mutex<VecDeque<..>>>`) is host
//! state; what is verified is what `push` and a response do to the queue, `push_queue` and `drain_acked_queue`, which
//! the methods apply under the lock. `drain_acked` is the fixed function: a response answers the oldest unanswered
//! request (one response per request, in request order) and credits that request's sending time; upstream credited
//! the last request the acknowledgement covered, and dropped covered requests whose own responses had not arrived.
//! `drain_conflicted` is upstream's.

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
/// [fix, F-O3] A stream returns one response per request, in request order: a response answers the
/// oldest unanswered request, whose sending time is returned for RTT calculation and the leader's
/// quorum-acknowledgement clock. Answered requests are drained once the matching log id covers them.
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

/// [fix, F-O3] Two queue records describe the same request (the `answered` mark aside).
pub(crate) open spec fn same_request(x: InflightAppend, y: InflightAppend) -> bool {
    x.sending_time == y.sending_time && x.prev_log_id == y.prev_log_id && x.last_log_id == y.last_log_id
}

/// [fix, F-O3] The queue against its stream, across calls. `sent` is every request the stream has sent, in sending
/// order, and `a` the number of responses received; the transport returns one response per request, in request order
/// (`NetStreamAppend`), so the responses received answered `sent[0..a]` and the next one answers `sent[a]`. The queue
/// holds the sent requests from `i0` on, and exactly those before `a` are marked answered: no request whose response
/// has not arrived has been removed.
pub(crate) open spec fn queue_ok(q: Seq<InflightAppend>, sent: Seq<InflightAppend>, i0: int, a: int) -> bool {
    &&& 0 <= i0 <= a <= sent.len()
    &&& q.len() == sent.len() - i0
    &&& forall|j: int| 0 <= j < q.len() ==> same_request(#[trigger] q[j], sent[i0 + j]) && q[j].answered == (i0 + j < a)
}

/// [fix, F-O3] A successful response acknowledges some of request `r`: it covers it, or reaches into its range.
pub(crate) open spec fn acknowledges(r: InflightAppend, matching: Option<LogIdOf>) -> bool {
    p_ge(matching, r.last_log_id) || p_gt(matching, r.prev_log_id)
}

/// A new stream's queue is empty: nothing sent, nothing answered.
pub(crate) proof fn lemma_queue_ok_empty()
    ensures queue_ok(Seq::<InflightAppend>::empty(), Seq::<InflightAppend>::empty(), 0, 0),
{
}

/// [fix, F-O3] Sending a request appends it to the queue, unanswered. Keeps `queue_ok` with the request sent.
pub(crate) fn push_queue(q: &mut VecDeque<InflightAppend>, req: InflightAppend,
    Ghost(sent): Ghost<Seq<InflightAppend>>, Ghost(i0): Ghost<int>, Ghost(a): Ghost<int>)
    requires queue_ok(old(q)@, sent, i0, a), !req.answered,
    ensures queue_ok(q@, sent.push(req), i0, a),
{
    q.push_back(req);
    proof {
        let s2 = sent.push(req);
        assert forall|j: int| 0 <= j < q@.len() implies same_request(#[trigger] q@[j], s2[i0 + j])
            && q@[j].answered == (i0 + j < a) by {
            if j < old(q)@.len() { assert(q@[j] == old(q)@[j]); assert(s2[i0 + j] == sent[i0 + j]); }
            else { assert(q@[j] == req); assert(s2[i0 + j] == req); }
        }
    }
}

/// [fix, F-O3] What a successful response does to the queue, verified (the body of `drain_acked`, under its lock).
/// The response answers request `a`, the oldest unanswered one: it is marked answered, and its sending time is
/// credited when the response acknowledges any of it. Then the answered requests at the front that `matching` covers
/// are dropped; a covered request whose own response has not arrived stays, so that its response is credited to it.
/// Across calls `queue_ok` holds with one more response, so the k-th response credits the k-th request, never a later
/// one. Upstream credited the last request the acknowledgement covered and dropped every covered request (F-O3,
/// findings.md); the first fix (credit the earliest covered request ending at the run's end) still dropped covered
/// requests not yet answered, so a later response could be credited to a request sent after its own.
pub(crate) fn drain_acked_queue(q: &mut VecDeque<InflightAppend>, matching: &Option<LogIdOf>,
    Ghost(sent): Ghost<Seq<InflightAppend>>, Ghost(i0): Ghost<int>, Ghost(a): Ghost<int>) -> (r: Option<InstantOf>)
    requires queue_ok(old(q)@, sent, i0, a),
    ensures
        a < sent.len() ==> r == (if acknowledges(sent[a], *matching) { Some(sent[a].sending_time) } else { None }),
        a < sent.len() ==> queue_ok(q@, sent, i0 + (old(q)@.len() - q@.len()), a + 1),
        a == sent.len() ==> r is None && queue_ok(q@, sent, i0 + (old(q)@.len() - q@.len()), a),
{
    proof { crate::ports::openraft::shims::verus_glue::lemma_cmp_agrees_log_id(); }
    let ghost q0 = q@;
    let n = q.len();
    // [port, T3] `q.iter_mut().find(|req| !req.answered)` as an index loop: the answered requests are a prefix
    let mut i: usize = 0;
    while i < n && q[i].answered
        invariant
            q@ == q0, q0 == old(q)@, n == q0.len(), 0 <= i <= n, queue_ok(q0, sent, i0, a),
            forall|j: int| 0 <= j < i ==> (#[trigger] q0[j]).answered,
        decreases n - i,
    {
        i = i + 1;
    }
    proof {
        if a < sent.len() {
            // the oldest unanswered request is at `a - i0`: every request before it is answered, it is not
            let k = a - i0;
            assert(0 <= k < q0.len());
            assert(!q0[k].answered);
            if (i as int) > k { assert(q0[k].answered); }
            if (i as int) < k { assert(q0[i as int].answered); }
            assert(i as int == k);
        } else {
            // every request in the queue is answered
            if i < n { assert(q0[i as int].answered); }
            assert(i == n);
        }
    }
    // [port, T3] the update in place through `remove` and `insert` (same queue as upstream's `&mut` through `find`)
    let answered = if i < n {
        let mut req = match q.remove(i) { Some(req) => req, None => { return None; } };
        req.answered = true;
        let acknowledged = *matching >= req.last_log_id || *matching > req.prev_log_id;
        let t = req.sending_time;
        q.insert(i, req);
        if acknowledged { Some(t) } else { None }
    } else {
        None
    };
    let ghost q1 = q@;
    let ghost a1: int = if a < sent.len() { a + 1 } else { a };
    proof {
        assert(q1.len() == q0.len());
        assert forall|j: int| 0 <= j < q1.len() implies same_request(#[trigger] q1[j], sent[i0 + j])
            && q1[j].answered == (i0 + j < a1) by {
            if i < n && j == i as int { assert(same_request(q0[j], sent[i0 + j])); } else { assert(q1[j] == q0[j]); }
        }
        assert(queue_ok(q1, sent, i0, a1));
    }
    // drop the answered requests at the front that `matching` covers
    loop
        invariant
            queue_ok(q@, sent, i0 + (q1.len() - q@.len()), a1), q@.len() <= q1.len(), q1.len() == old(q)@.len(),
            <Option<LogIdOf> as vstd::std_specs::cmp::PartialOrdSpec>::obeys_partial_cmp_spec(),
        decreases q@.len(),
    {
        let drop = match q.front() {
            Some(first) => first.answered && *matching >= first.last_log_id,
            None => false,
        };
        if !drop {
            break;
        }
        let ghost qb = q@;
        let ghost ib = i0 + (q1.len() - q@.len());
        q.pop_front();
        proof {
            assert(qb[0].answered);
            assert(ib < a1);
            assert forall|j: int| 0 <= j < q@.len() implies same_request(#[trigger] q@[j], sent[ib + 1 + j])
                && q@[j].answered == (ib + 1 + j < a1) by {
                assert(q@[j] == qb[j + 1]);
            }
        }
    }
    answered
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

    /// Records a new in-flight AppendEntries request. The computation is `push_queue`, verified; this method only
    /// takes the lock (the ghost stream is the host's, K row 49).
    #[verifier::external_body]
    pub(crate) fn push(&self, prev_log_id: Option<LogIdOf>, last_log_id: Option<LogIdOf>) {
        let mut q = self.queue.lock().unwrap();
        let inflight = InflightAppend::new(prev_log_id, last_log_id);
        push_queue(&mut q, inflight, Ghost(vstd::pervasive::arbitrary()), Ghost(0), Ghost(0))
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

    /// [fix, F-O3] Handles a successful response: it answers the oldest unanswered request, whose sending time is
    /// returned if the response acknowledges any of it; then removes the answered requests with
    /// `last_log_id <= matching`. The computation is `drain_acked_queue`, verified; this method only takes the lock
    /// (the ghost stream is the host's, K row 49).
    #[verifier::external_body]
    pub(crate) fn drain_acked(&self, matching: &Option<LogIdOf>) -> Option<InstantOf> {
        let mut q = self.queue.lock().unwrap();
        drain_acked_queue(&mut q, matching, Ghost(vstd::pervasive::arbitrary()), Ghost(0), Ghost(0))
    }
}

} // verus!
