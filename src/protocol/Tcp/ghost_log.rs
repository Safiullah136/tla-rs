//! [N3-2] The ghost log of one endpoint (docs/ghost-log/smoltcp/coupling.md §1).
//!
//! The method's log is flat: `Recv | Tick`, then `Set`, then at most one `Send`, then `Close(step)`
//! (docs/ghost-log/method/design.md §2). Every segment the smoltcp socket writes is closed within the
//! call that opens it, and its one `Set` carries the whole endpoint, so a segment is one record here:
//! the step, the time, the segment received (the `Recv` opener), the segment sent (the `Send`), and
//! the endpoint after it (the `Set`). `replay` is the last record's endpoint, and `log_inv` says that
//! every record is one `endpoint_step` from the endpoint the records before it replay to.
use vstd::prelude::*;
use super::types::*;
use super::endpoint::*;

verus! {

/// One closed segment of the log.
pub struct Rec {
    pub step: Step,
    pub now: nat,
    pub recv: Option<Segment>,
    pub sent: Option<Segment>,
    pub post: Endpoint,
}

/// The endpoint the log replays to.
pub open spec fn replay(log: Seq<Rec>) -> Endpoint {
    if log.len() == 0 { init_endpoint() } else { log.last().post }
}

/// The time of the last record (0 for the empty log).
pub open spec fn last_now(log: Seq<Rec>) -> nat {
    if log.len() == 0 { 0 } else { log.last().now }
}

/// Every record is a step of the spec from what the records before it replay to; time does not go
/// back.
pub open spec fn log_inv(c: Config, log: Seq<Rec>) -> bool {
    &&& forall|i: int| 0 <= i < log.len() ==> #[trigger] endpoint_step(c, log[i].now, replay(log.take(i)),
            log[i].post, log[i].recv, log[i].sent, log[i].step)
    &&& forall|i: int, j: int| 0 <= i < j < log.len() ==> #[trigger] log[i].now <= #[trigger] log[j].now
}

/// The empty log: the initial endpoint.
pub proof fn lemma_empty_log(c: Config)
    ensures log_inv(c, Seq::<Rec>::empty()), replay(Seq::<Rec>::empty()) == init_endpoint(),
{
}

/// Closing a segment that is a step of the spec keeps the invariant and moves the replay.
pub proof fn lemma_push(c: Config, log: Seq<Rec>, r: Rec)
    requires log_inv(c, log), last_now(log) <= r.now,
        endpoint_step(c, r.now, replay(log), r.post, r.recv, r.sent, r.step),
    ensures log_inv(c, log.push(r)), replay(log.push(r)) == r.post, last_now(log.push(r)) == r.now,
{
    let l2 = log.push(r);
    assert forall|i: int| 0 <= i < l2.len() implies #[trigger] endpoint_step(c, l2[i].now, replay(l2.take(i)),
        l2[i].post, l2[i].recv, l2[i].sent, l2[i].step) by {
        if i < log.len() {
            assert(l2.take(i) =~= log.take(i));
            assert(l2[i] == log[i]);
        } else {
            assert(l2.take(i) =~= log);
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < l2.len() implies #[trigger] l2[i].now <= #[trigger] l2[j].now by {
        if j == log.len() && i < log.len() {
            assert(log[i].now <= log.last().now || i == log.len() - 1);
        }
    }
}

} // verus!
