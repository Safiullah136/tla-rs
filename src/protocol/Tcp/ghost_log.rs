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

/// `rs` is a run of steps from `s` at time `t0` or later.
pub open spec fn chain_ok(c: Config, s: Endpoint, t0: nat, rs: Seq<Rec>) -> bool
    decreases rs.len(),
{
    if rs.len() == 0 { true } else {
        &&& t0 <= rs[0].now
        &&& endpoint_step(c, rs[0].now, s, rs[0].post, rs[0].recv, rs[0].sent, rs[0].step)
        &&& chain_ok(c, rs[0].post, rs[0].now, rs.drop_first())
    }
}

/// Closing a run of segments: the log grows by `rs`.
pub proof fn lemma_push_chain(c: Config, log: Seq<Rec>, rs: Seq<Rec>)
    requires log_inv(c, log), chain_ok(c, replay(log), last_now(log), rs),
    ensures log_inv(c, log + rs), replay(log + rs) == (if rs.len() == 0 { replay(log) } else { rs.last().post }),
        rs.len() > 0 ==> last_now(log + rs) == rs.last().now, rs.len() == 0 ==> log + rs == log,
    decreases rs.len(),
{
    if rs.len() == 0 {
        assert(log + rs =~= log);
    } else {
        lemma_push(c, log, rs[0]);
        let l1 = log.push(rs[0]);
        lemma_push_chain(c, l1, rs.drop_first());
        assert(l1 + rs.drop_first() =~= log + rs);
        if rs.len() > 1 { assert(rs.drop_first().last() == rs.last()); }
    }
}

/// The endpoint at the end of a run from `s`.
pub open spec fn run_end(s: Endpoint, rs: Seq<Rec>) -> Endpoint {
    if rs.len() == 0 { s } else { rs.last().post }
}

/// Two runs, the second from where the first ends, make one.
pub proof fn lemma_chain_concat(c: Config, s: Endpoint, t0: nat, rs1: Seq<Rec>, t1: nat, rs2: Seq<Rec>)
    requires chain_ok(c, s, t0, rs1), chain_ok(c, run_end(s, rs1), t1, rs2),
        rs1.len() > 0 ==> rs1.last().now <= t1, rs1.len() == 0 ==> t0 <= t1,
    ensures chain_ok(c, s, t0, rs1 + rs2),
    decreases rs1.len(),
{
    if rs1.len() == 0 {
        assert(rs1 + rs2 =~= rs2);
        if rs2.len() > 0 { assert(chain_ok(c, s, t1, rs2)); }
    } else {
        let tail = rs1.drop_first();
        assert((rs1 + rs2).drop_first() =~= tail + rs2);
        assert((rs1 + rs2)[0] == rs1[0]);
        if tail.len() > 0 { assert(tail.last() == rs1.last()); } else { assert(rs1.len() == 1); }
        lemma_chain_concat(c, rs1[0].post, rs1[0].now, tail, t1, rs2);
    }
}

/// The log extended by a run replays to where the run ends.
pub proof fn lemma_replay_concat(log: Seq<Rec>, rs: Seq<Rec>)
    ensures replay(log + rs) == run_end(replay(log), rs),
{
    if rs.len() == 0 { assert(log + rs =~= log); } else { assert((log + rs).last() == rs.last()); }
}

} // verus!
