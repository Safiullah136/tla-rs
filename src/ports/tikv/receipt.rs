//! Ghost provenance for delayed CheckTxnStatus pushed-floor replies.
//! The source's reply describes its send state, not its delivery state. Keep
//! that state and the actual returned lock; derive delivery authorization by
//! induction over enabled transitions. No extra protocol State field is needed.
//! This repairs proof admission, not a demonstrated TiKV implementation bug.
use vstd::prelude::*;
use crate::protocol::TiKV::{model as m, safety};
use super::{abort_coupling, certificate, client, ghost_log, read_coupling};
use super::storage::{Lock, Physical};
use super::types::{Error, ReleasedLock, TxnStatus};
use super::representation::{Values, corresponds};

verus! {

/// Immutable send-time provenance. This is ghost data, not a wire-format change.
pub struct Receipt {
    pub issued: m::State,
    pub txn: u64,
    pub key: u64,
    pub caller: u64,
    pub lock: Lock,
}

pub open spec fn reply(receipt: Receipt) -> Result<(TxnStatus, Option<ReleasedLock>), Error> {
    Ok((TxnStatus::Uncommitted { lock: receipt.lock, min_commit_ts_pushed: true }, None))
}

pub open spec fn authentic(c: m::Config, receipt: Receipt) -> bool {
    m::inv(c, receipt.issued)
        && abort_coupling::status_reply(c, receipt.issued, receipt.txn, receipt.key,
            receipt.caller, reply(receipt))
}

/// Unlike the source's MAX sentinel flag, a strict numeric floor is reusable.
/// Another snapshot is permitted only if it too lies strictly below that floor.
pub open spec fn permits(receipt: Receipt, snapshot: u64) -> bool {
    snapshot < receipt.lock.min_commit_ts
}

pub open spec fn retained(c: m::Config, s: m::State, receipt: Receipt) -> bool {
    authentic(c, receipt) && s.lower.dom().contains(receipt.txn as int)
        && receipt.lock.min_commit_ts as int <= s.lower[receipt.txn as int]
}

/// The two state facts are exactly run_status's output guarantees. Match its
/// actual Uncommitted result before calling; no delivery-time status is needed.
pub proof fn from_status(c: m::Config, issued: m::State, txn: u64, key: u64,
    caller: u64, lock: Lock, result: Result<(TxnStatus, Option<ReleasedLock>), Error>)
    -> (receipt: Receipt)
    requires m::inv(c, issued),
        abort_coupling::status_reply(c, issued, txn, key, caller, result),
        result == Ok((TxnStatus::Uncommitted { lock, min_commit_ts_pushed: true }, None)),
    ensures authentic(c, receipt), retained(c, issued, receipt),
        receipt.issued == issued, receipt.txn == txn, receipt.key == key,
        receipt.caller == caller, receipt.lock == lock, reply(receipt) == result,
{
    Receipt { issued, txn, key, caller, lock }
}

/// All model actions are covered, not just the decisions in example histories.
pub proof fn step_preserves(c: m::Config, s: m::State, a: m::Action, receipt: Receipt)
    requires m::config_ok(c), m::inv(c, s), m::enabled(c, s, a), retained(c, s, receipt),
    ensures retained(c, m::apply(c, s, a), receipt),
{
    safety::step_lower_bound(c, s, a, receipt.txn as int);
}

/// Arbitrary finite suffix of an execution, beginning at the actual reply state.
/// In particular, the suffix need not preserve pending, primary ownership,
/// tickets, physical rollback records, or the truth of the old status_reply.
pub proof fn path_preserves(c: m::Config, states: Seq<m::State>, actions: Seq<m::Action>,
    receipt: Receipt, i: int)
    requires m::config_ok(c), authentic(c, receipt), ghost_log::path(c, states, actions),
        states[0] == receipt.issued, 0 <= i < states.len(),
    ensures m::inv(c, states[i]), retained(c, states[i], receipt),
    decreases i,
{
    if i > 0 {
        path_preserves(c, states, actions, receipt, i - 1);
        assert(m::step(c, states[i - 1], states[i], actions[i - 1]));
        step_preserves(c, states[i - 1], actions[i - 1], receipt);
        safety::step_safe(c, states[i - 1], actions[i - 1]);
    }
}

/// The delivery guard is a conclusion. Its only snapshot premise is allocation
/// plus the bound in the old reply, never a fresh status/authorization premise.
pub proof fn delayed_admission(c: m::Config, states: Seq<m::State>, actions: Seq<m::Action>,
    receipt: Receipt, snapshot: u64)
    requires m::config_ok(c), authentic(c, receipt), ghost_log::path(c, states, actions),
        states[0] == receipt.issued, states.last().snapshots.contains(snapshot as int),
        permits(receipt, snapshot),
    ensures m::inv(c, states.last()), retained(c, states.last(), receipt),
        client::admitted(c, states.last(), client::Input::Bypass { txn: receipt.txn, snapshot }),
        m::enabled(c, states.last(), m::Action::AuthorizeBypass {
            txn: receipt.txn as int, snapshot: snapshot as int }),
        states.last().commits.dom().contains(receipt.txn as int) ==>
            states.last().commits[receipt.txn as int] > snapshot as int,
        forall|key: int| !m::visible(c, states.last(), snapshot as int, key, receipt.txn as int),
{
    path_preserves(c, states, actions, receipt, states.len() as int - 1);
    safety::lower_bound_excludes(c, states.last(), receipt.txn as int, snapshot as int);
}

/// End-to-end link to the real read wrapper's reader_authority precondition.
/// The ordinary client certificate preserves the physical image; no new server
/// observation or implementation-owned bypass check is smuggled into the path.
pub proof fn authorize_read(c: m::Config, states: Seq<m::State>, actions: Seq<m::Action>,
    receipt: Receipt, snapshot: u64, physical: Physical, values: Values)
    -> (out: certificate::Closed)
    requires m::config_ok(c), authentic(c, receipt), ghost_log::path(c, states, actions),
        states[0] == receipt.issued, states.last().snapshots.contains(snapshot as int),
        permits(receipt, snapshot), corresponds(c, states.last(), physical, values),
    ensures certificate::valid(c, out), out.before == states.last(),
        out.physical_before == physical, out.physical_after == physical,
        out.after == m::apply(c, states.last(), m::Action::AuthorizeBypass {
            txn: receipt.txn as int, snapshot: snapshot as int }),
        m::inv(c, out.after), corresponds(c, out.after, physical, values),
        snapshot < u64::MAX, out.after.snapshots.contains(snapshot as int),
        read_coupling::reader_authority(out.after, snapshot, seq![receipt.txn], Seq::empty()),
{
    delayed_admission(c, states, actions, receipt, snapshot);
    let out = client::input_certificate(c, states.last(), physical, values,
        client::Input::Bypass { txn: receipt.txn, snapshot });
    assert forall|id: u64| seq![receipt.txn].contains(id) implies
        out.after.abort_auth.contains(id as int)
            || out.after.bypass.contains((id as int, snapshot as int)) by {
        assert(id == receipt.txn);
    }
    out
}

/// A true pushed flag alone cannot authorize a different, too-new snapshot.
pub proof fn wrong_snapshot_rejected(receipt: Receipt, snapshot: u64)
    requires snapshot >= receipt.lock.min_commit_ts,
    ensures !permits(receipt, snapshot),
{}

} // verus!
