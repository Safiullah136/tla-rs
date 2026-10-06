//! Ghost replay of observed inputs, staged CF edits and actual application.
//! `Close` never executes the atomic model: a caller must prove that the raw
//! projection already equals the endpoint of its independently justified steps.
use vstd::prelude::*;
use crate::protocol::TiKV::model as m;
use crate::protocol::TiKV::safety;
use super::storage::{Physical, Modify, Kind, empty, edit};

verus! {

pub enum RequestKind { Prewrite, Commit, Cleanup, Rollback, CheckStatus, Resolve, Read, Gc }
pub struct Request {
    pub kind: RequestKind,
    pub txn: int,
    pub keys: Set<int>,
    pub timestamp: int,
}
pub enum Outcome { Committed { timestamp: int }, RolledBack }
pub enum Reply {
    /// The wire Commit response echoes the request. It is NOT status evidence.
    CommitAck { txn: int, requested: int },
    Status { txn: int, outcome: Outcome },
    Uncommitted { txn: int, minimum: int, bypass: bool },
    Prepared { txn: int, keys: Set<int> },
    Value { snapshot: int, key: int, value: Option<int> },
    Done,
    Failed,
}

pub enum Entry {
    Begin { txn: int },
    Snapshot { timestamp: int },
    ReserveCommit { txn: int, timestamp: int },
    Cancel { txn: int },
    Open { request: Request, observed: Physical },
    Stage { modification: Modify },
    Submit,
    Applied,
    /// Valid only for a definitely-not-applied batch, never an ambiguous timeout.
    Discarded,
    /// Causal evidence from a checked primary record/application certificate.
    /// Unlike CommitAck, its timestamp is the actual durable timestamp.
    Evidence { txn: int, outcome: Outcome },
    Bypass { txn: int, snapshot: int },
    Read { observation: m::Read },
    Respond { reply: Reply },
    Close { states: Seq<m::State>, actions: Seq<m::Action> },
}

/// This projection is a literal interpretation of a CF operation, NOT a call to
/// `model::apply`. Inconsistent intermediate write/unlock states are intentional;
/// only closed applied batches claim the independent model's invariant.
pub open spec fn project_modify(c: m::Config, s: m::State, modification: Modify) -> m::State {
    match modification {
        Modify::PutLock { key, lock } => {
            let t = lock.start_ts as int;
            let k = key as int;
            let lower = if c.dom().contains(t) && c[t].primary == k
                && s.lower.dom().contains(t) && (lock.min_commit_ts as int) > s.lower[t] {
                s.lower.insert(t, lock.min_commit_ts as int)
            } else { s.lower };
            m::State { locks: s.locks.insert(k, t), lower, ..s }
        },
        Modify::DeleteLock { key } => m::State { locks: s.locks.remove(key as int), ..s },
        Modify::PutWrite { key, ts, write } => {
            let t = write.start_ts as int;
            let k = key as int;
            let n = if write.kind == Kind::Rollback {
                m::State {
                    rollback: s.rollback.insert((t, k)),
                    aborted: if c.dom().contains(t) && c[t].primary == k {
                        s.aborted.insert(t)
                    } else { s.aborted }, ..s
                }
            } else {
                m::State {
                    installed: s.installed.insert((t, k)),
                    commits: if c.dom().contains(t) && c[t].primary == k {
                        s.commits.insert(t, ts as int)
                    } else { s.commits }, ..s
                }
            };
            if write.overlapped {
                m::State {
                    rollback: n.rollback.insert((ts as int, k)),
                    aborted: if c.dom().contains(ts as int) && c[ts as int].primary == k {
                        n.aborted.insert(ts as int)
                    } else { n.aborted }, ..n
                }
            } else { n }
        },
        // Physical collection never erases the logical decision history.
        Modify::DeleteWrite { .. } | Modify::PutValue { .. } | Modify::DeleteValue { .. } => s,
    }
}

pub open spec fn project_modifies(c: m::Config, s: m::State, modifications: Seq<Modify>) -> m::State
    decreases modifications.len(),
{
    if modifications.len() == 0 { s } else {
        project_modify(c, project_modifies(c, s, modifications.drop_last()), modifications.last())
    }
}

pub struct Replay {
    pub physical: Physical,
    pub projected: m::State,
    pub pending: Seq<Modify>,
    pub request: Option<Request>,
    pub observed: Physical,
    pub submitted: bool,
    pub boundary: m::State,
    pub responses: Seq<Reply>,
}

pub open spec fn replay_initial() -> Replay {
    Replay { physical: empty(), projected: m::initial(), pending: Seq::empty(),
        request: None, observed: empty(), submitted: false, boundary: m::initial(),
        responses: Seq::empty() }
}

pub open spec fn apply_entry(c: m::Config, r: Replay, e: Entry) -> Replay {
    let s = r.projected;
    match e {
        Entry::Begin { txn } => Replay { projected: m::State {
            clock: txn, lower: s.lower.insert(txn, c[txn].initial_floor),
            snapshots: s.snapshots.insert(txn), ..s }, ..r },
        Entry::Snapshot { timestamp } => Replay { projected: m::State {
            clock: timestamp, snapshots: s.snapshots.insert(timestamp), ..s }, ..r },
        Entry::ReserveCommit { txn, timestamp } => Replay { projected: m::State {
            clock: timestamp, tickets: s.tickets.insert(txn, timestamp), ..s }, ..r },
        Entry::Cancel { txn } => Replay { projected: m::State {
            cancelled: s.cancelled.insert(txn), ..s }, ..r },
        Entry::Open { request, observed } => Replay { request: Some(request), observed,
            pending: Seq::empty(), submitted: false, ..r },
        Entry::Stage { modification } => Replay { pending: r.pending.push(modification), ..r },
        Entry::Submit => Replay { submitted: true, ..r },
        Entry::Applied => Replay {
            physical: super::storage::edits(r.physical, r.pending),
            projected: project_modifies(c, s, r.pending),
            pending: Seq::empty(), submitted: false, ..r },
        Entry::Discarded => Replay { pending: Seq::empty(), submitted: false, ..r },
        Entry::Evidence { txn, outcome } => Replay { projected: match outcome {
            Outcome::Committed { timestamp } => m::State {
                commit_auth: s.commit_auth.insert(txn, timestamp), ..s },
            Outcome::RolledBack => m::State { abort_auth: s.abort_auth.insert(txn), ..s },
        }, ..r },
        Entry::Bypass { txn, snapshot } => Replay { projected: m::State {
            bypass: s.bypass.insert((txn, snapshot)), ..s }, ..r },
        Entry::Read { observation } => Replay { projected: m::State {
            reads: s.reads.insert(observation), ..s }, ..r },
        Entry::Respond { reply } => Replay { responses: r.responses.push(reply), ..r },
        Entry::Close { .. } => Replay { boundary: s, request: None, ..r },
    }
}

#[verifier::opaque]
pub open spec fn replay(c: m::Config, log: Seq<Entry>) -> Replay
    decreases log.len(),
{
    if log.len() == 0 { replay_initial() } else {
        apply_entry(c, replay(c, log.drop_last()), log.last())
    }
}

pub open spec fn path(c: m::Config, states: Seq<m::State>, actions: Seq<m::Action>) -> bool {
    &&& states.len() == actions.len() + 1
    &&& forall|i: int| 0 <= i < actions.len() ==>
        m::step(c, states[i], states[i + 1], actions[i])
}

/// Local sequencing rules do not manufacture storage/transport evidence.
/// Snapshot/latch owners preserve only the request footprint; disjoint keys may
/// change. This is a canonical linearization log, not an RPC-arrival order.
/// Unknown application outcomes admit no Discarded event.
pub open spec fn sequencing(c: m::Config, r: Replay, e: Entry) -> bool {
    match e {
        Entry::Open { request, observed } => r.request is None && r.pending.len() == 0
            && forall|key: u64| request.keys.contains(key as int) ==>
                super::framing::same_key(observed,r.physical,key),
        Entry::Stage { .. } => r.request is Some && !r.submitted,
        Entry::Submit => r.request is Some && !r.submitted,
        Entry::Applied => r.request is Some && r.submitted,
        Entry::Discarded => r.request is Some,
        Entry::Close { states, actions } => r.pending.len() == 0 && !r.submitted
            && path(c, states, actions) && states[0] == r.boundary
            && states.last() == r.projected,
        _ => true,
    }
}

pub open spec fn log_ok(c: m::Config, log: Seq<Entry>) -> bool {
    forall|i: int| 0 <= i < log.len() ==>
        sequencing(c, replay(c, log.subrange(0, i)), log[i])
}

pub proof fn replay_push(c: m::Config, log: Seq<Entry>, e: Entry)
    ensures replay(c, log.push(e)) == apply_entry(c, replay(c, log), e),
{
    reveal(replay);
    assert(log.push(e).drop_last() =~= log);
}

pub proof fn append_entry(c: m::Config, log: Seq<Entry>, e: Entry)
    requires log_ok(c, log), sequencing(c, replay(c, log), e),
    ensures log_ok(c, log.push(e)),
{
    assert forall|i: int| 0 <= i < log.push(e).len() implies
        sequencing(c, replay(c, log.push(e).subrange(0, i)), log.push(e)[i]) by {
        if i < log.len() {
            assert(log.push(e).subrange(0, i) =~= log.subrange(0, i));
        } else {
            assert(log.push(e).subrange(0, i) =~= log);
        }
    }
}

pub proof fn path_safe(c: m::Config, states: Seq<m::State>, actions: Seq<m::Action>, i: int)
    requires m::config_ok(c), path(c, states, actions), m::inv(c, states[0]),
        0 <= i < states.len(),
    ensures m::inv(c, states[i]),
    decreases i,
{
    if i > 0 {
        path_safe(c, states, actions, i - 1);
        assert(m::step(c, states[i - 1], states[i], actions[i - 1]));
        safety::step_safe(c, states[i - 1], actions[i - 1]);
    }
}

/// All closed segments refine the independent model, regardless of how many
/// intermediate staged edits exist. Code-owned close proofs discharge path.
pub proof fn closed_prefix_safe(c: m::Config, log: Seq<Entry>)
    requires m::config_ok(c), log_ok(c, log),
    ensures m::inv(c, replay(c, log).boundary),
    decreases log.len(),
{
    reveal(replay);
    if log.len() == 0 {
        safety::init_safe(c);
    } else {
        let before = log.drop_last();
        assert forall|i: int| 0 <= i < before.len() implies
            sequencing(c, replay(c, before.subrange(0, i)), before[i]) by {
            assert(before.subrange(0, i) =~= log.subrange(0, i));
        }
        closed_prefix_safe(c, before);
        assert(log.subrange(0, log.len() - 1) =~= before);
        assert(sequencing(c, replay(c, before), log.last()));
        match log.last() {
            Entry::Close { states, actions } => {
                path_safe(c, states, actions, states.len() as int - 1);
            },
            _ => {},
        }
    }
}

pub proof fn staged_is_not_applied(c: m::Config, r: Replay, modification: Modify)
    ensures
        apply_entry(c, r, Entry::Stage { modification }).physical == r.physical,
        apply_entry(c, r, Entry::Stage { modification }).projected == r.projected,
        apply_entry(c, r, Entry::Discarded).physical == r.physical,
        apply_entry(c, r, Entry::Discarded).projected == r.projected,
        apply_entry(c, r, Entry::Respond { reply: Reply::Failed }).physical == r.physical,
        apply_entry(c, r, Entry::Respond { reply: Reply::Failed }).projected == r.projected,
{}

} // verus!
