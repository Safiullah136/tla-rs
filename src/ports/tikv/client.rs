//! Named external-client boundary: TSO freshness, immutable intent, all-prepared
//! commit issuance, irreversible cancellation, and authenticated read bypass.
//! These are not claimed as a port of the TiDB client or PD allocator.
use vstd::prelude::*;
use crate::protocol::TiKV::{model as m, safety};
use super::storage::Physical;
use super::representation::{self, Values, corresponds};
use super::ghost_log::{self as log, Entry};
use super::certificate::{self, Closed, Origin};

verus! {

#[derive(Copy, Clone)]
pub enum Input {
    Begin { txn: u64 },
    Snapshot { timestamp: u64 },
    ReserveCommit { txn: u64, timestamp: u64 },
    Cancel { txn: u64 },
    Bypass { txn: u64, snapshot: u64 },
}

pub open spec fn admitted(c: m::Config, s: m::State, input: Input) -> bool {
    match input {
        Input::Begin { txn } => c.dom().contains(txn as int) && txn as int > s.clock,
        Input::Snapshot { timestamp } => timestamp as int > s.clock,
        Input::ReserveCommit { txn, timestamp } => {
            let t = txn as int;
            &&& m::pending(s,t) && !s.cancelled.contains(t)
            &&& !s.tickets.dom().contains(t) || s.tickets[t] < s.lower[t]
            &&& m::all_locked(c,s,t)
            &&& timestamp as int > s.clock && timestamp as int >= s.lower[t]
        },
        Input::Cancel { txn } => m::pending(s,txn as int) && !s.tickets.dom().contains(txn as int),
        Input::Bypass { txn, snapshot } => {
            let t = txn as int;
            let r = snapshot as int;
            &&& s.snapshots.contains(r) && s.lower.dom().contains(t)
            &&& s.abort_auth.contains(t)
                || (s.commit_auth.dom().contains(t) && s.commit_auth[t] > r)
                // receipt::delayed_admission derives this durable branch from
                // the original reply, not a fresh pending-primary observation.
                || s.lower[t] > r
        },
    }
}

pub open spec fn action(input: Input) -> m::Action {
    match input {
        Input::Begin { txn } => m::Action::Begin { txn: txn as int },
        Input::Snapshot { timestamp } => m::Action::Snapshot { ts: timestamp as int },
        Input::ReserveCommit { txn, timestamp } => m::Action::IssueCommit { txn: txn as int, ts: timestamp as int },
        Input::Cancel { txn } => m::Action::Cancel { txn: txn as int },
        Input::Bypass { txn, snapshot } => m::Action::AuthorizeBypass { txn: txn as int, snapshot: snapshot as int },
    }
}

pub open spec fn entry(input: Input) -> Entry {
    match input {
        Input::Begin { txn } => Entry::Begin { txn: txn as int },
        Input::Snapshot { timestamp } => Entry::Snapshot { timestamp: timestamp as int },
        Input::ReserveCommit { txn, timestamp } => Entry::ReserveCommit { txn: txn as int, timestamp: timestamp as int },
        Input::Cancel { txn } => Entry::Cancel { txn: txn as int },
        Input::Bypass { txn, snapshot } => Entry::Bypass { txn: txn as int, snapshot: snapshot as int },
    }
}

pub proof fn input_certificate(c: m::Config, s: m::State, p: Physical, values: Values, input: Input)
    -> (out: Closed)
    requires m::config_ok(c), m::inv(c,s), corresponds(c,s,p,values), admitted(c,s,input),
    ensures certificate::valid(c,out), out.before == s, out.physical_before == p,
        out.physical_after == p, out.after == m::apply(c,s,action(input)),
        corresponds(c,out.after,p,values), m::inv(c,out.after),
{
    let a = action(input);
    assert(m::enabled(c,s,a));
    safety::step_safe(c,s,a);
    let n = m::apply(c,s,a);
    assert(n.clock <= u64::MAX);
    assert(n.locks == s.locks && n.installed == s.installed && n.rollback == s.rollback
        && n.commits == s.commits && n.aborted == s.aborted);
    assert forall|t: int| s.lower.dom().contains(t) implies
        n.lower.dom().contains(t) && n.lower[t] == s.lower[t] by {
        if let Input::Begin { txn } = input { assert(t <= s.clock && t != txn as int); }
    }
    assert forall|t: int| m::pending(n,t) && !m::owns(n,t,c[t].primary)
        implies n.lower[t] == c[t].initial_floor by {
        if let Input::Begin { txn } = input {
            if t != txn as int { assert(m::pending(s,t)); }
        } else { assert(m::pending(s,t)); }
    }
    assert forall|key: u64| p.locks.contains_key(key) implies {
        let t = p.locks[key].start_ts as int;
        n.lower.dom().contains(t) && n.lower[t] == s.lower[t]
    } by {
        let t = p.locks[key].start_ts as int;
        assert(s.lower.dom().contains(t));
    }
    assert(representation::floor_provenance(c,n));
    assert(representation::lock_image(c,n,p,values));
    assert(representation::write_image(c,n,p,values));
    assert(corresponds(c,n,p,values));
    Closed { origin: Origin::Client { input: entry(input) }, before: s, after: n,
        physical_before: p, physical_after: p, staged: Seq::empty(), applied: false,
        read: Seq::empty(), evidence: Seq::empty(), reply: None,
        states: seq![s,n], actions: seq![a] }
}

} // verus!
