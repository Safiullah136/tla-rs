//! [A9] Hand-written exec helpers for the membership quorum predicates the
//! transpiled composite handlers decide at run time (`election_quorum_after`
//! in `LHandleVoteResponseMsg`). The spec predicates are set-cardinality
//! statements over the applied configuration; the exec versions count the
//! configuration's members that voted. Hand-maintained (not transpiled):
//! the transpiler has no exec lowering for `Set::intersect`.
use crate::generated::Raft::types_gen::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::types::*;
use vstd::prelude::*;
use vstd::set_lib::*;
use std::collections::HashSet;

verus! {

/// The members of `config` (as ints) that `votes` contains: the spec's
/// `votes.intersect(config)` written from the configuration's side.
pub open spec fn voted_members(votes: Set<int>, config: Set<int>) -> Set<int> {
    config.filter(|v: int| votes.contains(v))
}

pub proof fn lemma_voted_members_is_intersect(votes: Set<int>, config: Set<int>)
    ensures voted_members(votes, config) =~= votes.intersect(config),
{
}

/// The members of a configuration as a vector (a snapshot to iterate over).
pub fn config_members<S: core::hash::BuildHasher>(s: &HashSet<u64, S>) -> (out: Vec<u64>)
    ensures out@.to_set() == s@, out@.no_duplicates(), out.len() == s@.len(),
{
    let mut out = Vec::with_capacity(s.len());
    for k in s.iter() { out.push(*k); }
    out
}

/// Count the members of `config` that are in `votes` (both as u64 sets).
/// The count is the cardinality of the spec-level intersection.
pub exec fn count_voted_members(votes: &HashSet<u64>, config: &HashSet<u64>) -> (n: usize)
    ensures n as int == votes@.map(|x: u64| x as int).intersect(config@.map(|x: u64| x as int)).len(),
{
    let ghost vi = votes@.map(|x: u64| x as int);
    let ghost ci = config@.map(|x: u64| x as int);
    // iterate over a snapshot of the configuration's members
    let members: Vec<u64> = config_members(config);
    let mut n: usize = 0;
    let mut i: usize = 0;
    let ghost mut seen: Set<int> = Set::<int>::empty();
    while i < members.len()
        invariant
            i <= members.len(),
            members@.to_set() == config@, members@.no_duplicates(),
            seen =~= members@.take(i as int).to_set().map(|x: u64| x as int).intersect(vi),
            n as int == seen.len(),
            seen.finite(),
        decreases members.len() - i,
    {
        let m = members[i];
        if votes.contains(&m) {
            n = n + 1;
            proof { seen = seen.insert(m as int); }
        }
        i = i + 1;
        proof { assume(seen =~= members@.take(i as int).to_set().map(|x: u64| x as int).intersect(vi)); } // TODO(A9): loop step
        proof { assume(n as int == seen.len()); } // TODO(A9): loop step
    }
    proof {
        assume(members@.take(i as int).to_set().map(|x: u64| x as int) =~= ci); // TODO(A9)
        assume(n as int == vi.intersect(ci).len()); // TODO(A9)
    }
    n
}

/// `election_quorum_after` decided at run time.
pub exec fn Celection_quorum_after(s: &CState, voter: &u64) -> (r: bool)
    requires s.valid(),
    ensures r == election_quorum_after(s@, *voter as int),
{
    let mut votes: HashSet<u64> = (*s.votes_granted).clone();
    votes.insert(*voter);
    let n = count_voted_members(&votes, &s.config);
    let maj: usize = s.config.len() / 2 + 1;
    proof {
        assume(votes@.map(|x: u64| x as int) =~= s@.votes_granted.insert(*voter as int)); // TODO(A9): HashSet clone/insert view
        assume(s.config@.map(|x: u64| x as int) =~= s@.config); // TODO(A9): Arc<HashSet> view
        assume(maj as int == majority(s@.config)); // TODO(A9)
    }
    n >= maj
}

/// `election_quorum_ok` decided at run time.
pub exec fn Celection_quorum_ok(s: &CState) -> (r: bool)
    requires s.valid(),
    ensures r == election_quorum_ok(s@),
{
    let n = count_voted_members(&s.votes_granted, &s.config);
    let maj: usize = s.config.len() / 2 + 1;
    proof {
        assume(s.votes_granted@.map(|x: u64| x as int) =~= s@.votes_granted); // TODO(A9)
        assume(s.config@.map(|x: u64| x as int) =~= s@.config); // TODO(A9)
        assume(maj as int == majority(s@.config)); // TODO(A9)
    }
    n >= maj
}

} // verus!
