//! [A11] The rank of a raft id in the static universe: the spec's server
//! index (A4). Its own module so that the persistence certificates
//! (`certs.rs`) can name it without depending on `coupling.rs`, which
//! broadcasts a lemma about them (Verus refuses that cycle).

use vstd::prelude::*;

verus! {

/// The spec's server index of a raft id: its rank in the (static) voter
/// set. The distributed model (refinement_proof/) indexes servers 0..N-1
/// with `my_id == index`; raft-rs ids are arbitrary non-zero u64s, and the
/// rank is the canonical bijection every node computes from the same
/// configuration (A4).
pub open spec fn rank(voters: Set<u64>, id: u64) -> int {
    voters.filter(|x: u64| x < id).len() as int
}

/// The raft id at a server index (the inverse of `rank` on the voters).
pub open spec fn unrank(voters: Set<u64>, i: int) -> u64 {
    choose|x: u64| #[trigger] voters.contains(x) && rank(voters, x) == i
}

/// A set of raft ids as a set of server indices.
pub open spec fn idx_view(voters: Set<u64>, s: Set<u64>) -> Set<int> {
    s.map(|x: u64| rank(voters, x))
}

} // verus!
