//! [O9] The subsumption theorem: every clean raft-rs behavior lifts, prefix by prefix, to a valid RaftOR behavior
//! whose last state is in relation with the raft-rs state. RaftOR's safety invariant then holds at every lifted state.
use vstd::prelude::*;
use crate::protocol::Raft::refinement_proof::state_machine as RS;
use crate::protocol::Raft::refinement_proof::induction as RInd;
use crate::protocol::Raft::refinement_proof::invariants as RI;
use crate::protocol::RaftOR::refinement_proof::state_machine as OS;
use crate::protocol::RaftOR::refinement_proof::invariants as OI;
use crate::protocol::RaftOR::refinement_proof::induction as OInd;
use crate::protocol::RaftOR::subsumption::sim::*;
use crate::protocol::RaftOR::subsumption::step::*;

verus! {

/// [T1] The behavior never addresses a message to its own node.
pub open spec fn clean_behavior(b: RS::RaftBehavior) -> bool {
    forall|k: int| #![trigger b[k]] 0 <= k < b.len() - 1 ==> clean_step(b[k], b[k + 1])
}

/// A valid run extended by a run from its last state is valid.
pub proof fn lemma_append_run(B0: OS::RaftBehavior, B1: OS::RaftBehavior)
    requires
        OS::IsValidRaftBehavior(B0), B1.len() >= 2, B1[0] == B0.last(),
        forall|k: int| #![trigger B1[k]] 0 <= k < B1.len() - 1 ==> OS::RaftDistributedNext(B1[k], B1[k + 1]),
    ensures
        OS::IsValidRaftBehavior(B0 + B1.skip(1)),
        (B0 + B1.skip(1)).last() == B1.last(),
        (B0 + B1.skip(1)).len() == B0.len() + B1.len() - 1,
{
    let B = B0 + B1.skip(1);
    let n0 = B0.len() as int;
    assert(B[0] == B0[0]);
    assert forall|j: int| #![trigger B[j]] 0 <= j < B.len() - 1 implies OS::RaftDistributedNext(B[j], B[j + 1]) by {
        if j + 1 < n0 {
            assert(B[j] == B0[j] && B[j + 1] == B0[j + 1]);
        } else if j + 1 == n0 {
            assert(B[j] == B0[n0 - 1] && B[j + 1] == B1.skip(1)[0] && B1.skip(1)[0] == B1[1]);
            assert(B1[0] == B0[n0 - 1]);
        } else {
            assert(B[j] == B1.skip(1)[j - n0] && B1.skip(1)[j - n0] == B1[j - n0 + 1]);
            assert(B[j + 1] == B1.skip(1)[j + 1 - n0] && B1.skip(1)[j + 1 - n0] == B1[j + 2 - n0]);
        }
    }
    assert(B.last() == B1.skip(1)[B1.len() - 2] && B1.skip(1)[B1.len() - 2] == B1[B1.len() - 1]);
}

/// The initial state: its lift, a one-state RaftOR behavior.
pub proof fn lemma_init_case(b: RS::RaftBehavior) -> (B: OS::RaftBehavior)
    requires RS::IsValidRaftBehavior(b),
    ensures OS::IsValidRaftBehavior(B), sim(b[0], B.last()), clean(b[0]),
{
    assert(RS::RaftDistributedInit(b[0]));
    assert(clean(b[0])) by {
        assert forall|p: crate::protocol::Raft::types::LRaftPacket| #[trigger] b[0].network.contains(p)
            && (p.msg is AppendEntries || p.msg is AppendResponse || p.msg is Snapshot) implies p.src != p.dst by {
            assert(b[0].network == Set::<crate::protocol::Raft::types::LRaftPacket>::empty());
        }
    }
    lemma_init_lift(b[0]);
    let B = seq![lift_init(b[0])];
    assert(B.last() == lift_init(b[0]));
    B
}

/// Step `k` of the behavior, from a RaftOR state in relation with `b[k - 1]`.
pub proof fn lemma_step_case(b: RS::RaftBehavior, k: int, DS: OS::RaftDistributedState) -> (B1: OS::RaftBehavior)
    requires RS::IsValidRaftBehavior(b), clean_behavior(b), 1 <= k < b.len(), sim(b[k - 1], DS), clean(b[k - 1]),
    ensures lifts_to(b[k], DS, B1),
{
    hide(RI::RaftSafetyInvariant);
    hide(RS::RaftDistributedNext);
    hide(sim);
    hide(clean);
    hide(clean_step);
    hide(lifts_to);
    RInd::lemma_invariant_holds_throughout_behavior(b, k - 1);
    assert(RS::RaftDistributedNext(b[k - 1], b[k]));
    assert(clean_step(b[k - 1], b[k]));
    lemma_lift_step(b[k - 1], b[k], DS)
}

/// Every prefix of a clean raft-rs behavior lifts to a valid RaftOR behavior ending in relation with its last state.
pub proof fn theorem_subsumption(b: RS::RaftBehavior, k: int) -> (B: OS::RaftBehavior)
    requires RS::IsValidRaftBehavior(b), clean_behavior(b), 0 <= k < b.len(),
    ensures OS::IsValidRaftBehavior(B), sim(b[k], B.last()), clean(b[k]),
    decreases k,
{
    if k == 0 {
        lemma_init_case(b)
    } else {
        let B0 = theorem_subsumption(b, k - 1);
        let B1 = lemma_step_case(b, k, B0.last());
        lemma_append_run(B0, B1);
        B0 + B1.skip(1)
    }
}

/// RaftOR's safety invariant holds at the lift of every state of a clean raft-rs behavior.
pub proof fn theorem_subsumption_safety(b: RS::RaftBehavior, k: int) -> (DS: OS::RaftDistributedState)
    requires RS::IsValidRaftBehavior(b), clean_behavior(b), 0 <= k < b.len(),
    ensures sim(b[k], DS), OI::RaftSafetyInvariant(DS),
{
    let B = theorem_subsumption(b, k);
    OInd::lemma_invariant_holds_throughout_behavior(B, B.len() - 1);
    B.last()
}

} // verus!
