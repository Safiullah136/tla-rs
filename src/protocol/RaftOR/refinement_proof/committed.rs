use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::raft_refinement::LNextAtomic;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::invariants::*;
use crate::protocol::RaftOR::refinement_proof::induction::*;
use crate::protocol::RaftOR::refinement_proof::step_kinds::*; // [A10] extract_step
use crate::protocol::RaftOR::refinement_proof::log_induction::lemma_commit_log_extends;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::lemma_election_inv_from_safety;
use crate::protocol::RaftOR::refinement_proof::log_invariants::{prefix_eq, ServerCommitPrefix};
use vstd::prelude::*;
use vstd::{map::*, seq::*, set::*};

verus! {

    // =========================================================================
    // Prefix predicate for sequences
    // =========================================================================

    /// s1 is a prefix of s2 (or equal)
    pub open spec fn IsPrefix(s1: Seq<int>, s2: Seq<int>) -> bool {
        &&& s1.len() <= s2.len()
        &&& (forall |k: int| #![trigger s2[k]]
             0 <= k < s1.len() ==> s1[k] == s2[k])
    }

    // =========================================================================
    // The committed log is monotonically non-decreasing (prefix chain)
    // =========================================================================
    //
    // [S8-2, RaftOR] The abstraction reads the ghost committed log, which only
    // grows: a server's commit index may fall at a lossy restart (its saved
    // committed index lags), but what the cluster has committed never does. The
    // former per-server monotonicity lemmas are gone with that change.

    /// The committed log grows across a step (the ghost record, from the log bundle).
    proof fn lemma_commit_log_grows_folded(ds: RaftDistributedState, ds_: RaftDistributedState)
        requires safety_folded(ds), RaftDistributedNext(ds, ds_),
        ensures prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int),
    {
        reveal(safety_folded);
        let st = extract_step(ds, ds_);
        lemma_election_inv_from_safety(ds);
        lemma_commit_log_extends(ds, ds_, st);
    }

    /// The values of a log are a prefix of the values of any log extending it.
    proof fn lemma_extract_values_prefix(cl: Seq<LLogEntry>, cl_: Seq<LLogEntry>)
        requires prefix_eq(cl_, cl, cl.len() as int),
        ensures IsPrefix(ExtractLogValues(cl, cl.len() as int), ExtractLogValues(cl_, cl_.len() as int)),
    {
        let n = cl.len() as int;
        let n_ = cl_.len() as int;
        lemma_extract_log_values_len(cl, n);
        lemma_extract_log_values_len(cl_, n_);
        assert forall |k: int| #![trigger ExtractLogValues(cl_, n_)[k]] 0 <= k < n
            implies ExtractLogValues(cl, n)[k] == ExtractLogValues(cl_, n_)[k] by {
            lemma_extract_log_values_index(cl, n, k);
            lemma_extract_log_values_index(cl_, n_, k);
            assert(cl_[k] == cl[k]);
        }
    }

    pub proof fn lemma_committed_log_monotone(
        ds: RaftDistributedState, ds_: RaftDistributedState
    )
        requires
            RaftSafetyInvariant(ds),
            RaftDistributedNext(ds, ds_),
            RaftSafetyInvariant(ds_),
        ensures
            IsPrefix(GetCommittedLog(ds), GetCommittedLog(ds_))
    {
        assert(safety_folded(ds)) by { reveal(safety_folded); }
        lemma_commit_log_grows_folded(ds, ds_);
        lemma_extract_values_prefix(ds.commit_log, ds_.commit_log);
    }

    // =========================================================================
    // Abstract step follows from committed log monotonicity
    // =========================================================================
    //
    // Given that the committed log is a prefix chain, the abstract state
    // transition is a valid RaftSystemNext step.

    pub proof fn lemma_abstract_step_valid(
        ds: RaftDistributedState, ds_: RaftDistributedState,
        rs: RaftSystemState, rs_: RaftSystemState
    )
        requires
            RaftSafetyInvariant(ds),
            RaftDistributedNext(ds, ds_),
            RaftSafetyInvariant(ds_),
            RaftSystemRefinement(ds, rs),
            RaftSystemRefinement(ds_, rs_),
        ensures
            RaftSystemNext(rs, rs_),
    {
        lemma_committed_log_monotone(ds, ds_);

        let old_log = GetCommittedLog(ds);
        let new_log = GetCommittedLog(ds_);

        // rs.committed_log == old_log, rs_.committed_log == new_log
        // old_log is a prefix of new_log

        if old_log.len() == new_log.len() {
            // Same length + prefix → same log.
            // Need to show rs_ == rs.
            // rs.committed_log == old_log == new_log == rs_.committed_log
            // rs.server_ids == rs_.server_ids (both derived from num_servers)
            assert(rs_.server_ids == rs.server_ids);
            // For log equality with same length, prefix implies equality
            assert forall |k: int| #![trigger old_log[k]]
                0 <= k < old_log.len()
            implies old_log[k] == new_log[k]
            by {
                // From IsPrefix
            }
            // Extensional equality: same committed_log and same server_ids → same struct
            assert(rs_.committed_log =~= rs.committed_log);
            assert(rs_.server_ids =~= rs.server_ids);
        } else {
            // new_log is strictly longer: RaftSystemNextAppendCommitted
            assert(new_log.len() > old_log.len());
            // Prefix preservation: forall k < old_log.len(). old_log[k] == new_log[k]
            // → rs_.committed_log[k] == rs.committed_log[k]
            // This gives us RaftSystemNextAppendCommitted(rs, rs_)
        }
    }
}
