use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::raft_refinement::LNextAtomic;
use crate::protocol::Raft::refinement_proof::state_machine::*;
use crate::protocol::Raft::refinement_proof::invariants::*;
use crate::protocol::Raft::refinement_proof::induction::*;
use crate::protocol::Raft::refinement_proof::step_kinds::*; // [A10] extract_step
use crate::protocol::Raft::refinement_proof::log_induction::lemma_commit_log_extends;
use crate::protocol::Raft::refinement_proof::log_induction_frame::lemma_election_inv_from_safety;
use crate::protocol::Raft::refinement_proof::log_invariants::{prefix_eq, ServerCommitPrefix};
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
    // Per-server commit_index is monotonically non-decreasing
    // =========================================================================
    //
    // All Raft actions either preserve or increase a server's commit_index:
    // - LTimeout, LClientRequest, LSendAppendEntries: frame (commit_index unchanged)
    // - LGrantVote, LReceiveVoteGranted, LBecomeLeader: commit_index unchanged
    // - LHandleAppendResponse, LHandleAppendReject: commit_index unchanged
    // - LStepDown (step_down_if_needed): commit_index unchanged (..s preserves it)
    // - LFollowerAppendEntries / LFollowerHeartbeat: ae_commit_after / heartbeat_commit_after, never below old
    // - LAdvanceCommitIndex: commit_index increases

    pub proof fn lemma_commit_index_nondecreasing_for_server(
        ds: RaftDistributedState, ds_: RaftDistributedState, server_id: int, j: int
    )
        requires
            WellFormedRaftDistributed(ds),
            WellFormedRaftDistributed(ds_),
            CommitIndexBounded(ds),
            ds_.num_servers == ds.num_servers,
            ds_.server_constants == ds.server_constants,
            ServerTookStep(ds, ds_, server_id),
            0 <= j < ds.num_servers,
        ensures
            ds_.server_states[j].commit_index >= ds.server_states[j].commit_index
    {
        if j != server_id {
            // Non-stepping server: state unchanged
            assert(ds_.server_states[j] == ds.server_states[j]);
        } else {
            lemma_lnext_commit_index_monotone(
                ds.server_states[j], ds_.server_states[j], ds.server_constants[j]);
        }
    }

    /// A step never decreases a well-bounded commit index.
    pub proof fn lemma_lnext_commit_index_monotone(s: LState, s_: LState, c: LConstants)
        requires
            LNextAtomic(s, s_, c),
            s.commit_index <= s.log.len(),
        ensures
            s_.commit_index >= s.commit_index,
    {
        // Every branch keeps the commit index, raises it, or takes
        // ae_commit_after / heartbeat_commit_after, both at least the old value.
    }

    /// A step preserves the committed prefix of the log: truncation (round 3)
    /// only happens at or beyond the commit index.
    pub proof fn lemma_lnext_committed_prefix_preserved(s: LState, s_: LState, c: LConstants)
        requires
            LNextAtomic(s, s_, c),
            s.commit_index <= s.log.len(),
        ensures
            s_.log.len() >= s.commit_index,
            // [A10] or the log is replaced by an installed snapshot, committed whole (a
            // committed prefix by the distributed invariant, not a local fact)
            (forall |k: int| #![trigger s_.log[k]] #![trigger s.log[k]]
                0 <= k < s.commit_index ==> s_.log[k] == s.log[k])
            || (s.role is Follower && s_.commit_index >= s.commit_index && s_.log.len() == s_.commit_index),
    {
        // Branches that touch the log: LClientRequest (push) and
        // LFollowerAppendEntries (ae_log_after: unchanged / push / take(prev).push
        // with prev >= commit_index by truncate_ok). In each case the first
        // commit_index entries are kept. LInstallSnapshot replaces the log.
    }

    // =========================================================================
    // MaxCommitIndex is monotonically non-decreasing
    // =========================================================================

    /// Helper: MaxCommitIndex is at least each server's commit_index.
    /// Uses seq-based helper to avoid sub-state WellFormedness issues.
    pub proof fn lemma_max_commit_index_ge_server(
        ds: RaftDistributedState, j: int
    )
        requires
            WellFormedRaftDistributed(ds),
            0 <= j < ds.num_servers,
        ensures
            MaxCommitIndex(ds) >= ds.server_states[j].commit_index
    {
        // Establish equivalence: MaxCommitIndex(ds) == max_commit_index_seq(ds.server_states)
        lemma_max_commit_index_eq_seq(ds);
        // Use the seq-based lemma which doesn't need WellFormedness for recursion
        lemma_max_commit_seq_ge_server(ds.server_states, j);
    }

    /// MaxCommitIndex is non-decreasing across a distributed step.
    /// Uses seq-based helpers for clean recursive reasoning.
    pub proof fn lemma_max_commit_index_nondecreasing(
        ds: RaftDistributedState, ds_: RaftDistributedState, server_id: int
    )
        requires
            WellFormedRaftDistributed(ds),
            CommitIndexBounded(ds),
            WellFormedRaftDistributed(ds_),
            ds_.num_servers == ds.num_servers,
            ds_.server_constants == ds.server_constants,
            ServerTookStep(ds, ds_, server_id),
        ensures
            MaxCommitIndex(ds_) >= MaxCommitIndex(ds)
    {
        // Step 1: Per-server commit_index is non-decreasing
        assert forall |j: int| 0 <= j < ds.num_servers
        implies #[trigger] ds_.server_states[j].commit_index
                >= ds.server_states[j].commit_index by {
            lemma_commit_index_nondecreasing_for_server(ds, ds_, server_id, j);
        }

        // Step 2: Convert to seq-based helpers
        lemma_max_commit_index_eq_seq(ds);
        lemma_max_commit_index_eq_seq(ds_);

        // Step 3: Apply seq-based monotonicity
        lemma_max_commit_seq_monotone(ds.server_states, ds_.server_states);
    }

    // =========================================================================
    // Committed log is monotonically non-decreasing (prefix chain)
    // =========================================================================
    //
    // GetCommittedLog(ds) is a prefix of GetCommittedLog(ds_) when
    // ds →step ds_. This requires:
    // 1. MaxCommitIndex is non-decreasing (proved above)
    // 2. Log entries in the committed prefix are preserved (needs StateMachineSafety)

    /// Prefix preservation via a common server s that qualifies in both ds and ds_.
    /// s.commit_index(ds_) >= MaxCommitIndex(ds) and log preserved → prefix matches.
    proof fn lemma_committed_log_prefix_via_server(
        ds: RaftDistributedState, ds_: RaftDistributedState, s: int,
    )
        requires
            WellFormedRaftDistributed(ds),
            CommitIndexBounded(ds),
            StateMachineSafety(ds),
            WellFormedRaftDistributed(ds_),
            CommitIndexBounded(ds_),
            StateMachineSafety(ds_),
            ds_.num_servers == ds.num_servers,
            MaxCommitIndex(ds) > 0,
            MaxCommitIndex(ds_) >= MaxCommitIndex(ds),
            0 <= s < ds.num_servers,
            ds.server_states[s].commit_index >= MaxCommitIndex(ds),
            ds.server_states[s].log.len() >= MaxCommitIndex(ds),
            ds_.server_states[s].commit_index >= ds.server_states[s].commit_index,
            ds_.server_states[s].log.len() >= ds.server_states[s].commit_index,
            forall |k: int| #![trigger ds.server_states[s].log[k]]
                0 <= k < ds.server_states[s].commit_index ==>
                ds_.server_states[s].log[k] == ds.server_states[s].log[k],
        ensures
            forall |k: int| #![trigger GetCommittedLog(ds_)[k]]
                0 <= k < GetCommittedLog(ds).len()
                ==> GetCommittedLog(ds)[k] == GetCommittedLog(ds_)[k]
    {
        let old_log = GetCommittedLog(ds);
        let old_max = MaxCommitIndex(ds);
        lemma_committed_log_len(ds);
        lemma_committed_log_len(ds_);

        assert forall |k: int| #![trigger GetCommittedLog(ds_)[k]]
            0 <= k < old_log.len()
        implies GetCommittedLog(ds)[k] == GetCommittedLog(ds_)[k]
        by {
            lemma_committed_log_entry_via_server(ds, s, k);
            // ds.server_states[s].log[k] == ds_.server_states[s].log[k] (from requires)
            lemma_committed_log_entry_via_server(ds_, s, k);
        };
    }

    /// GetCommittedLog(ds)[k] == server.log[k].value for any server with
    /// commit_index > k and log.len() > k, given SMS(ds).
    /// This allows using any qualifying server to read committed log entries.
    proof fn lemma_committed_log_entry_via_server(
        ds: RaftDistributedState, server_id: int, k: int,
    )
        requires
            WellFormedRaftDistributed(ds),
            CommitIndexBounded(ds),
            StateMachineSafety(ds),
            MaxCommitIndex(ds) > 0,
            0 <= server_id < ds.num_servers,
            ds.server_states[server_id].commit_index > k,
            ds.server_states[server_id].log.len() > k,
            0 <= k < MaxCommitIndex(ds),
        ensures
            GetCommittedLog(ds)[k] == ds.server_states[server_id].log[k].value,
    {
        lemma_max_commit_index_witness(ds);
        let chosen = choose |id: int| #![trigger ds.server_states[id]] 0 <= id < ds.num_servers
            && ds.server_states[id].commit_index >= MaxCommitIndex(ds)
            && ds.server_states[id].log.len() >= MaxCommitIndex(ds);
        // GetCommittedLog(ds)[k] == chosen.log[k].value
        lemma_extract_log_values_index(ds.server_states[chosen].log, MaxCommitIndex(ds), k);
        // SMS(ds): chosen.log[k] == server_id.log[k] (both have commit_index > k)
        assert(StateMachineSafety(ds));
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
        // Extract step parameters first (in this function where RaftDistributedNext is available)
        lemma_distributed_next_implies_legacy(ds, ds_);
        let server_id = choose |sid: int| #![trigger ds.server_states[sid]] #![trigger ds_.server_states[sid]] #![trigger ds.server_constants[sid]] {
            &&& 0 <= sid < ds.num_servers
            &&& LNextAtomic(ds.server_states[sid], ds_.server_states[sid],
                       ds.server_constants[sid])
            &&& (forall |j: int| #![trigger ds_.server_states[j]]
                0 <= j < ds.num_servers && j != sid ==>
                ds_.server_states[j] == ds.server_states[j])
        };

        // Length monotonicity
        lemma_max_commit_index_nondecreasing(ds, ds_, server_id);
        lemma_committed_log_len(ds);
        lemma_committed_log_len(ds_);

        // [A10] the committed log only grows (for the installed-snapshot case of the core lemma)
        let st = extract_step(ds, ds_);
        lemma_election_inv_from_safety(ds);
        lemma_commit_log_extends(ds, ds_, st);
        assert(prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int));

        // Prefix preservation: delegate to core with minimal invariants
        lemma_committed_log_monotone_core(ds, ds_, server_id);
    }

    /// Core prefix preservation: takes only WellFormed, CommitIndexBounded, SMS.
    /// No LogMatching/LeaderCompleteness in scope to avoid quantifier blow-up.
    proof fn lemma_committed_log_monotone_core(
        ds: RaftDistributedState, ds_: RaftDistributedState, server_id: int,
    )
        requires
            WellFormedRaftDistributed(ds),
            CommitIndexBounded(ds),
            StateMachineSafety(ds),
            WellFormedRaftDistributed(ds_),
            CommitIndexBounded(ds_),
            StateMachineSafety(ds_),
            ds_.num_servers == ds.num_servers,
            ds_.server_constants == ds.server_constants,
            0 <= server_id < ds.num_servers,
            ServerTookStep(ds, ds_, server_id),
            MaxCommitIndex(ds_) >= MaxCommitIndex(ds),
            // [A10] for an installed snapshot: both logs' committed prefixes are the committed log's
            ServerCommitPrefix(ds), ServerCommitPrefix(ds_),
            prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int),
        ensures
            forall |k: int| #![trigger GetCommittedLog(ds_)[k]]
                0 <= k < GetCommittedLog(ds).len()
                ==> GetCommittedLog(ds)[k] == GetCommittedLog(ds_)[k]
    {
        let old_max = MaxCommitIndex(ds);
        if old_max > 0 {
            lemma_max_commit_index_witness(ds);
            let s0 = choose |id: int| #![trigger ds.server_states[id]] 0 <= id < ds.num_servers
                && ds.server_states[id].commit_index >= old_max
                && ds.server_states[id].log.len() >= old_max;
            if s0 != server_id {
                assert(ds_.server_states[s0] == ds.server_states[s0]);
                lemma_committed_log_prefix_via_server(ds, ds_, s0);
            } else {
                lemma_commit_index_nondecreasing_for_server(ds, ds_, server_id, s0);
                lemma_lnext_committed_prefix_preserved(
                    ds.server_states[s0], ds_.server_states[s0], ds.server_constants[s0]);
                let x = ds.server_states[s0];
                let x_ = ds_.server_states[s0];
                // [A10] an installed snapshot: the committed prefix is the committed log's on both sides
                assert forall |k: int| #![trigger x_.log[k]] #![trigger x.log[k]] 0 <= k < x.commit_index implies x_.log[k] == x.log[k] by {
                    if !(forall |k2: int| #![trigger x_.log[k2]] #![trigger x.log[k2]] 0 <= k2 < x.commit_index ==> x_.log[k2] == x.log[k2]) {
                        assert(prefix_eq(x.log, ds.commit_log, x.commit_index));
                        assert(prefix_eq(x_.log, ds_.commit_log, x_.commit_index));
                        assert(x_.commit_index >= x.commit_index);
                        assert(x.log[k] == ds.commit_log[k]);
                        assert(x_.log[k] == ds_.commit_log[k]);
                        assert(ds_.commit_log[k] == ds.commit_log[k]);
                    }
                }
                lemma_committed_log_prefix_via_server(ds, ds_, s0);
            }
        }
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

    // =========================================================================
    // [A26-1] What a server has committed stays committed, on every server
    // =========================================================================

    /// One step only extends the committed log (the history variable `commit_log`).
    pub proof fn lemma_commit_log_step(ds: RaftDistributedState, ds_: RaftDistributedState)
        requires
            RaftSafetyInvariant(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int),
    {
        lemma_distributed_next_implies_legacy(ds, ds_);
        let st = extract_step(ds, ds_);
        lemma_election_inv_from_safety(ds);
        lemma_commit_log_extends(ds, ds_, st);
    }

    /// Along a behavior the committed log only grows.
    pub proof fn lemma_commit_log_grows(b: RaftBehavior, k1: int, k2: int)
        requires IsValidRaftBehavior(b), 0 <= k1 <= k2 < b.len(),
        ensures prefix_eq(b[k2].commit_log, b[k1].commit_log, b[k1].commit_log.len() as int),
        decreases k2 - k1,
    {
        if k1 < k2 {
            lemma_commit_log_grows(b, k1, k2 - 1);
            lemma_invariant_holds_throughout_behavior(b, k2 - 1);
            assert(RaftDistributedNext(b[k2 - 1], b[k2]));
            lemma_commit_log_step(b[k2 - 1], b[k2]);
        }
    }

    /// The committed-prefix clause of the invariant at a point of a behavior (kept apart: the whole invariant in
    /// scope is costly).
    pub proof fn lemma_commit_prefix_at(b: RaftBehavior, k: int)
        requires IsValidRaftBehavior(b), 0 <= k < b.len(),
        ensures ServerCommitPrefix(b[k]),
    {
        lemma_invariant_holds_throughout_behavior(b, k);
    }

    /// Two servers' committed entries at one index, read off two committed logs of which one extends the other.
    pub proof fn lemma_committed_agree(d1: RaftDistributedState, d2: RaftDistributedState, i: int, j: int, idx: int)
        requires
            ServerCommitPrefix(d1), ServerCommitPrefix(d2),
            prefix_eq(d2.commit_log, d1.commit_log, d1.commit_log.len() as int),
            0 <= i < d1.num_servers, 0 <= j < d2.num_servers,
            0 <= idx < d1.server_states[i].commit_index,
            idx < d2.server_states[j].commit_index,
        ensures
            idx < d1.server_states[i].log.len(), idx < d2.server_states[j].log.len(),
            d1.server_states[i].log[idx] == d2.server_states[j].log[idx],
    {
        let s1 = d1.server_states[i];
        let s2 = d2.server_states[j];
        assert(prefix_eq(s1.log, d1.commit_log, s1.commit_index));
        assert(prefix_eq(s2.log, d2.commit_log, s2.commit_index));
        assert(s1.log[idx] == d1.commit_log[idx]);
        assert(s2.log[idx] == d2.commit_log[idx]);
        assert(d2.commit_log[idx] == d1.commit_log[idx]);
    }

    /// [A26-1] State Machine Safety across time: an entry a server holds committed at one point of a behavior is
    /// the entry any server holds committed at that index at any other point. (The invariant `StateMachineSafety`
    /// compares two servers at one point.)
    pub proof fn theorem_committed_stable(b: RaftBehavior, k1: int, k2: int, i: int, j: int, idx: int)
        requires
            IsValidRaftBehavior(b), 0 <= k1 < b.len(), 0 <= k2 < b.len(),
            0 <= i < b[k1].num_servers, 0 <= j < b[k2].num_servers,
            0 <= idx < b[k1].server_states[i].commit_index,
            idx < b[k2].server_states[j].commit_index,
        ensures
            idx < b[k1].server_states[i].log.len(), idx < b[k2].server_states[j].log.len(),
            b[k1].server_states[i].log[idx] == b[k2].server_states[j].log[idx],
    {
        lemma_commit_prefix_at(b, k1);
        lemma_commit_prefix_at(b, k2);
        if k1 <= k2 {
            lemma_commit_log_grows(b, k1, k2);
            lemma_committed_agree(b[k1], b[k2], i, j, idx);
        } else {
            lemma_commit_log_grows(b, k2, k1);
            lemma_committed_agree(b[k2], b[k1], j, i, idx);
        }
    }

}
