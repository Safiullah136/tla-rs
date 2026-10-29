// [S9, RaftOR] The eager discipline's records persist when the records grow: term logs only
// extend, commit_log only extends, commit records only rise, barriers are written once.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use vstd::prelude::*;

verus! {

    /// The records grow from `ds` to `ds2`.
    pub open spec fn records_grow(ds: RaftDistributedState, ds2: RaftDistributedState) -> bool {
        &&& ds2.server_constants == ds.server_constants
        &&& ds2.num_servers == ds.num_servers
        &&& (forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==>
                ds2.term_log.dom().contains(t)
                && prefix_eq(ds2.term_log[t], ds.term_log[t], ds.term_log[t].len() as int)
                && ds2.term_commit[t] >= ds.term_commit[t])
        &&& prefix_eq(ds2.commit_log, ds.commit_log, ds.commit_log.len() as int)
        &&& (forall |t: int| #![trigger ds.term_barrier.dom().contains(t)] ds.term_barrier.dom().contains(t) ==>
                ds2.term_barrier.dom().contains(t) && ds2.term_barrier[t] == ds.term_barrier[t])
    }

    pub proof fn lemma_committed_in_grow(ds: RaftDistributedState, ds2: RaftDistributedState, t: int, log: Seq<LLogEntry>, j: int)
        requires records_grow(ds, ds2), committed_in(ds, t, log, j),
        ensures committed_in(ds2, t, log, j),
    {
        assert forall |k: int| #![trigger log[k]] 0 <= k < j implies log[k] == ds2.commit_log[k] by {
            assert(log[k] == ds.commit_log[k]);
            assert(ds2.commit_log[k] == ds.commit_log[k]);
        }
        if j > 0 {
            let tc = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
                ds.term_log.dom().contains(tc) && tc <= t && j <= ds.term_commit[tc];
            assert(ds2.term_log.dom().contains(tc) && tc <= t && j <= ds2.term_commit[tc]);
        }
    }

    pub proof fn lemma_conf_committed_by_grow(ds: RaftDistributedState, ds2: RaftDistributedState, t: int, log: Seq<LLogEntry>)
        requires records_grow(ds, ds2), conf_committed_by(ds, t, log),
        ensures conf_committed_by(ds2, t, log),
    {
        assert forall |j1: int, j2: int| #![trigger is_conf_entry(log, j1), is_conf_entry(log, j2)]
            is_conf_entry(log, j1) && is_conf_entry(log, j2) && j1 < j2 implies committed_in(ds2, t, log, j1) by {
            lemma_committed_in_grow(ds, ds2, t, log, j1);
        }
    }

    pub proof fn lemma_entries_ok_grow(ds: RaftDistributedState, ds2: RaftDistributedState, log: Seq<LLogEntry>)
        requires records_grow(ds, ds2), entries_ok(ds, log),
        ensures entries_ok(ds2, log),
    {
        assert(init_config_of(ds2) == init_config_of(ds));
        assert forall |j: int| #![trigger is_conf_entry(log, j)] is_conf_entry(log, j) implies entry_ok(ds2, log, j) by {
            assert(entry_ok(ds, log, j));
            let tau = log[j - 1].term;
            if ds.term_barrier.dom().contains(tau) {
                assert(ds2.term_barrier[tau] == ds.term_barrier[tau]);
            }
        }
    }

    pub proof fn lemma_own_entries_ok_grow(ds: RaftDistributedState, ds2: RaftDistributedState, log: Seq<LLogEntry>, t: int)
        requires records_grow(ds, ds2), own_entries_ok(ds, log, t),
        ensures own_entries_ok(ds2, log, t),
    {
        assert(init_config_of(ds2) == init_config_of(ds));
        assert forall |j: int| #![trigger is_conf_entry(log, j)] is_conf_entry(log, j) && log[j - 1].term == t implies entry_ok(ds2, log, j) by {
            assert(entry_ok(ds, log, j));
            let tau = log[j - 1].term;
            if ds.term_barrier.dom().contains(tau) {
                assert(ds2.term_barrier[tau] == ds.term_barrier[tau]);
            }
        }
    }

    /// A commit event's shape persists (its term's barrier, when written later, lies at or
    /// below the event's commit: that is the caller's to show).
    pub proof fn lemma_event_shape_grow(ds: RaftDistributedState, ds2: RaftDistributedState, t: int, n: int, q: Set<int>, log: Seq<LLogEntry>)
        requires
            records_grow(ds, ds2), event_shape(ds, t, n, q, log),
            ds2.term_barrier.dom().contains(t) ==> ds.term_barrier.dom().contains(t) || ds2.term_barrier[t].commit <= n,
        ensures event_shape(ds2, t, n, q, log),
    {
        assert(init_config_of(ds2) == init_config_of(ds));
        assert(ds2.term_log[t][n - 1] == ds.term_log[t][n - 1]);
        assert forall |k: int| #![trigger log[k]] 0 <= k < n implies log[k] == ds2.term_log[t][k] by {
            assert(log[k] == ds.term_log[t][k]);
            assert(ds2.term_log[t][k] == ds.term_log[t][k]);
        }
        assert forall |i: int| #![trigger log[i]] 0 <= i < log.len() && log[i].term < t implies {
            let ti = log[i].term;
            &&& ds2.term_log.dom().contains(ti)
            &&& ds2.term_log[ti].len() > i
            &&& prefix_eq(log, ds2.term_log[ti], i + 1)
        } by {
            let ti = log[i].term;
            assert(ds.term_log.dom().contains(ti) && ds.term_log[ti].len() > i && prefix_eq(log, ds.term_log[ti], i + 1));
            assert forall |k: int| #![trigger log[k]] 0 <= k < i + 1 implies log[k] == ds2.term_log[ti][k] by {
                assert(log[k] == ds.term_log[ti][k]);
                assert(ds2.term_log[ti][k] == ds.term_log[ti][k]);
            }
        }
        lemma_conf_committed_by_grow(ds, ds2, t, log);
        lemma_entries_ok_grow(ds, ds2, log);
    }

} // verus!
