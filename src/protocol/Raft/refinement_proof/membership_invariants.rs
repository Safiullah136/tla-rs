//! [A9] Membership (single-server changes): the configuration chain, the
//! two lag facts and the certificate records the safety proof needs when
//! quorums are majorities of a changing configuration. Design and the
//! argument: docs/ghost-log/spec/raft-spec.md section 7.3.
//!
//! Every applied configuration is a point of one chain: `chain(k)` folds the
//! configuration entries of `commit_log.take(k)` from the initial
//! configuration. Consecutive points differ by one server, so their
//! majorities meet; the induction over terms in `commit_transfer` walks the
//! chain when an election and a commit sit further apart.
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::membership::*;
use crate::protocol::Raft::refinement_proof::state_machine::*;
use crate::protocol::Raft::refinement_proof::log_invariants::*;
use vstd::prelude::*;

verus! {

    // =====================================================================
    // The configuration chain
    // =====================================================================

    /// The configuration after applying the configuration entries of `log.take(k)`
    /// in order, from `cfg0`.
    pub open spec fn fold_config(cfg0: Set<int>, log: Seq<LLogEntry>, k: int) -> Set<int>
        decreases k,
    {
        if k <= 0 || k > log.len() {
            cfg0
        } else {
            apply_change(fold_config(cfg0, log, k - 1), log[k - 1].change)
        }
    }

    /// The cluster's initial configuration (the same at every server).
    pub open spec fn init_config_of(ds: RaftDistributedState) -> Set<int> {
        ds.server_constants[0].init_config
    }

    /// Point `k` of the chain: the configuration in force once the
    /// configuration entries of the committed prefix up to `k` are applied.
    pub open spec fn chain(ds: RaftDistributedState, k: int) -> Set<int> {
        fold_config(init_config_of(ds), ds.commit_log, k)
    }

    /// `log[i-1]` (1-based `i`) is a configuration entry.
    pub open spec fn is_conf_entry(log: Seq<LLogEntry>, i: int) -> bool {
        1 <= i <= log.len() && !(log[i - 1].change is NoChange)
    }

    /// The applied configuration has been loaded (LLoadConfig happened): the
    /// initial configuration is non-empty, so an unloaded node is the one
    /// with an empty configuration at index 0.
    pub open spec fn loaded(s: LState) -> bool {
        s.conf_index > 0 || s.config != Set::<int>::empty()
    }

    // =====================================================================
    // Per-server facts
    // =====================================================================

    /// ConfCommitted: whoever holds two configuration entries has committed
    /// the earlier one (the later was proposed only after the earlier was
    /// applied, and an append carries its sender's commit index).
    pub open spec fn conf_committed_log(log: Seq<LLogEntry>, commit_index: int) -> bool {
        forall |j1: int, j2: int| #![trigger is_conf_entry(log, j1), is_conf_entry(log, j2)]
            is_conf_entry(log, j1) && is_conf_entry(log, j2) && j1 < j2 ==> commit_index >= j1
    }

    pub open spec fn ConfCommitted(ds: RaftDistributedState) -> bool {
        forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers ==>
            conf_committed_log(ds.server_states[i].log, ds.server_states[i].commit_index)
    }

    /// Lag: the applied index is at least every configuration entry but the
    /// last one of the log.
    pub open spec fn conf_lag_log(log: Seq<LLogEntry>, conf_index: int) -> bool {
        forall |j1: int, j2: int| #![trigger is_conf_entry(log, j1), is_conf_entry(log, j2)]
            is_conf_entry(log, j1) && is_conf_entry(log, j2) && j1 < j2 ==> conf_index >= j1
    }

    /// ConfLag: a candidate or a leader lags its log's configuration entries by
    /// at most one (the campaign guard, then proposals only after an apply).
    pub open spec fn ConfLag(ds: RaftDistributedState) -> bool {
        forall |i: int| #![trigger ds.server_states[i]]
            0 <= i < ds.num_servers && !(ds.server_states[i].role is Follower) ==>
            conf_lag_log(ds.server_states[i].log, ds.server_states[i].conf_index)
    }

    /// ConfIndexOk: the applied index is a committed configuration entry (or
    /// 0), and the applied configuration is that point of the chain (or empty
    /// before the load).
    pub open spec fn ConfIndexOk(ds: RaftDistributedState) -> bool {
        forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers ==> {
            let s = ds.server_states[i];
            &&& 0 <= s.conf_index <= s.commit_index
            &&& (s.conf_index > 0 ==> is_conf_entry(s.log, s.conf_index))
            &&& (loaded(s) ==> s.config == chain(ds, s.conf_index))
            &&& (!loaded(s) ==> s.config == Set::<int>::empty() && s.conf_index == 0)
        }
    }

    // =====================================================================
    // Term records
    // =====================================================================

    /// TermConfigOk: the election of term t was decided by a majority of the
    /// candidate's applied configuration, which is a point of the chain that
    /// the election log had committed and applied, with the lag fact.
    pub open spec fn TermConfigOk(ds: RaftDistributedState) -> bool {
        forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==> {
            let l = ds.term_leader[t];
            let k = ds.term_conf_index[t];
            let cfg = ds.term_config[t];
            let elog = ds.vote_log[(l, t)];
            &&& ds.term_config.dom().contains(t)
            &&& ds.term_conf_index.dom().contains(t)
            &&& 0 <= k <= elog.len()
            &&& cfg == chain(ds, k)
            &&& (k > 0 ==> is_conf_entry(elog, k))
            &&& prefix_eq(elog, ds.commit_log, k)
            &&& conf_lag_log(elog, k)
            &&& is_majority_of(ds.term_voters[t].intersect(cfg), cfg)
        }
    }

    /// TermCommitConfigOk: the commit quorum recorded for a term is a majority
    /// of the configuration the leader had applied at that commit step, a point
    /// of the chain within the lag of the committed prefix.
    pub open spec fn TermCommitConfigOk(ds: RaftDistributedState) -> bool {
        forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==> {
            let k = ds.term_commit_conf_index[t];
            let cfg = ds.term_commit_config[t];
            let n = ds.term_commit[t];
            &&& ds.term_commit_config.dom().contains(t)
            &&& ds.term_commit_conf_index.dom().contains(t)
            &&& 0 <= k <= n
            &&& cfg == chain(ds, k)
            &&& (k > 0 ==> is_conf_entry(ds.term_log[t], k))
            &&& is_majority_of(ds.term_commit_quorum[t].intersect(cfg), cfg)
            // the lag at that step: every configuration entry below another one
            // at or below the commit record was applied
            &&& (forall |j1: int, j2: int| #![trigger is_conf_entry(ds.term_log[t], j1), is_conf_entry(ds.term_log[t], j2)]
                    is_conf_entry(ds.term_log[t], j1) && is_conf_entry(ds.term_log[t], j2) && j1 < j2 <= n ==> k >= j1)
        }
    }

    /// ConfCertsOk: every committed configuration entry carries a certificate:
    /// the term that committed it, whose commit record covers it; the
    /// configuration then applied by that leader, which is the chain point just
    /// before the entry; and a majority of that configuration that replicated
    /// the term's log up to the entry.
    pub open spec fn ConfCertsOk(ds: RaftDistributedState) -> bool {
        &&& (forall |j: int| #![trigger is_conf_entry(ds.commit_log, j)]
                is_conf_entry(ds.commit_log, j) ==> ds.conf_certs.dom().contains(j))
        &&& (forall |j: int| #![trigger ds.conf_certs.dom().contains(j)] ds.conf_certs.dom().contains(j) ==> {
                let cert = ds.conf_certs[j];
                &&& is_conf_entry(ds.commit_log, j)
                &&& ds.term_log.dom().contains(cert.term)
                &&& j <= ds.term_commit[cert.term]
                &&& 0 <= cert.conf_index < j
                &&& cert.config == chain(ds, cert.conf_index)
                // no configuration entry between the applied one and j
                &&& (forall |j1: int| #![trigger is_conf_entry(ds.commit_log, j1)]
                        is_conf_entry(ds.commit_log, j1) && j1 < j ==> j1 <= cert.conf_index)
                &&& is_majority_of(cert.quorum.intersect(cert.config), cert.config)
                &&& (forall |w: int| #![trigger cert.quorum.contains(w)] cert.quorum.contains(w) ==>
                        0 <= w < ds.num_servers && replicated(ds, cert.term, j, w))
            })
    }

    /// AppendConfCommitted: an append that carries a configuration entry
    /// carries a commit index covering every configuration entry before it in
    /// the sender's term log (the sender's ConfCommitted, sent along: an append
    /// with an entry carries the sender's commit index itself).
    pub open spec fn AppendConfCommitted(ds: RaftDistributedState) -> bool {
        forall |p: LRaftPacket| #![trigger ds.network.contains(p)]
            ds.network.contains(p)
            && p.msg is AppendEntries
            && p.msg->AppendEntries_has_entry
            && !(p.msg->AppendEntries_entry_change is NoChange)
            && ds.term_log.dom().contains(p.msg->AppendEntries_term)
            ==> (forall |j1: int| #![trigger is_conf_entry(ds.term_log[p.msg->AppendEntries_term], j1)]
                    is_conf_entry(ds.term_log[p.msg->AppendEntries_term], j1)
                    && j1 <= p.msg->AppendEntries_prev_index
                    ==> p.msg->AppendEntries_leader_commit >= j1)
    }

    /// ConfigsInUniverse: every applied configuration, and every point of the
    /// chain, names servers of the cluster (an added voter is one; the initial
    /// configuration is inside the index space).
    pub open spec fn ConfigsInUniverse(ds: RaftDistributedState) -> bool {
        &&& (forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers ==>
                ds.server_states[i].config.subset_of(Set::<int>::range(0, ds.num_servers)))
        &&& (forall |k: int| #![trigger chain(ds, k)] 0 <= k <= ds.commit_log.len() ==>
                chain(ds, k).subset_of(Set::<int>::range(0, ds.num_servers)))
    }

    /// The added voter of a configuration entry is a server of the cluster.
    pub open spec fn conf_entries_in_universe(log: Seq<LLogEntry>, n: int) -> bool {
        forall |k: int| #![trigger log[k]] 0 <= k < log.len() && log[k].change is AddVoter ==>
            0 <= log[k].change->AddVoter_node < n
    }

    /// ConfEntriesInUniverse: on every server log and every term log (whence
    /// the appends), a configuration entry adds a server of the cluster.
    pub open spec fn ConfEntriesInUniverse(ds: RaftDistributedState) -> bool {
        &&& (forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers ==>
                conf_entries_in_universe(ds.server_states[i].log, ds.num_servers))
        &&& (forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==>
                conf_entries_in_universe(ds.term_log[t], ds.num_servers))
    }

    /// The membership invariants, as one conjunct of `LogInvariants`.
    pub open spec fn MembershipInvariants(ds: RaftDistributedState) -> bool {
        &&& ConfEntriesInUniverse(ds)
        &&& ConfigsInUniverse(ds)
        &&& ConfCommitted(ds)
        &&& AppendConfCommitted(ds)
        &&& ConfLag(ds)
        &&& ConfIndexOk(ds)
        &&& TermConfigOk(ds)
        &&& TermCommitConfigOk(ds)
        &&& ConfCertsOk(ds)
    }

    // =====================================================================
    // Chain facts
    // =====================================================================

    /// The fold up to `k` reads only the first `k` entries.
    pub proof fn lemma_fold_config_prefix(cfg0: Set<int>, a: Seq<LLogEntry>, b: Seq<LLogEntry>, k: int)
        requires 0 <= k <= a.len(), 0 <= k <= b.len(), forall |i: int| 0 <= i < k ==> a[i] == b[i],
        ensures fold_config(cfg0, a, k) == fold_config(cfg0, b, k),
        decreases k,
    {
        if k > 0 { lemma_fold_config_prefix(cfg0, a, b, k - 1); }
    }

    /// Without a configuration entry in (k1, k2], the chain does not move.
    pub proof fn lemma_fold_config_flat(cfg0: Set<int>, log: Seq<LLogEntry>, k1: int, k2: int)
        requires 0 <= k1 <= k2 <= log.len(),
            forall |j: int| #![trigger is_conf_entry(log, j)] k1 < j <= k2 ==> !is_conf_entry(log, j),
        ensures fold_config(cfg0, log, k2) == fold_config(cfg0, log, k1),
        decreases k2 - k1,
    {
        if k2 > k1 {
            lemma_fold_config_flat(cfg0, log, k1, k2 - 1);
            assert(!is_conf_entry(log, k2));
        }
    }

    /// The chain is stable under extension of the committed prefix.
    pub proof fn lemma_chain_stable(ds: RaftDistributedState, ds_: RaftDistributedState, k: int)
        requires
            init_config_of(ds_) == init_config_of(ds),
            0 <= k <= ds.commit_log.len(),
            ds_.commit_log.len() >= ds.commit_log.len(),
            forall |i: int| 0 <= i < ds.commit_log.len() ==> ds_.commit_log[i] == ds.commit_log[i],
        ensures chain(ds_, k) == chain(ds, k),
    {
        lemma_fold_config_prefix(init_config_of(ds), ds.commit_log, ds_.commit_log, k);
    }

    /// A fold from a configuration inside the cluster stays inside it when the
    /// entries add servers of the cluster.
    pub proof fn lemma_fold_config_in_universe(cfg0: Set<int>, log: Seq<LLogEntry>, k: int, n: int)
        requires
            cfg0.subset_of(Set::<int>::range(0, n)),
            conf_entries_in_universe(log, n),
            0 <= k <= log.len(),
        ensures fold_config(cfg0, log, k).subset_of(Set::<int>::range(0, n)),
        decreases k,
    {
        if k > 0 {
            lemma_fold_config_in_universe(cfg0, log, k - 1, n);
            let prev = fold_config(cfg0, log, k - 1);
            match log[k - 1].change {
                LConfChange::NoChange => {},
                LConfChange::AddVoter { node } => {
                    assert(fold_config(cfg0, log, k) == prev.insert(node));
                    assert(Set::<int>::range(0, n).contains(node));
                },
                LConfChange::RemoveVoter { node } => {
                    assert(fold_config(cfg0, log, k) == prev.remove(node));
                },
            }
        }
    }

    /// `is_conf_entry` on a log and on a prefix-equal log agree.
    pub proof fn lemma_conf_entry_prefix(a: Seq<LLogEntry>, b: Seq<LLogEntry>, n: int, j: int)
        requires prefix_eq(a, b, n), 1 <= j <= n,
        ensures is_conf_entry(a, j) == is_conf_entry(b, j),
    {
    }

    /// Consecutive chain points differ by at most one server.
    pub proof fn lemma_chain_step(ds: RaftDistributedState, k1: int, k2: int)
        requires
            0 <= k1 < k2 <= ds.commit_log.len(),
            is_conf_entry(ds.commit_log, k2),
            forall |j: int| #![trigger is_conf_entry(ds.commit_log, j)] k1 < j < k2 ==> !is_conf_entry(ds.commit_log, j),
        ensures
            chain(ds, k2) == chain(ds, k1)
                || (exists |x: int| chain(ds, k2) == chain(ds, k1).insert(x))
                || (exists |x: int| chain(ds, k2) == chain(ds, k1).remove(x)),
    {
        lemma_fold_config_flat(init_config_of(ds), ds.commit_log, k1, k2 - 1);
        let e = ds.commit_log[k2 - 1];
        match e.change {
            LConfChange::NoChange => { assert(false); },
            LConfChange::AddVoter { node } => { assert(chain(ds, k2) == chain(ds, k1).insert(node)); },
            LConfChange::RemoveVoter { node } => { assert(chain(ds, k2) == chain(ds, k1).remove(node)); },
        }
    }

    // =====================================================================
    // Majorities of adjacent configurations meet
    // =====================================================================

    /// Two configurations that differ by at most one server: majorities of
    /// both share a member.
    pub proof fn lemma_adjacent_majorities_meet(a: Set<int>, b: Set<int>, qa: Set<int>, qb: Set<int>)
        requires
            a.finite(), b.finite(),
            b == a || (exists |x: int| b == a.insert(x)) || (exists |x: int| b == a.remove(x)),
            is_majority_of(qa, a), is_majority_of(qb, b),
        ensures exists |w: int| qa.contains(w) && qb.contains(w),
    {
        if b == a {
            lemma_majorities_of_one_meet(a, qa, qb);
        } else if exists |x: int| b == a.insert(x) {
            let x = choose |x: int| b == a.insert(x);
            lemma_majorities_of_extension_meet(a, x, qa, qb);
        } else {
            let x = choose |x: int| b == a.remove(x);
            assert(a == b.insert(x) || a == b) by {
                if a.contains(x) { assert(a =~= b.insert(x)); } else { assert(a =~= b); }
            }
            if a == b { lemma_majorities_of_one_meet(a, qa, qb); }
            else { lemma_majorities_of_extension_meet(b, x, qb, qa); }
        }
    }

    /// Two majorities of one configuration meet.
    pub proof fn lemma_majorities_of_one_meet(a: Set<int>, qa: Set<int>, qb: Set<int>)
        requires a.finite(), is_majority_of(qa, a), is_majority_of(qb, a),
        ensures exists |w: int| qa.contains(w) && qb.contains(w),
    {
        if !(exists |w: int| qa.contains(w) && qb.contains(w)) {
            assert(qa.disjoint(qb));
            vstd::set_lib::lemma_set_disjoint_lens(qa, qb);
            assert((qa + qb).subset_of(a));
            vstd::set_lib::lemma_len_subset(qa + qb, a);
            assert(false);
        }
    }

    /// A majority of `a` and a majority of `a + {x}` meet.
    pub proof fn lemma_majorities_of_extension_meet(a: Set<int>, x: int, qa: Set<int>, qb: Set<int>)
        requires a.finite(), is_majority_of(qa, a), is_majority_of(qb, a.insert(x)),
        ensures exists |w: int| qa.contains(w) && qb.contains(w),
    {
        let b = a.insert(x);
        if !(exists |w: int| qa.contains(w) && qb.contains(w)) {
            assert(qa.disjoint(qb));
            vstd::set_lib::lemma_set_disjoint_lens(qa, qb);
            assert((qa + qb).subset_of(b));
            vstd::set_lib::lemma_len_subset(qa + qb, b);
            if a.contains(x) { assert(b =~= a); } else { vstd::set::lemma_set_insert_len(a, x); }
            assert(false);
        }
    }

    /// A majority of a configuration is finite and inside it.
    pub open spec fn is_majority_of(q: Set<int>, config: Set<int>) -> bool {
        &&& config.len() > 0
        &&& q.subset_of(config)
        &&& q.len() as int >= majority(config)
    }

} // verus!
