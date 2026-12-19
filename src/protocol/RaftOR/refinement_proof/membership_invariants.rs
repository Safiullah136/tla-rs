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
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::membership::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use vstd::prelude::*;

verus! {

    // =====================================================================
    // The configuration chain
    // =====================================================================

    /// The configuration after applying the configuration entries of `log.take(k)`
    /// in order, from `cfg0`.
    pub open spec fn fold_config(cfg0: Set<int>, log: Seq<LLogEntry>, k: int) -> Set<int>
        decreases k, 1int,
    {
        if k <= 0 || k > log.len() {
            cfg0
        } else {
            config_after(fold_config(cfg0, log, k - 1), fold_outgoing(cfg0, log, k - 1), log[k - 1].change)
        }
    }

    /// [A9-2] The outgoing half after applying the configuration entries of
    /// `log.take(k)` in order, from the stable `cfg0`.
    pub open spec fn fold_outgoing(cfg0: Set<int>, log: Seq<LLogEntry>, k: int) -> Set<int>
        decreases k, 0int,
    {
        if k <= 0 || k > log.len() {
            Set::<int>::empty()
        } else {
            outgoing_after(fold_config(cfg0, log, k - 1), fold_outgoing(cfg0, log, k - 1), log[k - 1].change)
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

    /// [A9-2] The outgoing half at point `k` of the chain.
    pub open spec fn chain_out(ds: RaftDistributedState, k: int) -> Set<int> {
        fold_outgoing(init_config_of(ds), ds.commit_log, k)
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

    /// [S9] At commit only: an eager node learns no commit from an append (EagerCommitted
    /// states the cluster's version).
    pub open spec fn ConfCommitted(ds: RaftDistributedState) -> bool {
        !conf_eager_of(ds) ==> forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers ==>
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
    /// [S9] The configuration entry before position `k` of `log` (0: the initial configuration).
    pub open spec fn conf_parent(log: Seq<LLogEntry>, k: int) -> int {
        last_conf_index(log.take(k - 1))
    }

    /// [S9] The cluster's activation discipline.
    pub open spec fn conf_eager_of(ds: RaftDistributedState) -> bool {
        ds.server_constants[0].conf_eager
    }

    /// [S9] The per-server part of ConfIndexOk, local to the server's log, the initial
    /// configuration and the cluster's discipline. The active entry is the last configuration
    /// entry of the log (eager: a configuration takes effect when it is written) or a committed
    /// one (at commit); the configuration is the fold of the log up to it. (On a committed
    /// prefix the fold is the chain: `lemma_conf_chain_point`.)
    pub open spec fn conf_srv_ok(cfg0: Set<int>, eager: bool, s: LState) -> bool {
        &&& 0 <= s.conf_index <= s.log.len()
        &&& (s.conf_index > 0 ==> is_conf_entry(s.log, s.conf_index))
        &&& (eager ==> s.conf_index == last_conf_index(s.log))
        &&& (!eager ==> s.conf_index <= s.commit_index)
        &&& (loaded(s) ==> s.config == fold_config(cfg0, s.log, s.conf_index) && s.outgoing == fold_outgoing(cfg0, s.log, s.conf_index))
        &&& (!loaded(s) ==> s.config == Set::<int>::empty() && s.outgoing == Set::<int>::empty() && s.conf_index == 0)
        // a leader was elected by a quorum of its configuration, so has loaded one
        &&& (s.role is Leader ==> loaded(s))
    }

    /// A quorum of a configuration is a quorum of a non-empty one.
    pub proof fn lemma_quorum_config_nonempty(q: Set<int>, cfg: Set<int>, out: Set<int>)
        requires quorum_ok(q, cfg, out),
        ensures cfg != Set::<int>::empty(),
    {
        if cfg == Set::<int>::empty() {
            assert(q.intersect(cfg) =~= Set::<int>::empty());
        }
    }

    pub open spec fn ConfIndexOk(ds: RaftDistributedState) -> bool {
        forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers ==> {
            let s = ds.server_states[i];
            &&& conf_srv_ok(init_config_of(ds), conf_eager_of(ds), s)
            // a leader's applied index never falls below its election point
            &&& (s.role is Leader && ds.term_log.dom().contains(s.current_term)
                    ==> ds.term_conf_index[s.current_term] <= s.conf_index)
        }
    }

    /// [S9] A committed active entry is a chain point: the server's committed prefix is the
    /// committed log's (ServerCommitPrefix).
    pub proof fn lemma_conf_chain_point(ds: RaftDistributedState, eager: bool, s: LState)
        requires
            conf_srv_ok(init_config_of(ds), eager, s), loaded(s), s.conf_index <= s.commit_index,
            prefix_eq(s.log, ds.commit_log, s.commit_index),
        ensures
            s.config == chain(ds, s.conf_index), s.outgoing == chain_out(ds, s.conf_index),
            s.conf_index <= ds.commit_log.len(),
    {
        assert forall |i: int| 0 <= i < s.conf_index implies s.log[i] == ds.commit_log[i] by {}
        lemma_fold_config_prefix(init_config_of(ds), s.log, ds.commit_log, s.conf_index);
    }

    /// [S9] `last_conf_index` of a prefix that ends after the configuration entry `k` with no
    /// configuration entry beyond it.
    pub proof fn lemma_last_conf_index_take(log: Seq<LLogEntry>, k: int, m: int)
        requires
            0 <= k <= m <= log.len(),
            k == 0 || is_conf_entry(log, k),
            forall |j: int| #![trigger is_conf_entry(log, j)] k < j <= m ==> !is_conf_entry(log, j),
        ensures last_conf_index(log.take(m)) == k,
        decreases m,
    {
        if m > k {
            assert(!is_conf_entry(log, m));
            assert(log.take(m).drop_last() =~= log.take(m - 1));
            lemma_last_conf_index_take(log, k, m - 1);
        } else if m > 0 {
            assert(log.take(m).last() == log[m - 1]);
        }
    }

    /// [S9] `prefix_config` of a prefix is the fold of the whole log to its end.
    pub proof fn lemma_prefix_config_take(c: LConstants, log: Seq<LLogEntry>, k: int)
        requires 0 <= k <= log.len(),
        ensures
            prefix_config(c, log.take(k)).0 == fold_config(c.init_config, log, k),
            prefix_config(c, log.take(k)).1 == fold_outgoing(c.init_config, log, k),
    {
        lemma_prefix_config_is_fold(c, log.take(k));
        lemma_fold_config_prefix(c.init_config, log.take(k), log, k);
    }

    // =====================================================================
    // Term records
    // =====================================================================

    /// TermConfigOk: the election of term t was decided by a majority of the
    /// candidate's applied configuration, which is a point of the chain that
    /// the election log had committed and applied, with the lag fact.
    /// The election record of one term (see TermConfigOk).
    pub open spec fn term_config_rec(ds: RaftDistributedState, t: int) -> bool {
        let l = ds.term_leader[t];
        let k = ds.term_conf_index[t];
        let cfg = ds.term_config[t];
        let elog = ds.vote_log[(l, t)];
        &&& ds.term_config.dom().contains(t)
        &&& ds.term_conf_index.dom().contains(t)
        &&& ds.term_outgoing.dom().contains(t)
        &&& 0 <= k <= elog.len()
        &&& cfg == chain(ds, k)
        &&& ds.term_outgoing[t] == chain_out(ds, k)   // [A9-2]
        &&& (k > 0 ==> is_conf_entry(elog, k))
        &&& prefix_eq(elog, ds.commit_log, k)
        &&& conf_lag_log(elog, k)
        &&& is_quorum_of(term_voters_q(ds, t), cfg, ds.term_outgoing[t])
        // the leader's own commits run past its election point
        &&& (ds.term_commit[t] > 0 ==> k <= ds.term_commit[t])
        // the election point was committed by an earlier term
        &&& (k > 0 ==> exists |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                ds.term_log.dom().contains(t2) && t2 < t && k <= ds.term_commit[t2])
        // beyond the election log, the term log holds only the term's own entries
        &&& (forall |i: int| #![trigger ds.term_log[t][i]]
                elog.len() <= i < ds.term_log[t].len() ==> ds.term_log[t][i].term == t)
    }

    /// [S9] In the eager discipline the election record is `term_config_rec_e`.
    pub open spec fn TermConfigOk(ds: RaftDistributedState) -> bool {
        forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==>
            if conf_eager_of(ds) { term_config_rec_e(ds, t) } else { term_config_rec(ds, t) }
    }

    /// TermCommitConfigOk: the commit quorum recorded for a term is a majority
    /// of the configuration the leader had applied at that commit step, a point
    /// of the chain within the lag of the committed prefix.
    /// The commit record of one term (see TermCommitConfigOk).
    pub open spec fn term_commit_config_rec(ds: RaftDistributedState, t: int) -> bool {
        let k = ds.term_commit_conf_index[t];
        let cfg = ds.term_commit_config[t];
        let n = ds.term_commit[t];
        &&& ds.term_commit_config.dom().contains(t)
        &&& ds.term_commit_conf_index.dom().contains(t)
        &&& ds.term_commit_outgoing.dom().contains(t)
        &&& 0 <= k <= ds.commit_log.len()
        &&& k <= ds.term_log[t].len()
        &&& (n > 0 ==> k <= n)
        &&& cfg == chain(ds, k)
        &&& ds.term_commit_outgoing[t] == chain_out(ds, k)   // [A9-2]
        &&& (k > 0 ==> is_conf_entry(ds.term_log[t], k))
        &&& is_quorum_of(ds.term_commit_quorum[t], cfg, ds.term_commit_outgoing[t])
        // the lag at that step: every configuration entry below another one
        // at or below the commit record was applied
        &&& (forall |j1: int, j2: int| #![trigger is_conf_entry(ds.term_log[t], j1), is_conf_entry(ds.term_log[t], j2)]
                is_conf_entry(ds.term_log[t], j1) && is_conf_entry(ds.term_log[t], j2) && j1 < j2 <= n ==> k >= j1)
    }

    /// [S9] In the eager discipline the commit record is `term_commit_config_rec_e`.
    pub open spec fn TermCommitConfigOk(ds: RaftDistributedState) -> bool {
        forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==>
            if conf_eager_of(ds) { term_commit_config_rec_e(ds, t) } else { term_commit_config_rec(ds, t) }
    }

    /// Lag up to `n`: the applied index is at least every configuration entry
    /// but the last one among those at or below `n`.
    pub open spec fn conf_lag_upto(log: Seq<LLogEntry>, conf_index: int, n: int) -> bool {
        forall |j1: int, j2: int| #![trigger is_conf_entry(log, j1), is_conf_entry(log, j2)]
            is_conf_entry(log, j1) && is_conf_entry(log, j2) && j1 < j2 <= n ==> conf_index >= j1
    }

    /// A certificate `cert` of the configuration entry `j` of term_log[t]:
    /// the leader of `t` committed `cert.commit >= j` (an entry of its own
    /// term, within its commit record) with `cert.quorum`, a majority of the
    /// configuration it had applied, a point of the chain below `j` with the
    /// lag fact up to that commit.
    /// Opaque: revealed only where a certificate's clauses are read.
    /// [S9] In the eager discipline a certificate is `cert_ok_e`.
    #[verifier::opaque]
    pub open spec fn cert_ok(ds: RaftDistributedState, t: int, j: int, cert: LConfCert) -> bool {
        if conf_eager_of(ds) { cert_ok_e(ds, t, j, cert) } else { cert_ok_c(ds, t, j, cert) }
    }

    /// The at-commit certificate (A9).
    pub open spec fn cert_ok_c(ds: RaftDistributedState, t: int, j: int, cert: LConfCert) -> bool {
        &&& cert.term == t
        &&& ds.term_log.dom().contains(t)
        &&& is_conf_entry(ds.term_log[t], j)
        &&& j <= cert.commit <= ds.term_commit[t]
        &&& cert.commit <= ds.term_log[t].len()
        &&& ds.term_log[t][cert.commit - 1].term == t
        // the certified commit is part of commit_log
        &&& prefix_eq(ds.term_log[t], ds.commit_log, cert.commit)
        &&& 0 <= cert.conf_index < j
        &&& cert.conf_index <= ds.commit_log.len()
        &&& cert.config == chain(ds, cert.conf_index)
        &&& cert.outgoing == chain_out(ds, cert.conf_index)   // [A9-2]
        &&& conf_lag_upto(ds.term_log[t], cert.conf_index, cert.commit)
        &&& is_quorum_of(cert.quorum, cert.config, cert.outgoing)
        &&& (forall |w: int| #![trigger cert.quorum.contains(w)] cert.quorum.contains(w) ==>
                0 <= w < ds.num_servers && replicated_rec(ds, t, cert.commit, w))
    }

    /// ConfCertsOk: every committed configuration entry carries the
    /// certificate of the commit step that first extended commit_log past it.
    /// The certificate of one committed configuration entry (see ConfCertsOk).
    pub open spec fn conf_cert_rec(ds: RaftDistributedState, j: int) -> bool {
        let cert = ds.conf_certs[j];
        &&& is_conf_entry(ds.commit_log, j)
        &&& cert_ok(ds, cert.term, j, cert)
        // no configuration entry between the applied one and j
        &&& (forall |j1: int| #![trigger is_conf_entry(ds.commit_log, j1)]
                is_conf_entry(ds.commit_log, j1) && j1 < j ==> j1 <= cert.conf_index)
    }

    pub open spec fn ConfCertsOk(ds: RaftDistributedState) -> bool {
        &&& (forall |j: int| #![trigger is_conf_entry(ds.commit_log, j)]
                is_conf_entry(ds.commit_log, j) ==> ds.conf_certs.dom().contains(j))
        &&& (forall |j: int| #![trigger ds.conf_certs.dom().contains(j)] ds.conf_certs.dom().contains(j) ==> conf_cert_rec(ds, j))
    }

    /// TermConfCertsOk: a term's leader that committed past a configuration
    /// entry of its log certified it at the step that first did so; and every
    /// configuration entry within a term's commit record is certified by that
    /// term or an earlier one (the leader's inherited commit was made by an
    /// earlier term).
    /// The configuration entry `j` is certified by a term at or below `t`.
    /// Opaque: the certificate is fetched only where it is used (the
    /// existential would otherwise be unfolded for every term and entry the
    /// prover mentions, and each certificate's clauses fan out further).
    #[verifier::opaque]
    pub open spec fn cert_before(ds: RaftDistributedState, t: int, j: int) -> bool {
        exists |t2: int| #![trigger ds.term_conf_certs.dom().contains((t2, j))]
            t2 <= t && ds.term_conf_certs.dom().contains((t2, j))
    }

    pub open spec fn TermConfCertsOk(ds: RaftDistributedState) -> bool {
        &&& (forall |t: int, j: int| #![trigger ds.term_conf_certs.dom().contains((t, j))]
                ds.term_conf_certs.dom().contains((t, j)) ==> cert_ok(ds, t, j, ds.term_conf_certs[(t, j)]))
        &&& (forall |t: int, j: int| #![trigger ds.term_log.dom().contains(t), is_conf_entry(ds.commit_log, j)]
                ds.term_log.dom().contains(t) && is_conf_entry(ds.commit_log, j) && j <= ds.term_commit[t]
                ==> cert_before(ds, t, j))
    }

    /// AppendConfCommitted: an append that carries a configuration entry
    /// carries a commit index covering every configuration entry before it in
    /// the sender's term log (the sender's ConfCommitted, sent along: an append
    /// with an entry carries the sender's commit index itself).
    pub open spec fn AppendConfCommitted(ds: RaftDistributedState) -> bool {
        !conf_eager_of(ds) ==> forall |p: LRaftPacket| #![trigger ds.network.contains(p)]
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
                ds.server_states[i].config.subset_of(Set::<int>::range(0, ds.num_servers))
                && ds.server_states[i].outgoing.subset_of(Set::<int>::range(0, ds.num_servers)))
        &&& (forall |k: int| #![trigger chain(ds, k)] 0 <= k <= ds.commit_log.len() ==>
                chain(ds, k).subset_of(Set::<int>::range(0, ds.num_servers))
                && chain_out(ds, k).subset_of(Set::<int>::range(0, ds.num_servers)))
    }

    /// The added voter of a configuration entry is a server of the cluster.
    pub open spec fn conf_entries_in_universe(log: Seq<LLogEntry>, n: int) -> bool {
        forall |k: int| #![trigger log[k]] 0 <= k < log.len() ==> change_in_universe_n(log[k].change, n)
    }

    /// [A9-2] The nodes a change adds are in `0..n` (`change_in_universe` on the index space).
    pub open spec fn change_in_universe_n(change: LConfChange, n: int) -> bool {
        match change {
            LConfChange::AddVoter { node } => 0 <= node < n,
            LConfChange::EnterJoint { adds, removes } => adds.subset_of(Set::<int>::range(0, n)),
            LConfChange::SetConfig { incoming, outgoing } =>   // [S9]
                incoming.subset_of(Set::<int>::range(0, n)) && outgoing.subset_of(Set::<int>::range(0, n)),
            _ => true,
        }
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
        &&& TermConfCertsOk(ds)
        &&& EagerOk(ds)   // [S9]
        &&& LegalOk(ds)   // [S9]
    }

    // =====================================================================
    // [S9] Legality: the proposal guard, read on the logs
    // =====================================================================

    /// The configuration entry `j` of `log` passes the proposal guard against its parent
    /// (`change_legal`). A `SetConfig` entry applies whatever it carries (`change_applies`),
    /// so the meeting of its quorums with its parent's lives here.
    pub open spec fn entry_legal(cfg0: Set<int>, log: Seq<LLogEntry>, j: int) -> bool {
        let p = conf_parent(log, j);
        change_legal(fold_config(cfg0, log, p), fold_outgoing(cfg0, log, p), log[j - 1].change)
    }

    /// Every configuration entry of `log` is legal.
    pub open spec fn entries_legal(cfg0: Set<int>, log: Seq<LLogEntry>) -> bool {
        forall |j: int| #![trigger is_conf_entry(log, j)] is_conf_entry(log, j) ==> entry_legal(cfg0, log, j)
    }

    /// Every configuration entry of term `t` in `log` is legal.
    pub open spec fn own_entries_legal(cfg0: Set<int>, log: Seq<LLogEntry>, t: int) -> bool {
        forall |j: int| #![trigger is_conf_entry(log, j)] is_conf_entry(log, j) && log[j - 1].term == t ==> entry_legal(cfg0, log, j)
    }

    /// commit_log's configuration entries are legal.
    #[verifier::opaque]
    pub open spec fn CommitLogLegal(ds: RaftDistributedState) -> bool {
        entries_legal(init_config_of(ds), ds.commit_log)
    }

    /// LegalOk (both disciplines): a leader's own entries passed its proposal guard, so do
    /// the term logs' (published from the leaders), and so commit_log's (taken from them).
    pub open spec fn LegalOk(ds: RaftDistributedState) -> bool {
        &&& TermLogsLegal(ds)
        &&& LeadersLegal(ds)
        &&& CommitLogLegal(ds)
    }

    #[verifier::opaque]
    pub open spec fn TermLogsLegal(ds: RaftDistributedState) -> bool {
        forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==>
            own_entries_legal(init_config_of(ds), ds.term_log[t], t)
    }

    #[verifier::opaque]
    pub open spec fn LeadersLegal(ds: RaftDistributedState) -> bool {
        forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers ==> {
            let s = ds.server_states[i];
            s.role is Leader && ds.term_log.dom().contains(s.current_term) ==>
                own_entries_legal(init_config_of(ds), s.log, s.current_term)
        }
    }

    // =====================================================================
    // [S9] The eager discipline: records (openraft-spec.md S9 §4b)
    // =====================================================================

    /// `j` (1-based) was committed by a term at or below `t`, and `log` agrees with
    /// `commit_log` up to it.
    pub open spec fn committed_in(ds: RaftDistributedState, t: int, log: Seq<LLogEntry>, j: int) -> bool {
        &&& 0 <= j <= ds.commit_log.len()
        &&& j <= log.len()
        &&& prefix_eq(log, ds.commit_log, j)
        &&& (j > 0 ==> exists |tc: int| #![trigger ds.term_log.dom().contains(tc)]
                ds.term_log.dom().contains(tc) && tc <= t && j <= ds.term_commit[tc])
    }

    /// Every configuration entry of `log` but the last was committed by a term at or below `t`
    /// (eager: the decider's ConfCommitted, read off its commit index).
    pub open spec fn conf_committed_by(ds: RaftDistributedState, t: int, log: Seq<LLogEntry>) -> bool {
        forall |j1: int, j2: int| #![trigger is_conf_entry(log, j1), is_conf_entry(log, j2)]
            is_conf_entry(log, j1) && is_conf_entry(log, j2) && j1 < j2 ==> committed_in(ds, t, log, j1)
    }

    /// The configuration of the last configuration entry of `log`: the one a decision on
    /// `log` is made under, in the eager discipline.
    pub open spec fn last_config(cfg0: Set<int>, log: Seq<LLogEntry>) -> Set<int> {
        fold_config(cfg0, log, last_conf_index(log))
    }

    pub open spec fn last_outgoing(cfg0: Set<int>, log: Seq<LLogEntry>) -> Set<int> {
        fold_outgoing(cfg0, log, last_conf_index(log))
    }

    /// The legality of the configuration entry `j` of `log` in the eager discipline: it
    /// passed the guard against its parent, and its quorums are quorums of its parent's, or
    /// its term's barrier came before it (the proposal guard, `LProposeConfChange`).
    pub open spec fn entry_ok(ds: RaftDistributedState, log: Seq<LLogEntry>, j: int) -> bool {
        let tau = log[j - 1].term;
        &&& entry_legal(init_config_of(ds), log, j)
        &&& (entry_refines(ds, log, j)
            || (ds.term_barrier.dom().contains(tau) && ds.term_barrier[tau].commit < j))
    }

    /// The configuration entry `j` of `log` refines its parent's quorums.
    pub open spec fn entry_refines(ds: RaftDistributedState, log: Seq<LLogEntry>, j: int) -> bool {
        let cfg0 = init_config_of(ds);
        let p = conf_parent(log, j);
        quorum_refines(fold_config(cfg0, log, j), fold_outgoing(cfg0, log, j), fold_config(cfg0, log, p), fold_outgoing(cfg0, log, p))
    }

    /// Every configuration entry of `log` is legal.
    pub open spec fn entries_ok(ds: RaftDistributedState, log: Seq<LLogEntry>) -> bool {
        forall |j: int| #![trigger is_conf_entry(log, j)] is_conf_entry(log, j) ==> entry_ok(ds, log, j)
    }

    /// Every configuration entry of term `t` in `log` is legal.
    pub open spec fn own_entries_ok(ds: RaftDistributedState, log: Seq<LLogEntry>, t: int) -> bool {
        forall |j: int| #![trigger is_conf_entry(log, j)] is_conf_entry(log, j) && log[j - 1].term == t ==> entry_ok(ds, log, j)
    }

    /// The shape of a commit event of term `t` (S9 §4b): it committed `n`, an entry of its
    /// own term, with `q`, a quorum of the last configuration entry of the leader's log `L` at
    /// that step; `L` agrees with the term's leader log up to `n`, its other configuration
    /// entries were committed, its entries came from leaders and are legal, and the term's
    /// barrier is at or below `n`. (The replication of `n` by `q` is stated separately.)
    pub open spec fn event_shape(ds: RaftDistributedState, t: int, n: int, q: Set<int>, log: Seq<LLogEntry>) -> bool {
        let cfg0 = init_config_of(ds);
        &&& ds.term_log.dom().contains(t)
        &&& 0 < n <= log.len()
        &&& n <= ds.term_log[t].len()
        &&& prefix_eq(log, ds.term_log[t], n)
        &&& ds.term_log[t][n - 1].term == t
        &&& quorum_ok(q, last_config(cfg0, log), last_outgoing(cfg0, log))
        &&& (forall |w: int| #![trigger q.contains(w)] q.contains(w) ==> 0 <= w < ds.num_servers)
        &&& conf_committed_by(ds, t, log)
        &&& terms_monotone(log)
        &&& (forall |i: int| #![trigger log[i]] 0 <= i < log.len() ==> log[i].term <= t)
        // the entries of earlier terms are those terms' leaders' (log_from_leaders below t)
        &&& (forall |i: int| #![trigger log[i]] 0 <= i < log.len() && log[i].term < t ==> {
                let ti = log[i].term;
                &&& ds.term_log.dom().contains(ti)
                &&& ds.term_log[ti].len() > i
                &&& prefix_eq(log, ds.term_log[ti], i + 1)
            })
        &&& entries_ok(ds, log)
        &&& conf_entries_in_universe(log, ds.num_servers)
        // the term's barrier, if any, is at or below `n` (before it, an own entry only refines)
        &&& (ds.term_barrier.dom().contains(t) ==> ds.term_barrier[t].commit <= n)
    }

    /// The eager election record of `t`: the leader was elected under the last
    /// configuration entry of its election log, whose other configuration entries were
    /// committed by earlier terms.
    pub open spec fn term_config_rec_e(ds: RaftDistributedState, t: int) -> bool {
        let l = ds.term_leader[t];
        let k = ds.term_conf_index[t];
        let elog = ds.vote_log[(l, t)];
        let cfg0 = init_config_of(ds);
        &&& ds.term_config.dom().contains(t)
        &&& ds.term_conf_index.dom().contains(t)
        &&& ds.term_outgoing.dom().contains(t)
        &&& k == last_conf_index(elog)
        &&& ds.term_config[t] == fold_config(cfg0, elog, k)
        &&& ds.term_outgoing[t] == fold_outgoing(cfg0, elog, k)
        &&& is_quorum_of(term_voters_q(ds, t), ds.term_config[t], ds.term_outgoing[t])
        &&& conf_committed_by(ds, t - 1, elog)
        // beyond the election log, the term log holds only the term's own entries
        &&& (forall |i: int| #![trigger ds.term_log[t][i]]
                elog.len() <= i < ds.term_log[t].len() ==> ds.term_log[t][i].term == t)
    }

    /// The eager commit record of `t`: the configuration of the latest commit step (or the
    /// election) is the last configuration entry of the leader's log at that step, and a
    /// commit of an own entry is a commit event.
    pub open spec fn term_commit_config_rec_e(ds: RaftDistributedState, t: int) -> bool {
        let lg = ds.term_commit_log[t];
        let cfg0 = init_config_of(ds);
        &&& ds.term_commit_config.dom().contains(t)
        &&& ds.term_commit_conf_index.dom().contains(t)
        &&& ds.term_commit_outgoing.dom().contains(t)
        &&& ds.term_commit_log.dom().contains(t)
        &&& ds.term_commit_conf_index[t] == last_conf_index(lg)
        &&& ds.term_commit_config[t] == last_config(cfg0, lg)
        &&& ds.term_commit_outgoing[t] == last_outgoing(cfg0, lg)
        &&& (ds.term_commit[t] > 0 ==> event_shape(ds, t, ds.term_commit[t], ds.term_commit_quorum[t], lg))
    }

    /// The barrier record of `t`: the first commit of an own entry, a commit event whose
    /// quorum is also a quorum of the configuration the leader was elected under.
    pub open spec fn barrier_rec(ds: RaftDistributedState, t: int) -> bool {
        let b = ds.term_barrier[t];
        &&& ds.term_barrier_log.dom().contains(t)
        &&& b.term == t
        &&& 0 < b.commit <= ds.term_commit[t]
        &&& event_shape(ds, t, b.commit, b.quorum, ds.term_barrier_log[t])
        &&& (forall |w: int| #![trigger b.quorum.contains(w)] b.quorum.contains(w) ==> replicated_rec(ds, t, b.commit, w))
        &&& quorum_ok(b.quorum, ds.term_config[t], ds.term_outgoing[t])
    }

    /// [S9, eager] The eager discipline's own invariants: entry legality (term logs, and a
    /// leader's own entries), the barriers, and a leader before its barrier only refining the
    /// configuration it was elected under.
    /// [S9 §4f] The known-committed configuration entry of a server (openraft's committed
    /// membership): at or below the active entry, a configuration entry of its log, and committed
    /// by a term at or below the server's (`committed_in`). The proposal guard reads it in place of
    /// the local commit index.
    pub open spec fn conf_committed_srv_ok(ds: RaftDistributedState, s: LState) -> bool {
        &&& 0 <= s.conf_committed <= s.conf_index
        &&& s.conf_committed > 0 ==> is_conf_entry(s.log, s.conf_committed) && committed_in(ds, s.current_term, s.log, s.conf_committed)
    }

    pub open spec fn ConfCommittedOk(ds: RaftDistributedState) -> bool {
        forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers ==> conf_committed_srv_ok(ds, ds.server_states[i])
    }

    pub open spec fn EagerOk(ds: RaftDistributedState) -> bool {
        conf_eager_of(ds) ==> {
            &&& ConfCommittedOk(ds)   // [S9 §4f]
            &&& (forall |t: int| #![trigger ds.term_barrier.dom().contains(t)] ds.term_barrier.dom().contains(t) ==>
                    ds.term_log.dom().contains(t))
            &&& (forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==>
                    own_entries_ok(ds, ds.term_log[t], t)
                    && (ds.term_barrier.dom().contains(t) <==> ds.term_commit[t] > 0)
                    && (ds.term_barrier.dom().contains(t) ==> barrier_rec(ds, t)))
            &&& (forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers ==> {
                    let s = ds.server_states[i];
                    let t = s.current_term;
                    s.role is Leader && ds.term_log.dom().contains(t) ==> {
                        &&& own_entries_ok(ds, s.log, t)
                        &&& (ds.term_commit[t] == 0 ==> (forall |j: int| #![trigger is_conf_entry(s.log, j)]
                                is_conf_entry(s.log, j) && s.log[j - 1].term == t ==>
                                quorum_refines(fold_config(init_config_of(ds), s.log, j), fold_outgoing(init_config_of(ds), s.log, j),
                                    ds.term_config[t], ds.term_outgoing[t])))
                    }
                })
            &&& EagerCommitted(ds)
        }
    }

    /// [S9, eager] Every configuration entry but the last of a term log, or of a leader's log, was
    /// committed by a term at or below that term (the cluster's knowledge; an eager node's own commit
    /// index may lag it, ConfCommitted holds at commit only).
    #[verifier::opaque]
    pub open spec fn EagerCommitted(ds: RaftDistributedState) -> bool {
        &&& (forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==>
                conf_committed_by(ds, t, ds.term_log[t]))
        &&& (forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers ==> {
                let s = ds.server_states[i];
                s.role is Leader && ds.term_log.dom().contains(s.current_term) ==> conf_committed_by(ds, s.current_term, s.log)
            })
    }

    /// The eager certificate of the configuration entry `j` of term_log[t]: the step at
    /// which the leader of `t` first committed past `j` was made under `j` itself (any later
    /// configuration entry of its log would have made `j` committed already), a commit event
    /// on the term log's prefix up to the certified commit.
    pub open spec fn cert_ok_e(ds: RaftDistributedState, t: int, j: int, cert: LConfCert) -> bool {
        &&& cert.term == t
        &&& ds.term_log.dom().contains(t)
        &&& is_conf_entry(ds.term_log[t], j)
        &&& j <= cert.commit <= ds.term_commit[t]
        &&& cert.commit <= ds.term_log[t].len()
        &&& prefix_eq(ds.term_log[t], ds.commit_log, cert.commit)
        &&& cert.conf_index == j
        &&& j <= ds.commit_log.len()
        &&& cert.config == chain(ds, j)
        &&& cert.outgoing == chain_out(ds, j)
        &&& (forall |j2: int| #![trigger is_conf_entry(ds.term_log[t], j2)]
                j < j2 <= cert.commit ==> !is_conf_entry(ds.term_log[t], j2))
        &&& event_shape(ds, t, cert.commit, cert.quorum, ds.term_log[t].take(cert.commit))
        &&& ds.term_barrier.dom().contains(t)   // the term has committed an own entry
        &&& is_quorum_of(cert.quorum, cert.config, cert.outgoing)
        &&& (forall |w: int| #![trigger cert.quorum.contains(w)] cert.quorum.contains(w) ==>
                0 <= w < ds.num_servers && replicated_rec(ds, t, cert.commit, w))
    }

    // =====================================================================
    // Chain facts
    // =====================================================================

    /// The fold up to `k` reads only the first `k` entries.
    pub proof fn lemma_fold_config_prefix(cfg0: Set<int>, a: Seq<LLogEntry>, b: Seq<LLogEntry>, k: int)
        requires 0 <= k <= a.len(), 0 <= k <= b.len(), forall |i: int| 0 <= i < k ==> a[i] == b[i],
        ensures fold_config(cfg0, a, k) == fold_config(cfg0, b, k), fold_outgoing(cfg0, a, k) == fold_outgoing(cfg0, b, k),
        decreases k,
    {
        if k > 0 { lemma_fold_config_prefix(cfg0, a, b, k - 1); }
    }

    /// Without a configuration entry in (k1, k2], the chain does not move.
    /// [A10] `prefix_config` (the spec's fold, used by an installed snapshot) is
    /// the proof's fold of the whole log from the initial configuration.
    pub proof fn lemma_prefix_config_is_fold(c: LConstants, log: Seq<LLogEntry>)
        ensures
            prefix_config(c, log).0 == fold_config(c.init_config, log, log.len() as int),
            prefix_config(c, log).1 == fold_outgoing(c.init_config, log, log.len() as int),
        decreases log.len(),
    {
        if log.len() > 0 {
            let n = log.len() as int;
            let cfg0 = c.init_config;
            lemma_prefix_config_is_fold(c, log.drop_last());
            lemma_fold_config_prefix(cfg0, log.drop_last(), log, n - 1);
            let ch = log[n - 1].change;
            if ch is NoChange {
                // a command leaves the configuration as it is
                assert(!change_applies(fold_config(cfg0, log, n - 1), fold_outgoing(cfg0, log, n - 1), ch));
            }
        }
    }

    /// [A10] The last configuration entry's position: a configuration entry (or 0),
    /// with none above it.
    pub proof fn lemma_last_conf_index_facts(log: Seq<LLogEntry>)
        ensures
            0 <= last_conf_index(log) <= log.len(),
            last_conf_index(log) > 0 ==> is_conf_entry(log, last_conf_index(log)),
            forall |j: int| #![trigger is_conf_entry(log, j)] last_conf_index(log) < j <= log.len() ==> !is_conf_entry(log, j),
        decreases log.len(),
    {
        if log.len() > 0 {
            let lci = last_conf_index(log);
            lemma_last_conf_index_facts(log.drop_last());
            if log.last().change is NoChange {
                assert forall |j: int| #![trigger is_conf_entry(log, j)] lci < j <= log.len() implies !is_conf_entry(log, j) by {
                    if j < log.len() {
                        assert(log.drop_last()[j - 1] == log[j - 1]);
                        assert(!is_conf_entry(log.drop_last(), j));
                    }
                }
                if lci > 0 {
                    assert(is_conf_entry(log.drop_last(), lci));
                    assert(log.drop_last()[lci - 1] == log[lci - 1]);
                }
            }
        }
    }

    pub proof fn lemma_fold_config_flat(cfg0: Set<int>, log: Seq<LLogEntry>, k1: int, k2: int)
        requires 0 <= k1 <= k2 <= log.len(),
            forall |j: int| #![trigger is_conf_entry(log, j)] k1 < j <= k2 ==> !is_conf_entry(log, j),
        ensures fold_config(cfg0, log, k2) == fold_config(cfg0, log, k1), fold_outgoing(cfg0, log, k2) == fold_outgoing(cfg0, log, k1),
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
        ensures chain(ds_, k) == chain(ds, k), chain_out(ds_, k) == chain_out(ds, k),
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
        ensures
            fold_config(cfg0, log, k).subset_of(Set::<int>::range(0, n)),
            fold_outgoing(cfg0, log, k).subset_of(Set::<int>::range(0, n)),
        decreases k,
    {
        if k > 0 {
            lemma_fold_config_in_universe(cfg0, log, k - 1, n);
            let prev = fold_config(cfg0, log, k - 1);
            let prev_out = fold_outgoing(cfg0, log, k - 1);
            let ch = log[k - 1].change;
            assert(change_in_universe_n(ch, n));
            if change_applies(prev, prev_out, ch) {
                match ch {
                    LConfChange::NoChange => {},
                    LConfChange::AddVoter { node } => {
                        assert(fold_config(cfg0, log, k) == prev.insert(node));
                        assert(Set::<int>::range(0, n).contains(node));
                    },
                    LConfChange::RemoveVoter { node } => {
                        assert(fold_config(cfg0, log, k) == prev.remove(node));
                    },
                    LConfChange::EnterJoint { adds, removes } => {
                        assert(fold_config(cfg0, log, k) == prev.difference(removes).union(adds));
                        assert(fold_outgoing(cfg0, log, k) == prev);
                    },
                    LConfChange::LeaveJoint => {
                        assert(fold_config(cfg0, log, k) == prev);
                        assert(fold_outgoing(cfg0, log, k) =~= Set::<int>::empty());
                    },
                    LConfChange::SetConfig { incoming, outgoing } => {   // [S9]
                        assert(fold_config(cfg0, log, k) == incoming);
                        assert(fold_outgoing(cfg0, log, k) == outgoing);
                    },
                }
            } else {
                assert(fold_config(cfg0, log, k) == prev);
                assert(fold_outgoing(cfg0, log, k) == prev_out);
            }
        }
    }

    /// The certificates added by one commit step: exactly the configuration
    /// entries of `(lo, hi]`, all with `cert`; earlier keys keep their value.
    pub proof fn lemma_add_conf_certs(m: Map<int, LConfCert>, log: Seq<LLogEntry>, lo: int, hi: int, cert: LConfCert)
        requires 0 <= lo <= hi <= log.len(),
        ensures
            forall |j: int| #![trigger add_conf_certs(m, log, lo, hi, cert).dom().contains(j)]
                add_conf_certs(m, log, lo, hi, cert).dom().contains(j)
                <==> (m.dom().contains(j) || (lo < j <= hi && is_conf_entry(log, j))),
            forall |j: int| #![trigger add_conf_certs(m, log, lo, hi, cert)[j]]
                lo < j <= hi && is_conf_entry(log, j) ==> add_conf_certs(m, log, lo, hi, cert)[j] == cert,
            forall |j: int| #![trigger add_conf_certs(m, log, lo, hi, cert)[j]]
                m.dom().contains(j) && !(lo < j <= hi) ==> add_conf_certs(m, log, lo, hi, cert)[j] == m[j],
        decreases hi - lo,
    {
        if hi > lo {
            lemma_add_conf_certs(m, log, lo, hi - 1, cert);
            let m2 = add_conf_certs(m, log, lo, hi - 1, cert);
            let r = add_conf_certs(m, log, lo, hi, cert);
            if 0 < hi <= log.len() && !(log[hi - 1].change is NoChange) {
                assert(r == m2.insert(hi, cert));
                assert(is_conf_entry(log, hi));
                assert forall |j: int| #![trigger r.dom().contains(j)]
                    r.dom().contains(j) <==> (m.dom().contains(j) || (lo < j <= hi && is_conf_entry(log, j))) by {
                    assert(r.dom().contains(j) <==> (j == hi || m2.dom().contains(j)));
                    assert(m2.dom().contains(j) <==> (m.dom().contains(j) || (lo < j <= hi - 1 && is_conf_entry(log, j))));
                }
                assert forall |j: int| #![trigger r[j]] lo < j <= hi && is_conf_entry(log, j) implies r[j] == cert by {
                    if j != hi { assert(r[j] == m2[j]); assert(m2[j] == cert); }
                }
                assert forall |j: int| #![trigger r[j]] m.dom().contains(j) && !(lo < j <= hi) implies r[j] == m[j] by {
                    assert(j != hi);
                    assert(r[j] == m2[j]);
                }
            } else {
                assert(r == m2);
                assert(!is_conf_entry(log, hi));
                assert forall |j: int| #![trigger r.dom().contains(j)]
                    r.dom().contains(j) <==> (m.dom().contains(j) || (lo < j <= hi && is_conf_entry(log, j))) by {
                    assert(m2.dom().contains(j) <==> (m.dom().contains(j) || (lo < j <= hi - 1 && is_conf_entry(log, j))));
                }
            }
        }
    }

    /// The same for the (term, index)-keyed map ([S9] the entries at or above the certificate's own).
    pub proof fn lemma_add_term_conf_certs(m: Map<(int, int), LConfCert>, log: Seq<LLogEntry>, lo: int, hi: int, cert: LConfCert)
        requires 0 <= lo <= hi <= log.len(),
        ensures
            forall |t: int, j: int| #![trigger add_term_conf_certs(m, log, lo, hi, cert).dom().contains((t, j))]
                add_term_conf_certs(m, log, lo, hi, cert).dom().contains((t, j))
                <==> (m.dom().contains((t, j)) || (t == cert.term && lo < j <= hi && is_conf_entry(log, j) && j >= cert.conf_index)),
            forall |j: int| #![trigger add_term_conf_certs(m, log, lo, hi, cert)[(cert.term, j)]]
                lo < j <= hi && is_conf_entry(log, j) && j >= cert.conf_index ==> add_term_conf_certs(m, log, lo, hi, cert)[(cert.term, j)] == cert,
            forall |t: int, j: int| #![trigger add_term_conf_certs(m, log, lo, hi, cert)[(t, j)]]
                m.dom().contains((t, j)) && !(t == cert.term && lo < j <= hi) ==> add_term_conf_certs(m, log, lo, hi, cert)[(t, j)] == m[(t, j)],
        decreases hi - lo,
    {
        if hi > lo {
            lemma_add_term_conf_certs(m, log, lo, hi - 1, cert);
            let m2 = add_term_conf_certs(m, log, lo, hi - 1, cert);
            let r = add_term_conf_certs(m, log, lo, hi, cert);
            if 0 < hi <= log.len() && !(log[hi - 1].change is NoChange) && hi >= cert.conf_index {
                assert(r == m2.insert((cert.term, hi), cert));
                assert(is_conf_entry(log, hi));
                assert forall |t: int, j: int| #![trigger r.dom().contains((t, j))]
                    r.dom().contains((t, j)) <==> (m.dom().contains((t, j)) || (t == cert.term && lo < j <= hi && is_conf_entry(log, j) && j >= cert.conf_index)) by {
                    assert(r.dom().contains((t, j)) <==> ((t, j) == (cert.term, hi) || m2.dom().contains((t, j))));
                    assert(m2.dom().contains((t, j)) <==> (m.dom().contains((t, j)) || (t == cert.term && lo < j <= hi - 1 && is_conf_entry(log, j) && j >= cert.conf_index)));
                }
                assert forall |j: int| #![trigger r[(cert.term, j)]] lo < j <= hi && is_conf_entry(log, j) && j >= cert.conf_index implies r[(cert.term, j)] == cert by {
                    if j != hi { assert(r[(cert.term, j)] == m2[(cert.term, j)]); assert(m2[(cert.term, j)] == cert); }
                }
                assert forall |t: int, j: int| #![trigger r[(t, j)]] m.dom().contains((t, j)) && !(t == cert.term && lo < j <= hi) implies r[(t, j)] == m[(t, j)] by {
                    assert((t, j) != (cert.term, hi));
                    assert(r[(t, j)] == m2[(t, j)]);
                }
            } else {
                assert(r == m2);
                assert(!(is_conf_entry(log, hi) && hi >= cert.conf_index));
                assert forall |t: int, j: int| #![trigger r.dom().contains((t, j))]
                    r.dom().contains((t, j)) <==> (m.dom().contains((t, j)) || (t == cert.term && lo < j <= hi && is_conf_entry(log, j) && j >= cert.conf_index)) by {
                    assert(m2.dom().contains((t, j)) <==> (m.dom().contains((t, j)) || (t == cert.term && lo < j <= hi - 1 && is_conf_entry(log, j) && j >= cert.conf_index)));
                }
            }
        }
    }

    /// A configuration entry in (lo, hi] has a least one.
    pub proof fn lemma_least_conf_entry(log: Seq<LLogEntry>, lo: int, hi: int)
        requires
            lo < hi,
            exists |j: int| lo < j <= hi && #[trigger] is_conf_entry(log, j),
        ensures
            exists |j: int| lo < j <= hi && #[trigger] is_conf_entry(log, j)
                && (forall |j2: int| lo < j2 < j ==> !(#[trigger] is_conf_entry(log, j2))),
        decreases hi - lo,
    {
        if is_conf_entry(log, lo + 1) {
            let j = lo + 1;
            assert(lo < j <= hi && is_conf_entry(log, j)
                && (forall |j2: int| lo < j2 < j ==> !(#[trigger] is_conf_entry(log, j2))));
        } else {
            let j0 = choose |j: int| lo < j <= hi && #[trigger] is_conf_entry(log, j);
            assert(lo + 1 < j0 <= hi);
            lemma_least_conf_entry(log, lo + 1, hi);
            let j = choose |j: int| lo + 1 < j <= hi && #[trigger] is_conf_entry(log, j)
                && (forall |j2: int| lo + 1 < j2 < j ==> !(#[trigger] is_conf_entry(log, j2)));
            assert forall |j2: int| lo < j2 < j implies !(#[trigger] is_conf_entry(log, j2)) by {
                if j2 == lo + 1 {} else { assert(lo + 1 < j2 < j); }
            }
            assert(lo < j <= hi && is_conf_entry(log, j)
                && (forall |j2: int| lo < j2 < j ==> !(#[trigger] is_conf_entry(log, j2))));
        }
    }

    /// An entry of a term's log from an earlier term lies in its election log.
    pub proof fn lemma_election_log_has_entry(ds: RaftDistributedState, t: int, i: int)
        requires
            TermVotersOk(ds), TermConfigOk(ds),
            ds.term_log.dom().contains(t),
            1 <= i <= ds.term_log[t].len(),
            ds.term_log[t][i - 1].term < t,
        ensures ({
            let elog = ds.vote_log[(ds.term_leader[t], t)];
            &&& i <= elog.len()
            &&& elog[i - 1] == ds.term_log[t][i - 1]
        }),
    {
        let elog = ds.vote_log[(ds.term_leader[t], t)];
        // [S9] either discipline's record: beyond the election log only own entries
        if conf_eager_of(ds) { assert(term_config_rec_e(ds, t)); } else { assert(term_config_rec(ds, t)); }
        if i > elog.len() {
            assert(ds.term_log[t][i - 1].term == t);
        }
        assert(prefix_eq(ds.term_log[t], elog, elog.len() as int));
    }

    /// A configuration entry of commit_log within a term's commit record is a
    /// configuration entry of that term's log.
    pub proof fn lemma_conf_entry_in_term_log(ds: RaftDistributedState, t: int, j: int)
        requires
            CommitLogOk(ds),
            ds.term_log.dom().contains(t),
            is_conf_entry(ds.commit_log, j),
            j <= ds.term_commit[t],
        ensures is_conf_entry(ds.term_log[t], j),
    {
        assert(prefix_eq(ds.commit_log, ds.term_log[t], ds.term_commit[t]));
        assert(ds.commit_log[j - 1] == ds.term_log[t][j - 1]);
    }

    /// A certified configuration entry of a term is a configuration entry of
    /// commit_log: the certificate's commit lies within the term's commit
    /// record, which commit_log covers.
    pub proof fn lemma_cert_entry_committed(ds: RaftDistributedState, t: int, j: int, cert: LConfCert)
        requires cert_ok(ds, t, j, cert),
        ensures is_conf_entry(ds.commit_log, j), j <= ds.commit_log.len(),
    {
        reveal(cert_ok);
        assert(ds.commit_log[j - 1] == ds.term_log[t][j - 1]);
    }

    /// The clauses of a certificate of `j2` that the chain arguments read,
    /// for an earlier configuration entry `j1` of commit_log: both entries are
    /// in the certifying term's log within the certified commit, and the
    /// certifying leader had applied `j1` (its lag).
    pub proof fn lemma_cert_entries(ds: RaftDistributedState, t: int, j2: int, cert: LConfCert, j1: int)
        requires
            !conf_eager_of(ds),   // [S9] the at-commit certificate
            cert_ok(ds, t, j2, cert),
            is_conf_entry(ds.commit_log, j1),
            0 < j1 < j2,
        ensures
            ds.term_log.dom().contains(t),
            cert.term == t,
            is_conf_entry(ds.term_log[t], j1), is_conf_entry(ds.term_log[t], j2),
            j2 <= cert.commit <= ds.term_log[t].len(),
            cert.commit <= ds.term_commit[t],
            0 < cert.commit,
            ds.term_log[t][cert.commit - 1].term == t,
            j1 <= cert.conf_index < j2,
            cert.conf_index <= ds.commit_log.len(),
            cert.config == chain(ds, cert.conf_index),
            cert.outgoing == chain_out(ds, cert.conf_index),
            is_quorum_of(cert.quorum, cert.config, cert.outgoing),
            forall |w: int| #![trigger cert.quorum.contains(w)] cert.quorum.contains(w) ==>
                0 <= w < ds.num_servers && replicated_rec(ds, t, cert.commit, w),
    {
        reveal(cert_ok);
        assert(ds.term_log[t][j1 - 1] == ds.commit_log[j1 - 1]);
        assert(is_conf_entry(ds.term_log[t], j1));
        assert(cert.conf_index >= j1);
    }

    /// `is_conf_entry` on a log and on a prefix-equal log agree.
    pub proof fn lemma_conf_entry_prefix(a: Seq<LLogEntry>, b: Seq<LLogEntry>, n: int, j: int)
        requires prefix_eq(a, b, n), 1 <= j <= n,
        ensures is_conf_entry(a, j) == is_conf_entry(b, j),
    {
    }

    /// [A9-2] One legal step of the configuration chain: the same configuration
    /// (an entry the changer refuses), one voter added or removed from a stable
    /// configuration, an entry into joint (the old voters become the outgoing
    /// half), or a leave (the outgoing half is dropped).
    pub open spec fn phase_step(c1: Set<int>, o1: Set<int>, c2: Set<int>, o2: Set<int>) -> bool {
        ||| (c2 == c1 && o2 == o1)
        ||| (o1 =~= Set::<int>::empty() && o2 =~= Set::<int>::empty()
                && ((exists |x: int| c2 == c1.insert(x)) || (exists |x: int| c2 == c1.remove(x))))
        ||| (o1 =~= Set::<int>::empty() && o2 == c1)
        ||| (o2 =~= Set::<int>::empty() && c2 == c1)
        // [S9] a whole configuration set by `SetConfig`, legal only if its quorums meet the parent's
        ||| quorums_meet(c2, o2, c1, o1)
    }

    /// Consecutive chain points are one legal step apart.
    pub proof fn lemma_chain_step(ds: RaftDistributedState, k1: int, k2: int)
        requires
            CommitLogLegal(ds),
            0 <= k1 < k2 <= ds.commit_log.len(),
            is_conf_entry(ds.commit_log, k2),
            forall |j: int| #![trigger is_conf_entry(ds.commit_log, j)] k1 < j < k2 ==> !is_conf_entry(ds.commit_log, j),
        ensures phase_step(chain(ds, k1), chain_out(ds, k1), chain(ds, k2), chain_out(ds, k2)),
    {
        lemma_fold_config_flat(init_config_of(ds), ds.commit_log, k1, k2 - 1);
        let e = ds.commit_log[k2 - 1];
        let c1 = chain(ds, k1);
        let o1 = chain_out(ds, k1);
        assert(chain(ds, k2) == config_after(c1, o1, e.change));
        assert(chain_out(ds, k2) == outgoing_after(c1, o1, e.change));
        if change_applies(c1, o1, e.change) {
            match e.change {
                LConfChange::NoChange => { assert(false); },
                LConfChange::AddVoter { node } => { assert(chain(ds, k2) == c1.insert(node)); },
                LConfChange::RemoveVoter { node } => { assert(chain(ds, k2) == c1.remove(node)); },
                LConfChange::EnterJoint { adds, removes } => { assert(chain_out(ds, k2) == c1); },
                LConfChange::LeaveJoint => { assert(chain(ds, k2) == c1); },
                LConfChange::SetConfig { incoming, outgoing } => {   // [S9] legal: its quorums meet the parent's
                    assert(chain(ds, k2) == incoming && chain_out(ds, k2) == outgoing);
                    reveal(CommitLogLegal);
                    assert(entry_legal(init_config_of(ds), ds.commit_log, k2));
                    let p = conf_parent(ds.commit_log, k2);
                    crate::protocol::RaftOR::refinement_proof::commit_transfer_eager::lemma_conf_parent_facts(ds.commit_log, k2);
                    lemma_fold_config_flat(init_config_of(ds), ds.commit_log, p, k2 - 1);
                    assert(quorums_meet(incoming, outgoing, c1, o1));
                },
            }
        }
    }

    // =====================================================================
    // Majorities of adjacent configurations meet
    // =====================================================================

    /// [A9-2] The voters of term `t` that were members of its election
    /// configuration (either half): the quorum the election record certifies.
    pub open spec fn term_voters_q(ds: RaftDistributedState, t: int) -> Set<int> {
        ds.term_voters[t].intersect(ds.term_config[t].union(ds.term_outgoing[t]))
    }

    /// [A9-2] A set that passes the spec's quorum test, restricted to the
    /// voters, is a quorum of the configuration.
    pub proof fn lemma_quorum_of_votes(v: Set<int>, cfg: Set<int>, out: Set<int>)
        requires quorum_ok(v, cfg, out),
        ensures is_quorum_of(v.intersect(cfg.union(out)), cfg, out),
    {
        let q = v.intersect(cfg.union(out));
        assert(q.intersect(cfg) =~= v.intersect(cfg));
        assert(q.intersect(out) =~= v.intersect(out));
        assert(cfg.len() > 0) by {
            if cfg.len() == 0 {
                assert(v.intersect(cfg).subset_of(cfg));
                vstd::set_lib::lemma_len_subset(v.intersect(cfg), cfg);
            }
        }
    }

    /// [A9-2] The replicators that let a leader commit are a quorum of its
    /// configuration (they are drawn from its voters).
    pub proof fn lemma_quorum_of_replicators(s: LState, c: LConstants, idx: int)
        requires commit_quorum_ok(s, c, idx),
        ensures is_quorum_of(replicator_set(s, c, idx), s.config, s.outgoing),
    {
        let q = replicator_set(s, c, idx);
        assert(q.subset_of(voters_of(s)));
        lemma_quorum_of_votes(q, s.config, s.outgoing);
        assert(q.intersect(s.config.union(s.outgoing)) =~= q);
    }

    /// [A9-2] A quorum of a configuration `(cfg, out)`: a majority of `cfg`
    /// and, in a joint configuration, of `out` as well, drawn from the voters
    /// of both halves.
    pub open spec fn is_quorum_of(q: Set<int>, cfg: Set<int>, out: Set<int>) -> bool {
        &&& cfg.len() > 0
        &&& q.subset_of(cfg.union(out))
        &&& q.intersect(cfg).len() as int >= majority(cfg)
        &&& (out =~= Set::<int>::empty() || q.intersect(out).len() as int >= majority(out))
    }

    /// [A9-2] Quorums of configurations one legal step apart (either way)
    /// share a member: across a single-voter step the two incoming halves
    /// differ by one server; entering joint, the new quorum holds a majority
    /// of the outgoing half, which is the old configuration; leaving, the old
    /// quorum holds a majority of the incoming half, which is the new
    /// configuration.
    pub proof fn lemma_adjacent_quorums_meet(c1: Set<int>, o1: Set<int>, c2: Set<int>, o2: Set<int>, qa: Set<int>, qb: Set<int>)
        requires
            c1.finite(), o1.finite(), c2.finite(), o2.finite(),
            phase_step(c1, o1, c2, o2) || phase_step(c2, o2, c1, o1),
            is_quorum_of(qa, c1, o1), is_quorum_of(qb, c2, o2),
        ensures exists |w: int| #![auto] qa.contains(w) && qb.contains(w),
    {
        // [S9] a `SetConfig` step: the quorums meet by its legality
        if quorums_meet(c2, o2, c1, o1) {
            assert(quorum_ok(qb, c2, o2) && quorum_ok(qa, c1, o1));
            let w = choose |w: int| qb.contains(w) && qa.contains(w);
            assert(qa.contains(w) && qb.contains(w));
            return;
        }
        if quorums_meet(c1, o1, c2, o2) {
            assert(quorum_ok(qa, c1, o1) && quorum_ok(qb, c2, o2));
            let w = choose |w: int| qa.contains(w) && qb.contains(w);
            return;
        }
        let ma = qa.intersect(c1);
        let mb = qb.intersect(c2);
        assert(is_majority_of(ma, c1));
        assert(is_majority_of(mb, c2));
        if c2 == c1 && o2 == o1 {
            lemma_majorities_of_one_meet(c1, ma, mb);
        } else if o1 =~= Set::<int>::empty() && o2 =~= Set::<int>::empty()
                && ((exists |x: int| c2 == c1.insert(x)) || (exists |x: int| c2 == c1.remove(x))) {
            lemma_adjacent_majorities_meet(c1, c2, ma, mb);
        } else if o1 =~= Set::<int>::empty() && o2 == c1 {
            // entering joint from c1: qb holds a majority of the outgoing half c1
            let mb_out = qb.intersect(o2);
            assert(is_majority_of(mb_out, c1));
            lemma_majorities_of_one_meet(c1, ma, mb_out);
        } else if o2 =~= Set::<int>::empty() && c2 == c1 {
            lemma_majorities_of_one_meet(c1, ma, mb);
        } else if o2 =~= Set::<int>::empty() && o1 =~= Set::<int>::empty()
                && ((exists |x: int| c1 == c2.insert(x)) || (exists |x: int| c1 == c2.remove(x))) {
            lemma_adjacent_majorities_meet(c2, c1, mb, ma);
        } else if o2 =~= Set::<int>::empty() && o1 == c2 {
            // the reverse of entering joint: qa holds a majority of its outgoing half c2
            let ma_out = qa.intersect(o1);
            assert(is_majority_of(ma_out, c2));
            lemma_majorities_of_one_meet(c2, ma_out, mb);
        } else {
            assert(o1 =~= Set::<int>::empty() && c1 == c2);
            lemma_majorities_of_one_meet(c1, ma, mb);
        }
        let w = choose |w: int| #![auto] ma.contains(w) && mb.contains(w) || ma.contains(w) && qb.intersect(o2).contains(w) || qa.intersect(o1).contains(w) && mb.contains(w);
        assert(qa.contains(w) && qb.contains(w));
    }

    /// Two configurations that differ by at most one server: majorities of
    /// both share a member.
    pub proof fn lemma_adjacent_majorities_meet(a: Set<int>, b: Set<int>, qa: Set<int>, qb: Set<int>)
        requires
            a.finite(), b.finite(),
            b == a || (exists |x: int| b == a.insert(x)) || (exists |x: int| b == a.remove(x)),
            is_majority_of(qa, a), is_majority_of(qb, b),
        ensures exists |w: int| #![auto] qa.contains(w) && qb.contains(w),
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
        ensures exists |w: int| #![auto] qa.contains(w) && qb.contains(w),
    {
        if !(exists |w: int| #![auto] qa.contains(w) && qb.contains(w)) {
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
        ensures exists |w: int| #![auto] qa.contains(w) && qb.contains(w),
    {
        let b = a.insert(x);
        if !(exists |w: int| #![auto] qa.contains(w) && qb.contains(w)) {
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
