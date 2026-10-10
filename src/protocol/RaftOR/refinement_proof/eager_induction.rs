// [S9, RaftOR] The eager discipline's records are inductive (docs/ghost-log/spec/openraft-spec.md
// S9 §4b): the election and commit records, the certificates, the barriers, entry legality and
// a leader's refinement of its election configuration before its barrier.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::membership::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::step_kinds::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::message_invariants::*;
use crate::protocol::RaftOR::refinement_proof::log_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_commit::lemma_new_quorum_replicated_rec;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use crate::protocol::RaftOR::refinement_proof::membership_induction::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer_eager::{lemma_agree_conf, lemma_conf_parent_facts, lemma_last_config_whole};
use crate::protocol::RaftOR::refinement_proof::election_eager::{lemma_leader_event_facts, lemma_election_inv_eager_facts, lemma_election_inv_misc, lemma_ei_terms, lemma_server_conf_committed, lemma_ei_lot};
use crate::protocol::RaftOR::refinement_proof::eager_records::*;
use vstd::prelude::*;

verus! {

    /// The records grow across a step (a barrier is written once).
    pub proof fn lemma_step_grow(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st),
        ensures records_grow(ds, ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let t = s_.current_term;
        assert(ghost_step(ds, ds_, st.server_id, s, s_, st_c(ds, st), st.sent));
        assert(prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int));
        assert forall |tb: int| #![trigger ds.term_barrier.dom().contains(tb)] ds.term_barrier.dom().contains(tb) implies
            ds_.term_barrier.dom().contains(tb) && ds_.term_barrier[tb] == ds.term_barrier[tb] by {
            if leader_committed(s, s_) && !ds.term_barrier.dom().contains(t) {
                assert(tb != t);
            }
        }
    }

    // =====================================================================
    // The election records
    // =====================================================================

    pub proof fn lemma_term_config_ok_inductive_e(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            TermConfigOk(ds), ServerCommitPrefix(ds), TermVotersOk(ds), LeadersOwnTermLogs(ds),
            election_inv(ds), conf_eager_of(ds),
        ensures TermConfigOk(ds_),
    {
        lemma_step_grow(ds, ds_, st);
        assert(conf_eager_of(ds_));
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)] ds_.term_log.dom().contains(t)
            implies term_config_rec_e(ds_, t) by {
            if ds.term_log.dom().contains(t) {
                assert(term_config_rec_e(ds, t));
                lemma_term_config_rec_old_e(ds, ds_, st, t);
            } else {
                lemma_new_term_is_election(ds, ds_, st, t);
                lemma_term_config_rec_new_e(ds, ds_, st);
            }
        }
    }

    /// The election a step records.
    proof fn lemma_term_config_rec_new_e(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st), records_grow(ds, ds_),
            became_leader(st_s(ds, st), ds_.server_states[st.server_id]),
            election_inv(ds), conf_eager_of(ds),
        ensures term_config_rec_e(ds_, ds_.server_states[st.server_id].current_term),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let t = s_.current_term;
        let cfg0 = init_config_of(ds);
        lemma_election_inv_eager_facts(ds);
        assert(init_config_of(ds_) == cfg0);
        assert(ds_.term_log.dom().contains(t));
        assert(ds_.term_leader[t] == sid);
        let k = s.conf_index;
        let elog = ds_.vote_log[(sid, t)];
        assert(elog == s.log);
        assert(ds_.term_config[t] == s.config && ds_.term_conf_index[t] == k && ds_.term_voters[t] == s.votes_granted);
        assert(ds_.term_outgoing[t] == s.outgoing);
        assert(LBecomeLeader(s, s_, c, st.sent));
        assert(election_quorum_ok(s));
        lemma_quorum_config_nonempty(s.votes_granted, s.config, s.outgoing);
        assert(conf_srv_ok(cfg0, true, s));
        assert(loaded(s));
        lemma_quorum_of_votes(s.votes_granted, s.config, s.outgoing);
        // the configuration entries but the last were committed by earlier terms (EagerCommitted)
        assert(ds.server_states[sid] == s);
        lemma_server_conf_committed(ds, sid);
        assert forall |j1: int, j2: int| #![trigger is_conf_entry(s.log, j1), is_conf_entry(s.log, j2)]
            is_conf_entry(s.log, j1) && is_conf_entry(s.log, j2) && j1 < j2 implies committed_in(ds, t - 1, s.log, j1) by {
            assert(committed_in(ds, t, s.log, j1));
            if j1 > 0 {
                let tc = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
                    ds.term_log.dom().contains(tc) && tc <= t && j1 <= ds.term_commit[tc];
                assert(tc != t);
            }
        }
        lemma_conf_committed_by_grow(ds, ds_, t - 1, s.log);
        assert(ds_.term_log[t] == s.log);
    }

    /// An election record from before the step.
    proof fn lemma_term_config_rec_old_e(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st), records_grow(ds, ds_),
            ds.term_log.dom().contains(t), term_config_rec_e(ds, t), TermVotersOk(ds),
        ensures term_config_rec_e(ds_, t),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        assert(init_config_of(ds_) == init_config_of(ds));
        assert(!became_leader(s, s_) || t != s_.current_term);
        assert(ds_.term_config[t] == ds.term_config[t]);
        assert(ds_.term_conf_index[t] == ds.term_conf_index[t]);
        assert(ds_.term_outgoing[t] == ds.term_outgoing[t]);
        assert(ds_.term_voters[t] == ds.term_voters[t]);
        assert(ds_.term_leader[t] == ds.term_leader[t]);
        let l = ds.term_leader[t];
        assert(ds_.vote_log[(l, t)] == ds.vote_log[(l, t)]) by {
            assert(ds.vote_log.dom().contains((l, t)));
        }
        let elog = ds.vote_log[(l, t)];
        lemma_conf_committed_by_grow(ds, ds_, t - 1, elog);
        assert forall |i: int| #![trigger ds_.term_log[t][i]]
            elog.len() <= i < ds_.term_log[t].len() implies ds_.term_log[t][i].term == t by {
            if i < ds.term_log[t].len() {
                assert(ds_.term_log[t][i] == ds.term_log[t][i]);
            } else {
                assert(ds_.term_log[t] != ds.term_log[t]);
            }
        }
    }

    // =====================================================================
    // The commit records
    // =====================================================================

    /// A leader's commit step, on the post-state records, is a commit event.
    pub proof fn lemma_commit_step_event_e(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st), records_grow(ds, ds_),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            election_inv(ds), conf_eager_of(ds),
        ensures ({
            let s = st_s(ds, st);
            let s_ = ds_.server_states[st.server_id];
            event_shape(ds_, s_.current_term, s_.commit_index, replicators(s, st_c(ds, st), s_.commit_index), s.log)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let t = s_.current_term;
        let nci = s_.commit_index;
        let q = replicators(s, c, nci);
        let cfg0 = init_config_of(ds);
        assert(ds.server_states[sid] == s);
        lemma_leader_event_facts(ds, sid);
        lemma_election_inv_eager_facts(ds);
        assert(st.kind is AdvanceCommit && nci == st.kind->AdvanceCommit_nci);
        assert(LAdvanceCommitIndex(s, s_, c, nci, st.sent));
        lemma_quorum_of_replicators(s, c, nci);
        assert(is_quorum_of(q, s.config, s.outgoing));
        let tl_ = ds_.term_log[t];
        assert(nci <= tl_.len() <= s.log.len() && tl_ == s.log.take(tl_.len() as int) && s_.log == s.log);
        assert(prefix_eq(s.log, tl_, nci)) by {
            assert forall |k: int| #![trigger s.log[k]] 0 <= k < nci implies s.log[k] == tl_[k] by {}
        }
        assert(tl_[nci - 1] == s.log[nci - 1]);
        assert forall |w: int| #![trigger q.contains(w)] q.contains(w) implies 0 <= w < ds_.num_servers by {
            assert(voters_of(s).contains(w));
        }
        assert(init_config_of(ds_) == cfg0);
        lemma_conf_committed_by_grow(ds, ds_, t, s.log);
        lemma_entries_ok_grow(ds, ds_, s.log);
        assert forall |k: int| #![trigger s.log[k]] 0 <= k < s.log.len() && s.log[k].term < t implies {
            let tk = s.log[k].term;
            &&& ds_.term_log.dom().contains(tk)
            &&& ds_.term_log[tk].len() > k
            &&& prefix_eq(s.log, ds_.term_log[tk], k + 1)
        } by {
            let tk = s.log[k].term;
            assert(prefix_eq(s.log, ds.term_log[tk], k + 1));
            assert forall |m: int| #![trigger s.log[m]] 0 <= m < k + 1 implies s.log[m] == ds_.term_log[tk][m] by {
                assert(ds_.term_log[tk][m] == ds.term_log[tk][m]);
            }
        }
        assert(ds_.term_barrier.dom().contains(t) ==> ds_.term_barrier[t].commit <= nci) by {
            if ds.term_barrier.dom().contains(t) {
                assert(ds_.term_barrier[t] == ds.term_barrier[t]);
            }
        }
    }

    pub proof fn lemma_term_commit_config_ok_inductive_e(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            TermCommitConfigOk(ds), LeadersOwnTermLogs(ds),
            election_inv(ds), conf_eager_of(ds),
        ensures TermCommitConfigOk(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let tn = s_.current_term;
        lemma_step_grow(ds, ds_, st);
        lemma_election_inv_eager_facts(ds);
        assert(conf_eager_of(ds_));
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)] ds_.term_log.dom().contains(t)
            implies term_commit_config_rec_e(ds_, t) by {
            if (became_leader(s, s_) || leader_committed(s, s_)) && t == tn {
                lemma_term_commit_config_rec_new_e(ds, ds_, st);
            } else {
                if !ds.term_log.dom().contains(t) { lemma_new_term_is_election(ds, ds_, st, t); }
                assert(term_commit_config_rec_e(ds, t));
                lemma_term_commit_config_rec_old_e(ds, ds_, st, t);
            }
        }
    }

    /// The commit record a step writes (an election, or a commit step).
    proof fn lemma_term_commit_config_rec_new_e(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st), records_grow(ds, ds_),
            became_leader(st_s(ds, st), ds_.server_states[st.server_id])
                || leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            election_inv(ds), conf_eager_of(ds),
        ensures term_commit_config_rec_e(ds_, ds_.server_states[st.server_id].current_term),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let t = s_.current_term;
        let cfg0 = init_config_of(ds);
        lemma_election_inv_eager_facts(ds);
        assert(init_config_of(ds_) == cfg0);
        assert(ds_.term_commit_log[t] == s.log);
        assert(ds_.term_commit_conf_index[t] == s.conf_index);
        assert(conf_srv_ok(cfg0, true, s));
        assert(loaded(s)) by {
            if became_leader(s, s_) {
                assert(LBecomeLeader(s, s_, c, st.sent));
                lemma_quorum_config_nonempty(s.votes_granted, s.config, s.outgoing);
            }
        }
        lemma_last_conf_index_facts(s.log);
        lemma_last_config_whole(cfg0, s.log);
        lemma_fold_config_flat(cfg0, s.log, s.conf_index, s.log.len() as int);
        if leader_committed(s, s_) {
            lemma_commit_step_event_e(ds, ds_, st);
        }
    }

    /// A commit record the step leaves alone.
    proof fn lemma_term_commit_config_rec_old_e(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st), records_grow(ds, ds_),
            ds.term_log.dom().contains(t), term_commit_config_rec_e(ds, t), EagerOk(ds), conf_eager_of(ds),
            !((became_leader(st_s(ds, st), ds_.server_states[st.server_id])
                || leader_committed(st_s(ds, st), ds_.server_states[st.server_id]))
                && t == ds_.server_states[st.server_id].current_term),
        ensures term_commit_config_rec_e(ds_, t),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        assert(init_config_of(ds_) == init_config_of(ds));
        assert(ds_.term_commit_log[t] == ds.term_commit_log[t]);
        assert(ds_.term_commit[t] == ds.term_commit[t]);
        assert(ds_.term_commit_quorum[t] == ds.term_commit_quorum[t]);
        if ds.term_commit[t] > 0 {
            assert(ds.term_barrier.dom().contains(t));
            lemma_event_shape_grow(ds, ds_, t, ds.term_commit[t], ds.term_commit_quorum[t], ds.term_commit_log[t]);
        }
    }

    // =====================================================================
    // Certificates
    // =====================================================================

    /// A commit event's log cut at its commit, when its last configuration entry lies at or
    /// below the commit, is the same commit event.
    pub proof fn lemma_event_take(ds: RaftDistributedState, t: int, n: int, q: Set<int>, lg: Seq<LLogEntry>)
        requires event_shape(ds, t, n, q, lg), last_conf_index(lg) <= n,
        ensures event_shape(ds, t, n, q, lg.take(n)),
    {
        let lt = lg.take(n);
        let cfg0 = init_config_of(ds);
        let k = last_conf_index(lg);
        lemma_last_conf_index_facts(lg);
        assert forall |j: int| #![trigger is_conf_entry(lg, j)] k < j <= n implies !is_conf_entry(lg, j) by {}
        lemma_last_conf_index_take(lg, k, n);
        assert(prefix_eq(lt, lg, n)) by {
            assert forall |i: int| #![trigger lt[i]] 0 <= i < n implies lt[i] == lg[i] by {}
        }
        lemma_agree_conf(cfg0, lt, lg, k);
        assert forall |i: int| #![trigger lt[i]] 0 <= i < n implies lt[i] == ds.term_log[t][i] by {
            assert(lt[i] == lg[i]);
        }
        assert forall |j1: int, j2: int| #![trigger is_conf_entry(lt, j1), is_conf_entry(lt, j2)]
            is_conf_entry(lt, j1) && is_conf_entry(lt, j2) && j1 < j2 implies committed_in(ds, t, lt, j1) by {
            assert(lt[j1 - 1] == lg[j1 - 1] && lt[j2 - 1] == lg[j2 - 1]);
            assert(is_conf_entry(lg, j1) && is_conf_entry(lg, j2));
            assert(committed_in(ds, t, lg, j1));
            assert forall |i: int| #![trigger lt[i]] 0 <= i < j1 implies lt[i] == ds.commit_log[i] by {
                assert(lt[i] == lg[i]);
            }
        }
        assert forall |a: int, b: int| #![trigger lt[a], lt[b]] 0 <= a <= b < lt.len() implies lt[a].term <= lt[b].term by {
            assert(lt[a] == lg[a] && lt[b] == lg[b]);
        }
        assert forall |i: int| #![trigger lt[i]] 0 <= i < lt.len() && lt[i].term < t implies {
            let ti = lt[i].term;
            &&& ds.term_log.dom().contains(ti)
            &&& ds.term_log[ti].len() > i
            &&& prefix_eq(lt, ds.term_log[ti], i + 1)
        } by {
            assert(lt[i] == lg[i]);
            let ti = lg[i].term;
            assert(prefix_eq(lg, ds.term_log[ti], i + 1));
            assert forall |m: int| #![trigger lt[m]] 0 <= m < i + 1 implies lt[m] == ds.term_log[ti][m] by {
                assert(lt[m] == lg[m]);
            }
        }
        assert forall |j: int| #![trigger is_conf_entry(lt, j)] is_conf_entry(lt, j) implies entry_ok(ds, lt, j) by {
            assert(lt[j - 1] == lg[j - 1]);
            assert(is_conf_entry(lg, j));
            assert(entry_ok(ds, lg, j));
            assert(prefix_eq(lt, lg, j)) by {
                assert forall |i: int| #![trigger lt[i]] 0 <= i < j implies lt[i] == lg[i] by {}
            }
            lemma_agree_conf(cfg0, lt, lg, j);
            lemma_conf_parent_facts(lt, j);
            lemma_agree_conf(cfg0, lt, lg, conf_parent(lt, j));
        }
        assert forall |i: int| #![trigger lt[i]] 0 <= i < lt.len() implies change_in_universe_n(lt[i].change, ds.num_servers) by {
            assert(lt[i] == lg[i]);
        }
        assert forall |i: int| #![trigger lt[i]] 0 <= i < lt.len() implies lt[i].term <= t by {
            assert(lt[i] == lg[i]);
        }
    }

    /// An eager certificate persists.
    pub proof fn lemma_cert_ok_e_persists(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int, j: int, cert: LConfCert)
        requires step_facts(ds, ds_, st), cert_ok_e(ds, t, j, cert),
        ensures cert_ok_e(ds_, t, j, cert),
    {
        lemma_step_grow(ds, ds_, st);
        let tl = ds.term_log[t];
        let tl_ = ds_.term_log[t];
        assert(init_config_of(ds_) == init_config_of(ds));
        assert(prefix_eq(tl_, tl, tl.len() as int));
        assert(ds_.term_commit[t] >= ds.term_commit[t]);
        assert(tl_[j - 1] == tl[j - 1]);
        assert(tl_.take(cert.commit) =~= tl.take(cert.commit));
        lemma_event_shape_grow(ds, ds_, t, cert.commit, cert.quorum, tl.take(cert.commit));
        lemma_chain_stable(ds, ds_, j);
        assert forall |k: int| #![trigger tl_[k]] 0 <= k < cert.commit implies tl_[k] == ds_.commit_log[k] by {
            assert(tl_[k] == tl[k]);
            assert(ds_.commit_log[k] == ds.commit_log[k]);
        }
        assert forall |j2: int| #![trigger is_conf_entry(tl_, j2)] j < j2 <= cert.commit implies !is_conf_entry(tl_, j2) by {
            assert(tl_[j2 - 1] == tl[j2 - 1]);
            assert(!is_conf_entry(tl, j2));
        }
        assert forall |w: int| #![trigger cert.quorum.contains(w)] cert.quorum.contains(w)
            implies 0 <= w < ds_.num_servers && replicated_rec(ds_, t, cert.commit, w) by {
            lemma_replicated_persists(ds, ds_, st, t, cert.commit, w);
        }
    }

    /// The leader's last configuration entry is the one its commit step first passes.
    proof fn lemma_new_cert_last_entry(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            step_facts(ds, ds_, st),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            election_inv(ds), conf_eager_of(ds),
            st_s(ds, st).commit_index < j <= ds_.server_states[st.server_id].commit_index,
            is_conf_entry(ds_.server_states[st.server_id].log, j),
            j >= st_s(ds, st).conf_index || j > ds.commit_log.len(),
        ensures last_conf_index(st_s(ds, st).log) == j, st_s(ds, st).conf_index == j,
            ds_.server_states[st.server_id].log == st_s(ds, st).log,
    {
        let s = st_s(ds, st);
        let sid = st.server_id;
        assert(ds.server_states[sid] == s);
        lemma_leader_event_facts(ds, sid);
        lemma_election_inv_eager_facts(ds);
        assert(ds_.server_states[sid].log == s.log);
        lemma_last_conf_index_facts(s.log);
        let lk = last_conf_index(s.log);
        if lk > j {
            // an earlier entry was committed by the cluster (EagerCommitted), so lies within commit_log
            assert(is_conf_entry(s.log, lk));
            assert(committed_in(ds, s.current_term, s.log, j));
        }
    }

    /// [S9] A configuration entry below the leader's own one that its commit step passes was
    /// committed by an earlier term already (EagerCommitted), which certified it.
    #[verifier::spinoff_prover]
    pub proof fn lemma_eager_old_certified(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            election_inv(ds), conf_eager_of(ds), TermConfCertsOk(ds),
            st_s(ds, st).commit_index < j < st_s(ds, st).conf_index,
            is_conf_entry(st_s(ds, st).log, j),
        ensures cert_before(ds_, ds_.server_states[st.server_id].current_term, j),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let tn = s_.current_term;
        assert(ds.server_states[sid] == s);
        lemma_election_inv_misc(ds);
        lemma_election_inv_eager_facts(ds);
        lemma_commit_step_facts(ds, ds_, st);
        lemma_old_committed_by_earlier(ds, sid, j);
        let tc = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
            ds.term_log.dom().contains(tc) && tc < tn && j <= ds.term_commit[tc] && is_conf_entry(ds.commit_log, j);
        assert(cert_before(ds, tc, j));
        reveal(cert_before);
        let t2 = choose |t2: int| #![trigger ds.term_conf_certs.dom().contains((t2, j))]
            t2 <= tc && ds.term_conf_certs.dom().contains((t2, j));
        lemma_add_term_conf_certs(ds.term_conf_certs, s_.log, s.commit_index, s_.commit_index, step_cert(ds, ds_, st));
        assert(ds_.term_conf_certs.dom().contains((t2, j)));
    }

    /// [S9] A leader's configuration entry below its active one and above its commit index was
    /// committed by an earlier term.
    #[verifier::spinoff_prover]
    proof fn lemma_old_committed_by_earlier(ds: RaftDistributedState, i: int, j: int)
        requires
            election_inv(ds), conf_eager_of(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Leader,
            ds.server_states[i].commit_index < j < ds.server_states[i].conf_index,
            is_conf_entry(ds.server_states[i].log, j),
        ensures exists |tc: int| #![trigger ds.term_log.dom().contains(tc)]
            ds.term_log.dom().contains(tc) && tc < ds.server_states[i].current_term && j <= ds.term_commit[tc]
            && is_conf_entry(ds.commit_log, j),
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        lemma_election_inv_eager_facts(ds);
        lemma_ei_lot(ds);
        assert(conf_srv_ok(init_config_of(ds), true, s));
        assert(ds.term_log.dom().contains(t));
        reveal(EagerCommitted);
        assert(conf_committed_by(ds, t, s.log));
        lemma_last_conf_index_facts(s.log);
        assert(is_conf_entry(s.log, s.conf_index));
        assert(committed_in(ds, t, s.log, j));
        let tc = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
            ds.term_log.dom().contains(tc) && tc <= t && j <= ds.term_commit[tc];
        // the term's own record is the leader's commit index, below `j`
        assert(ds.term_commit[t] <= s.commit_index) by {
            lemma_leader_event_facts(ds, i);
        }
        assert(tc != t);
        assert(is_conf_entry(ds.commit_log, j)) by { assert(ds.commit_log[j - 1] == s.log[j - 1]); }
    }

    /// A leader's commit step: its term log after the step is the published prefix past the
    /// commit, its commit record is the commit, and its term has a barrier.
    proof fn lemma_commit_term_log_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
        ensures ({
            let s = st_s(ds, st);
            let s_ = ds_.server_states[st.server_id];
            let tn = s_.current_term;
            let nci = s_.commit_index;
            let tl_ = ds_.term_log[tn];
            &&& st.kind is AdvanceCommit && nci == st.kind->AdvanceCommit_nci
            &&& s_.log == s.log
            &&& nci <= tl_.len() <= s.log.len()
            &&& tl_ == s.log.take(tl_.len() as int)
            &&& ds_.term_commit[tn] == nci
            &&& ds_.term_barrier.dom().contains(tn)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let tn = s_.current_term;
        let tl_ = ds_.term_log[tn];
        assert(st.kind is AdvanceCommit);
        assert(s_.log == s.log);
        assert(s_.commit_index <= tl_.len() <= s.log.len() && tl_ == s.log.take(tl_.len() as int));
        if ds.term_barrier.dom().contains(tn) { assert(ds_.term_barrier[tn] == ds.term_barrier[tn]); }
    }

    /// The configuration facts of a new eager certificate: the leader's configuration entry is
    /// `j`, the chain point `j`, and the term log holds no configuration entry past it up to the
    /// commit.
    proof fn lemma_new_cert_core_e(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            election_inv(ds), conf_eager_of(ds), CommitLogOk(ds_),
            st_s(ds, st).commit_index < j <= ds_.server_states[st.server_id].commit_index,
            is_conf_entry(ds_.server_states[st.server_id].log, j),
            j >= st_s(ds, st).conf_index || j > ds.commit_log.len(),
        ensures ({
            let s = st_s(ds, st);
            let s_ = ds_.server_states[st.server_id];
            let tn = s_.current_term;
            let nci = s_.commit_index;
            let tl_ = ds_.term_log[tn];
            &&& st.kind is AdvanceCommit && nci == st.kind->AdvanceCommit_nci
            &&& s_.log == s.log
            &&& last_conf_index(s.log) == j && s.conf_index == j
            &&& nci <= tl_.len() <= s.log.len()
            &&& tl_.take(nci) =~= s.log.take(nci)
            &&& is_conf_entry(tl_, j)
            &&& ds_.term_commit[tn] == nci
            &&& prefix_eq(tl_, ds_.commit_log, nci)
            &&& j <= ds_.commit_log.len()
            &&& s.config == chain(ds_, j) && s.outgoing == chain_out(ds_, j)
            &&& (forall |j2: int| #![trigger is_conf_entry(tl_, j2)] j < j2 <= nci ==> !is_conf_entry(tl_, j2))
            &&& ds_.term_barrier.dom().contains(tn)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let tn = s_.current_term;
        let nci = s_.commit_index;
        lemma_new_cert_last_entry(ds, ds_, st, j);
        lemma_commit_term_log_facts(ds, ds_, st);
        lemma_new_cert_chain(ds, ds_, st, j);
    }

    /// The chain point of a new eager certificate.
    proof fn lemma_new_cert_chain(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            election_inv(ds), conf_eager_of(ds), CommitLogOk(ds_),
            init_config_of(ds_) == init_config_of(ds),
            0 <= st.server_id < ds.num_servers,
            ds.server_states[st.server_id].role is Leader,
            last_conf_index(ds.server_states[st.server_id].log) == j,
            ds.server_states[st.server_id].conf_index == j,
            1 <= j <= ds_.server_states[st.server_id].commit_index,
            ({
                let s = ds.server_states[st.server_id];
                let tn = s.current_term;
                let nci = ds_.server_states[st.server_id].commit_index;
                let tl_ = ds_.term_log[tn];
                &&& ds_.term_log.dom().contains(tn)
                &&& nci <= tl_.len() <= s.log.len()
                &&& tl_ == s.log.take(tl_.len() as int)
                &&& ds_.term_commit[tn] == nci
            }),
        ensures ({
            let s = ds.server_states[st.server_id];
            let tn = s.current_term;
            let nci = ds_.server_states[st.server_id].commit_index;
            let tl_ = ds_.term_log[tn];
            &&& tl_.take(nci) =~= s.log.take(nci)
            &&& is_conf_entry(tl_, j)
            &&& prefix_eq(tl_, ds_.commit_log, nci)
            &&& j <= ds_.commit_log.len()
            &&& s.config == chain(ds_, j) && s.outgoing == chain_out(ds_, j)
            &&& (forall |j2: int| #![trigger is_conf_entry(tl_, j2)] j < j2 <= nci ==> !is_conf_entry(tl_, j2))
        }),
    {
        let s = ds.server_states[st.server_id];
        let tn = s.current_term;
        let nci = ds_.server_states[st.server_id].commit_index;
        let tl_ = ds_.term_log[tn];
        let cfg0 = init_config_of(ds);
        lemma_election_inv_eager_facts(ds);
        assert(conf_srv_ok(cfg0, true, s));
        assert(loaded(s));
        assert(s.config == fold_config(cfg0, s.log, j) && s.outgoing == fold_outgoing(cfg0, s.log, j));
        lemma_last_conf_index_facts(s.log);
        assert(is_conf_entry(s.log, j));
        assert(tl_[j - 1] == s.log[j - 1]);
        assert(prefix_eq(ds_.commit_log, tl_, nci));
        assert(prefix_eq(ds_.commit_log, s.log, j)) by {
            assert forall |k: int| #![trigger ds_.commit_log[k]] 0 <= k < j implies ds_.commit_log[k] == s.log[k] by {
                assert(ds_.commit_log[k] == tl_[k]);
            }
        }
        lemma_agree_conf(cfg0, ds_.commit_log, s.log, j);
        assert forall |j2: int| #![trigger is_conf_entry(tl_, j2)] j < j2 <= nci implies !is_conf_entry(tl_, j2) by {
            assert(tl_[j2 - 1] == s.log[j2 - 1]);
            assert(!is_conf_entry(s.log, j2));
        }
        assert(tl_.take(nci) =~= s.log.take(nci));
    }

    /// The eager certificate a leader's commit step writes: the step first passing `j` is made
    /// under `j` itself.
    pub proof fn lemma_new_cert_ok_e(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            election_inv(ds), conf_eager_of(ds), CommitLogOk(ds_), TermLogsWellFormed(ds_),
            st_s(ds, st).commit_index < j <= ds_.server_states[st.server_id].commit_index,
            is_conf_entry(ds_.server_states[st.server_id].log, j),
            j >= st_s(ds, st).conf_index || j > ds.commit_log.len(),
        ensures cert_ok_e(ds_, ds_.server_states[st.server_id].current_term, j, step_cert(ds, ds_, st)),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let tn = s_.current_term;
        let nci = s_.commit_index;
        let q = replicators(s, c, nci);
        lemma_step_grow(ds, ds_, st);
        lemma_commit_step_event_e(ds, ds_, st);
        lemma_new_cert_core_e(ds, ds_, st, j);
        lemma_event_take(ds_, tn, nci, q, s.log);
        lemma_quorum_of_replicators(s, c, nci);
        assert(LAdvanceCommitIndex(s, s_, c, nci, st.sent));
        assert forall |w: int| #![trigger q.contains(w)] q.contains(w)
            implies 0 <= w < ds_.num_servers && replicated_rec(ds_, tn, nci, w) by {
            lemma_new_quorum_replicated_rec(ds, ds_, st, w);
        }
    }

    // =====================================================================
    // EagerOk: entry legality, barriers, refinement before the barrier
    // =====================================================================

    /// A leader that has committed an entry of its own term has a commit record.
    pub proof fn lemma_own_commit_recorded(ds: RaftDistributedState, i: int)
        requires
            election_inv(ds), 0 <= i < ds.num_servers, ds.server_states[i].role is Leader,
            committed_at_current_term_of(ds.server_states[i]),
        ensures ds.term_commit[ds.server_states[i].current_term] >= ds.server_states[i].commit_index > 0,
    {
        lemma_election_inv_misc(ds);
        let s = ds.server_states[i];
        let t = s.current_term;
        let c = s.commit_index;
        let tc = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
            ds.term_log.dom().contains(tc) && tc <= s.current_term && c <= ds.term_commit[tc];
        assert(s.log[c - 1] == ds.commit_log[c - 1]);
        assert(prefix_eq(ds.commit_log, ds.term_log[tc], ds.term_commit[tc]));
        assert(ds.term_log[tc][c - 1] == ds.commit_log[c - 1]);
        assert(ds.term_log[tc][c - 1].term <= tc);
        assert(tc == t);
    }

    /// A leader's configuration, when its entry is not of its own term, is the configuration it
    /// was elected under (its log beyond the election log holds only its own entries).
    proof fn lemma_leader_config_elected(ds: RaftDistributedState, i: int)
        requires
            election_inv(ds), conf_eager_of(ds),
            0 <= i < ds.num_servers, ds.server_states[i].role is Leader,
            ({
                let s = ds.server_states[i];
                let k = last_conf_index(s.log);
                !(k > 0 && s.log[k - 1].term == s.current_term)
            }),
        ensures ({
            let s = ds.server_states[i];
            let t = s.current_term;
            s.config == ds.term_config[t] && s.outgoing == ds.term_outgoing[t]
        }),
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let cfg0 = init_config_of(ds);
        lemma_ei_terms(ds);
        assert(conf_srv_ok(cfg0, true, s));
        assert(loaded(s));
        let k = last_conf_index(s.log);
        lemma_last_conf_index_facts(s.log);
        assert(ds.term_log.dom().contains(t));
        assert(term_config_rec_e(ds, t));
        let elog = ds.vote_log[(ds.term_leader[t], t)];
        let e = elog.len() as int;
        let tl = ds.term_log[t];
        assert(ds.term_leader[t] == i);
        assert(prefix_eq(tl, elog, e));
        assert(prefix_eq(s.log, tl, tl.len() as int));
        assert(k <= e) by {
            if k > e {
                if k - 1 < tl.len() { assert(tl[k - 1].term == t); assert(s.log[k - 1] == tl[k - 1]); }
                else { assert(s.log[k - 1].term == t); }
            }
        }
        assert(elog =~= s.log.take(e)) by {
            assert forall |m: int| #![trigger elog[m]] 0 <= m < e implies elog[m] == s.log[m] by {
                assert(tl[m] == elog[m]);
                assert(s.log[m] == tl[m]);
            }
        }
        assert forall |j: int| #![trigger is_conf_entry(s.log, j)] k < j <= e implies !is_conf_entry(s.log, j) by {}
        lemma_last_conf_index_take(s.log, k, e);
        assert(prefix_eq(elog, s.log, k)) by {
            assert forall |m: int| #![trigger elog[m]] 0 <= m < k implies elog[m] == s.log[m] by {}
        }
        lemma_agree_conf(cfg0, elog, s.log, k);
    }

    /// Before its barrier, a leader's configuration refines the one it was elected under.
    pub proof fn lemma_leader_config_refines(ds: RaftDistributedState, i: int)
        requires
            election_inv(ds), conf_eager_of(ds),
            0 <= i < ds.num_servers, ds.server_states[i].role is Leader,
            ds.term_commit[ds.server_states[i].current_term] == 0,
        ensures ({
            let s = ds.server_states[i];
            let t = s.current_term;
            quorum_refines(s.config, s.outgoing, ds.term_config[t], ds.term_outgoing[t])
        }),
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        let cfg0 = init_config_of(ds);
        let k = last_conf_index(s.log);
        if k > 0 && s.log[k - 1].term == t {
            lemma_election_inv_eager_facts(ds);
            lemma_election_inv_misc(ds);
            assert(conf_srv_ok(cfg0, true, s));
            assert(loaded(s));
            lemma_last_conf_index_facts(s.log);
            assert(is_conf_entry(s.log, k));
            assert(ds.term_log.dom().contains(t));
        } else {
            lemma_leader_config_elected(ds, i);
        }
    }

    /// The stepping server, a leader after the step: its own entries are legal, and before its
    /// barrier they refine its election configuration.
    proof fn lemma_eager_stepping_leader(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st), records_grow(ds, ds_),
            election_inv(ds), conf_eager_of(ds),
            ds_.server_states[st.server_id].role is Leader,
            ds_.term_log.dom().contains(ds_.server_states[st.server_id].current_term),
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            let t = s_.current_term;
            &&& own_entries_ok(ds_, s_.log, t)
            &&& (ds_.term_commit[t] == 0 ==> (forall |j: int| #![trigger is_conf_entry(s_.log, j)]
                    is_conf_entry(s_.log, j) && s_.log[j - 1].term == t ==>
                    quorum_refines(fold_config(init_config_of(ds_), s_.log, j), fold_outgoing(init_config_of(ds_), s_.log, j),
                        ds_.term_config[t], ds_.term_outgoing[t])))
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let t = s_.current_term;
        let cfg0 = init_config_of(ds);
        assert(init_config_of(ds_) == cfg0);
        lemma_election_inv_misc(ds);
        lemma_election_inv_eager_facts(ds);
        lemma_leader_frame(ds, ds_, st);
        if became_leader(s, s_) {
            // a candidate's log holds no entry of its term
            assert(s.role is Candidate && s_.log == s.log);
            assert(last_term(s.log) < t);
            assert forall |j: int| #![trigger is_conf_entry(s_.log, j)] is_conf_entry(s_.log, j) implies s_.log[j - 1].term != t by {
                assert(ds.server_states[sid].log[j - 1].term <= ds.server_states[sid].log[s.log.len() - 1].term);
            }
            return;
        }
        assert(s.role is Leader && s.current_term == t);
        assert(ds.server_states[sid] == s);
        lemma_leader_event_facts(ds, sid);
        assert(ds.term_log.dom().contains(t));
        lemma_own_entries_ok_grow(ds, ds_, s.log, t);
        assert(ds_.term_config[t] == ds.term_config[t] && ds_.term_outgoing[t] == ds.term_outgoing[t]);
        // a prefix of s.log keeps the legality and the refinement of its entries
        let n = s.log.len() as int;
        assert forall |j: int| #![trigger is_conf_entry(s_.log, j)]
            is_conf_entry(s_.log, j) && j <= n && j <= s_.log.len() && prefix_eq(s_.log, s.log, j) implies
            is_conf_entry(s.log, j) && s_.log[j - 1] == s.log[j - 1]
            && fold_config(cfg0, s_.log, j) == fold_config(cfg0, s.log, j)
            && fold_outgoing(cfg0, s_.log, j) == fold_outgoing(cfg0, s.log, j) by {
            lemma_agree_conf(cfg0, s_.log, s.log, j);
        }
        if st.kind is ProposeConfChange {
            let ch = st.kind->ProposeConfChange_change;
            assert(LProposeConfChange(s, s_, c, ch, st.sent));
            lemma_eager_propose_entry(ds, ds_, st);
        } else if st.kind is Restart {
            lemma_eager_prefix_entries(ds, ds_, st);
        } else {
            lemma_eager_prefix_entries(ds, ds_, st);
        }
    }

    /// The leader's log after the step is a prefix of its log before, or that log with a
    /// command pushed: its own entries keep their legality and refinement.
    proof fn lemma_eager_prefix_entries(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), records_grow(ds, ds_),
            election_inv(ds), conf_eager_of(ds),
            st_s(ds, st).role is Leader,
            ds_.server_states[st.server_id].role is Leader,
            ds_.server_states[st.server_id].current_term == st_s(ds, st).current_term,
            !(st.kind is ProposeConfChange),
            ds_.term_config[st_s(ds, st).current_term] == ds.term_config[st_s(ds, st).current_term],
            ds_.term_outgoing[st_s(ds, st).current_term] == ds.term_outgoing[st_s(ds, st).current_term],
            ds_.term_commit[st_s(ds, st).current_term] >= ds.term_commit[st_s(ds, st).current_term],
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            let t = s_.current_term;
            &&& own_entries_ok(ds_, s_.log, t)
            &&& (ds_.term_commit[t] == 0 ==> (forall |j: int| #![trigger is_conf_entry(s_.log, j)]
                    is_conf_entry(s_.log, j) && s_.log[j - 1].term == t ==>
                    quorum_refines(fold_config(init_config_of(ds_), s_.log, j), fold_outgoing(init_config_of(ds_), s_.log, j),
                        ds_.term_config[t], ds_.term_outgoing[t])))
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let t = s.current_term;
        let cfg0 = init_config_of(ds);
        assert(init_config_of(ds_) == cfg0);
        assert(ds.server_states[sid] == s);
        lemma_leader_event_facts(ds, sid);
        lemma_election_inv_eager_facts(ds);
        lemma_leader_frame(ds, ds_, st);
        lemma_own_entries_ok_grow(ds, ds_, s.log, t);
        // every configuration entry of the new log is one of the old log, with the same prefix
        assert forall |j: int| #![trigger is_conf_entry(s_.log, j)] is_conf_entry(s_.log, j) implies
            j <= s.log.len() && prefix_eq(s_.log, s.log, j) && is_conf_entry(s.log, j) by {
            if st.kind is ClientRequest && s_.log != s.log {
                assert(s_.log.len() == s.log.len() + 1);
                if j == s_.log.len() { assert(s_.log[j - 1].change is NoChange); }
            }
            assert forall |k: int| #![trigger s_.log[k]] 0 <= k < j implies s_.log[k] == s.log[k] by {}
        }
        assert forall |j: int| #![trigger is_conf_entry(s_.log, j)] is_conf_entry(s_.log, j) && s_.log[j - 1].term == t
            implies entry_ok(ds_, s_.log, j) by {
            assert(entry_ok(ds_, s.log, j));
            lemma_agree_conf(cfg0, s_.log, s.log, j);
            lemma_conf_parent_facts(s_.log, j);
            lemma_agree_conf(cfg0, s_.log, s.log, conf_parent(s_.log, j));
        }
        if ds_.term_commit[t] == 0 {
            assert forall |j: int| #![trigger is_conf_entry(s_.log, j)] is_conf_entry(s_.log, j) && s_.log[j - 1].term == t
                implies quorum_refines(fold_config(cfg0, s_.log, j), fold_outgoing(cfg0, s_.log, j), ds_.term_config[t], ds_.term_outgoing[t]) by {
                lemma_agree_conf(cfg0, s_.log, s.log, j);
            }
        }
    }

    /// A proposed configuration entry is legal: it refines its parent, or its term's barrier,
    /// the commit of an own entry, came before it.
    proof fn lemma_eager_propose_entry(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), records_grow(ds, ds_),
            election_inv(ds), conf_eager_of(ds),
            st.kind is ProposeConfChange,
            st_s(ds, st).role is Leader,
            ds_.term_config[st_s(ds, st).current_term] == ds.term_config[st_s(ds, st).current_term],
            ds_.term_outgoing[st_s(ds, st).current_term] == ds.term_outgoing[st_s(ds, st).current_term],
            ds_.term_commit[st_s(ds, st).current_term] == ds.term_commit[st_s(ds, st).current_term],
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            let t = s_.current_term;
            &&& own_entries_ok(ds_, s_.log, t)
            &&& (ds_.term_commit[t] == 0 ==> (forall |j: int| #![trigger is_conf_entry(s_.log, j)]
                    is_conf_entry(s_.log, j) && s_.log[j - 1].term == t ==>
                    quorum_refines(fold_config(init_config_of(ds_), s_.log, j), fold_outgoing(init_config_of(ds_), s_.log, j),
                        ds_.term_config[t], ds_.term_outgoing[t])))
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let t = s.current_term;
        let ch = st.kind->ProposeConfChange_change;
        let cfg0 = init_config_of(ds);
        let n = s.log.len() as int;
        assert(init_config_of(ds_) == cfg0);
        assert(ds.server_states[sid] == s);
        assert(LProposeConfChange(s, s_, c, ch, st.sent));
        assert(c.conf_eager);
        lemma_leader_event_facts(ds, sid);
        lemma_election_inv_eager_facts(ds);
        lemma_own_entries_ok_grow(ds, ds_, s.log, t);
        assert(s_.log == s.log.push(LLogEntry { term: s.current_term, value: 0int, change: ch }));
        assert(s_.current_term == t);
        // the new entry: its parent is the active entry, the last of the old log
        lemma_last_conf_index_facts(s.log);
        assert(s_.log.take(n) =~= s.log);
        assert(conf_parent(s_.log, n + 1) == s.conf_index);
        lemma_fold_config_flat(cfg0, s.log, s.conf_index, n);
        assert forall |k: int| 0 <= k < n implies s_.log[k] == s.log[k] by {}
        lemma_fold_config_prefix(cfg0, s_.log, s.log, n);
        lemma_fold_config_prefix(cfg0, s_.log, s.log, s.conf_index);
        assert(fold_config(cfg0, s_.log, s.conf_index) == s.config && fold_outgoing(cfg0, s_.log, s.conf_index) == s.outgoing);
        assert(s_.log[n].change == ch);
        assert(fold_config(cfg0, s_.log, n + 1) == config_after(s.config, s.outgoing, ch));
        assert(fold_outgoing(cfg0, s_.log, n + 1) == outgoing_after(s.config, s.outgoing, ch));
        let refines = quorum_refines(config_after(s.config, s.outgoing, ch), outgoing_after(s.config, s.outgoing, ch), s.config, s.outgoing);
        if !refines {
            assert(committed_at_current_term_of(s));
            lemma_own_commit_recorded(ds, sid);
            assert(ds.term_barrier.dom().contains(t));
            assert(barrier_rec(ds, t));
            assert(ds_.term_barrier[t] == ds.term_barrier[t]);
        }
        assert(entry_ok(ds_, s_.log, n + 1));
        // the old entries keep theirs
        assert forall |j: int| #![trigger is_conf_entry(s_.log, j)] is_conf_entry(s_.log, j) && s_.log[j - 1].term == t
            implies entry_ok(ds_, s_.log, j) by {
            if j <= n {
                assert(s_.log[j - 1] == s.log[j - 1]);
                assert(is_conf_entry(s.log, j));
                assert(entry_ok(ds_, s.log, j));
                assert(prefix_eq(s_.log, s.log, j)) by {
                    assert forall |k: int| #![trigger s_.log[k]] 0 <= k < j implies s_.log[k] == s.log[k] by {}
                }
                lemma_agree_conf(cfg0, s_.log, s.log, j);
                lemma_conf_parent_facts(s_.log, j);
                lemma_agree_conf(cfg0, s_.log, s.log, conf_parent(s_.log, j));
            }
        }
        if ds_.term_commit[t] == 0 {
            // before the barrier: the new entry refines the active configuration, which refines the
            // election configuration
            assert(!committed_at_current_term_of(s)) by {
                if committed_at_current_term_of(s) { lemma_own_commit_recorded(ds, sid); }
            }
            lemma_leader_config_refines(ds, sid);
            assert forall |j: int| #![trigger is_conf_entry(s_.log, j)] is_conf_entry(s_.log, j) && s_.log[j - 1].term == t
                implies quorum_refines(fold_config(cfg0, s_.log, j), fold_outgoing(cfg0, s_.log, j), ds_.term_config[t], ds_.term_outgoing[t]) by {
                if j <= n {
                    assert(s_.log[j - 1] == s.log[j - 1]);
                    assert(is_conf_entry(s.log, j));
                    assert(prefix_eq(s_.log, s.log, j)) by {
                        assert forall |k: int| #![trigger s_.log[k]] 0 <= k < j implies s_.log[k] == s.log[k] by {}
                    }
                    lemma_agree_conf(cfg0, s_.log, s.log, j);
                } else {
                    assert(j == n + 1);
                    assert forall |q: Set<int>| #[trigger] quorum_ok(q, fold_config(cfg0, s_.log, j), fold_outgoing(cfg0, s_.log, j))
                        implies quorum_ok(q, ds_.term_config[t], ds_.term_outgoing[t]) by {
                        assert(quorum_ok(q, s.config, s.outgoing));
                    }
                }
            }
        }
    }

    /// EagerOk is inductive.
    pub proof fn lemma_eager_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            election_inv(ds), CommitLogOk(ds_), TermLogsWellFormed(ds_),
            LogInvariants(ds), ServerCommitPrefix(ds_), ConfIndexOk(ds_),   // [S9 §4f] the known-committed entry
        ensures EagerOk(ds_),
    {
        if !conf_eager_of(ds) {
            assert(!conf_eager_of(ds_));
            return;
        }
        lemma_step_grow(ds, ds_, st);
        lemma_election_inv_eager_facts(ds);
        assert(conf_eager_of(ds_));
        lemma_eager_leaders(ds, ds_, st);
        lemma_eager_committed_inductive(ds, ds_, st);   // [S9] the cluster's committed parents
        crate::protocol::RaftOR::refinement_proof::conf_committed_induction::lemma_conf_committed_ok_inductive(ds, ds_, st);   // [S9 §4f]
        assert forall |t: int| #![trigger ds_.term_barrier.dom().contains(t)] ds_.term_barrier.dom().contains(t) implies
            ds_.term_log.dom().contains(t) by {
            if ds.term_barrier.dom().contains(t) { assert(ds.term_log.dom().contains(t)); }
        }
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)] ds_.term_log.dom().contains(t) implies
            own_entries_ok(ds_, ds_.term_log[t], t)
            && (ds_.term_barrier.dom().contains(t) <==> ds_.term_commit[t] > 0)
            && (ds_.term_barrier.dom().contains(t) ==> barrier_rec(ds_, t)) by {
            lemma_eager_term_log(ds, ds_, st, t);
            lemma_eager_barrier(ds, ds_, st, t);
        }
    }

    // ---- EagerCommitted --------------------------------------------------

    /// A prefix keeps the committed parents.
    pub proof fn lemma_cc_take(ds: RaftDistributedState, t: int, lg: Seq<LLogEntry>, m: int)
        requires conf_committed_by(ds, t, lg), 0 <= m <= lg.len(),
        ensures conf_committed_by(ds, t, lg.take(m)),
    {
        let lt = lg.take(m);
        assert forall |j1: int, j2: int| #![trigger is_conf_entry(lt, j1), is_conf_entry(lt, j2)]
            is_conf_entry(lt, j1) && is_conf_entry(lt, j2) && j1 < j2 implies committed_in(ds, t, lt, j1) by {
            assert(lt[j1 - 1] == lg[j1 - 1] && lt[j2 - 1] == lg[j2 - 1]);
            assert(is_conf_entry(lg, j1) && is_conf_entry(lg, j2));
            assert(committed_in(ds, t, lg, j1));
            assert forall |k: int| #![trigger lt[k]] 0 <= k < j1 implies lt[k] == ds.commit_log[k] by { assert(lt[k] == lg[k]); }
        }
    }

    /// The stepping leader's log after the step.
    proof fn lemma_eager_committed_stepping(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), records_grow(ds, ds_),
            election_inv(ds), conf_eager_of(ds),
            ds_.server_states[st.server_id].role is Leader,
        ensures conf_committed_by(ds_, ds_.server_states[st.server_id].current_term, ds_.server_states[st.server_id].log),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let t = s_.current_term;
        lemma_leader_frame(ds, ds_, st);
        assert(ds.server_states[sid] == s);
        if became_leader(s, s_) {
            lemma_server_conf_committed(ds, sid);
            lemma_conf_committed_by_grow(ds, ds_, t, s.log);
        } else {
            lemma_eager_committed_leader_step(ds, ds_, st);
            lemma_conf_committed_by_grow(ds, ds_, t, s_.log);
        }
    }

    /// A leader's step: its log as it was, with a command, or with a proposed entry whose parent,
    /// the active one, is committed.
    proof fn lemma_eager_committed_leader_step(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            election_inv(ds), conf_eager_of(ds),
            st_s(ds, st).role is Leader,
            ds_.server_states[st.server_id].role is Leader,
            !became_leader(st_s(ds, st), ds_.server_states[st.server_id]),
        ensures conf_committed_by(ds, st_s(ds, st).current_term, ds_.server_states[st.server_id].log),
    {
        let s = st_s(ds, st);
        let sid = st.server_id;
        let t = s.current_term;
        lemma_leader_frame(ds, ds_, st);
        assert(ds.server_states[sid] == s);
        lemma_election_inv_eager_facts(ds);
        lemma_ei_lot(ds);
        assert(ds.term_log.dom().contains(t));
        reveal(EagerCommitted);
        assert(conf_committed_by(ds, t, s.log));
        if st.kind is ProposeConfChange {
            lemma_eager_committed_propose(ds, ds_, st);
        } else {
            lemma_eager_committed_keep(ds, ds_, st);
        }
    }

    /// `committed_in` reads only the first `j` entries.
    pub proof fn lemma_committed_in_prefix(ds: RaftDistributedState, t: int, a: Seq<LLogEntry>, b: Seq<LLogEntry>, j: int)
        requires committed_in(ds, t, a, j), prefix_eq(b, a, j),
        ensures committed_in(ds, t, b, j),
    {
        assert forall |k: int| #![trigger b[k]] 0 <= k < j implies b[k] == ds.commit_log[k] by { assert(b[k] == a[k]); }
    }

    /// The log as it was, a prefix of it (a resume), or with a command pushed.
    #[verifier::spinoff_prover]
    proof fn lemma_eager_committed_keep(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            !(st.kind is ProposeConfChange),
            st_s(ds, st).role is Leader,
            ds_.server_states[st.server_id].role is Leader,
            !became_leader(st_s(ds, st), ds_.server_states[st.server_id]),
            conf_committed_by(ds, st_s(ds, st).current_term, st_s(ds, st).log),
        ensures conf_committed_by(ds, st_s(ds, st).current_term, ds_.server_states[st.server_id].log),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let t = s.current_term;
        lemma_leader_frame(ds, ds_, st);
        if st.kind is Restart {
            lemma_cc_take(ds, t, s.log, s.durable_len);
            return;
        }
        let n = s.log.len() as int;
        assert(s_.log == s.log || (st.kind is ClientRequest && s_.log.len() == n + 1 && s_.log[n].change is NoChange));
        assert forall |j1: int, j2: int| #![trigger is_conf_entry(s_.log, j1), is_conf_entry(s_.log, j2)]
            is_conf_entry(s_.log, j1) && is_conf_entry(s_.log, j2) && j1 < j2 implies committed_in(ds, t, s_.log, j1) by {
            assert(j2 <= n);
            assert(s_.log[j1 - 1] == s.log[j1 - 1] && s_.log[j2 - 1] == s.log[j2 - 1]);
            assert(is_conf_entry(s.log, j1) && is_conf_entry(s.log, j2));
            assert(prefix_eq(s_.log, s.log, j1)) by {
                assert forall |k: int| #![trigger s_.log[k]] 0 <= k < j1 implies s_.log[k] == s.log[k] by {}
            }
            lemma_committed_in_prefix(ds, t, s.log, s_.log, j1);
        }
    }

    /// A leader whose active entry is committed: every configuration entry of its log is.
    #[verifier::spinoff_prover]
    proof fn lemma_all_conf_committed(ds: RaftDistributedState, i: int)
        requires
            conf_eager_of(ds), ConfIndexOk(ds), ServerCommitPrefix(ds),
            0 <= i < ds.num_servers,
            ds.server_states[i].role is Leader,
            ds.server_states[i].conf_index <= ds.server_states[i].commit_index,
            conf_committed_by(ds, ds.server_states[i].current_term, ds.server_states[i].log),
        ensures forall |j1: int| #![trigger is_conf_entry(ds.server_states[i].log, j1)]
            is_conf_entry(ds.server_states[i].log, j1) ==> committed_in(ds, ds.server_states[i].current_term, ds.server_states[i].log, j1),
    {
        let s = ds.server_states[i];
        let t = s.current_term;
        assert(conf_srv_ok(init_config_of(ds), true, s));
        lemma_last_conf_index_facts(s.log);
        assert(prefix_eq(s.log, ds.commit_log, s.commit_index));
        assert forall |j1: int| #![trigger is_conf_entry(s.log, j1)] is_conf_entry(s.log, j1) implies committed_in(ds, t, s.log, j1) by {
            if j1 < s.conf_index {
                assert(is_conf_entry(s.log, s.conf_index));
            } else {
                assert(j1 <= s.conf_index);
                if s.commit_index > 0 {
                    let tc = choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
                        ds.term_log.dom().contains(tc) && tc <= s.current_term && s.commit_index <= ds.term_commit[tc];
                    assert(j1 <= ds.term_commit[tc]);
                }
            }
        }
    }

    /// A proposed entry: its parent, the active one, is committed.
    #[verifier::spinoff_prover]
    proof fn lemma_eager_committed_propose(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            election_inv(ds), conf_eager_of(ds),
            st.kind is ProposeConfChange,
            st_s(ds, st).role is Leader,
            ds.server_states[st.server_id] == st_s(ds, st),
            conf_committed_by(ds, st_s(ds, st).current_term, st_s(ds, st).log),
        ensures conf_committed_by(ds, st_s(ds, st).current_term, ds_.server_states[st.server_id].log),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let t = s.current_term;
        let ch = st.kind->ProposeConfChange_change;
        assert(LProposeConfChange(s, s_, c, ch, st.sent));
        lemma_election_inv_eager_facts(ds);
        let n = s.log.len() as int;
        assert(s_.log == s.log.push(LLogEntry { term: s.current_term, value: 0int, change: ch }));
        // [S9 §4f] the active entry is committed: within the commit index, or the known-committed one
        assert(conf_srv_ok(init_config_of(ds), true, s));
        lemma_last_conf_index_facts(s.log);
        assert(s.conf_index > 0 ==> committed_in(ds, t, s.log, s.conf_index)) by {
            if s.conf_index > 0 {
                if s.conf_index <= s.commit_index {
                    crate::protocol::RaftOR::refinement_proof::conf_committed_induction::lemma_committed_within_commit(ds, st.server_id, s.conf_index);
                } else {
                    assert(s.conf_committed == s.conf_index);
                    assert(conf_committed_srv_ok(ds, s));
                }
            }
        }
        assert forall |j1: int, j2: int| #![trigger is_conf_entry(s_.log, j1), is_conf_entry(s_.log, j2)]
            is_conf_entry(s_.log, j1) && is_conf_entry(s_.log, j2) && j1 < j2 implies committed_in(ds, t, s_.log, j1) by {
            assert(s_.log[j1 - 1] == s.log[j1 - 1]);
            assert(is_conf_entry(s.log, j1));
            if j2 <= n { assert(is_conf_entry(s.log, j2)); }
            else if j1 < s.conf_index { assert(is_conf_entry(s.log, s.conf_index)); }
            else { assert(j1 == s.conf_index); }
            assert(committed_in(ds, t, s.log, j1));
            assert(prefix_eq(s_.log, s.log, j1)) by {
                assert forall |k: int| #![trigger s_.log[k]] 0 <= k < j1 implies s_.log[k] == s.log[k] by {}
            }
            lemma_committed_in_prefix(ds, t, s.log, s_.log, j1);
        }
    }

    /// EagerCommitted is inductive.
    proof fn lemma_eager_committed_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st), records_grow(ds, ds_),
            election_inv(ds), conf_eager_of(ds),
        ensures EagerCommitted(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        lemma_election_inv_misc(ds);
        lemma_election_inv_eager_facts(ds);
        reveal(EagerCommitted);
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies {
            let si = ds_.server_states[i];
            si.role is Leader && ds_.term_log.dom().contains(si.current_term) ==> conf_committed_by(ds_, si.current_term, si.log)
        } by {
            let si = ds_.server_states[i];
            if si.role is Leader && ds_.term_log.dom().contains(si.current_term) {
                if i == sid {
                    lemma_eager_committed_stepping(ds, ds_, st);
                } else {
                    assert(si == ds.server_states[i]);
                    assert(ds.term_log.dom().contains(si.current_term));
                    lemma_conf_committed_by_grow(ds, ds_, si.current_term, si.log);
                }
            }
        }
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)] ds_.term_log.dom().contains(t) implies
            conf_committed_by(ds_, t, ds_.term_log[t]) by {
            let tl_ = ds_.term_log[t];
            if !ds.term_log.dom().contains(t) {
                // a new election: the candidate's log
                lemma_new_term_is_election(ds, ds_, st, t);
                assert(tl_ == s.log);
                assert(ds.server_states[sid] == s && s.role is Candidate) by { lemma_leader_frame(ds, ds_, st); }
                lemma_server_conf_committed(ds, sid);
                lemma_conf_committed_by_grow(ds, ds_, t, s.log);
            } else if tl_ == ds.term_log[t] {
                lemma_conf_committed_by_grow(ds, ds_, t, tl_);
            } else if s_.role is Leader && t == s_.current_term && tl_ == s_.log.take(tl_.len() as int) && tl_.len() <= s_.log.len() {
                // the published prefix of the leader's log
                lemma_eager_committed_stepping(ds, ds_, st);
                lemma_cc_take(ds_, t, s_.log, tl_.len() as int);
            } else {
                // the leaving leader's whole log
                assert(!(s_.role is Leader) && tl_ == s.log);
                assert(s.role is Leader && s.current_term == t);
                assert(ds.server_states[sid] == s);
                lemma_conf_committed_by_grow(ds, ds_, t, s.log);
            }
        }
    }

    /// The leaders after the step.
    proof fn lemma_eager_leaders(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st), records_grow(ds, ds_),
            election_inv(ds), conf_eager_of(ds), EagerOk(ds),
        ensures forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers ==> {
            let s = ds_.server_states[i];
            let t = s.current_term;
            s.role is Leader && ds_.term_log.dom().contains(t) ==> {
                &&& own_entries_ok(ds_, s.log, t)
                &&& (ds_.term_commit[t] == 0 ==> (forall |j: int| #![trigger is_conf_entry(s.log, j)]
                        is_conf_entry(s.log, j) && s.log[j - 1].term == t ==>
                        quorum_refines(fold_config(init_config_of(ds_), s.log, j), fold_outgoing(init_config_of(ds_), s.log, j),
                            ds_.term_config[t], ds_.term_outgoing[t])))
            }
        },
    {
        let sid = st.server_id;
        lemma_election_inv_misc(ds);
        assert(init_config_of(ds_) == init_config_of(ds));
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies {
            let s = ds_.server_states[i];
            let t = s.current_term;
            s.role is Leader && ds_.term_log.dom().contains(t) ==> {
                &&& own_entries_ok(ds_, s.log, t)
                &&& (ds_.term_commit[t] == 0 ==> (forall |j: int| #![trigger is_conf_entry(s.log, j)]
                        is_conf_entry(s.log, j) && s.log[j - 1].term == t ==>
                        quorum_refines(fold_config(init_config_of(ds_), s.log, j), fold_outgoing(init_config_of(ds_), s.log, j),
                            ds_.term_config[t], ds_.term_outgoing[t])))
            }
        } by {
            let s = ds_.server_states[i];
            let t = s.current_term;
            if s.role is Leader && ds_.term_log.dom().contains(t) {
                if i == sid {
                    lemma_eager_stepping_leader(ds, ds_, st);
                } else {
                    assert(s == ds.server_states[i]);
                    assert(ds.term_log.dom().contains(t));
                    lemma_own_entries_ok_grow(ds, ds_, s.log, t);
                    // another leader's term: the step writes no record of it
                    assert(ds.term_leader[t] == i);
                    let s0 = st_s(ds, st);
                    let s1 = ds_.server_states[sid];
                    assert(!(became_leader(s0, s1) && s1.current_term == t));
                    assert(!(leader_committed(s0, s1) && s1.current_term == t)) by {
                        if leader_committed(s0, s1) && s1.current_term == t { assert(ds.term_leader[t] == sid); }
                    }
                    assert(ds_.term_config[t] == ds.term_config[t] && ds_.term_outgoing[t] == ds.term_outgoing[t]);
                    assert(ds_.term_commit[t] == ds.term_commit[t]);
                }
            }
        }
    }

    /// A term log after the step: its own entries are legal.
    proof fn lemma_eager_term_log(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st), records_grow(ds, ds_),
            election_inv(ds), conf_eager_of(ds), EagerOk(ds),
            ds_.term_log.dom().contains(t),
            forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers ==> {
                let s = ds_.server_states[i];
                s.role is Leader && ds_.term_log.dom().contains(s.current_term) ==> own_entries_ok(ds_, s.log, s.current_term)
            },
        ensures own_entries_ok(ds_, ds_.term_log[t], t),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let cfg0 = init_config_of(ds);
        assert(init_config_of(ds_) == cfg0);
        lemma_election_inv_misc(ds);
        let tl_ = ds_.term_log[t];
        if !ds.term_log.dom().contains(t) {
            // a new election: the candidate's log, with no entry of its term
            lemma_new_term_is_election(ds, ds_, st, t);
            assert(tl_ == s.log);
            assert(last_term(s.log) < t);
            assert forall |j: int| #![trigger is_conf_entry(tl_, j)] is_conf_entry(tl_, j) implies tl_[j - 1].term != t by {
                assert(ds.server_states[sid].log[j - 1].term <= ds.server_states[sid].log[s.log.len() - 1].term);
            }
        } else if tl_ == ds.term_log[t] {
            lemma_own_entries_ok_grow(ds, ds_, ds.term_log[t], t);
        } else if s_.role is Leader && t == s_.current_term && tl_ == s_.log.take(tl_.len() as int) && tl_.len() <= s_.log.len() {
            // the published prefix of the leader's log
            assert(own_entries_ok(ds_, s_.log, t));
            lemma_own_entries_take(ds_, s_.log, t, tl_.len() as int);
        } else {
            // the leaving leader's whole log
            assert(!(s_.role is Leader) && tl_ == s.log);
            assert(s.role is Leader && s.current_term == t);
            assert(ds.server_states[sid] == s);
            assert(own_entries_ok(ds, s.log, t));
            lemma_own_entries_ok_grow(ds, ds_, s.log, t);
        }
    }

    /// A prefix of a log keeps its own entries' legality.
    pub proof fn lemma_own_entries_take(ds: RaftDistributedState, lg: Seq<LLogEntry>, t: int, m: int)
        requires own_entries_ok(ds, lg, t), 0 <= m <= lg.len(),
        ensures own_entries_ok(ds, lg.take(m), t),
    {
        let lt = lg.take(m);
        let cfg0 = init_config_of(ds);
        assert forall |j: int| #![trigger is_conf_entry(lt, j)] is_conf_entry(lt, j) && lt[j - 1].term == t implies entry_ok(ds, lt, j) by {
            assert(lt[j - 1] == lg[j - 1]);
            assert(is_conf_entry(lg, j));
            assert(entry_ok(ds, lg, j));
            assert(prefix_eq(lt, lg, j)) by {
                assert forall |i: int| #![trigger lt[i]] 0 <= i < j implies lt[i] == lg[i] by {}
            }
            lemma_agree_conf(cfg0, lt, lg, j);
            lemma_conf_parent_facts(lt, j);
            lemma_agree_conf(cfg0, lt, lg, conf_parent(lt, j));
        }
    }

    /// A term's barrier after the step.
    proof fn lemma_eager_barrier(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st), records_grow(ds, ds_),
            election_inv(ds), conf_eager_of(ds), EagerOk(ds), CommitLogOk(ds_),
            ds_.term_log.dom().contains(t),
        ensures
            ds_.term_barrier.dom().contains(t) <==> ds_.term_commit[t] > 0,
            ds_.term_barrier.dom().contains(t) ==> barrier_rec(ds_, t),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let tn = s_.current_term;
        assert(init_config_of(ds_) == init_config_of(ds));
        lemma_election_inv_misc(ds);
        assert(0 <= s.commit_index) by { assert(ds.server_states[sid] == s); }
        if !ds.term_log.dom().contains(t) {
            lemma_new_term_is_election(ds, ds_, st, t);
            assert(ds_.term_commit[t] == 0);
            assert(!ds.term_barrier.dom().contains(t));
            assert(!leader_committed(s, s_));
            assert(ds_.term_barrier == ds.term_barrier);
            return;
        }
        if leader_committed(s, s_) && t == tn {
            assert(ds_.term_commit[t] == s_.commit_index && s_.commit_index > 0);
            if ds.term_barrier.dom().contains(t) {
                lemma_barrier_persists(ds, ds_, st, t);
            } else {
                lemma_new_barrier(ds, ds_, st);
            }
        } else {
            assert(ds_.term_commit[t] == ds.term_commit[t]);
            assert(ds_.term_barrier.dom().contains(t) == ds.term_barrier.dom().contains(t));
            if ds.term_barrier.dom().contains(t) {
                lemma_barrier_persists(ds, ds_, st, t);
            }
        }
    }

    /// A barrier persists.
    proof fn lemma_barrier_persists(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st), records_grow(ds, ds_),
            conf_eager_of(ds), EagerOk(ds),
            ds.term_log.dom().contains(t), ds.term_barrier.dom().contains(t),
        ensures barrier_rec(ds_, t),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        assert(barrier_rec(ds, t));
        let b = ds.term_barrier[t];
        assert(ds_.term_barrier[t] == b);
        assert(ds_.term_barrier_log[t] == ds.term_barrier_log[t]);
        lemma_event_shape_grow(ds, ds_, t, b.commit, b.quorum, ds.term_barrier_log[t]);
        assert forall |w: int| #![trigger b.quorum.contains(w)] b.quorum.contains(w) implies replicated_rec(ds_, t, b.commit, w) by {
            lemma_replicated_persists(ds, ds_, st, t, b.commit, w);
        }
        assert(!(became_leader(s, s_) && s_.current_term == t));
        assert(ds_.term_config[t] == ds.term_config[t] && ds_.term_outgoing[t] == ds.term_outgoing[t]);
    }

    /// The barrier a step writes: the leader's first commit of an own entry, made under a
    /// configuration that refines its election configuration.
    proof fn lemma_new_barrier(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st), records_grow(ds, ds_),
            election_inv(ds), conf_eager_of(ds), EagerOk(ds),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            !ds.term_barrier.dom().contains(ds_.server_states[st.server_id].current_term),
        ensures barrier_rec(ds_, ds_.server_states[st.server_id].current_term),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let t = s_.current_term;
        let nci = s_.commit_index;
        let q = replicators(s, c, nci);
        assert(ds.server_states[sid] == s);
        assert(ds.term_log.dom().contains(t));
        lemma_election_inv_misc(ds);
        assert(0 <= ds.term_commit[t]);
        assert(ds.term_barrier.dom().contains(t) <==> ds.term_commit[t] > 0);
        assert(ds.term_commit[t] == 0);
        assert(ds_.term_barrier[t] == step_cert(ds, ds_, st));
        assert(ds_.term_barrier_log[t] == s.log);
        lemma_commit_step_event_e(ds, ds_, st);
        assert(st.kind is AdvanceCommit && nci == st.kind->AdvanceCommit_nci);
        assert(LAdvanceCommitIndex(s, s_, c, nci, st.sent));
        lemma_quorum_of_replicators(s, c, nci);
        assert forall |w: int| #![trigger q.contains(w)] q.contains(w) implies replicated_rec(ds_, t, nci, w) by {
            lemma_new_quorum_replicated_rec(ds, ds_, st, w);
        }
        // the quorum is one of the election configuration
        lemma_leader_config_refines(ds, sid);
        assert(quorum_ok(q, s.config, s.outgoing));
        assert(ds_.term_config[t] == ds.term_config[t] && ds_.term_outgoing[t] == ds.term_outgoing[t]);
        assert(quorum_ok(q, ds_.term_config[t], ds_.term_outgoing[t]));
    }

} // verus!
