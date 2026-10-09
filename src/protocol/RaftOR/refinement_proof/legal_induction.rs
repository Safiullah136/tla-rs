//! [S9, RaftOR] LegalOk is inductive (both disciplines): a configuration entry passed its
//! leader's proposal guard against its parent, and keeps that on every log it is copied to
//! (the legality of entry `j` reads the first `j` entries only). Design:
//! docs/ghost-log/spec/openraft-spec.md S9.
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::membership::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::step_kinds::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::log_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use crate::protocol::RaftOR::refinement_proof::membership_induction::lemma_new_term_is_election;
use crate::protocol::RaftOR::refinement_proof::commit_transfer_eager::{lemma_agree_conf, lemma_conf_parent_facts};
use crate::protocol::RaftOR::refinement_proof::election_eager::{lemma_election_inv_eager_facts, lemma_election_inv_misc};
use vstd::prelude::*;

verus! {

    /// Entry `j` is legal on a log that agrees with a legal one up to `j`.
    pub proof fn lemma_legal_agree(cfg0: Set<int>, a: Seq<LLogEntry>, b: Seq<LLogEntry>, j: int)
        requires prefix_eq(a, b, j), is_conf_entry(b, j), entry_legal(cfg0, b, j),
        ensures is_conf_entry(a, j), entry_legal(cfg0, a, j),
    {
        assert(a[j - 1] == b[j - 1]);
        lemma_agree_conf(cfg0, a, b, j);
        lemma_conf_parent_facts(a, j);
        lemma_agree_conf(cfg0, a, b, conf_parent(a, j));
    }

    /// A prefix of a log keeps its own entries' legality.
    pub proof fn lemma_legal_take(cfg0: Set<int>, lg: Seq<LLogEntry>, t: int, m: int)
        requires own_entries_legal(cfg0, lg, t), 0 <= m <= lg.len(),
        ensures own_entries_legal(cfg0, lg.take(m), t),
    {
        let lt = lg.take(m);
        assert forall |j: int| #![trigger is_conf_entry(lt, j)] is_conf_entry(lt, j) && lt[j - 1].term == t implies entry_legal(cfg0, lt, j) by {
            assert(lt[j - 1] == lg[j - 1]);
            assert(is_conf_entry(lg, j));
            assert(prefix_eq(lt, lg, j)) by {
                assert forall |i: int| #![trigger lt[i]] 0 <= i < j implies lt[i] == lg[i] by {}
            }
            lemma_legal_agree(cfg0, lt, lg, j);
        }
    }

    /// A log from leaders inherits the term logs' legality.
    pub proof fn lemma_legal_from_leaders(ds: RaftDistributedState, log: Seq<LLogEntry>)
        requires TermLogsLegal(ds), log_from_leaders(ds, log),
        ensures entries_legal(init_config_of(ds), log),
    {
        reveal(TermLogsLegal);
        let cfg0 = init_config_of(ds);
        assert forall |j: int| #![trigger is_conf_entry(log, j)] is_conf_entry(log, j) implies entry_legal(cfg0, log, j) by {
            let tau = log[j - 1].term;
            let tl = ds.term_log[tau];
            assert(ds.term_log.dom().contains(tau) && prefix_eq(log, tl, j));
            assert(tl[j - 1] == log[j - 1]);
            assert(is_conf_entry(tl, j) && tl[j - 1].term == tau);
            assert(own_entries_legal(cfg0, tl, tau));
            lemma_legal_agree(cfg0, log, tl, j);
        }
    }

    /// The leader's active entry is the last configuration entry of its log when every
    /// configuration entry of the log has been applied.
    proof fn lemma_applied_is_last(s: LState)
        requires
            confs_applied(s),
            0 <= s.conf_index <= s.log.len(),
            s.conf_index > 0 ==> is_conf_entry(s.log, s.conf_index),
        ensures s.conf_index == last_conf_index(s.log),
    {
        let lci = last_conf_index(s.log);
        lemma_last_conf_index_facts(s.log);
        if lci > s.conf_index {
            assert(conf_entry_at(s, lci));
        } else if lci < s.conf_index {
            assert(is_conf_entry(s.log, s.conf_index));
        }
    }

    /// The stepping server, a leader after the step: its own entries are legal.
    proof fn lemma_legal_stepping_leader(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), election_inv(ds), LegalOk(ds),
            init_config_of(ds_) == init_config_of(ds),
            ds_.server_states[st.server_id].role is Leader,
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            own_entries_legal(init_config_of(ds), s_.log, s_.current_term)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let t = s_.current_term;
        lemma_election_inv_misc(ds);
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
        assert(ds.term_log.dom().contains(t));
        reveal(LeadersLegal);
        assert(own_entries_legal(init_config_of(ds), s.log, t));
        if st.kind is ProposeConfChange {
            lemma_legal_propose(ds, ds_, st);
        } else {
            lemma_legal_keep(ds, ds_, st);
        }
    }

    /// A proposed entry passed the guard against the active configuration, which (every
    /// configuration entry of the leader's log applied) is its parent's.
    #[verifier::spinoff_prover]
    proof fn lemma_legal_propose(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), election_inv(ds),
            st.kind is ProposeConfChange,
            st_s(ds, st).role is Leader,
            ds.server_states[st.server_id] == st_s(ds, st),
            own_entries_legal(init_config_of(ds), st_s(ds, st).log, st_s(ds, st).current_term),
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            own_entries_legal(init_config_of(ds), s_.log, st_s(ds, st).current_term)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let t = s.current_term;
        let cfg0 = init_config_of(ds);
        let ch = st.kind->ProposeConfChange_change;
        let n = s.log.len() as int;
        lemma_election_inv_eager_facts(ds);
        assert(LProposeConfChange(s, s_, c, ch, st.sent));
        assert(s_.log == s.log.push(LLogEntry { term: s.current_term, value: 0int, change: ch }));
        assert(conf_srv_ok(cfg0, conf_eager_of(ds), s));
        assert(loaded(s));
        lemma_applied_is_last(s);
        assert(s_.log.take(n) =~= s.log);
        assert(conf_parent(s_.log, n + 1) == s.conf_index);
        assert forall |k: int| 0 <= k < n implies s_.log[k] == s.log[k] by {}
        lemma_fold_config_prefix(cfg0, s_.log, s.log, s.conf_index);
        assert(s_.log[n].change == ch);
        assert(entry_legal(cfg0, s_.log, n + 1));
        assert forall |j: int| #![trigger is_conf_entry(s_.log, j)] is_conf_entry(s_.log, j) && s_.log[j - 1].term == t
            implies entry_legal(cfg0, s_.log, j) by {
            if j <= n {
                assert(s_.log[j - 1] == s.log[j - 1]);
                assert(is_conf_entry(s.log, j));
                assert(prefix_eq(s_.log, s.log, j)) by {
                    assert forall |k: int| #![trigger s_.log[k]] 0 <= k < j implies s_.log[k] == s.log[k] by {}
                }
                lemma_legal_agree(cfg0, s_.log, s.log, j);
            }
        }
    }

    /// Any other step of a leader leaves its log as it was or pushes a command.
    #[verifier::spinoff_prover]
    proof fn lemma_legal_keep(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            !(st.kind is ProposeConfChange),
            st_s(ds, st).role is Leader,
            ds_.server_states[st.server_id].role is Leader,
            !became_leader(st_s(ds, st), ds_.server_states[st.server_id]),
            own_entries_legal(init_config_of(ds), st_s(ds, st).log, st_s(ds, st).current_term),
        ensures ({
            let s_ = ds_.server_states[st.server_id];
            own_entries_legal(init_config_of(ds), s_.log, st_s(ds, st).current_term)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let t = s.current_term;
        let cfg0 = init_config_of(ds);
        let n = s.log.len() as int;
        lemma_leader_frame(ds, ds_, st);
        assert forall |j: int| #![trigger is_conf_entry(s_.log, j)] is_conf_entry(s_.log, j) && s_.log[j - 1].term == t
            implies entry_legal(cfg0, s_.log, j) by {
            if st.kind is ClientRequest && s_.log != s.log {
                assert(s_.log.len() == s.log.len() + 1);
                if j == s_.log.len() { assert(s_.log[j - 1].change is NoChange); }
            }
            assert(j <= n);
            assert(s_.log[j - 1] == s.log[j - 1]);
            assert(is_conf_entry(s.log, j));
            assert(prefix_eq(s_.log, s.log, j)) by {
                assert forall |k: int| #![trigger s_.log[k]] 0 <= k < j implies s_.log[k] == s.log[k] by {}
            }
            lemma_legal_agree(cfg0, s_.log, s.log, j);
        }
    }

    /// The leaders after the step.
    proof fn lemma_legal_leaders(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), election_inv(ds), LegalOk(ds),
            init_config_of(ds_) == init_config_of(ds),
        ensures LeadersLegal(ds_),
    {
        reveal(LeadersLegal);
        let sid = st.server_id;
        lemma_election_inv_misc(ds);
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies {
            let s = ds_.server_states[i];
            s.role is Leader && ds_.term_log.dom().contains(s.current_term) ==>
                own_entries_legal(init_config_of(ds_), s.log, s.current_term)
        } by {
            let s = ds_.server_states[i];
            if s.role is Leader && ds_.term_log.dom().contains(s.current_term) {
                if i == sid {
                    lemma_legal_stepping_leader(ds, ds_, st);
                } else {
                    assert(s == ds.server_states[i]);
                    assert(ds.term_log.dom().contains(s.current_term));
                }
            }
        }
    }

    /// A term log after the step: its own entries are legal.
    proof fn lemma_legal_term_log(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st), election_inv(ds), LegalOk(ds), LeadersLegal(ds_),
            init_config_of(ds_) == init_config_of(ds),
            ds_.term_log.dom().contains(t),
        ensures own_entries_legal(init_config_of(ds), ds_.term_log[t], t),
    {
        reveal(TermLogsLegal);
        reveal(LeadersLegal);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let cfg0 = init_config_of(ds);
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
        } else if s_.role is Leader && t == s_.current_term && tl_ == s_.log.take(tl_.len() as int) && tl_.len() <= s_.log.len() {
            // the published prefix of the leader's log
            assert(own_entries_legal(cfg0, s_.log, t));
            lemma_legal_take(cfg0, s_.log, t, tl_.len() as int);
        } else {
            // the leaving leader's whole log
            assert(!(s_.role is Leader) && tl_ == s.log);
            assert(s.role is Leader && s.current_term == t);
            assert(ds.server_states[sid] == s);
        }
    }

    /// LegalOk is inductive.
    pub proof fn lemma_legal_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), election_inv(ds), LegalOk(ds), CommitLogOk(ds_),
            ds_.server_constants == ds.server_constants,
        ensures LegalOk(ds_),
    {
        assert(init_config_of(ds_) == init_config_of(ds));
        lemma_legal_leaders(ds, ds_, st);
        reveal(TermLogsLegal);
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)] ds_.term_log.dom().contains(t) implies
            own_entries_legal(init_config_of(ds_), ds_.term_log[t], t) by {
            lemma_legal_term_log(ds, ds_, st, t);
        }
        lemma_legal_from_leaders(ds_, ds_.commit_log);
        reveal(CommitLogLegal);
    }

}
