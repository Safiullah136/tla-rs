//! [A9] Membership: the initial and inductive proofs of `MembershipInvariants`.
//! One lemma per invariant, each a case analysis over the step kind; the
//! term records and the two certificate maps are proved per case (new
//! record / old record, commit step / other step) to keep each context small.
use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::membership::*;
use crate::protocol::RaftOR::read_index::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::step_kinds::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::message_invariants::*;
use crate::protocol::RaftOR::refinement_proof::log_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_commit::lemma_new_quorum_replicated_rec; // [S8]
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::*;
use crate::protocol::RaftOR::refinement_proof::invariants::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use crate::protocol::RaftOR::refinement_proof::eager_induction::*; // [S9]
use vstd::prelude::*;

verus! {

    // =====================================================================
    // Init
    // =====================================================================

    pub proof fn lemma_membership_invariants_init(ds: RaftDistributedState)
        requires RaftDistributedInit(ds),
        ensures MembershipInvariants(ds),
    {
        assert forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers implies {
            let s = ds.server_states[i];
            &&& s.config.subset_of(Set::<int>::range(0, ds.num_servers))
            &&& conf_committed_log(s.log, s.commit_index)
            &&& conf_lag_log(s.log, s.conf_index)
            &&& !loaded(s) && s.config == Set::<int>::empty() && s.conf_index == 0
            &&& s.conf_committed == 0   // [S9 §4f]
            &&& conf_entries_in_universe(s.log, ds.num_servers)
        } by {
            assert(LInit(ds.server_states[i], ds.server_constants[i]));
        }
        assert forall |k: int| #![trigger chain(ds, k)] 0 <= k <= ds.commit_log.len() implies
            chain(ds, k).subset_of(Set::<int>::range(0, ds.num_servers)) by {
            assert(k == 0);
            assert(chain(ds, 0) == init_config_of(ds));
            assert(ds.server_constants[0].init_config.subset_of(Set::<int>::range(0, ds.num_servers)));
        }
        // [S9] no term log, no leader, an empty commit_log
        reveal(EagerCommitted);
        reveal(TermLogsLegal);
        reveal(LeadersLegal);
        reveal(CommitLogLegal);
        assert forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers implies !(ds.server_states[i].role is Leader) by {
            assert(LInit(ds.server_states[i], ds.server_constants[i]));
        }
    }

    // =====================================================================
    // Per-step facts about the configuration fields
    // =====================================================================

    /// What one step does to the membership fields of the stepping server.
    pub open spec fn conf_change_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step) -> bool {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        &&& (st.kind is Restart || s_.commit_index >= s.commit_index) // [S8-2] a saved commit may lag
        &&& (st.kind is LoadConfig ==> s.config == Set::<int>::empty() && s.conf_index == 0
                && s_ == (LState { config: st_c(ds, st).init_config, ..s }))
        &&& (st.kind is ApplyConfChange ==> {
                let i = st.kind->ApplyConfChange_conf_index;
                &&& s.conf_index < i <= s.commit_index
                &&& conf_entry_at(s, i)
                &&& no_conf_entry_in(s, s.conf_index, i - 1)
                &&& s_ == (LState { config: config_after(s.config, s.outgoing, s.log[i - 1].change),
                        outgoing: outgoing_after(s.config, s.outgoing, s.log[i - 1].change), conf_index: i,
                        match_index: s_.match_index, ..s })
                &&& match_shrunk(s_.match_index, s.match_index)
            })
        // [A10] an installed snapshot recomputes the configuration from the new log (the
        // prefix); the other outcomes leave it alone
        &&& (st.kind is InstallSnapshot ==> {
                if s_.log == s.log {
                    s_.config == s.config && s_.outgoing == s.outgoing && s_.conf_index == s.conf_index
                } else {
                    &&& s_.log == st.kind->InstallSnapshot_prefix
                    &&& s_.commit_index == s_.log.len()
                    &&& s_.config == prefix_config(st_c(ds, st), s_.log).0
                    &&& s_.outgoing == prefix_config(st_c(ds, st), s_.log).1
                    &&& s_.conf_index == last_conf_index(s_.log)
                }
            })
        // [S8-2] a restart: a resumed leader keeps its applied configuration; a follower
        // recomputes it from the saved committed prefix (as after an installed snapshot)
        &&& (st.kind is Restart ==> {
                let nc = st.kind->Restart_new_commit;
                let clog = s.log.take(nc);
                &&& 0 <= nc <= s.commit_index
                &&& nc <= s.durable_len <= s.log.len()
                &&& s_.log == s.log.take(s.durable_len)
                &&& s_.commit_index == nc
                &&& s_.current_term == s.current_term
                // [S9] a resumed leader cuts its configuration at its durable prefix; a follower
                // takes the last configuration entry of its durable log (eager) or of its saved
                // committed prefix
                &&& (st.kind->Restart_resume ==> s.role is Leader && s_.role is Leader && nc == s.commit_index
                        && (s_.config, s_.outgoing, s_.conf_index) == conf_after_cut(st_c(ds, st), s, s.durable_len))
                &&& 0 <= st.kind->Restart_new_applied <= nc   // [B45, M1] the applied index may lag the saved commit
                &&& (!st.kind->Restart_resume ==> s_.role is Follower
                        && s_.conf_index == restart_conf_index(st_c(ds, st), s.log.take(s.durable_len), st.kind->Restart_new_applied)
                        && s_.config == prefix_config(st_c(ds, st), s.log.take(s.durable_len).take(s_.conf_index)).0
                        && s_.outgoing == prefix_config(st_c(ds, st), s.log.take(s.durable_len).take(s_.conf_index)).1)
                &&& (!st_c(ds, st).conf_eager ==> conf_committed_log(s_.log, nc))   // [S9] K13, at commit
            })
        // [S9] an accept or a refusal may cut the log at or above the commit index, which reverts
        // the active configuration when its entry is cut away
        // [S9] an eager leader switches to the entry it proposes
        &&& (st.kind is ProposeConfChange ==> (s_.config, s_.outgoing, s_.conf_index) == (if st_c(ds, st).conf_eager {
                (config_after(s.config, s.outgoing, st.kind->ProposeConfChange_change),
                 outgoing_after(s.config, s.outgoing, st.kind->ProposeConfChange_change), s.log.len() as int + 1)
            } else { (s.config, s.outgoing, s.conf_index) }))
        &&& ((st.kind is FollowerAppend || st.kind is RejectAppend) ==> {
                let kept = cut_kept(ds, ds_, st);
                let m = kind_pkt(st.kind).unwrap().msg;
                &&& (st.kind is RejectAppend ==> (s_.config, s_.outgoing, s_.conf_index) == conf_after_cut(st_c(ds, st), s, kept))
                &&& (st.kind is FollowerAppend ==> (s_.config, s_.outgoing, s_.conf_index) == ae_conf_after(st_c(ds, st), s,
                        m->AppendEntries_prev_index, m->AppendEntries_entry_term, m->AppendEntries_entry_change, m->AppendEntries_has_entry))
                // (given the commit index within the log, as ServerCommitPrefix has it)
                &&& (s.commit_index <= s.log.len() ==> {
                        &&& (kept == s.log.len() || s.commit_index <= kept)
                        &&& 0 <= kept <= s.log.len()
                        &&& kept <= s_.log.len()
                        &&& (forall |j: int| #![trigger s_.log[j]] 0 <= j < kept ==> s_.log[j] == s.log[j])
                    })
            })
        &&& (!(st.kind is LoadConfig) && !(st.kind is ApplyConfChange) && !(st.kind is InstallSnapshot) && !(st.kind is Restart)
                && !(st.kind is FollowerAppend) && !(st.kind is RejectAppend) && !(st.kind is ProposeConfChange)
                ==> s_.config == s.config && s_.outgoing == s.outgoing && s_.conf_index == s.conf_index)
    }

    /// [S9] The prefix of the log a cut keeps: the accept's `ae_kept`, the refusal's new log.
    pub open spec fn cut_kept(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step) -> int {
        let s = st_s(ds, st);
        let m = kind_pkt(st.kind).unwrap().msg;
        if st.kind is FollowerAppend {
            ae_kept(s, m->AppendEntries_prev_index, m->AppendEntries_entry_term, m->AppendEntries_has_entry)
        } else {
            ds_.server_states[st.server_id].log.len() as int
        }
    }

    pub proof fn lemma_conf_change_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_ok(ds, ds_, st), WellFormedRaftDistributed(ds),
        ensures conf_change_facts(ds, ds_, st),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        assert(kind_holds(st.kind, ds, st.server_id, s, s_, c, st.sent));
        lemma_lnext_term_monotone(s, s_, c);
        match st.kind {
            StepKind::LoadConfig => {},
            StepKind::ApplyConfChange { conf_index } => {},
            StepKind::Timeout => {},
            StepKind::ClientRequest { .. } => {},
            StepKind::ProposeConfChange { .. } => {},
            StepKind::SendAppend { .. } => {},
            StepKind::AdvanceCommit { .. } => {},
            StepKind::BecomeLeader => {},
            StepKind::StepAside => {},
            StepKind::StepDown { .. } => {},
            StepKind::GrantVote { .. } => {},
            StepKind::RejectVote { .. } => {},
            StepKind::LearnCommit { .. } => {},
            StepKind::ReceiveVoteGranted { .. } => {},
            StepKind::FollowerHeartbeat { .. } => {},
            StepKind::FollowerAppend { .. } => {
                // [S9] the kept prefix
                let m = kind_pkt(st.kind).unwrap().msg;
                let prev = m->AppendEntries_prev_index;
                let et = m->AppendEntries_entry_term;
                let he = m->AppendEntries_has_entry;
                assert(truncate_ok(s, prev, et, he));
                assert(s_.log == ae_log_after(s, prev, et, m->AppendEntries_value, m->AppendEntries_entry_change, he));
                let kept = ae_kept(s, prev, et, he);
                assert(LFollowerAppendEntries(s, s_, c, m->AppendEntries_term, m->AppendEntries_leader, prev, m->AppendEntries_prev_term, et,
                    m->AppendEntries_value, m->AppendEntries_entry_change, he, m->AppendEntries_leader_commit, st.sent));
                if s.commit_index > s.log.len() {
                } else if !he {
                    assert(s_.log == s.log);
                } else if prev == s.log.len() {
                    assert forall |j: int| #![trigger s_.log[j]] 0 <= j < kept implies s_.log[j] == s.log[j] by {
                        assert(s_.log == s.log.push(LLogEntry { term: et, value: m->AppendEntries_value, change: m->AppendEntries_entry_change }));
                    }
                } else if s.log[prev].term == et {
                    assert(s_.log == s.log);
                } else {
                    assert(prev < s.log.len());
                    assert(kept == prev);
                    assert forall |j: int| #![trigger s_.log[j]] 0 <= j < kept implies s_.log[j] == s.log[j] by {
                        assert(s_.log == s.log.take(prev).push(LLogEntry { term: et, value: m->AppendEntries_value, change: m->AppendEntries_entry_change }));
                    }
                }
            },
            StepKind::RejectAppend { .. } => {
                if s_.log != s.log {
                    lemma_reject_truncation_facts(ds, ds_, st);
                }
            },
            StepKind::StaleAppend { .. } => {},
            StepKind::HandleAppendResponse { .. } => {},
            StepKind::HandleAppendReject { .. } => {},
            StepKind::ShareCommit { .. } => {},
            StepKind::ReadRequest { .. } => {},
            StepKind::ReadRecvAck { .. } => {},
            StepKind::ReadAnswer { .. } => {},
            StepKind::TakeReadAnswer { .. } => {}, // [A13]
            StepKind::SendSnapshot { .. } => {},
            StepKind::InstallSnapshot { .. } => {},
            StepKind::Flush { .. } => {}, // [S8]
            StepKind::Restart { resume, new_commit, new_applied } => {
                // [S8-2] K13 in the proof's terms
                assert(LRestart(s, s_, c, resume, new_commit, new_applied, st.sent));
                let dlog = s.log.take(s.durable_len);
                if !c.conf_eager {
                assert(superseded_conf_committed(dlog, new_commit));
                assert forall |j1: int, j2: int| #![trigger is_conf_entry(dlog, j1), is_conf_entry(dlog, j2)]
                    is_conf_entry(dlog, j1) && is_conf_entry(dlog, j2) && j1 < j2 implies new_commit >= j1 by {
                    assert(conf_entry(dlog, j1) && conf_entry(dlog, j2));
                }
                }
            },
        }
    }

    // =====================================================================
    // ConfEntriesInUniverse / ConfigsInUniverse
    // =====================================================================

    /// [A10] An installed prefix's entries name servers: they are the committing
    /// term's log's, whose entries do (ConfEntriesInUniverse).
    proof fn lemma_conf_entries_in_universe_install(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), ConfEntriesInUniverse(ds), TermLogsWellFormed(ds),
            CommitLogOk(ds), SnapshotPrefixOk(ds),
            st.kind is InstallSnapshot, ds_.server_states[st.server_id].log != st_s(ds, st).log,
        ensures conf_entries_in_universe(ds_.server_states[st.server_id].log, ds.num_servers),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let n = ds.num_servers;
        let index = st.kind->InstallSnapshot_index;
        let term = st.kind->InstallSnapshot_term;
        assert(ds.network.contains(kind_pkt(st.kind).unwrap()));
        assert(s_.log == ds.commit_log.take(index));
        let ti = choose |ti: int| #![trigger ds.term_log.dom().contains(ti)]
            ds.term_log.dom().contains(ti) && ti <= term && index <= ds.term_commit[ti];
        assert(prefix_eq(ds.commit_log, ds.term_log[ti], ds.term_commit[ti]));
        assert(conf_entries_in_universe(ds.term_log[ti], n));
        assert forall |k: int| #![trigger s_.log[k]] 0 <= k < s_.log.len() implies change_in_universe_n(s_.log[k].change, n) by {
            assert(s_.log[k] == ds.commit_log[k]);
            assert(ds.commit_log[k] == ds.term_log[ti][k]);
        }
    }

    #[verifier::rlimit(30)]
    proof fn lemma_conf_entries_in_universe_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), ConfEntriesInUniverse(ds), TermLogsWellFormed(ds),
            CommitLogOk(ds), SnapshotPrefixOk(ds), // [A10]
        ensures ConfEntriesInUniverse(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let n = ds.num_servers;
        assert(c.servers =~= Set::<int>::range(0, n));
        // the stepping server's log
        assert(conf_entries_in_universe(s_.log, n)) by {
            if st.kind is ClientRequest || st.kind is ProposeConfChange {
                assert forall |k: int| #![trigger s_.log[k]] 0 <= k < s_.log.len() && s_.log[k].change is AddVoter
                    implies 0 <= s_.log[k].change->AddVoter_node < n by {
                    if k < s.log.len() { assert(s_.log[k] == s.log[k]); }
                    else {
                        assert(k == s.log.len());
                        if st.kind is ProposeConfChange {
                            assert(LProposeConfChange(s, s_, c, st.kind->ProposeConfChange_change, st.sent));
                        }
                    }
                }
            } else if st.kind is FollowerHeartbeat || st.kind is FollowerAppend {
                let pkt = kind_pkt(st.kind).unwrap();
                let m = pkt.msg;
                let tt = m->AppendEntries_term;
                let last_new = m->AppendEntries_prev_index + ae_entry_count(m->AppendEntries_has_entry);
                // [S8] on the published records: the sender's term log, or the accepting
                // leader's own log
                let dsP = pre_published(ds, s);
                assert(accept_post(dsP, s, s_, c, m, st.sent, st.kind is FollowerHeartbeat));
                assert(prefix_eq(s_.log, dsP.term_log[tt], last_new));
                assert(conf_entries_in_universe(dsP.term_log[tt], n)) by {
                    if s.role is Leader && tt == s.current_term {
                        assert(dsP.term_log[tt] == s.log);
                        assert(conf_entries_in_universe(ds.server_states[st.server_id].log, n));
                    } else {
                        assert(dsP.term_log[tt] == ds.term_log[tt]);
                    }
                }
                assert forall |k: int| #![trigger s_.log[k]] 0 <= k < s_.log.len() && s_.log[k].change is AddVoter
                    implies 0 <= s_.log[k].change->AddVoter_node < n by {
                    if k < last_new { assert(s_.log[k] == dsP.term_log[tt][k]); }
                    else {
                        // beyond the append: the entry is the follower's own (kept tail)
                        assert(s_.log[k] == s.log[k]) by {
                            if st.kind is FollowerHeartbeat { assert(s_.log == s.log); }
                            else {
                                let prev = m->AppendEntries_prev_index;
                                let et = m->AppendEntries_entry_term;
                                assert(s_.log == ae_log_after(s, prev, et, m->AppendEntries_value, m->AppendEntries_entry_change, m->AppendEntries_has_entry));
                                if !m->AppendEntries_has_entry { assert(s_.log == s.log); }
                                else if prev == s.log.len() { assert(false); }
                                else if s.log[prev].term == et { assert(s_.log == s.log); }
                                else { assert(false); }
                            }
                        }
                    }
                }
            } else if st.kind is InstallSnapshot && s_.log != s.log {
                lemma_conf_entries_in_universe_install(ds, ds_, st); // [A10]
            } else if st.kind is RejectAppend && s_.log != s.log {
                // [S3] the kept prefix's entries are the old log's
                lemma_reject_truncation_facts(ds, ds_, st);
                assert forall |k: int| #![trigger s_.log[k]] 0 <= k < s_.log.len() implies change_in_universe_n(s_.log[k].change, n) by {
                    assert(s_.log[k] == s.log[k]);
                }
            } else if st.kind is Restart {
                // [S8-2] the durable prefix of the old log
                assert(s_.log == s.log.take(s.durable_len));
                assert forall |k: int| #![trigger s_.log[k]] 0 <= k < s_.log.len() implies change_in_universe_n(s_.log[k].change, n) by {
                    assert(s_.log[k] == s.log[k]);
                }
            } else {
                assert(s_.log == s.log);
            }
        }
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies
            conf_entries_in_universe(ds_.server_states[i].log, ds_.num_servers) by {
            if i != st.server_id { assert(ds_.server_states[i] == ds.server_states[i]); }
        }
        // the term logs: unchanged, or the stepping leader's log
        assert forall |tt: int| #![trigger ds_.term_log.dom().contains(tt)] ds_.term_log.dom().contains(tt) implies
            conf_entries_in_universe(ds_.term_log[tt], ds_.num_servers) by {
            if s_.role is Leader && tt == s_.current_term {
                // [S8] the published prefix of the leader's log
                let tl = ds_.term_log[tt];
                assert(tl == s_.log.take(tl.len() as int) && tl.len() <= s_.log.len());
                assert(conf_entries_in_universe(tl, ds_.num_servers)) by {
                    assert forall |k: int| #![trigger tl[k]] 0 <= k < tl.len() implies change_in_universe_n(tl[k].change, ds_.num_servers) by {
                        assert(tl[k] == s_.log[k]);
                    }
                }
            } else if !(s_.role is Leader) && s.role is Leader && tt == s.current_term {
                // [S8] the leaving leader's whole log
                assert(ds_.term_log == ds.term_log.insert(s.current_term, s.log));
                assert(ds_.term_log[tt] == s.log);
                assert(conf_entries_in_universe(ds.server_states[st.server_id].log, ds.num_servers));
            } else {
                assert(ds_.term_log[tt] == ds.term_log[tt]);
            }
        }
    }

    /// [S2 split, 2026-10-05] The stepping server's configuration after the step stays inside the
    /// universe. [S9] It is the fold of the server's log up to its active entry (ConfIndexOk of the
    /// post state), whose entries name servers.
    proof fn lemma_stepping_server_config_in_universe(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), ConfigsInUniverse(ds), ConfEntriesInUniverse(ds_), ConfIndexOk(ds_),
        ensures
            ds_.server_states[st.server_id].config.subset_of(Set::<int>::range(0, ds.num_servers)),
            ds_.server_states[st.server_id].outgoing.subset_of(Set::<int>::range(0, ds.num_servers)),
    {
        let s_ = ds_.server_states[st.server_id];
        let n = ds.num_servers;
        let cfg0 = init_config_of(ds_);
        assert(init_config_of(ds_) == init_config_of(ds));
        assert(chain(ds, 0) == init_config_of(ds));
        assert(cfg0.subset_of(Set::<int>::range(0, n)));
        assert(conf_srv_ok(cfg0, conf_eager_of(ds_), s_));
        assert(conf_entries_in_universe(s_.log, n));
        if loaded(s_) {
            lemma_fold_config_in_universe(cfg0, s_.log, s_.conf_index, n);
        }
    }

    #[verifier::rlimit(30)]
    proof fn lemma_configs_in_universe_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), ConfigsInUniverse(ds), ConfEntriesInUniverse(ds), ConfEntriesInUniverse(ds_), ServerCommitPrefix(ds_), CommitLogOk(ds_),
            ConfIndexOk(ds_),   // [S9]
        ensures ConfigsInUniverse(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let n = ds.num_servers;
        lemma_conf_change_facts(ds, ds_, st);
        // the chain of the post state
        assert(init_config_of(ds_) == init_config_of(ds));
        assert(init_config_of(ds_).subset_of(Set::<int>::range(0, n)));
        assert(conf_entries_in_universe(ds_.commit_log, n)) by {
            if ds_.commit_log.len() > 0 {
                let t2 = choose |t2: int| #![trigger ds_.term_log.dom().contains(t2)]
                    ds_.term_log.dom().contains(t2)
                    && ds_.term_commit[t2] == ds_.commit_log.len()
                    && prefix_eq(ds_.commit_log, ds_.term_log[t2], ds_.commit_log.len() as int);
                assert forall |k: int| #![trigger ds_.commit_log[k]] 0 <= k < ds_.commit_log.len()
                    implies change_in_universe_n(ds_.commit_log[k].change, n) by {
                    assert(ds_.commit_log[k] == ds_.term_log[t2][k]);
                }
            }
        }
        assert forall |k: int| #![trigger chain(ds_, k)] 0 <= k <= ds_.commit_log.len() implies
            chain(ds_, k).subset_of(Set::<int>::range(0, n)) && chain_out(ds_, k).subset_of(Set::<int>::range(0, n)) by {
            lemma_fold_config_in_universe(init_config_of(ds_), ds_.commit_log, k, n);
        }
        // the stepping server's configuration: split out, see lemma_stepping_server_config_in_universe
        lemma_stepping_server_config_in_universe(ds, ds_, st);
        assert(s_.config.subset_of(Set::<int>::range(0, n)) && s_.outgoing.subset_of(Set::<int>::range(0, n)));
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies
            ds_.server_states[i].config.subset_of(Set::<int>::range(0, ds_.num_servers))
            && ds_.server_states[i].outgoing.subset_of(Set::<int>::range(0, ds_.num_servers)) by {
            if i != st.server_id { assert(ds_.server_states[i] == ds.server_states[i]); }
        }
    }

    // =====================================================================
    // ConfIndexOk
    // =====================================================================

    /// [S9] A step that leaves the configuration alone keeps the per-server facts when the log
    /// keeps the active entry (and, eager, the active entry stays the last configuration entry).
    pub proof fn lemma_conf_srv_frame(cfg0: Set<int>, eager: bool, s: LState, s_: LState)
        requires
            conf_srv_ok(cfg0, eager, s),
            s_.config == s.config, s_.outgoing == s.outgoing, s_.conf_index == s.conf_index,
            s.conf_index <= s_.log.len(),
            forall |j: int| #![trigger s_.log[j]] 0 <= j < s.conf_index ==> s_.log[j] == s.log[j],
            s_.commit_index >= s.commit_index,
            eager ==> last_conf_index(s_.log) == s.conf_index,
            s_.role is Leader ==> loaded(s),
        ensures conf_srv_ok(cfg0, eager, s_),
    {
        let k = s.conf_index;
        assert forall |j: int| 0 <= j < k implies s_.log[j] == s.log[j] by {}
        lemma_fold_config_prefix(cfg0, s_.log, s.log, k);
        if k > 0 { assert(s_.log[k - 1] == s.log[k - 1]); }
        assert(loaded(s_) == loaded(s));
    }

    /// [S9] At commit: activating the next committed configuration entry `i`.
    pub proof fn lemma_conf_srv_activate(cfg0: Set<int>, eager: bool, s: LState, s_: LState, i: int)
        requires
            conf_srv_ok(cfg0, eager, s), loaded(s),
            s.conf_index < i <= s.commit_index, s.commit_index <= s.log.len(),
            conf_entry_at(s, i),
            no_conf_entry_in(s, s.conf_index, i - 1),
            s_.log == s.log, s_.commit_index == s.commit_index, s_.role == s.role,
            s_.config == config_after(s.config, s.outgoing, s.log[i - 1].change),
            s_.outgoing == outgoing_after(s.config, s.outgoing, s.log[i - 1].change),
            s_.conf_index == i,
        ensures conf_srv_ok(cfg0, eager, s_),
    {
        let k = s.conf_index;
        assert(is_conf_entry(s.log, i));
        if eager {
            // the active entry is the last configuration entry: nothing beyond it to activate
            lemma_last_conf_index_facts(s.log);
            assert(false);
        }
        assert forall |j: int| #![trigger is_conf_entry(s.log, j)] k < j <= i - 1 implies !is_conf_entry(s.log, j) by {
            assert(!conf_entry_at(s, j));
        }
        lemma_fold_config_flat(cfg0, s.log, k, i - 1);
        assert(is_conf_entry(s_.log, i));
        assert(loaded(s_));
    }

    /// [S9] Eager: the configuration entry a leader proposes becomes the active one.
    pub proof fn lemma_conf_srv_propose_eager(cfg0: Set<int>, s: LState, s_: LState, ch: LConfChange)
        requires
            conf_srv_ok(cfg0, true, s), loaded(s), !(ch is NoChange),
            s_.log == s.log.push(LLogEntry { term: s.current_term, value: 0int, change: ch }),
            s_.commit_index >= s.commit_index,
            s_.config == config_after(s.config, s.outgoing, ch),
            s_.outgoing == outgoing_after(s.config, s.outgoing, ch),
            s_.conf_index == s.log.len() + 1,
        ensures conf_srv_ok(cfg0, true, s_),
    {
        let n = s.log.len() as int;
        lemma_last_conf_index_facts(s.log);
        lemma_fold_config_flat(cfg0, s.log, s.conf_index, n);
        assert forall |j: int| 0 <= j < n implies s_.log[j] == s.log[j] by {}
        lemma_fold_config_prefix(cfg0, s_.log, s.log, n);
        assert(s_.log[n].change == ch);
        assert(s_.config == fold_config(cfg0, s_.log, n + 1));
        assert(s_.outgoing == fold_outgoing(cfg0, s_.log, n + 1));
        assert(last_conf_index(s_.log) == n + 1);
        assert(is_conf_entry(s_.log, n + 1));
        assert(loaded(s_));
    }

    /// [S9] A cut to the prefix `kept`: the configuration is unchanged when its entry survives;
    /// otherwise (eager only: at commit the active entry lies at or below the commit index) it
    /// reverts to the last configuration entry of the kept prefix.
    pub proof fn lemma_conf_srv_cut(c: LConstants, eager: bool, s: LState, s_: LState, kept: int)
        requires
            conf_srv_ok(c.init_config, eager, s),
            c.init_config != Set::<int>::empty(),
            s.commit_index <= kept || s.conf_index <= kept,
            0 <= kept <= s.log.len(),
            s_.log == s.log.take(kept),
            (s_.config, s_.outgoing, s_.conf_index) == conf_after_cut(c, s, kept),
            s_.commit_index >= s.commit_index,
            s_.role is Leader ==> s.role is Leader,
        ensures conf_srv_ok(c.init_config, eager, s_),
            loaded(s) ==> loaded(s_),
            s_.conf_index <= s.conf_index,
            s.conf_index <= kept ==> s_.conf_index == s.conf_index,
            s_.conf_index == s.conf_index || s_.conf_index == last_conf_index(s.log.take(kept)),
    {
        let cfg0 = c.init_config;
        let k = s.conf_index;
        if k <= kept {
            if eager {
                lemma_last_conf_index_facts(s.log);
                assert forall |j: int| #![trigger is_conf_entry(s.log, j)] k < j <= kept implies !is_conf_entry(s.log, j) by {}
                lemma_last_conf_index_take(s.log, k, kept);
            }
            assert forall |j: int| #![trigger s_.log[j]] 0 <= j < k implies s_.log[j] == s.log[j] by {}
            lemma_conf_srv_frame(cfg0, eager, s, s_);
        } else {
            assert(eager);
            let p = last_conf_index(s.log.take(kept));
            lemma_last_conf_index_facts(s.log.take(kept));
            lemma_last_conf_index_facts(s.log);
            assert(s_.conf_index == p);
            lemma_prefix_config_take(c, s.log, p);
            assert forall |j: int| 0 <= j < p implies s_.log[j] == s.log[j] by {}
            lemma_fold_config_prefix(cfg0, s_.log, s.log, p);
            if p > 0 {
                assert(s_.log[p - 1] == s.log[p - 1]);
                assert(is_conf_entry(s_.log, p));
            } else {
                assert(s_.config == cfg0);
            }
            assert(loaded(s_));
            if p > 0 {
                assert(s.log.take(kept)[p - 1] == s.log[p - 1]);
                assert(is_conf_entry(s.log, p));
            }
        }
    }

    /// [S9] A follower's restart: the last configuration entry of the durable log (eager) or of
    /// the saved applied prefix ([B45, M1] the applied index `na` may lag the saved commit `nc`).
    pub proof fn lemma_conf_srv_restart(c: LConstants, s_: LState, dlog: Seq<LLogEntry>, nc: int, na: int)
        requires
            c.init_config != Set::<int>::empty(),
            s_.log == dlog, s_.commit_index == nc, 0 <= na <= nc <= dlog.len(), s_.role is Follower,
            s_.conf_index == restart_conf_index(c, dlog, na),
            s_.config == prefix_config(c, dlog.take(s_.conf_index)).0,
            s_.outgoing == prefix_config(c, dlog.take(s_.conf_index)).1,
        ensures conf_srv_ok(c.init_config, c.conf_eager, s_),
    {
        let k = s_.conf_index;
        if c.conf_eager {
            lemma_last_conf_index_facts(dlog);
        } else {
            lemma_last_conf_index_facts(dlog.take(na));
            if k > 0 { assert(dlog.take(na)[k - 1] == dlog[k - 1]); }
        }
        lemma_prefix_config_take(c, dlog, k);
        if k == 0 { assert(s_.config == c.init_config); }
        assert(loaded(s_));
    }

    /// [S9] An accept: the cut rule on the kept prefix, then (eager) the configuration entry the
    /// step places becomes active.
    #[verifier::rlimit(30)]
    proof fn lemma_conf_srv_accept(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), ConfIndexOk(ds), ServerCommitPrefix(ds), st.kind is FollowerAppend,
        ensures conf_srv_ok(init_config_of(ds_), conf_eager_of(ds_), ds_.server_states[st.server_id]),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let cfg0 = init_config_of(ds);
        let eager = conf_eager_of(ds);
        lemma_conf_change_facts(ds, ds_, st);
        assert(c.init_config == cfg0 && c.conf_eager == eager);
        assert(init_config_of(ds_) == cfg0 && conf_eager_of(ds_) == eager);
        assert(cfg0 != Set::<int>::empty()) by { assert(cfg0.len() > 0); }
        assert(conf_srv_ok(cfg0, eager, s));
        assert(prefix_eq(s.log, ds.commit_log, s.commit_index));
        let m = kind_pkt(st.kind).unwrap().msg;
        let prev = m->AppendEntries_prev_index;
        let et = m->AppendEntries_entry_term;
        let ch = m->AppendEntries_entry_change;
        let he = m->AppendEntries_has_entry;
        assert(LFollowerAppendEntries(s, s_, c, m->AppendEntries_term, m->AppendEntries_leader, prev, m->AppendEntries_prev_term, et,
            m->AppendEntries_value, ch, he, m->AppendEntries_leader_commit, st.sent));
        assert(s_.role is Follower);
        let kept = cut_kept(ds, ds_, st);
        assert(kept == ae_kept(s, prev, et, he));
        let e = LLogEntry { term: et, value: m->AppendEntries_value, change: ch };
        let base = conf_after_cut(c, s, kept);
        let placed = he && (prev == s.log.len() || (prev < s.log.len() && s.log[prev].term != et));
        assert(s_.log == ae_log_after(s, prev, et, m->AppendEntries_value, ch, he));
        if placed {
            assert(kept == prev);
            assert(s_.log =~= s.log.take(prev).push(e));
        } else {
            assert(s_.log == s.log);
            assert(kept == s.log.len());
        }
        // the cut part: a state with the base configuration and the kept log
        let sb = LState { log: s.log.take(kept), config: base.0, outgoing: base.1, conf_index: base.2, ..s };
        lemma_conf_srv_cut(c, eager, s, sb, kept);
        if eager && placed && !(ch is NoChange) {
            assert(conf_loaded(s));
            assert(loaded(sb));
            assert(s_.config == config_after(sb.config, sb.outgoing, ch));
            assert(s_.outgoing == outgoing_after(sb.config, sb.outgoing, ch));
            assert(s_.conf_index == kept + 1);
            lemma_last_conf_index_facts(sb.log);
            lemma_fold_config_flat(cfg0, sb.log, sb.conf_index, kept);
            assert forall |j: int| 0 <= j < kept implies s_.log[j] == sb.log[j] by {}
            lemma_fold_config_prefix(cfg0, s_.log, sb.log, kept);
            assert(s_.log[kept] == e);
            assert(s_.config == fold_config(cfg0, s_.log, kept + 1));
            assert(s_.outgoing == fold_outgoing(cfg0, s_.log, kept + 1));
            assert(s_.log.drop_last() =~= sb.log);
            assert(last_conf_index(s_.log) == kept + 1);
            assert(is_conf_entry(s_.log, kept + 1));
            assert(loaded(s_));
        } else {
            assert((s_.config, s_.outgoing, s_.conf_index) == base);
            if placed {
                assert(s_.log.drop_last() =~= sb.log);
                if !(ch is NoChange) { assert(!eager); }
            } else {
                assert(sb.log =~= s_.log);
            }
            assert forall |j: int| #![trigger s_.log[j]] 0 <= j < sb.conf_index implies s_.log[j] == sb.log[j] by {}
            assert(eager ==> last_conf_index(s_.log) == sb.conf_index);
            lemma_conf_srv_frame(cfg0, eager, sb, s_);
        }
    }

    /// [S9] The stepping server keeps the per-server facts.
    #[verifier::rlimit(30)]
    proof fn lemma_conf_srv_step(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), ConfIndexOk(ds), ConfCommitted(ds),
            ServerCommitPrefix(ds), SnapshotPrefixOk(ds),
        ensures conf_srv_ok(init_config_of(ds_), conf_eager_of(ds_), ds_.server_states[st.server_id]),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let cfg0 = init_config_of(ds);
        let eager = conf_eager_of(ds);
        lemma_conf_change_facts(ds, ds_, st);
        assert(init_config_of(ds_) == cfg0 && conf_eager_of(ds_) == eager);
        assert(c.init_config == cfg0 && c.conf_eager == eager);
        assert(cfg0 != Set::<int>::empty()) by { assert(cfg0.len() > 0); }
        assert(conf_srv_ok(cfg0, eager, s));
        assert(prefix_eq(s.log, ds.commit_log, s.commit_index));
        assert(s.commit_index <= s.log.len());
        assert(kind_holds(st.kind, ds, st.server_id, s, s_, c, st.sent));
        if st.kind is LoadConfig {
            assert(s_.conf_index == 0 && s_.config == cfg0 && s_.outgoing == s.outgoing && s_.log == s.log);
            assert(loaded(s_));
        } else if st.kind is ApplyConfChange {
            let i = st.kind->ApplyConfChange_conf_index;
            assert(loaded(s)) by { if !loaded(s) { assert(s.config == c.init_config); } }
            lemma_conf_srv_activate(cfg0, eager, s, s_, i);
        } else if st.kind is ProposeConfChange && eager {
            let ch = st.kind->ProposeConfChange_change;
            assert(LProposeConfChange(s, s_, c, ch, st.sent));
            lemma_conf_srv_propose_eager(cfg0, s, s_, ch);
            assert(s_.role is Leader);
        } else if st.kind is InstallSnapshot && s_.log != s.log {
            let lci = last_conf_index(s_.log);
            lemma_last_conf_index_facts(s_.log);
            lemma_prefix_config_is_fold(c, s_.log);
            lemma_fold_config_flat(cfg0, s_.log, lci, s_.log.len() as int);
            assert(s_.conf_index == lci && s_.commit_index == s_.log.len());
            if lci == 0 { assert(s_.config == cfg0); }
            assert(loaded(s_));
        } else if st.kind is Restart {
            let nc = st.kind->Restart_new_commit;
            let dlog = s.log.take(s.durable_len);
            if st.kind->Restart_resume {
                lemma_conf_srv_cut(c, eager, s, s_, s.durable_len);
            } else {
                lemma_conf_srv_restart(c, s_, dlog, nc, st.kind->Restart_new_applied);
            }
        } else if st.kind is FollowerAppend {
            lemma_conf_srv_accept(ds, ds_, st);
        } else if st.kind is RejectAppend {
            let kept = cut_kept(ds, ds_, st);
            if s_.log != s.log {
                lemma_reject_truncation_facts(ds, ds_, st);
                assert(s_.log =~= s.log.take(kept));
            } else {
                assert(s.log.take(kept) =~= s.log);
            }
            lemma_conf_srv_cut(c, eager, s, s_, kept);
        } else {
            // the log is unchanged, or grows by one entry (a command, or a configuration entry at commit)
            assert(s_.config == s.config && s_.outgoing == s.outgoing && s_.conf_index == s.conf_index);
            if st.kind is ClientRequest || st.kind is ProposeConfChange {
                assert(s_.log.drop_last() =~= s.log);
                assert forall |j: int| #![trigger s_.log[j]] 0 <= j < s.conf_index implies s_.log[j] == s.log[j] by {}
                if st.kind is ClientRequest {
                    assert(s_.log.last().change is NoChange);
                }
            } else {
                assert(s_.log == s.log) by {
                    if st.kind is FollowerHeartbeat {
                        let m = kind_pkt(st.kind).unwrap().msg;
                        assert(LFollowerHeartbeat(s, s_, c, m->AppendEntries_term, m->AppendEntries_leader_commit, m->AppendEntries_read_ctx, st.sent));
                    }
                }
            }
            if s_.role is Leader {
                if st.kind is BecomeLeader {
                    assert(LBecomeLeader(s, s_, c, st.sent));
                    lemma_quorum_config_nonempty(s.votes_granted, s.config, s.outgoing);
                } else {
                    assert(s.role is Leader) by {
                        match st.kind {
                            StepKind::Timeout => {},
                            StepKind::ClientRequest { .. } => {},
                            StepKind::ProposeConfChange { .. } => {},
                            StepKind::SendAppend { .. } => {},
                            StepKind::AdvanceCommit { .. } => {},
                            StepKind::StepAside => {},
                            StepKind::StepDown { .. } => {},
                            StepKind::GrantVote { .. } => {},
                            StepKind::RejectVote { .. } => {},
                            StepKind::LearnCommit { .. } => {},
                            StepKind::ReceiveVoteGranted { .. } => {},
                            StepKind::FollowerHeartbeat { .. } => {},
                            StepKind::StaleAppend { .. } => {},
                            StepKind::HandleAppendResponse { .. } => {},
                            StepKind::HandleAppendReject { .. } => {},
                            StepKind::ShareCommit { .. } => {},
                            StepKind::ReadRequest { .. } => {},
                            StepKind::ReadRecvAck { .. } => {},
                            StepKind::ReadAnswer { .. } => {},
                            StepKind::TakeReadAnswer { .. } => {},
                            StepKind::SendSnapshot { .. } => {},
                            StepKind::InstallSnapshot { .. } => {},
                            StepKind::Flush { .. } => {},
                            _ => {},
                        }
                    }
                }
            }
            lemma_conf_srv_frame(cfg0, eager, s, s_);
        }
    }

    #[verifier::rlimit(30)]
    proof fn lemma_conf_index_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), record_change_facts(ds, ds_, st), LeadersOwnTermLogs(ds),
            TermConfigOk(ds), TermVotersOk(ds), PublishedBound(ds),
            ConfIndexOk(ds), ConfCommitted(ds), ServerCommitPrefix(ds), ServerCommitPrefix(ds_),
            SnapshotPrefixOk(ds), // [A10] an installed prefix is committed
        ensures ConfIndexOk(ds_),
    {
        lemma_conf_index_leader_inductive(ds, ds_, st);
        lemma_conf_srv_step(ds, ds_, st);
        let sid = st.server_id;
        assert(init_config_of(ds_) == init_config_of(ds) && conf_eager_of(ds_) == conf_eager_of(ds));
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies
            conf_srv_ok(init_config_of(ds_), conf_eager_of(ds_), ds_.server_states[i]) by {
            if i != sid { assert(ds_.server_states[i] == ds.server_states[i]); }
        }
    }

    /// [S9] A cut to `kept`, at or above the commit index, keeps the configuration at or above a
    /// configuration entry `ke` of the kept prefix (a revert lands on the kept prefix's last
    /// configuration entry).
    pub proof fn lemma_cut_keeps_point(c: LConstants, eager: bool, s: LState, kept: int, ke: int)
        requires
            conf_srv_ok(c.init_config, eager, s),
            0 <= ke <= s.conf_index, ke == 0 || is_conf_entry(s.log, ke),
            ke <= kept <= s.log.len(),
        ensures conf_after_cut(c, s, kept).2 >= ke,
    {
        lemma_last_conf_index_facts(s.log.take(kept));
        if s.conf_index > kept && ke > 0 {
            assert(s.log.take(kept)[ke - 1] == s.log[ke - 1]);
            assert(is_conf_entry(s.log.take(kept), ke));
        }
    }

    /// [S9] A resumed leader's cut keeps its election point.
    proof fn lemma_resume_keeps_election_point(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), LeadersOwnTermLogs(ds), ConfIndexOk(ds), TermConfigOk(ds), TermVotersOk(ds), PublishedBound(ds),
            st.kind is Restart, st_s(ds, st).role is Leader, ds_.server_states[st.server_id].role is Leader,
            ds_.term_conf_index == ds.term_conf_index,
        ensures ds.term_conf_index[st_s(ds, st).current_term] <= ds_.server_states[st.server_id].conf_index,
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let t = s.current_term;
        lemma_conf_change_facts(ds, ds_, st);
        assert(st.kind->Restart_resume);
        assert(ds.term_log.dom().contains(t) && ds.term_leader[t] == st.server_id);
        let ke = ds.term_conf_index[t];
        let elog = ds.vote_log[(st.server_id, t)];
        // [S9] either discipline's record: the election point is a configuration entry of the election log
        if conf_eager_of(ds) {
            assert(term_config_rec_e(ds, t));
            lemma_last_conf_index_facts(elog);
        } else {
            assert(term_config_rec(ds, t));
        }
        assert(0 <= ke <= elog.len() && (ke > 0 ==> is_conf_entry(elog, ke)));
        assert(prefix_eq(ds.term_log[t], elog, elog.len() as int));
        assert(prefix_eq(s.log, ds.term_log[t], ds.term_log[t].len() as int));
        assert(published_bound_at(ds, t));
        assert(elog.len() <= s.durable_len);
        assert(c.init_config == init_config_of(ds) && c.conf_eager == conf_eager_of(ds));
        assert(conf_srv_ok(c.init_config, conf_eager_of(ds), s));
        if ke > 0 {
            assert(s.log[ke - 1] == ds.term_log[t][ke - 1]);
            assert(ds.term_log[t][ke - 1] == elog[ke - 1]);
            assert(is_conf_entry(s.log, ke));
        }
        lemma_cut_keeps_point(c, conf_eager_of(ds), s, s.durable_len, ke);
    }

    /// The leader conjunct of ConfIndexOk: the stepping server's election
    /// point is written at its election and its applied index only grows; an
    /// unchanged leader's record is untouched (a second election at its term
    /// is impossible).
    proof fn lemma_conf_index_leader_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), record_change_facts(ds, ds_, st), LeadersOwnTermLogs(ds), ConfIndexOk(ds),
            ConfCommitted(ds), TermConfigOk(ds), TermVotersOk(ds), PublishedBound(ds),   // [S9] a resume's cut stays above the election point
        ensures forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers ==> {
            let x = ds_.server_states[i];
            x.role is Leader && ds_.term_log.dom().contains(x.current_term)
                ==> ds_.term_conf_index[x.current_term] <= x.conf_index
        },
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        lemma_conf_change_facts(ds, ds_, st);
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies {
            let x = ds_.server_states[i];
            x.role is Leader && ds_.term_log.dom().contains(x.current_term)
                ==> ds_.term_conf_index[x.current_term] <= x.conf_index
        } by {
            let x = ds_.server_states[i];
            if x.role is Leader && ds_.term_log.dom().contains(x.current_term) {
                let t = x.current_term;
                if i == sid {
                    if became_leader(s, s_) {
                        assert(ds_.term_conf_index[t] == s_.conf_index);
                    } else {
                        assert(s.role is Leader);
                        lemma_leader_frame(ds, ds_, st);
                        assert(s.current_term == t);
                        assert(ds.term_log.dom().contains(t));
                        assert(ds_.term_conf_index == ds.term_conf_index);
                        assert(ds.term_conf_index[t] <= s.conf_index);
                        if st.kind is Restart {
                            // [S9] a resume cuts the configuration at the durable prefix, which holds
                            // the election log and so the election point, an active entry
                            lemma_resume_keeps_election_point(ds, ds_, st);
                        } else {
                            assert(s_.conf_index >= s.conf_index);
                        }
                    }
                } else {
                    assert(x == ds.server_states[i]);
                    assert(ds.term_log.dom().contains(t));
                    assert(ds.term_conf_index[t] <= x.conf_index);
                    if became_leader(s, s_) && s_.current_term == t {
                        assert(!ds.term_log.dom().contains(t));
                        assert(false);
                    }
                    assert(ds_.term_conf_index[t] == ds.term_conf_index[t]);
                }
            }
        }
    }

    // =====================================================================
    // ConfCommitted / AppendConfCommitted / ConfLag
    // =====================================================================

    /// The stepping server's post log is `s.log` with at most a push, or the
    /// accept's rewrite; conf pairs of the kept prefix have their earlier
    /// member committed by monotonicity of the commit index.
    #[verifier::rlimit(30)]
    proof fn lemma_conf_committed_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), ConfCommitted(ds), AppendConfCommitted(ds), ConfIndexOk(ds),
            AppendEntriesFromTermLog(ds), LeadersOwnTermLogs(ds), // [S8] lemma_accept_core
        ensures ConfCommitted(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        if conf_eager_of(ds) { assert(conf_eager_of(ds_)); return; }   // [S9] at commit only
        assert(!c.conf_eager);
        lemma_conf_change_facts(ds, ds_, st);
        assert(conf_committed_log(s.log, s.commit_index));
        assert(conf_committed_log(s_.log, s_.commit_index)) by {
            if st.kind is ClientRequest {
                assert forall |j1: int, j2: int| #![trigger is_conf_entry(s_.log, j1), is_conf_entry(s_.log, j2)]
                    is_conf_entry(s_.log, j1) && is_conf_entry(s_.log, j2) && j1 < j2 implies s_.commit_index >= j1 by {
                    assert(j2 <= s.log.len());
                    assert(is_conf_entry(s.log, j1) && is_conf_entry(s.log, j2));
                }
            } else if st.kind is ProposeConfChange {
                assert(LProposeConfChange(s, s_, c, st.kind->ProposeConfChange_change, st.sent));
                assert forall |j1: int, j2: int| #![trigger is_conf_entry(s_.log, j1), is_conf_entry(s_.log, j2)]
                    is_conf_entry(s_.log, j1) && is_conf_entry(s_.log, j2) && j1 < j2 implies s_.commit_index >= j1 by {
                    assert(is_conf_entry(s.log, j1));
                    if j2 <= s.log.len() { assert(is_conf_entry(s.log, j2)); }
                    else {
                        // confs_applied: no configuration entry beyond conf_index <= commit_index
                        assert(!conf_entry_at(s, j1) || j1 <= s.conf_index);
                        assert(conf_entry_at(s, j1));
                        assert(0 <= s.conf_index <= s.commit_index);
                    }
                }
            } else if st.kind is FollowerAppend {
                let pkt = kind_pkt(st.kind).unwrap();
                let m = pkt.msg;
                let tt = m->AppendEntries_term;
                let prev = m->AppendEntries_prev_index;
                let et = m->AppendEntries_entry_term;
                let lc = m->AppendEntries_leader_commit;
                let has_e = m->AppendEntries_has_entry;
                assert(s_.log == ae_log_after(s, prev, et, m->AppendEntries_value, m->AppendEntries_entry_change, has_e));
                lemma_accept_core(ds, ds_, st); // [S8]
                assert(accept_post_core(ds, s, s_, c, m, st.sent, false));
                if !has_e || (prev < s.log.len() && s.log[prev].term == et) {
                    assert(s_.log == s.log);
                } else {
                    // a push at prev (prev == len, or a truncation to prev): the new
                    // entry sits at prev + 1; the kept prefix is s.log.take(prev)
                    let e = LLogEntry { term: et, value: m->AppendEntries_value, change: m->AppendEntries_entry_change };
                    assert(s_.log == s.log.take(prev).push(e) || s_.log == s.log.push(e));
                    assert(s_.log.len() == prev + 1);
                    assert forall |k: int| 0 <= k < prev implies #[trigger] s_.log[k] == s.log[k] by {}
                    assert forall |j1: int, j2: int| #![trigger is_conf_entry(s_.log, j1), is_conf_entry(s_.log, j2)]
                        is_conf_entry(s_.log, j1) && is_conf_entry(s_.log, j2) && j1 < j2 implies s_.commit_index >= j1 by {
                        assert(j1 <= prev);
                        assert(is_conf_entry(s.log, j1));
                        if j2 <= prev {
                            assert(is_conf_entry(s.log, j2));
                            assert(s.commit_index >= j1);
                        } else {
                            // j2 == prev + 1: the carried entry is a configuration entry
                            assert(j2 == prev + 1);
                            assert(!(m->AppendEntries_entry_change is NoChange));
                            // [S6, S6'] a configuration entry's payload binds the commit's lower end
                            assert(s_.commit_index >= ae_commit_after(s, lc, prev + ae_entry_count(has_e)));
                            // j1 is a configuration entry of the sender's term log
                            assert(prefix_eq(s_.log, ds.term_log[tt], prev + 1));
                            assert(is_conf_entry(ds.term_log[tt], j1));
                            assert(lc >= j1);
                            assert(s_.commit_index >= j1);
                        }
                    }
                }
            } else if st.kind is InstallSnapshot && s_.log != s.log {
                // [A10] the installed log is committed whole
                assert(s_.commit_index == s_.log.len());
                assert forall |j1: int, j2: int| #![trigger is_conf_entry(s_.log, j1), is_conf_entry(s_.log, j2)]
                    is_conf_entry(s_.log, j1) && is_conf_entry(s_.log, j2) && j1 < j2 implies s_.commit_index >= j1 by {}
            } else if st.kind is RejectAppend && s_.log != s.log {
                // [S3] the kept prefix's configuration entries are the old log's
                lemma_reject_truncation_facts(ds, ds_, st);
                assert forall |j1: int, j2: int| #![trigger is_conf_entry(s_.log, j1), is_conf_entry(s_.log, j2)]
                    is_conf_entry(s_.log, j1) && is_conf_entry(s_.log, j2) && j1 < j2 implies s_.commit_index >= j1 by {
                    assert(s_.log[j1 - 1] == s.log[j1 - 1]);
                    assert(s_.log[j2 - 1] == s.log[j2 - 1]);
                    assert(is_conf_entry(s.log, j1) && is_conf_entry(s.log, j2));
                }
            } else if st.kind is Restart {
                // [S8-2] K13: the saved committed index covers every superseded configuration entry
                assert(conf_committed_log(s_.log, s_.commit_index));
            } else {
                assert(s_.log == s.log) by {
                    if st.kind is FollowerHeartbeat {
                        let m = kind_pkt(st.kind).unwrap().msg;
                        assert(LFollowerHeartbeat(s, s_, c, m->AppendEntries_term, m->AppendEntries_leader_commit, m->AppendEntries_read_ctx, st.sent));
                    }
                }
            }
        }
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies
            conf_committed_log(ds_.server_states[i].log, ds_.server_states[i].commit_index) by {
            if i != st.server_id { assert(ds_.server_states[i] == ds.server_states[i]); }
        }
    }

    #[verifier::rlimit(30)]
    proof fn lemma_append_conf_committed_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), AppendConfCommitted(ds), ConfCommitted(ds), AppendEntriesFromTermLog(ds), LeadersOwnTermLogs(ds),
        ensures AppendConfCommitted(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        if conf_eager_of(ds) { assert(conf_eager_of(ds_)); return; }   // [S9] at commit only
        assert(!c.conf_eager);
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)]
            ds_.network.contains(p)
            && p.msg is AppendEntries
            && p.msg->AppendEntries_has_entry
            && !(p.msg->AppendEntries_entry_change is NoChange)
            && ds_.term_log.dom().contains(p.msg->AppendEntries_term)
            implies (forall |j1: int| #![trigger is_conf_entry(ds_.term_log[p.msg->AppendEntries_term], j1)]
                    is_conf_entry(ds_.term_log[p.msg->AppendEntries_term], j1)
                    && j1 <= p.msg->AppendEntries_prev_index
                    ==> p.msg->AppendEntries_leader_commit >= j1) by {
            let tt = p.msg->AppendEntries_term;
            let prev = p.msg->AppendEntries_prev_index;
            if ds.network.contains(p) {
                // an old packet: the term log only grew
                assert(ds.term_log.dom().contains(tt));
                assert(prefix_eq(ds_.term_log[tt], ds.term_log[tt], ds.term_log[tt].len() as int));
                assert(prev + 1 <= ds.term_log[tt].len());
                assert forall |j1: int| #![trigger is_conf_entry(ds_.term_log[tt], j1)]
                    is_conf_entry(ds_.term_log[tt], j1) && j1 <= prev implies p.msg->AppendEntries_leader_commit >= j1 by {
                    assert(ds_.term_log[tt][j1 - 1] == ds.term_log[tt][j1 - 1]);
                    assert(is_conf_entry(ds.term_log[tt], j1));
                }
            } else {
                // a new packet: sent by the stepping server in this step
                assert(p.src == st.server_id);
                assert(exists |i: int| 0 <= i < st.sent.len() && p.msg == st.sent[i]);
                lemma_append_packet_kind(ds, ds_, st, p);
                match st.kind {
                    StepKind::SendAppend { follower, entry_term, value, entry_change, prev: pli, prev_term, has_entry, leader_commit, .. } => {
                        assert(kind_holds(st.kind, ds, st.server_id, s, s_, c, st.sent));
                        assert(st.sent.len() == 1 && p.msg == st.sent[0]);
                        assert(pli == prev && has_entry && leader_commit == s.commit_index);
                    },
                    _ => { assert(false); },
                }
                assert(s.role is Leader);
                assert(tt == s.current_term);
                // [S8] the term log is the published prefix of the leader's log
                let tl = ds_.term_log[tt];
                assert(tl == s_.log.take(tl.len() as int) && tl.len() <= s_.log.len());
                assert(s_.log == s.log);
                assert(p.msg->AppendEntries_leader_commit == s.commit_index);
                assert(is_conf_entry(s.log, prev + 1));
                assert forall |j1: int| #![trigger is_conf_entry(ds_.term_log[tt], j1)]
                    is_conf_entry(ds_.term_log[tt], j1) && j1 <= prev implies p.msg->AppendEntries_leader_commit >= j1 by {
                    assert(tl[j1 - 1] == s.log[j1 - 1]);
                    assert(is_conf_entry(s.log, j1) && is_conf_entry(s.log, prev + 1));
                    assert(conf_committed_log(s.log, s.commit_index));
                }
            }
        }
    }

    #[verifier::rlimit(30)]
    /// A step whose sends include an AppendEntries is a leader send.
    proof fn lemma_append_packet_kind(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, p: LRaftPacket)
        requires
            step_ok(ds, ds_, st),
            exists |i: int| 0 <= i < st.sent.len() && p.msg == st.sent[i],
            p.msg is AppendEntries,
        ensures st.kind is SendAppend,
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let i = choose |i: int| 0 <= i < st.sent.len() && p.msg == st.sent[i];
        match st.kind {
            StepKind::SendAppend { .. } => {},
            StepKind::ReadRequest { ctx, tag, read_index, has_origin, origin } => {
                lemma_read_request_sends(s, s_, c, ctx, tag, read_index, has_origin, origin, st.sent, i);
            },
            StepKind::ReadRecvAck { term, ctx, voter, lo, .. } => {
                lemma_read_recv_ack_sends(s, s_, c, term, ctx, voter, lo, st.sent, i);
            },
            StepKind::ReadAnswer { ctx } => {
                lemma_read_answer_sends(s, s_, c, ctx, st.sent, i);
            },
            StepKind::Timeout => { assert(st.sent[0] is RequestVote); },
            StepKind::GrantVote { .. } => { assert(st.sent[0] is VoteResponse); },
            StepKind::RejectVote { .. } => { assert(st.sent[0] is VoteResponse); },
            StepKind::FollowerHeartbeat { .. } => { assert(st.sent[0] is AppendResponse); },
            StepKind::FollowerAppend { .. } => { assert(st.sent[0] is AppendResponse); },
            StepKind::RejectAppend { .. } => { assert(st.sent[0] is AppendResponse); },
            StepKind::StaleAppend { .. } => { assert(st.sent[0] is AppendResponse); },
            StepKind::ShareCommit { .. } => { assert(st.sent[0] is CommitInfo); },
            _ => { assert(st.sent.len() == 0); },
        }
    }

    proof fn lemma_conf_lag_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), ConfLag(ds), ConfCommitted(ds), ConfIndexOk(ds),
            conf_eager_of(ds) ==> ConfIndexOk(ds_),   // [S9]
        ensures ConfLag(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        if conf_eager_of(ds) {
            // [S9] the active entry is the last one of the log
            assert(init_config_of(ds_) == init_config_of(ds) && conf_eager_of(ds_));
            assert forall |i: int| #![trigger ds_.server_states[i]]
                0 <= i < ds_.num_servers && !(ds_.server_states[i].role is Follower) implies
                conf_lag_log(ds_.server_states[i].log, ds_.server_states[i].conf_index) by {
                let si = ds_.server_states[i];
                assert(conf_srv_ok(init_config_of(ds_), true, si));
                lemma_last_conf_index_facts(si.log);
                assert forall |j1: int, j2: int| #![trigger is_conf_entry(si.log, j1), is_conf_entry(si.log, j2)]
                    is_conf_entry(si.log, j1) && is_conf_entry(si.log, j2) && j1 < j2 implies si.conf_index >= j1 by {
                    if j2 > si.conf_index { assert(!is_conf_entry(si.log, j2)); }
                }
            }
            return;
        }
        assert(!c.conf_eager);
        lemma_conf_change_facts(ds, ds_, st);
        assert(!(s_.role is Follower) ==> conf_lag_log(s_.log, s_.conf_index)) by {
            if s_.role is Follower {}
            else if st.kind is Timeout {
                assert(LTimeout(s, s_, c, s_.current_term, st.sent) && timeout_ok(s, c));
                assert(s_.log == s.log && s_.conf_index == s.conf_index);
                assert(conf_committed_log(s.log, s.commit_index));
                assert forall |j1: int, j2: int| #![trigger is_conf_entry(s_.log, j1), is_conf_entry(s_.log, j2)]
                    is_conf_entry(s_.log, j1) && is_conf_entry(s_.log, j2) && j1 < j2 implies s_.conf_index >= j1 by {
                    assert(s.commit_index >= j1);
                    if j1 > s.conf_index {
                        assert(!conf_entry_at(s, j1));
                        assert(false);
                    }
                }
            } else if st.kind is ProposeConfChange {
                assert(LProposeConfChange(s, s_, c, st.kind->ProposeConfChange_change, st.sent));
                assert(conf_lag_log(s.log, s.conf_index));
                assert forall |j1: int, j2: int| #![trigger is_conf_entry(s_.log, j1), is_conf_entry(s_.log, j2)]
                    is_conf_entry(s_.log, j1) && is_conf_entry(s_.log, j2) && j1 < j2 implies s_.conf_index >= j1 by {
                    assert(is_conf_entry(s.log, j1));
                    if j2 <= s.log.len() { assert(is_conf_entry(s.log, j2)); }
                    else { assert(conf_entry_at(s, j1)); assert(j1 <= s.conf_index); }
                }
            } else if st.kind is ApplyConfChange {
                assert(!(s.role is Follower));
                assert(s_.log == s.log && s_.conf_index > s.conf_index);
            } else if st.kind is Restart {
                // [S8-2] a resumed leader keeps its applied index and the durable prefix of its log
                assert(st.kind->Restart_resume && s.role is Leader);
                assert(s_.log == s.log.take(s.durable_len));
                assert(conf_lag_log(s.log, s.conf_index));
                // [S9] the cut keeps the configuration, or reverts it to the last configuration
                // entry of the durable prefix
                assert(c.init_config == init_config_of(ds) && c.conf_eager == conf_eager_of(ds));
                assert(conf_srv_ok(c.init_config, conf_eager_of(ds), s));
                assert(c.init_config != Set::<int>::empty()) by { assert(c.init_config.len() > 0); }
                assert forall |j: int| #![trigger s_.log[j]] 0 <= j < s.durable_len implies s_.log[j] == s.log[j] by {}
                assert(conf_committed_log(s.log, s.commit_index));
                lemma_conf_srv_cut(c, conf_eager_of(ds), s, s_, s.durable_len);
                lemma_last_conf_index_facts(s_.log);
                assert forall |j1: int, j2: int| #![trigger is_conf_entry(s_.log, j1), is_conf_entry(s_.log, j2)]
                    is_conf_entry(s_.log, j1) && is_conf_entry(s_.log, j2) && j1 < j2 implies s_.conf_index >= j1 by {
                    assert(s_.log[j1 - 1] == s.log[j1 - 1] && s_.log[j2 - 1] == s.log[j2 - 1]);
                    assert(is_conf_entry(s.log, j1) && is_conf_entry(s.log, j2));
                    if s_.conf_index != s.conf_index { assert(j2 <= s_.conf_index); }
                }
            } else {
                // every other kind that leaves the server a candidate or a leader
                // keeps its log (a client request pushes a command) and its applied index
                assert(!(s.role is Follower)) by {
                    match st.kind {
                        StepKind::Timeout => {},
                        StepKind::LoadConfig => {},
                        StepKind::ApplyConfChange { .. } => {},
                        StepKind::ClientRequest { .. } => {},
                        StepKind::ProposeConfChange { .. } => {},
                        StepKind::SendAppend { .. } => {},
                        StepKind::AdvanceCommit { .. } => {},
                        StepKind::BecomeLeader => {},
                        StepKind::StepAside => {},
                        StepKind::StepDown { .. } => {},
                        StepKind::GrantVote { .. } => {},
                        StepKind::RejectVote { .. } => {},
                        StepKind::LearnCommit { .. } => {},
                        StepKind::ReceiveVoteGranted { .. } => {},
                        StepKind::FollowerHeartbeat { .. } => {},
                        StepKind::FollowerAppend { .. } => {},
                        StepKind::RejectAppend { .. } => {},
                        StepKind::StaleAppend { .. } => {},
                        StepKind::HandleAppendResponse { .. } => {},
                        StepKind::HandleAppendReject { .. } => {},
                        StepKind::ShareCommit { .. } => {},
                        StepKind::ReadRequest { .. } => {},
                        StepKind::ReadRecvAck { .. } => {},
                        StepKind::ReadAnswer { .. } => {},
                        StepKind::TakeReadAnswer { .. } => {}, // [A13]
                        StepKind::SendSnapshot { .. } => {},
                        StepKind::InstallSnapshot { .. } => { assert(s_ == s); }, // [A10] a follower's step; [S11] else a stale refusal
                        StepKind::Flush { .. } => {}, // [S8]
                        StepKind::Restart { .. } => { assert(false); }, // [S8-2] handled above
                    }
                }
                assert(conf_lag_log(s.log, s.conf_index));
                assert(s_.conf_index == s.conf_index);
                if st.kind is ClientRequest {
                    assert forall |j1: int, j2: int| #![trigger is_conf_entry(s_.log, j1), is_conf_entry(s_.log, j2)]
                        is_conf_entry(s_.log, j1) && is_conf_entry(s_.log, j2) && j1 < j2 implies s_.conf_index >= j1 by {
                        assert(j2 <= s.log.len());
                        assert(is_conf_entry(s.log, j1) && is_conf_entry(s.log, j2));
                    }
                } else {
                    assert(s_.log == s.log);
                }
            }
        }
        assert forall |i: int| #![trigger ds_.server_states[i]]
            0 <= i < ds_.num_servers && !(ds_.server_states[i].role is Follower) implies
            conf_lag_log(ds_.server_states[i].log, ds_.server_states[i].conf_index) by {
            if i != st.server_id { assert(ds_.server_states[i] == ds.server_states[i]); }
        }
    }

    // =====================================================================
    // The term records and the certificates
    // =====================================================================

    /// The membership records move only at an election (term_config /
    /// term_conf_index) and at an election or a leader commit (the commit
    /// configuration); the certificates grow only when commit_log does.
    pub open spec fn record_change_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step) -> bool {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let t = s_.current_term;
        &&& ds_.term_config == (if became_leader(s, s_) { ds.term_config.insert(t, s_.config) } else { ds.term_config })
        &&& ds_.term_conf_index == (if became_leader(s, s_) { ds.term_conf_index.insert(t, s_.conf_index) } else { ds.term_conf_index })
        &&& ds_.term_commit_config == (if became_leader(s, s_) || leader_committed(s, s_) { ds.term_commit_config.insert(t, s.config) } else { ds.term_commit_config })
        &&& ds_.term_commit_conf_index == (if became_leader(s, s_) || leader_committed(s, s_) { ds.term_commit_conf_index.insert(t, s.conf_index) } else { ds.term_commit_conf_index })
        &&& ds_.term_outgoing == (if became_leader(s, s_) { ds.term_outgoing.insert(t, s_.outgoing) } else { ds.term_outgoing })
        &&& ds_.term_commit_outgoing == (if became_leader(s, s_) || leader_committed(s, s_) { ds.term_commit_outgoing.insert(t, s.outgoing) } else { ds.term_commit_outgoing })
        &&& ds_.term_voters == (if became_leader(s, s_) { ds.term_voters.insert(t, s_.votes_granted) } else { ds.term_voters })
        &&& ds_.term_commit_quorum == (if became_leader(s, s_) {
                ds.term_commit_quorum.insert(t, voters_of(s_))
            } else if leader_committed(s, s_) {
                ds.term_commit_quorum.insert(t, replicators(s, st_c(ds, st), s_.commit_index))
            } else { ds.term_commit_quorum })
        &&& ds_.term_commit == (if became_leader(s, s_) { ds.term_commit.insert(t, 0int) }
                else if leader_committed(s, s_) { ds.term_commit.insert(t, s_.commit_index) } else { ds.term_commit })
        &&& ds_.conf_certs == (if leader_committed(s, s_) && s_.commit_index > ds.commit_log.len() {
                add_conf_certs(ds.conf_certs, s_.log, ds.commit_log.len() as int, s_.commit_index, step_cert(ds, ds_, st))
            } else { ds.conf_certs })
        &&& ds_.term_conf_certs == (if leader_committed(s, s_) {
                add_term_conf_certs(ds.term_conf_certs, s_.log, s.commit_index, s_.commit_index, step_cert(ds, ds_, st))
            } else { ds.term_conf_certs })
        &&& (became_leader(s, s_) ==> !ds.term_log.dom().contains(t) && st.kind is BecomeLeader && s.role is Candidate
                && s_.log == s.log && s_.config == s.config && s_.outgoing == s.outgoing && s_.conf_index == s.conf_index && s_.commit_index == s.commit_index
                && s_.votes_granted == s.votes_granted && s_.current_term == s.current_term)
        &&& (leader_committed(s, s_) ==> st.kind is AdvanceCommit && s_.commit_index == st.kind->AdvanceCommit_nci
                && s_.log == s.log && s_.config == s.config && s_.outgoing == s.outgoing && s_.conf_index == s.conf_index && ds.term_log.dom().contains(t)
                && ds.term_leader[t] == st.server_id && s.current_term == t)
        &&& (ds_.vote_log.dom().contains((st.server_id, t)) && became_leader(s, s_) ==> ds_.vote_log[(st.server_id, t)] == s.log)
        // [S9] the log behind the commit record, and the barrier
        &&& ds_.term_commit_log == (if became_leader(s, s_) || leader_committed(s, s_) { ds.term_commit_log.insert(t, s.log) } else { ds.term_commit_log })
        &&& ds_.term_barrier == (if leader_committed(s, s_) && !ds.term_barrier.dom().contains(t) {
                ds.term_barrier.insert(t, step_cert(ds, ds_, st))
            } else { ds.term_barrier })
        &&& ds_.term_barrier_log == (if leader_committed(s, s_) && !ds.term_barrier.dom().contains(t) {
                ds.term_barrier_log.insert(t, s.log)
            } else { ds.term_barrier_log })
    }

    /// The certificate a leader commit writes.
    pub open spec fn step_cert(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step) -> LConfCert {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        LConfCert {
            term: s_.current_term, config: s.config, outgoing: s.outgoing, conf_index: s.conf_index,
            quorum: replicators(s, st_c(ds, st), s_.commit_index), commit: s_.commit_index,
        }
    }

    pub proof fn lemma_record_change_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), election_inv(ds), TermLogsWellFormed(ds), LeadersOwnTermLogs(ds), TermVotersOk(ds), CandidatesFrozen(ds),
            VotesGrantedAreServers(ds), VotersVotedForCandidate(ds), OneVotePerTermInNetwork(ds), VoteResponseIntegrity(ds),
            CandidateOrLeaderVotedForSelfId(ds),
        ensures record_change_facts(ds, ds_, st),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let t = s_.current_term;
        assert(ghost_step(ds, ds_, st.server_id, s, s_, c, st.sent));
        lemma_conf_change_facts(ds, ds_, st);
        if became_leader(s, s_) {
            lemma_no_second_election(ds, ds_, st);
            lemma_leader_frame(ds, ds_, st);
            assert(st.kind is BecomeLeader) by {
                if !(st.kind is BecomeLeader) { assert(false); }
            }
            if ds.vote_log.dom().contains((st.server_id, t)) {
                assert(ds.vote_log[(st.server_id, t)] == s.log);
            }
        }
        if leader_committed(s, s_) {
            lemma_leader_frame(ds, ds_, st);
            assert(st.kind is AdvanceCommit) by { if !(st.kind is AdvanceCommit) { assert(false); } }
        }
    }

    /// A term that appears in the records is the stepping server's election.
    pub proof fn lemma_new_term_is_election(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st), LeadersOwnTermLogs(ds),
            ds_.term_log.dom().contains(t), !ds.term_log.dom().contains(t),
        ensures
            became_leader(st_s(ds, st), ds_.server_states[st.server_id]),
            t == ds_.server_states[st.server_id].current_term,
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        assert(s_.role is Leader) by { if !(s_.role is Leader) { assert(ds_.term_log == ds.term_log); } }
        assert(ds_.term_log == ds.term_log.insert(s_.current_term, s_.log));
        assert(t == s_.current_term);
        if !became_leader(s, s_) {
            assert(s.role is Leader);
            lemma_leader_frame(ds, ds_, st);
            assert(s.current_term == t);
            assert(ds.term_log.dom().contains(t));
        }
    }

    // ---- TermConfigOk ----------------------------------------------------

    /// The new election record of the step (the term the server just won).
    proof fn lemma_term_config_rec_new(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            !conf_eager_of(ds),
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            became_leader(st_s(ds, st), ds_.server_states[st.server_id]),
            ConfIndexOk(ds), ConfLag(ds), ServerCommitPrefix(ds), CommitIndexBounded(ds),
            TermLogsWellFormed(ds_),
        ensures term_config_rec(ds_, ds_.server_states[st.server_id].current_term),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        let t = s_.current_term;
        assert(init_config_of(ds_) == init_config_of(ds));
        assert(ds_.term_log.dom().contains(t));
        assert(ds_.term_leader[t] == sid);
        let k = s.conf_index;
        let cfg = s.config;
        let elog = ds_.vote_log[(sid, t)];
        assert(elog == s.log);
        assert(ds_.term_config[t] == cfg && ds_.term_conf_index[t] == k && ds_.term_voters[t] == s.votes_granted);
        assert(LBecomeLeader(s, s_, c, st.sent));
        assert(election_quorum_ok(s));
        assert(0 <= k <= s.commit_index <= s.log.len());
        assert(cfg.len() > 0) by {
            if cfg.len() == 0 {
                assert(s.votes_granted.intersect(cfg).subset_of(cfg));
                vstd::set_lib::lemma_len_subset(s.votes_granted.intersect(cfg), cfg);
            }
        }
        assert(loaded(s));
        assert(conf_srv_ok(init_config_of(ds), false, s));
        lemma_conf_chain_point(ds, false, s);
        assert(cfg == chain(ds, k));
        assert(k <= ds.commit_log.len());
        lemma_chain_stable(ds, ds_, k);
        assert(prefix_eq(s.log, ds.commit_log, s.commit_index));
        lemma_prefix_eq_shrink(s.log, ds.commit_log, s.commit_index, k);
        assert(prefix_eq(elog, ds_.commit_log, k)) by {
            assert(prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int));
        }
        assert(conf_lag_log(s.log, k));
        lemma_quorum_of_votes(s.votes_granted, s.config, s.outgoing);
        // no own commit yet
        assert(ds_.term_commit[t] == 0);
        // the election point was committed by an earlier term
        if k > 0 {
            assert(s.commit_index > 0);
            let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                ds.term_log.dom().contains(t2) && t2 <= s.current_term && s.commit_index <= ds.term_commit[t2];
            assert(t2 != t);
            assert(ds_.term_log.dom().contains(t2));
            assert(ds_.term_commit[t2] == ds.term_commit[t2]);
            assert(ds_.term_log.dom().contains(t2) && t2 < t && k <= ds_.term_commit[t2]);
        }
        // the term log is the election log itself
        assert(ds_.term_log[t] == s.log);
    }

    /// An election record that existed before the step: unchanged, over an
    /// extended commit_log.
    proof fn lemma_term_config_rec_old(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            !conf_eager_of(ds),
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            ds.term_log.dom().contains(t),
            term_config_rec(ds, t),
            ConfIndexOk(ds), TermVotersOk(ds),
        ensures term_config_rec(ds_, t),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        assert(init_config_of(ds_) == init_config_of(ds));
        assert(!became_leader(s, s_) || t != s_.current_term);
        // the leader's own commits run past its election point
        assert(ds_.term_commit[t] > 0 ==> ds.term_conf_index[t] <= ds_.term_commit[t]) by {
            if ds_.term_commit[t] != ds.term_commit[t] {
                assert(leader_committed(s, s_) && t == s_.current_term);
                assert(s.role is Leader && s.current_term == t);
                assert(ds.term_conf_index[t] <= s.conf_index);
                assert(s.conf_index <= s.commit_index);
                assert(ds_.term_commit[t] == s_.commit_index);
            }
        }
        // the earlier committing term persists
        if ds.term_conf_index[t] > 0 {
            let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                ds.term_log.dom().contains(t2) && t2 < t && ds.term_conf_index[t] <= ds.term_commit[t2];
            assert(ds_.term_log.dom().contains(t2) && ds_.term_commit[t2] >= ds.term_commit[t2]);
        }
        // beyond the election log, only entries of the term
        assert forall |i: int| #![trigger ds_.term_log[t][i]]
            ds.vote_log[(ds.term_leader[t], t)].len() <= i < ds_.term_log[t].len() implies ds_.term_log[t][i].term == t by {
            if i < ds.term_log[t].len() {
                assert(ds_.term_log[t][i] == ds.term_log[t][i]);
            } else {
                // [S8] the entries published beyond the old prefix are of term t
                assert(ds_.term_log[t] != ds.term_log[t]);
            }
        }
        assert(ds_.term_config[t] == ds.term_config[t]);
        assert(ds_.term_conf_index[t] == ds.term_conf_index[t]);
        assert(ds_.term_voters[t] == ds.term_voters[t]);
        assert(ds_.term_leader[t] == ds.term_leader[t]);
        let l = ds.term_leader[t];
        let k = ds.term_conf_index[t];
        assert(ds_.vote_log[(l, t)] == ds.vote_log[(l, t)]) by {
            assert(ds.vote_log.dom().contains((l, t)));
        }
        let elog = ds.vote_log[(l, t)];
        assert(prefix_eq(elog, ds.commit_log, k));
        assert(k <= ds.commit_log.len());
        lemma_chain_stable(ds, ds_, k);
        assert(prefix_eq(elog, ds_.commit_log, k)) by {
            assert(prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int));
        }
    }

    #[verifier::rlimit(30)]
    proof fn lemma_term_config_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            TermConfigOk(ds), ConfIndexOk(ds), ConfLag(ds), ServerCommitPrefix(ds), CommitIndexBounded(ds),
            TermLogsWellFormed(ds_), TermVotersOk(ds), LeadersOwnTermLogs(ds),
            election_inv(ds), // [S9]
        ensures TermConfigOk(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let tn = s_.current_term;
        if conf_eager_of(ds) {
            lemma_term_config_ok_inductive_e(ds, ds_, st);
            return;
        }
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)] ds_.term_log.dom().contains(t)
            implies term_config_rec(ds_, t) by {
            if ds.term_log.dom().contains(t) {
                lemma_term_config_rec_old(ds, ds_, st, t);
            } else {
                lemma_new_term_is_election(ds, ds_, st, t);
                lemma_term_config_rec_new(ds, ds_, st);
            }
        }
    }

    // ---- TermCommitConfigOk ---------------------------------------------

    /// The commit record written by the step (an election or a leader commit).
    #[verifier::spinoff_prover]   // [S6'] isolated: the step context grew and pushed it past the rolling release's limit
    proof fn lemma_term_commit_config_rec_new(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            !conf_eager_of(ds),
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            became_leader(st_s(ds, st), ds_.server_states[st.server_id])
                || leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            ConfIndexOk(ds), ConfLag(ds), ServerCommitPrefix(ds), CommitIndexBounded(ds),
            TermLogsWellFormed(ds_),
        ensures term_commit_config_rec(ds_, ds_.server_states[st.server_id].current_term),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let t = s_.current_term;
        assert(init_config_of(ds_) == init_config_of(ds));
        assert(ds_.term_log.dom().contains(t));
        let k = s.conf_index;
        let cfg = s.config;
        assert(ds_.term_commit_config[t] == cfg && ds_.term_commit_conf_index[t] == k);
        // [S8] the term log is the published prefix of the leader's log, past the commit
        let tl_ = ds_.term_log[t];
        assert(tl_ == s_.log.take(tl_.len() as int) && tl_.len() <= s_.log.len() && s_.commit_index <= tl_.len());
        assert(s_.log == s.log);
        assert forall |i: int| #![trigger tl_[i]] #![trigger s.log[i]] 0 <= i < tl_.len() implies tl_[i] == s.log[i] by {}
        assert(0 <= k <= s.commit_index <= s.log.len());
        assert(k <= ds.commit_log.len());
        if became_leader(s, s_) {
            assert(LBecomeLeader(s, s_, c, st.sent));
            assert(election_quorum_ok(s));
            assert(cfg.len() > 0) by {
                if cfg.len() == 0 {
                    assert(s.votes_granted.intersect(cfg).subset_of(cfg));
                    vstd::set_lib::lemma_len_subset(s.votes_granted.intersect(cfg), cfg);
                }
            }
            assert(ds_.term_commit_quorum[t] == voters_of(s));
            assert(voters_of(s).intersect(s.config) =~= s.config);
            assert(voters_of(s).intersect(s.outgoing) =~= s.outgoing);
            assert(quorum_ok(voters_of(s), s.config, s.outgoing)) by {
                if !stable(s.outgoing) {
                    assert(s.outgoing.len() > 0) by { if s.outgoing.len() == 0 { s.outgoing.lemma_len0_is_empty(); } }
                }
            }
            lemma_quorum_of_votes(voters_of(s), s.config, s.outgoing);
            assert(voters_of(s).intersect(s.config.union(s.outgoing)) =~= voters_of(s));
            assert(is_quorum_of(voters_of(s), cfg, s.outgoing));
            assert(ds_.term_commit[t] == 0);
        } else {
            let nci = st.kind->AdvanceCommit_nci;
            let q = replicators(s, c, nci);
            lemma_quorum_of_replicators(s, c, nci);
            assert(is_quorum_of(q, cfg, s.outgoing));
            assert(ds_.term_commit[t] == nci);
            assert(conf_lag_log(s.log, k));
        }
        assert(loaded(s)) by { if !loaded(s) { assert(cfg == Set::<int>::empty()); assert(cfg.len() == 0); } }
        assert(conf_srv_ok(init_config_of(ds), false, s));
        lemma_conf_chain_point(ds, false, s);
        assert(cfg == chain(ds, k));
        lemma_chain_stable(ds, ds_, k);
        // [S8] the record's clauses on the published prefix
        assert(k <= s_.commit_index <= tl_.len());
        assert(k > 0 ==> is_conf_entry(tl_, k)) by {
            if k > 0 { assert(is_conf_entry(s.log, k)); assert(tl_[k - 1] == s.log[k - 1]); }
        }
        assert forall |j1: int, j2: int| #![trigger is_conf_entry(tl_, j1), is_conf_entry(tl_, j2)]
            is_conf_entry(tl_, j1) && is_conf_entry(tl_, j2) && j1 < j2 <= ds_.term_commit[t] implies k >= j1 by {
            assert(tl_[j1 - 1] == s.log[j1 - 1] && tl_[j2 - 1] == s.log[j2 - 1]);
            assert(is_conf_entry(s.log, j1) && is_conf_entry(s.log, j2));
            assert(conf_lag_log(s.log, k));
        }
    }

    /// A commit record that the step does not rewrite: the term log only grew.
    proof fn lemma_term_commit_config_rec_old(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            !conf_eager_of(ds),
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            ds.term_log.dom().contains(t),
            term_commit_config_rec(ds, t),
            !((became_leader(st_s(ds, st), ds_.server_states[st.server_id])
                || leader_committed(st_s(ds, st), ds_.server_states[st.server_id]))
              && t == ds_.server_states[st.server_id].current_term),
            TermLogsWellFormed(ds), TermLogsWellFormed(ds_),
        ensures term_commit_config_rec(ds_, t),
    {
        assert(init_config_of(ds_) == init_config_of(ds));
        assert(ds_.term_commit_config[t] == ds.term_commit_config[t]);
        assert(ds_.term_commit_conf_index[t] == ds.term_commit_conf_index[t]);
        assert(ds_.term_commit_quorum[t] == ds.term_commit_quorum[t]);
        assert(ds_.term_commit[t] == ds.term_commit[t]);
        let k = ds.term_commit_conf_index[t];
        let n = ds.term_commit[t];
        assert(k <= ds.commit_log.len());
        lemma_chain_stable(ds, ds_, k);
        // the term log only grew: its prefix up to n (and k) is unchanged
        assert(prefix_eq(ds_.term_log[t], ds.term_log[t], ds.term_log[t].len() as int));
        assert(n <= ds.term_log[t].len());
        if k > 0 { assert(ds_.term_log[t][k - 1] == ds.term_log[t][k - 1]); }
        assert forall |j1: int, j2: int| #![trigger is_conf_entry(ds_.term_log[t], j1), is_conf_entry(ds_.term_log[t], j2)]
            is_conf_entry(ds_.term_log[t], j1) && is_conf_entry(ds_.term_log[t], j2) && j1 < j2 <= n implies k >= j1 by {
            assert(ds_.term_log[t][j1 - 1] == ds.term_log[t][j1 - 1]);
            assert(ds_.term_log[t][j2 - 1] == ds.term_log[t][j2 - 1]);
            assert(is_conf_entry(ds.term_log[t], j1) && is_conf_entry(ds.term_log[t], j2));
        }
    }

    #[verifier::rlimit(30)]
    proof fn lemma_term_commit_config_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            TermCommitConfigOk(ds), ConfIndexOk(ds), ConfLag(ds), ServerCommitPrefix(ds), CommitIndexBounded(ds),
            TermLogsWellFormed(ds), TermLogsWellFormed(ds_), LeadersOwnTermLogs(ds),
            election_inv(ds), // [S9]
        ensures TermCommitConfigOk(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let tn = s_.current_term;
        if conf_eager_of(ds) {
            lemma_term_commit_config_ok_inductive_e(ds, ds_, st);
            return;
        }
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)] ds_.term_log.dom().contains(t)
            implies term_commit_config_rec(ds_, t) by {
            if (became_leader(s, s_) || leader_committed(s, s_)) && t == tn {
                lemma_term_commit_config_rec_new(ds, ds_, st);
            } else {
                if !ds.term_log.dom().contains(t) { lemma_new_term_is_election(ds, ds_, st, t); }
                lemma_term_commit_config_rec_old(ds, ds_, st, t);
            }
        }
    }

    // ---- ConfCertsOk / TermConfCertsOk ------------------------------------

    /// `replicated` persists across a step (the leader records are stable and
    /// the network only grows).
    pub proof fn lemma_replicated_persists(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, tt: int, j: int, w: int)
        requires
            step_facts(ds, ds_, st),
            ds.term_log.dom().contains(tt),
            replicated_rec(ds, tt, j, w),
        ensures replicated_rec(ds_, tt, j, w),
    {
        assert(ds_.term_leader[tt] == ds.term_leader[tt]);
        assert(ds_.term_vouched[tt] >= ds.term_vouched[tt]); // [S8] the vouch only grows
        if !(w == ds.term_leader[tt] && j <= ds.term_vouched[tt]) && j != 0 {
            let m = choose |m: int| #![trigger success_response(ds, tt, m, w)] m >= j && success_response(ds, tt, m, w);
            let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                &&& ds.network.contains(p)
                &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
                &&& success && term == tt && follower == w && match_index == m
            };
            assert(ds_.network.contains(p));
            assert(success_response(ds_, tt, m, w));
        }
    }

    /// A certificate stays valid when the records grow: the term log and the
    /// commit record only grow, the chain is stable, replication persists.
    proof fn lemma_cert_ok_persists(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int, j: int, cert: LConfCert)
        requires step_facts(ds, ds_, st), cert_ok(ds, t, j, cert),
        ensures cert_ok(ds_, t, j, cert),
    {
        reveal(cert_ok);
        if conf_eager_of(ds) {
            lemma_cert_ok_e_persists(ds, ds_, st, t, j, cert);
            return;
        }
        assert(init_config_of(ds_) == init_config_of(ds));
        assert(ds_.term_log.dom().contains(t));
        assert(prefix_eq(ds_.term_log[t], ds.term_log[t], ds.term_log[t].len() as int));
        assert(ds_.term_commit[t] >= ds.term_commit[t]);
        assert(ds_.term_log[t][j - 1] == ds.term_log[t][j - 1]);
        assert(ds_.term_log[t][cert.commit - 1] == ds.term_log[t][cert.commit - 1]);
        assert(prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int));
        assert(prefix_eq(ds_.term_log[t], ds_.commit_log, cert.commit)) by {
            assert forall |k: int| #![trigger ds_.term_log[t][k]] #![trigger ds_.commit_log[k]] 0 <= k < cert.commit
                implies ds_.term_log[t][k] == ds_.commit_log[k] by {
                assert(ds_.term_log[t][k] == ds.term_log[t][k]);
                assert(ds.term_log[t][k] == ds.commit_log[k]);
                assert(ds_.commit_log[k] == ds.commit_log[k]);
            }
        }
        lemma_chain_stable(ds, ds_, cert.conf_index);
        assert forall |j1: int, j2: int| #![trigger is_conf_entry(ds_.term_log[t], j1), is_conf_entry(ds_.term_log[t], j2)]
            is_conf_entry(ds_.term_log[t], j1) && is_conf_entry(ds_.term_log[t], j2) && j1 < j2 <= cert.commit
            implies cert.conf_index >= j1 by {
            assert(ds_.term_log[t][j1 - 1] == ds.term_log[t][j1 - 1]);
            assert(ds_.term_log[t][j2 - 1] == ds.term_log[t][j2 - 1]);
            assert(is_conf_entry(ds.term_log[t], j1) && is_conf_entry(ds.term_log[t], j2));
        }
        assert forall |w: int| #![trigger cert.quorum.contains(w)] cert.quorum.contains(w)
            implies 0 <= w < ds_.num_servers && replicated_rec(ds_, t, cert.commit, w) by {
            lemma_replicated_persists(ds, ds_, st, t, cert.commit, w);
        }
    }

    /// [S8] The term-log facts a new certificate reads: the term log is the
    /// published prefix of the leader's log, past the commit; it holds the
    /// configuration entry and the leader's configuration lag up to the commit.
    proof fn lemma_new_cert_term_log_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            step_facts(ds, ds_, st),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            ConfLag(ds),
            st_s(ds, st).commit_index < j <= ds_.server_states[st.server_id].commit_index,
            is_conf_entry(ds_.server_states[st.server_id].log, j),
        ensures ({
            let s = st_s(ds, st);
            let s_ = ds_.server_states[st.server_id];
            let tn = s_.current_term;
            let tl_ = ds_.term_log[tn];
            let nci = s_.commit_index;
            &&& st.kind is AdvanceCommit && nci == st.kind->AdvanceCommit_nci
            &&& s.role is Leader && s.current_term == tn && ds.term_log.dom().contains(tn)
            &&& s_.log == s.log
            &&& ds_.term_log.dom().contains(tn)
            &&& nci <= tl_.len() <= s.log.len()
            &&& forall |i: int| #![trigger tl_[i]] #![trigger s.log[i]] 0 <= i < tl_.len() ==> tl_[i] == s.log[i]
            &&& tl_[nci - 1].term == tn
            &&& is_conf_entry(tl_, j)
            &&& conf_lag_upto(tl_, s.conf_index, nci)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let tn = s_.current_term;
        let nci = s_.commit_index;
        if st.kind is LearnCommit {
            // [S10] a leader learns no configuration entry
            assert(s_.log == s.log);
            assert(s.log[j - 1].change is NoChange);
            assert(false);
        }
        assert(st.kind is AdvanceCommit && nci == st.kind->AdvanceCommit_nci);
        let tl_ = ds_.term_log[tn];
        assert(nci <= tl_.len() <= s.log.len() && tl_ == s.log.take(tl_.len() as int) && s_.log == s.log);
        assert forall |i: int| #![trigger tl_[i]] #![trigger s.log[i]] 0 <= i < tl_.len() implies tl_[i] == s.log[i] by {}
        assert(tl_[nci - 1].term == tn);
        assert(is_conf_entry(tl_, j)) by { assert(tl_[j - 1] == s.log[j - 1]); }
        assert(conf_lag_log(s.log, s.conf_index));
        assert forall |j1: int, j2: int| #![trigger is_conf_entry(tl_, j1), is_conf_entry(tl_, j2)]
            is_conf_entry(tl_, j1) && is_conf_entry(tl_, j2) && j1 < j2 <= nci implies s.conf_index >= j1 by {
            assert(tl_[j1 - 1] == s.log[j1 - 1] && tl_[j2 - 1] == s.log[j2 - 1]);
            assert(is_conf_entry(s.log, j1) && is_conf_entry(s.log, j2));
        }
    }

    /// The certificate a leader commit writes is valid for every
    /// configuration entry it commits past.
    proof fn lemma_new_cert_ok(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            ConfIndexOk(ds), ConfLag(ds), ServerCommitPrefix(ds), ServerCommitPrefix(ds_), TermLogsWellFormed(ds_),
            st_s(ds, st).commit_index < j <= ds_.server_states[st.server_id].commit_index,
            is_conf_entry(ds_.server_states[st.server_id].log, j),
            conf_eager_of(ds) ==> election_inv(ds) && CommitLogOk(ds_),   // [S9]
            conf_eager_of(ds) ==> j >= st_s(ds, st).conf_index || j > ds.commit_log.len(),   // [S9] the step's own entry, or one not committed yet
        ensures cert_ok(ds_, ds_.server_states[st.server_id].current_term, j, step_cert(ds, ds_, st)),
    {
        reveal(cert_ok);
        if conf_eager_of(ds) {
            lemma_new_cert_ok_e(ds, ds_, st, j);
        } else {
            lemma_new_cert_ok_c(ds, ds_, st, j);
        }
    }

    /// The at-commit certificate (A9).
    proof fn lemma_new_cert_ok_c(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            ConfIndexOk(ds), ConfLag(ds), ServerCommitPrefix(ds), ServerCommitPrefix(ds_), TermLogsWellFormed(ds_),
            st_s(ds, st).commit_index < j <= ds_.server_states[st.server_id].commit_index,
            is_conf_entry(ds_.server_states[st.server_id].log, j),
            !conf_eager_of(ds),
        ensures cert_ok_c(ds_, ds_.server_states[st.server_id].current_term, j, step_cert(ds, ds_, st)),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let tn = s_.current_term;
        let nci = s_.commit_index;
        let cert = step_cert(ds, ds_, st);
        assert(init_config_of(ds_) == init_config_of(ds));
        assert(st.kind is AdvanceCommit && nci == st.kind->AdvanceCommit_nci);
        assert(s.role is Leader && s.current_term == tn && ds.term_log.dom().contains(tn));
        // [S8] the term log is the published prefix of the leader's log, past the commit
        lemma_new_cert_term_log_facts(ds, ds_, st, j);
        let tl_ = ds_.term_log[tn];
        assert(ds_.term_commit[tn] == nci);
        assert(tl_[nci - 1].term == tn);
        assert(0 <= s.conf_index <= s.commit_index <= ds.commit_log.len());
        assert(prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int));
        // the committed prefix of the leader is commit_log's (SCP in the post state)
        assert(prefix_eq(s_.log, ds_.commit_log, s_.commit_index));
        let q = replicators(s, c, nci);
        lemma_quorum_of_replicators(s, c, nci);
        assert(is_quorum_of(q, s.config, s.outgoing));
        assert(loaded(s)) by { if !loaded(s) { assert(s.config == Set::<int>::empty()); assert(s.config.len() == 0); } }
        assert(conf_srv_ok(init_config_of(ds), false, s));
        lemma_conf_chain_point(ds, false, s);
        assert(s.config == chain(ds, s.conf_index));
        lemma_chain_stable(ds, ds_, s.conf_index);
        assert(conf_lag_log(s.log, s.conf_index));
        assert forall |w: int| #![trigger q.contains(w)] q.contains(w)
            implies 0 <= w < ds_.num_servers && replicated_rec(ds_, tn, nci, w) by {
            assert(replicated(ds, tn, nci, w));
            lemma_new_quorum_replicated_rec(ds, ds_, st, w); // [S8] the leader through the recorded vouch
        }
    }

    /// A certificate that existed before the step keeps its clauses over the
    /// extended commit_log (which agrees with the old one where the old one
    /// is defined).
    proof fn lemma_conf_cert_rec_old(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            step_facts(ds, ds_, st),
            ds.conf_certs.dom().contains(j),
            conf_cert_rec(ds, j),
            ds_.conf_certs[j] == ds.conf_certs[j],
            forall |j1: int| #![trigger is_conf_entry(ds_.commit_log, j1)]
                is_conf_entry(ds_.commit_log, j1) && j1 < j ==> is_conf_entry(ds.commit_log, j1),
        ensures conf_cert_rec(ds_, j),
    {
        let cl = ds.commit_log;
        let cl_ = ds_.commit_log;
        let ct = ds.conf_certs[j];
        assert(prefix_eq(cl_, cl, cl.len() as int));
        assert(is_conf_entry(cl, j));
        assert(is_conf_entry(cl_, j)) by { assert(cl_[j - 1] == cl[j - 1]); }
        lemma_cert_ok_persists(ds, ds_, st, ct.term, j, ct);
    }

    /// The certificates written by a leader commit that extends commit_log.
    proof fn lemma_conf_certs_ok_extend(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            election_inv(ds), CommitLogOk(ds_), // [S9]
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            ds_.server_states[st.server_id].commit_index > ds.commit_log.len(),
            ConfCertsOk(ds), ConfIndexOk(ds), ConfLag(ds), ServerCommitPrefix(ds), ServerCommitPrefix(ds_),
            TermLogsWellFormed(ds_),
        ensures ConfCertsOk(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let tn = s_.current_term;
        let cl = ds.commit_log;
        let cl_ = ds_.commit_log;
        let nci = s_.commit_index;
        let lo = cl.len() as int;
        let cert = step_cert(ds, ds_, st);
        assert(st.kind is AdvanceCommit && nci == st.kind->AdvanceCommit_nci);
        assert(prefix_eq(cl_, cl, lo));
        assert(cl_ == s.log.take(nci) && cl_.len() == nci);
        assert(ds_.conf_certs == add_conf_certs(ds.conf_certs, s_.log, lo, nci, cert));
        lemma_add_conf_certs(ds.conf_certs, s_.log, lo, nci, cert);
        assert(s.commit_index <= lo);
        assert(conf_lag_log(s.log, s.conf_index));
        assert forall |j: int| #![trigger is_conf_entry(cl_, j)] is_conf_entry(cl_, j) implies ds_.conf_certs.dom().contains(j) by {
            if j <= lo { assert(is_conf_entry(cl, j)); }
            else { assert(is_conf_entry(s_.log, j)); }
        }
        assert forall |j1: int| #![trigger is_conf_entry(cl_, j1)] is_conf_entry(cl_, j1) && j1 <= lo
            implies is_conf_entry(cl, j1) by {}
        assert forall |j: int| #![trigger ds_.conf_certs.dom().contains(j)] ds_.conf_certs.dom().contains(j)
            implies conf_cert_rec(ds_, j) by {
            if ds.conf_certs.dom().contains(j) {
                assert(is_conf_entry(cl, j));
                assert(j <= lo);
                assert(ds_.conf_certs[j] == ds.conf_certs[j]);
                lemma_conf_cert_rec_old(ds, ds_, st, j);
            } else {
                assert(lo < j <= nci && is_conf_entry(s_.log, j));
                assert(ds_.conf_certs[j] == cert);
                assert(is_conf_entry(cl_, j));
                lemma_new_cert_ok(ds, ds_, st, j);
                assert forall |j1: int| #![trigger is_conf_entry(cl_, j1)] is_conf_entry(cl_, j1) && j1 < j implies j1 <= s.conf_index by {
                    assert(is_conf_entry(s.log, j1) && is_conf_entry(s.log, j));
                }
            }
        }
    }

    #[verifier::rlimit(30)]
    proof fn lemma_conf_certs_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            election_inv(ds), CommitLogOk(ds_), // [S9]
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            ConfCertsOk(ds), ConfIndexOk(ds), ConfLag(ds), ServerCommitPrefix(ds), ServerCommitPrefix(ds_),
            TermLogsWellFormed(ds_),
        ensures ConfCertsOk(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let cl = ds.commit_log;
        let cl_ = ds_.commit_log;
        if leader_committed(s, s_) && s_.commit_index > cl.len() {
            lemma_conf_certs_ok_extend(ds, ds_, st);
        } else {
            assert(ds_.conf_certs == ds.conf_certs);
            assert(cl_ == cl) by {
                if cl_ != cl { assert(leader_committed(s, s_) && s_.commit_index > cl.len()); }
            }
            assert forall |j: int| #![trigger ds_.conf_certs.dom().contains(j)] ds_.conf_certs.dom().contains(j)
                implies conf_cert_rec(ds_, j) by {
                lemma_conf_cert_rec_old(ds, ds_, st, j);
            }
        }
    }

    /// The (term, index)-keyed certificates: valid ones persist, a leader
    /// commit writes valid ones for the entries it commits past, and an
    /// entry the leader had committed before its own first commit was
    /// certified by an earlier term.
    #[verifier::rlimit(30)]
    proof fn lemma_term_conf_certs_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            election_inv(ds), CommitLogOk(ds_), // [S9]
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            TermConfCertsOk(ds), ConfIndexOk(ds), ConfLag(ds), ServerCommitPrefix(ds), ServerCommitPrefix(ds_), CommitLogOk(ds),
            LeadersOwnTermLogs(ds), TermLogsWellFormed(ds), TermLogsWellFormed(ds_),
        ensures TermConfCertsOk(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let tn = s_.current_term;
        if leader_committed(s, s_) {
            lemma_term_conf_certs_ok_commit(ds, ds_, st);
        } else {
            lemma_term_conf_certs_ok_nocommit(ds, ds_, st);
        }
    }

    /// No leader commit: the certificates and the commit records are
    /// unchanged (a new election's record is 0), and the entries persist.
    proof fn lemma_term_conf_certs_ok_nocommit(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            !leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            TermConfCertsOk(ds), LeadersOwnTermLogs(ds),
        ensures TermConfCertsOk(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let tn = s_.current_term;
        assert(ds_.term_conf_certs == ds.term_conf_certs);
        assert forall |t: int, j: int| #![trigger ds_.term_conf_certs.dom().contains((t, j))]
            ds_.term_conf_certs.dom().contains((t, j)) implies cert_ok(ds_, t, j, ds_.term_conf_certs[(t, j)]) by {
            lemma_cert_ok_persists(ds, ds_, st, t, j, ds.term_conf_certs[(t, j)]);
        }
        assert(ds_.commit_log == ds.commit_log) by {
            if ds_.commit_log != ds.commit_log { assert(st.kind is AdvanceCommit); assert(leader_committed(s, s_)); }
        }
        assert forall |t: int, j: int| #![trigger ds_.term_log.dom().contains(t), is_conf_entry(ds_.commit_log, j)]
            ds_.term_log.dom().contains(t) && is_conf_entry(ds_.commit_log, j) && j <= ds_.term_commit[t]
            implies cert_before(ds_, t, j) by {
            if ds.term_log.dom().contains(t) {
                assert(ds_.term_commit[t] == ds.term_commit[t]) by {
                    if became_leader(s, s_) { assert(t != tn); }
                }
                assert(is_conf_entry(ds.commit_log, j));
                assert(cert_before(ds, t, j));
                reveal(cert_before);
            } else {
                lemma_new_term_is_election(ds, ds_, st, t);
                assert(ds_.term_commit[t] == 0);
                assert(false);
            }
        }
    }

    proof fn lemma_term_conf_certs_ok_commit(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            election_inv(ds), CommitLogOk(ds_), // [S9]
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            TermConfCertsOk(ds), ConfIndexOk(ds), ConfLag(ds), ServerCommitPrefix(ds), ServerCommitPrefix(ds_), CommitLogOk(ds),
            LeadersOwnTermLogs(ds), TermLogsWellFormed(ds), TermLogsWellFormed(ds_),
        ensures TermConfCertsOk(ds_),
    {
        lemma_term_conf_certs_commit_valid(ds, ds_, st);
        lemma_term_conf_certs_commit_exists(ds, ds_, st);
    }

    /// The certificates after a leader commit are valid.
    proof fn lemma_term_conf_certs_commit_valid(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            election_inv(ds), CommitLogOk(ds_), // [S9]
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            TermConfCertsOk(ds), ConfIndexOk(ds), ConfLag(ds), ServerCommitPrefix(ds), ServerCommitPrefix(ds_), CommitLogOk(ds),
            LeadersOwnTermLogs(ds), TermLogsWellFormed(ds), TermLogsWellFormed(ds_),
        ensures forall |t: int, j: int| #![trigger ds_.term_conf_certs.dom().contains((t, j))]
            ds_.term_conf_certs.dom().contains((t, j)) ==> cert_ok(ds_, t, j, ds_.term_conf_certs[(t, j)]),
    {
        reveal(cert_ok);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let tn = s_.current_term;
        let lo = s.commit_index;
        let nci = s_.commit_index;
        let cert = step_cert(ds, ds_, st);
        assert(st.kind is AdvanceCommit && nci == st.kind->AdvanceCommit_nci);
        assert(s.role is Leader && s.current_term == tn && ds.term_log.dom().contains(tn));
        assert(s_.log == s.log);
        assert(ds_.term_commit[tn] == nci);
        assert(0 <= lo < nci <= s.log.len());
        assert(ds_.term_conf_certs == add_term_conf_certs(ds.term_conf_certs, s_.log, lo, nci, cert));
        lemma_add_term_conf_certs(ds.term_conf_certs, s_.log, lo, nci, cert);
        assert(ds.term_commit[tn] <= lo);
        // validity
        assert forall |t: int, j: int| #![trigger ds_.term_conf_certs.dom().contains((t, j))]
            ds_.term_conf_certs.dom().contains((t, j)) implies cert_ok(ds_, t, j, ds_.term_conf_certs[(t, j)]) by {
            if ds.term_conf_certs.dom().contains((t, j)) {
                let ct = ds.term_conf_certs[(t, j)];
                assert(cert_ok(ds, t, j, ct));
                if t == tn && lo < j <= nci {
                    assert(j <= ct.commit <= ds.term_commit[tn] <= lo);
                    assert(false);
                }
                assert(ds_.term_conf_certs[(t, j)] == ct);
                lemma_cert_ok_persists(ds, ds_, st, t, j, ct);
            } else {
                assert(t == tn && lo < j <= nci && is_conf_entry(s_.log, j) && j >= cert.conf_index);
                assert(ds_.term_conf_certs[(t, j)] == cert);
                lemma_new_cert_ok(ds, ds_, st, j);
            }
        }
    }

    /// Every configuration entry within a commit record is certified by that
    /// term or an earlier one, after a leader commit.
    proof fn lemma_term_conf_certs_commit_exists(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            election_inv(ds),   // [S9]
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            TermConfCertsOk(ds), ConfIndexOk(ds), ConfLag(ds), ServerCommitPrefix(ds), ServerCommitPrefix(ds_), CommitLogOk(ds),
            LeadersOwnTermLogs(ds), TermLogsWellFormed(ds), TermLogsWellFormed(ds_),
        ensures forall |t: int, j: int| #![trigger ds_.term_log.dom().contains(t), is_conf_entry(ds_.commit_log, j)]
            ds_.term_log.dom().contains(t) && is_conf_entry(ds_.commit_log, j) && j <= ds_.term_commit[t]
            ==> cert_before(ds_, t, j),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let tn = s_.current_term;
        assert forall |t: int, j: int| #![trigger ds_.term_log.dom().contains(t), is_conf_entry(ds_.commit_log, j)]
            ds_.term_log.dom().contains(t) && is_conf_entry(ds_.commit_log, j) && j <= ds_.term_commit[t]
            implies cert_before(ds_, t, j) by {
            if t != tn {
                lemma_term_conf_certs_commit_exists_other(ds, ds_, st, t, j);
            } else {
                lemma_term_conf_certs_commit_exists_own(ds, ds_, st, j);
            }
        }
    }

    /// The facts of a leader commit step the certificate proofs read.
    pub proof fn lemma_commit_step_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            ServerCommitPrefix(ds),
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            LeadersOwnTermLogs(ds), ConfIndexOk(ds),
        ensures ({
            let s = st_s(ds, st);
            let s_ = ds_.server_states[st.server_id];
            let tn = s_.current_term;
            &&& st.kind is AdvanceCommit && s_.commit_index == st.kind->AdvanceCommit_nci
            &&& s.role is Leader && s.current_term == tn && ds.term_log.dom().contains(tn)
            // [S8] the term log is the published prefix of the leader's log, past the commit
            &&& s_.log == s.log
            &&& ds_.term_log.dom().contains(tn) && ds_.term_log[tn].len() >= s_.commit_index
            &&& ds_.term_log[tn] == s.log.take(ds_.term_log[tn].len() as int)
            &&& ds_.term_commit[tn] == s_.commit_index
            &&& 0 <= s.commit_index < s_.commit_index <= s.log.len()
            &&& ds.term_commit[tn] <= s.commit_index
            &&& ds_.term_conf_certs == add_term_conf_certs(ds.term_conf_certs, s_.log, s.commit_index, s_.commit_index, step_cert(ds, ds_, st))
            &&& (forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) && t != tn ==> ds_.term_commit[t] == ds.term_commit[t])
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let tn = s_.current_term;
        assert(st.kind is AdvanceCommit && s_.commit_index == st.kind->AdvanceCommit_nci);
        assert(s.role is Leader && s.current_term == tn && ds.term_log.dom().contains(tn));
        assert(s_.log == s.log);
        assert(ds_.term_commit[tn] == s_.commit_index);
        assert(0 <= s.commit_index);
        assert(s.commit_index < s_.commit_index <= s.log.len());
        assert(ds.term_commit[tn] <= s.commit_index);
    }

    /// Existence for a term other than the committing one: its record is
    /// untouched and its log only grew.
    proof fn lemma_term_conf_certs_commit_exists_other(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int, j: int)
        requires
            ServerCommitPrefix(ds),
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            TermConfCertsOk(ds), ConfIndexOk(ds), LeadersOwnTermLogs(ds), TermLogsWellFormed(ds), CommitLogOk(ds),
            t != ds_.server_states[st.server_id].current_term,
            ds_.term_log.dom().contains(t), is_conf_entry(ds_.commit_log, j), j <= ds_.term_commit[t],
        ensures cert_before(ds_, t, j),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        lemma_commit_step_facts(ds, ds_, st);
        lemma_add_term_conf_certs(ds.term_conf_certs, s_.log, s.commit_index, s_.commit_index, step_cert(ds, ds_, st));
        assert(ds.term_log.dom().contains(t)) by {
            if !ds.term_log.dom().contains(t) { lemma_new_term_is_election(ds, ds_, st, t); }
        }
        assert(ds_.term_commit[t] == ds.term_commit[t]);
        assert(j <= ds.term_commit[t] <= ds.commit_log.len());
        assert(prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int));
        assert(ds_.commit_log[j - 1] == ds.commit_log[j - 1]);
        assert(is_conf_entry(ds.commit_log, j));
        reveal(cert_before);
        assert(cert_before(ds, t, j));
        let t2 = choose |t2: int| #![trigger ds.term_conf_certs.dom().contains((t2, j))]
            t2 <= t && ds.term_conf_certs.dom().contains((t2, j));
        assert(ds_.term_conf_certs.dom().contains((t2, j)));
    }

    /// Existence for the committing term: an entry within its old record was
    /// certified already; one it commits past now is certified now; one it
    /// had committed before its own first commit was certified by the earlier
    /// term that made that commit.
    #[verifier::rlimit(40)] // at the default limit in the single-crate run but over it in the merged crate (2026-12-12)
    proof fn lemma_term_conf_certs_commit_exists_own(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, j: int)
        requires
            election_inv(ds),   // [S9]
            step_facts(ds, ds_, st), record_change_facts(ds, ds_, st),
            leader_committed(st_s(ds, st), ds_.server_states[st.server_id]),
            TermConfCertsOk(ds), ConfIndexOk(ds), ServerCommitPrefix(ds), ServerCommitPrefix(ds_), CommitLogOk(ds),
            LeadersOwnTermLogs(ds), TermLogsWellFormed(ds),
            is_conf_entry(ds_.commit_log, j),
            j <= ds_.term_commit[ds_.server_states[st.server_id].current_term],
        ensures cert_before(ds_, ds_.server_states[st.server_id].current_term, j),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let tn = s_.current_term;
        lemma_commit_step_facts(ds, ds_, st);
        assert(prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int));
        assert(prefix_eq(s_.log, ds_.commit_log, s_.commit_index));
        assert(s.commit_index <= ds.commit_log.len());
        let tc = if s.commit_index > 0 {
            choose |tc: int| #![trigger ds.term_log.dom().contains(tc)]
                ds.term_log.dom().contains(tc) && tc <= s.current_term && s.commit_index <= ds.term_commit[tc]
        } else { tn };
        assert(ds.term_log.dom().contains(tc) && tc <= tn && s.commit_index <= ds.term_commit[tc]);
        // [S9] an entry below the step's own one: at commit there is none (the active entry is
        // committed); eager, it was certified by the earlier term that committed it
        assert forall |j2: int| #![trigger is_conf_entry(ds_.commit_log, j2)]
            s.commit_index < j2 <= s_.commit_index && j2 < s.conf_index && is_conf_entry(ds_.commit_log, j2)
            implies cert_before(ds_, tn, j2) by {
            assert(ds.server_states[st.server_id] == s);
            if !conf_eager_of(ds) {
                assert(conf_srv_ok(init_config_of(ds), false, s));
            } else {
                assert(prefix_eq(s_.log, ds_.commit_log, s_.commit_index));
                assert(s_.log[j2 - 1] == ds_.commit_log[j2 - 1]);
                crate::protocol::RaftOR::refinement_proof::eager_induction::lemma_eager_old_certified(ds, ds_, st, j2);
            }
        }
        lemma_term_conf_certs_exists_own_core(ds, ds_, s.log, tn, s.commit_index, s_.commit_index, step_cert(ds, ds_, st), ds.term_commit[tn], tc, j);
    }

    /// The core of the previous lemma over the extracted facts of the step.
    proof fn lemma_term_conf_certs_exists_own_core(
        ds: RaftDistributedState, ds_: RaftDistributedState, log: Seq<LLogEntry>,
        tn: int, lo: int, nci: int, cert: LConfCert, old_commit: int, tc: int, j: int,
    )
        requires
            TermConfCertsOk(ds),
            ds.term_log.dom().contains(tn),
            ds_.term_conf_certs == add_term_conf_certs(ds.term_conf_certs, log, lo, nci, cert),
            cert.term == tn,
            0 <= lo < nci <= log.len(),
            old_commit <= lo,
            old_commit == ds.term_commit[tn],
            lo <= ds.commit_log.len(),
            prefix_eq(ds_.commit_log, ds.commit_log, ds.commit_log.len() as int),
            prefix_eq(log, ds_.commit_log, nci),
            ds.term_log.dom().contains(tc), tc <= tn, lo <= ds.term_commit[tc],
            is_conf_entry(ds_.commit_log, j),
            j <= nci,
            forall |j2: int| #![trigger is_conf_entry(ds_.commit_log, j2)]   // [S9]
                lo < j2 <= nci && j2 < cert.conf_index && is_conf_entry(ds_.commit_log, j2) ==> cert_before(ds_, tn, j2),
        ensures cert_before(ds_, tn, j),
    {
        lemma_add_term_conf_certs(ds.term_conf_certs, log, lo, nci, cert);
        reveal(cert_before);
        assert(is_conf_entry(log, j)) by { assert(log[j - 1] == ds_.commit_log[j - 1]); }
        if j <= old_commit {
            assert(j <= ds.commit_log.len());
            assert(is_conf_entry(ds.commit_log, j)) by { assert(ds_.commit_log[j - 1] == ds.commit_log[j - 1]); }
            assert(cert_before(ds, tn, j));
            let t2 = choose |t2: int| #![trigger ds.term_conf_certs.dom().contains((t2, j))]
                t2 <= tn && ds.term_conf_certs.dom().contains((t2, j));
            assert(ds_.term_conf_certs.dom().contains((t2, j)));
        } else if j > lo {
            if j >= cert.conf_index { assert(ds_.term_conf_certs.dom().contains((tn, j))); }
        } else {
            assert(j <= ds.commit_log.len());
            assert(is_conf_entry(ds.commit_log, j)) by { assert(ds_.commit_log[j - 1] == ds.commit_log[j - 1]); }
            assert(cert_before(ds, tc, j));
            let t2 = choose |t2: int| #![trigger ds.term_conf_certs.dom().contains((t2, j))]
                t2 <= tc && ds.term_conf_certs.dom().contains((t2, j));
            assert(ds_.term_conf_certs.dom().contains((t2, j)));
            assert(t2 <= tn);
        }
    }

    // =====================================================================
    // The bundle
    // =====================================================================

    pub proof fn lemma_membership_invariants_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), LogInvariants(ds), CommitIndexBounded(ds), VotesGrantedAreServers(ds),
            election_inv(ds),
            VotersVotedForCandidate(ds), OneVotePerTermInNetwork(ds), VoteResponseIntegrity(ds), CandidateOrLeaderVotedForSelfId(ds),
            ServerCommitPrefix(ds_), CommitLogOk(ds_), TermLogsWellFormed(ds_), TermVotersOk(ds_),
        ensures MembershipInvariants(ds_),
    {
        lemma_record_change_facts(ds, ds_, st);
        lemma_conf_entries_in_universe_inductive(ds, ds_, st);
        lemma_conf_index_ok_inductive(ds, ds_, st);
        lemma_configs_in_universe_inductive(ds, ds_, st);
        lemma_conf_committed_inductive(ds, ds_, st);
        lemma_append_conf_committed_inductive(ds, ds_, st);
        lemma_conf_lag_inductive(ds, ds_, st);
        lemma_term_config_ok_inductive(ds, ds_, st);
        lemma_term_commit_config_ok_inductive(ds, ds_, st);
        lemma_conf_certs_ok_inductive(ds, ds_, st);
        lemma_term_conf_certs_ok_inductive(ds, ds_, st);
        lemma_eager_ok_inductive(ds, ds_, st); // [S9]
        crate::protocol::RaftOR::refinement_proof::legal_induction::lemma_legal_ok_inductive(ds, ds_, st); // [S9]
    }

} // verus!
