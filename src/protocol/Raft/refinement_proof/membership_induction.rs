//! [A9] Membership: the initial and inductive proofs of `MembershipInvariants`.
//! One lemma per invariant, each a case analysis over the step kind; the
//! placeholders marked TODO(A9-proof) are the term-record invariants still
//! being closed (the branch does not merge with any of them left).
use crate::protocol::Raft::types::*;
use crate::protocol::Raft::raft::*;
use crate::protocol::Raft::membership::*;
use crate::protocol::Raft::read_index::*;
use crate::protocol::Raft::refinement_proof::state_machine::*;
use crate::protocol::Raft::refinement_proof::step_kinds::*;
use crate::protocol::Raft::refinement_proof::log_invariants::*;
use crate::protocol::Raft::refinement_proof::log_induction::*;
use crate::protocol::Raft::refinement_proof::log_induction_frame::*;
use crate::protocol::Raft::refinement_proof::invariants::*;
use crate::protocol::Raft::refinement_proof::commit_transfer::*;
use crate::protocol::Raft::refinement_proof::membership_invariants::*;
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
    }

    // =====================================================================
    // Per-step facts about the configuration fields
    // =====================================================================

    /// What one step does to the membership fields of the stepping server.
    pub open spec fn conf_change_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step) -> bool {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        &&& s_.commit_index >= s.commit_index
        &&& (st.kind is LoadConfig ==> s.config == Set::<int>::empty() && s.conf_index == 0
                && s_ == (LState { config: st_c(ds, st).init_config, ..s }))
        &&& (st.kind is ApplyConfChange ==> {
                let i = st.kind->ApplyConfChange_conf_index;
                &&& s.conf_index < i <= s.commit_index
                &&& conf_entry_at(s, i)
                &&& no_conf_entry_in(s, s.conf_index, i - 1)
                &&& s_ == (LState { config: apply_change(s.config, s.log[i - 1].change), conf_index: i, ..s })
            })
        &&& (!(st.kind is LoadConfig) && !(st.kind is ApplyConfChange) ==> s_.config == s.config && s_.conf_index == s.conf_index)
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
            StepKind::LoseElection => {},
            StepKind::Abdicate => {},
            StepKind::StepDown { .. } => {},
            StepKind::GrantVote { .. } => {},
            StepKind::RejectVote { .. } => {},
            StepKind::CommitByVote { .. } => {},
            StepKind::ReceiveVoteGranted { .. } => {},
            StepKind::FollowerHeartbeat { .. } => {},
            StepKind::FollowerAppend { .. } => {},
            StepKind::RejectAppend { .. } => {},
            StepKind::StaleAppend { .. } => {},
            StepKind::HandleAppendResponse { .. } => {},
            StepKind::HandleAppendReject { .. } => {},
            StepKind::PreVote => {},
            StepKind::GrantPreVote { .. } => {},
            StepKind::RejectPreVote { .. } => {},
            StepKind::ReadRequest { .. } => {},
            StepKind::SendReadProbe { .. } => {},
            StepKind::ReadAck { .. } => {},
            StepKind::ReadRecvAck { .. } => {},
        }
    }

    // =====================================================================
    // ConfEntriesInUniverse / ConfigsInUniverse
    // =====================================================================

    #[verifier::rlimit(30)]
    proof fn lemma_conf_entries_in_universe_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), ConfEntriesInUniverse(ds), TermLogsWellFormed(ds),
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
                assert(accept_post(ds, s, s_, c, m, st.sent, st.kind is FollowerHeartbeat));
                assert(prefix_eq(s_.log, ds.term_log[tt], last_new));
                assert(conf_entries_in_universe(ds.term_log[tt], n));
                assert forall |k: int| #![trigger s_.log[k]] 0 <= k < s_.log.len() && s_.log[k].change is AddVoter
                    implies 0 <= s_.log[k].change->AddVoter_node < n by {
                    if k < last_new { assert(s_.log[k] == ds.term_log[tt][k]); }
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
                assert(ds_.term_log[tt] == s_.log);
            } else {
                assert(ds_.term_log[tt] == ds.term_log[tt]);
            }
        }
    }

    #[verifier::rlimit(30)]
    proof fn lemma_configs_in_universe_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), ConfigsInUniverse(ds), ConfEntriesInUniverse(ds), ConfEntriesInUniverse(ds_), ServerCommitPrefix(ds_), CommitLogOk(ds_),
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
                assert forall |k: int| #![trigger ds_.commit_log[k]] 0 <= k < ds_.commit_log.len() && ds_.commit_log[k].change is AddVoter
                    implies 0 <= ds_.commit_log[k].change->AddVoter_node < n by {
                    assert(ds_.commit_log[k] == ds_.term_log[t2][k]);
                }
            }
        }
        assert forall |k: int| #![trigger chain(ds_, k)] 0 <= k <= ds_.commit_log.len() implies
            chain(ds_, k).subset_of(Set::<int>::range(0, n)) by {
            lemma_fold_config_in_universe(init_config_of(ds_), ds_.commit_log, k, n);
        }
        // the stepping server's configuration
        assert(s_.config.subset_of(Set::<int>::range(0, n))) by {
            if st.kind is LoadConfig {
                assert(s_.config == c.init_config);
                assert(c.init_config == init_config_of(ds));
            } else if st.kind is ApplyConfChange {
                let i = st.kind->ApplyConfChange_conf_index;
                assert(s_.config == apply_change(s.config, s.log[i - 1].change));
                assert(conf_entries_in_universe(s.log, n));
                match s.log[i - 1].change {
                    LConfChange::NoChange => {},
                    LConfChange::AddVoter { node } => { assert(0 <= node < n); },
                    LConfChange::RemoveVoter { node } => {},
                }
            } else {
                assert(s_.config == s.config);
            }
        }
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies
            ds_.server_states[i].config.subset_of(Set::<int>::range(0, ds_.num_servers)) by {
            if i != st.server_id { assert(ds_.server_states[i] == ds.server_states[i]); }
        }
    }

    // =====================================================================
    // ConfIndexOk
    // =====================================================================

    #[verifier::rlimit(30)]
    proof fn lemma_conf_index_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), ConfIndexOk(ds), ServerCommitPrefix(ds), ServerCommitPrefix(ds_),
        ensures ConfIndexOk(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        lemma_conf_change_facts(ds, ds_, st);
        assert(init_config_of(ds_) == init_config_of(ds));
        assert(c.init_config == init_config_of(ds));
        // the chain is stable on the old committed prefix
        assert forall |k: int| 0 <= k <= ds.commit_log.len() implies #[trigger] chain(ds_, k) == chain(ds, k) by {
            lemma_chain_stable(ds, ds_, k);
        }
        // the stepping server
        assert({
            &&& 0 <= s_.conf_index <= s_.commit_index
            &&& (s_.conf_index > 0 ==> is_conf_entry(s_.log, s_.conf_index))
            &&& (loaded(s_) ==> s_.config == chain(ds_, s_.conf_index))
            &&& (!loaded(s_) ==> s_.config == Set::<int>::empty() && s_.conf_index == 0)
        }) by {
            assert(0 <= s.conf_index <= s.commit_index <= ds.commit_log.len());
            if st.kind is LoadConfig {
                assert(s_.conf_index == 0 && s_.config == c.init_config);
                assert(chain(ds_, 0) == init_config_of(ds_));
                assert(init_config_of(ds).len() > 0);
                assert(loaded(s_));
            } else if st.kind is ApplyConfChange {
                let i = st.kind->ApplyConfChange_conf_index;
                let k = s.conf_index;
                assert(loaded(s)) by { if !loaded(s) { assert(s.config == c.init_config); assert(c.init_config.len() > 0); } }
                assert(s.config == chain(ds, k));
                // s.log agrees with commit_log up to commit_index >= i
                assert(prefix_eq(s.log, ds.commit_log, s.commit_index));
                assert(is_conf_entry(ds.commit_log, i)) by { assert(ds.commit_log[i - 1] == s.log[i - 1]); }
                assert forall |j: int| #![trigger is_conf_entry(ds.commit_log, j)] k < j < i implies !is_conf_entry(ds.commit_log, j) by {
                    assert(!conf_entry_at(s, j));
                    if is_conf_entry(ds.commit_log, j) { assert(ds.commit_log[j - 1] == s.log[j - 1]); }
                }
                lemma_fold_config_flat(init_config_of(ds), ds.commit_log, k, i - 1);
                assert(chain(ds, i) == apply_change(chain(ds, i - 1), ds.commit_log[i - 1].change));
                assert(ds.commit_log[i - 1] == s.log[i - 1]);
                assert(s_.config == chain(ds, i));
                assert(chain(ds_, i) == chain(ds, i));
                assert(is_conf_entry(s_.log, i));
                assert(loaded(s_));
            } else {
                assert(s_.config == s.config && s_.conf_index == s.conf_index);
                assert(s_.commit_index >= s.commit_index);
                if s.conf_index > 0 {
                    // the entry at conf_index survives every log change (all changes
                    // happen at or beyond the commit index)
                    assert(is_conf_entry(s_.log, s.conf_index)) by {
                        let k = s.conf_index;
                        if st.kind is ClientRequest || st.kind is ProposeConfChange {
                            assert(s_.log[k - 1] == s.log[k - 1]);
                        } else if st.kind is FollowerAppend {
                            let m = kind_pkt(st.kind).unwrap().msg;
                            let prev = m->AppendEntries_prev_index;
                            let et = m->AppendEntries_entry_term;
                            assert(s_.log == ae_log_after(s, prev, et, m->AppendEntries_value, m->AppendEntries_entry_change, m->AppendEntries_has_entry));
                            assert(truncate_ok(s, prev, et, m->AppendEntries_has_entry));
                            if !m->AppendEntries_has_entry { assert(s_.log == s.log); }
                            else if prev == s.log.len() { assert(s_.log[k - 1] == s.log[k - 1]); }
                            else if s.log[prev].term == et { assert(s_.log == s.log); }
                            else { assert(prev >= s.commit_index >= k); assert(s_.log[k - 1] == s.log[k - 1]); }
                        } else {
                            assert(s_.log == s.log) by {
                                if st.kind is FollowerHeartbeat {
                                    let m = kind_pkt(st.kind).unwrap().msg;
                                    assert(LFollowerHeartbeat(s, s_, c, m->AppendEntries_term, m->AppendEntries_leader_commit, st.sent));
                                }
                            }
                        }
                    }
                }
                if loaded(s) { assert(loaded(s_)); assert(s_.config == chain(ds_, s_.conf_index)); }
                else { assert(!loaded(s_)); }
            }
        }
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies {
            let x = ds_.server_states[i];
            &&& 0 <= x.conf_index <= x.commit_index
            &&& (x.conf_index > 0 ==> is_conf_entry(x.log, x.conf_index))
            &&& (loaded(x) ==> x.config == chain(ds_, x.conf_index))
            &&& (!loaded(x) ==> x.config == Set::<int>::empty() && x.conf_index == 0)
        } by {
            if i != sid {
                assert(ds_.server_states[i] == ds.server_states[i]);
                let x = ds.server_states[i];
                assert(0 <= x.conf_index <= x.commit_index <= ds.commit_log.len());
                if loaded(x) { assert(chain(ds_, x.conf_index) == chain(ds, x.conf_index)); }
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
        ensures ConfCommitted(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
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
                assert(s_.commit_index == ae_commit_after(s, lc, prev + ae_entry_count(has_e)));
                assert(accept_post(ds, s, s_, c, m, st.sent, false));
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
                            // j1 is a configuration entry of the sender's term log
                            assert(prefix_eq(s_.log, ds.term_log[tt], prev + 1));
                            assert(is_conf_entry(ds.term_log[tt], j1));
                            assert(lc >= j1);
                            assert(s_.commit_index >= j1);
                        }
                    }
                }
            } else {
                assert(s_.log == s.log) by {
                    if st.kind is FollowerHeartbeat {
                        let m = kind_pkt(st.kind).unwrap().msg;
                        assert(LFollowerHeartbeat(s, s_, c, m->AppendEntries_term, m->AppendEntries_leader_commit, st.sent));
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
                    StepKind::SendAppend { follower, entry_term, value, entry_change, prev: pli, prev_term, has_entry, leader_commit } => {
                        assert(kind_holds(st.kind, ds, st.server_id, s, s_, c, st.sent));
                        assert(st.sent.len() == 1 && p.msg == st.sent[0]);
                        assert(pli == prev && has_entry && leader_commit == s.commit_index);
                    },
                    _ => { assert(false); },
                }
                assert(s.role is Leader);
                assert(tt == s.current_term);
                assert(ds_.term_log[tt] == s_.log);
                assert(s_.log == s.log);
                assert(p.msg->AppendEntries_leader_commit == s.commit_index);
                assert(is_conf_entry(s.log, prev + 1));
                assert forall |j1: int| #![trigger is_conf_entry(ds_.term_log[tt], j1)]
                    is_conf_entry(ds_.term_log[tt], j1) && j1 <= prev implies p.msg->AppendEntries_leader_commit >= j1 by {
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
            StepKind::ReadRequest { ctx, has_origin, origin } => {
                lemma_read_request_sends(s, s_, c, ctx, has_origin, origin, st.sent, i);
            },
            StepKind::ReadRecvAck { term, ctx, voter, .. } => {
                lemma_read_recv_ack_sends(s, s_, c, term, ctx, voter, st.sent, i);
            },
            StepKind::Timeout => { assert(st.sent[0] is RequestVote); },
            StepKind::GrantVote { .. } => { assert(st.sent[0] is VoteResponse); },
            StepKind::RejectVote { .. } => { assert(st.sent[0] is VoteResponse); },
            StepKind::FollowerHeartbeat { .. } => { assert(st.sent[0] is AppendResponse); },
            StepKind::FollowerAppend { .. } => { assert(st.sent[0] is AppendResponse); },
            StepKind::RejectAppend { .. } => { assert(st.sent[0] is AppendResponse); },
            StepKind::StaleAppend { .. } => { assert(st.sent[0] is AppendResponse); },
            StepKind::PreVote => { assert(st.sent[0] is PreVote); },
            StepKind::GrantPreVote { .. } => { assert(st.sent[0] is PreVoteResponse); },
            StepKind::RejectPreVote { .. } => { assert(st.sent[0] is PreVoteResponse); },
            StepKind::SendReadProbe { .. } => { assert(st.sent[0] is ReadProbe); },
            StepKind::ReadAck { .. } => { assert(st.sent[0] is ReadAck); },
            _ => { assert(st.sent.len() == 0); },
        }
    }

    proof fn lemma_conf_lag_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), ConfLag(ds), ConfCommitted(ds), ConfIndexOk(ds),
        ensures ConfLag(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        lemma_conf_change_facts(ds, ds_, st);
        assert(!(s_.role is Follower) ==> conf_lag_log(s_.log, s_.conf_index)) by {
            if s_.role is Follower {}
            else if st.kind is Timeout {
                assert(LTimeout(s, s_, c, st.sent) && timeout_ok(s, c));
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
                        StepKind::LoseElection => {},
                        StepKind::Abdicate => {},
                        StepKind::StepDown { .. } => {},
                        StepKind::GrantVote { .. } => {},
                        StepKind::RejectVote { .. } => {},
                        StepKind::CommitByVote { .. } => {},
                        StepKind::ReceiveVoteGranted { .. } => {},
                        StepKind::FollowerHeartbeat { .. } => {},
                        StepKind::FollowerAppend { .. } => {},
                        StepKind::RejectAppend { .. } => {},
                        StepKind::StaleAppend { .. } => {},
                        StepKind::HandleAppendResponse { .. } => {},
                        StepKind::HandleAppendReject { .. } => {},
                        StepKind::PreVote => {},
                        StepKind::GrantPreVote { .. } => {},
                        StepKind::RejectPreVote { .. } => {},
                        StepKind::ReadRequest { .. } => {},
                        StepKind::SendReadProbe { .. } => {},
                        StepKind::ReadAck { .. } => {},
                        StepKind::ReadRecvAck { .. } => {},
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

    proof fn lemma_term_config_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), LogInvariants(ds),
        ensures TermConfigOk(ds_),
    {
        assume(false); // TODO(A9-proof)
    }

    proof fn lemma_term_commit_config_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), LogInvariants(ds),
        ensures TermCommitConfigOk(ds_),
    {
        assume(false); // TODO(A9-proof)
    }

    proof fn lemma_conf_certs_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), LogInvariants(ds),
        ensures ConfCertsOk(ds_),
    {
        assume(false); // TODO(A9-proof)
    }

    // =====================================================================
    // The bundle
    // =====================================================================

    pub proof fn lemma_membership_invariants_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires step_facts(ds, ds_, st), LogInvariants(ds), ServerCommitPrefix(ds_), CommitLogOk(ds_),
        ensures MembershipInvariants(ds_),
    {
        lemma_conf_entries_in_universe_inductive(ds, ds_, st);
        lemma_configs_in_universe_inductive(ds, ds_, st);
        lemma_conf_index_ok_inductive(ds, ds_, st);
        lemma_conf_committed_inductive(ds, ds_, st);
        lemma_append_conf_committed_inductive(ds, ds_, st);
        lemma_conf_lag_inductive(ds, ds_, st);
        lemma_term_config_ok_inductive(ds, ds_, st);
        lemma_term_commit_config_ok_inductive(ds, ds_, st);
        lemma_conf_certs_ok_inductive(ds, ds_, st);
    }

} // verus!
