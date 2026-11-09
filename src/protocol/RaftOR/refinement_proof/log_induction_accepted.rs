//! [S6, RaftOR] The accepted prefix (`LState::accepted`) agrees with the
//! leader log of the node's own term: `AcceptedAgrees`, its induction.
//!
//! openraft commits, on a follower, up to `min(leader commit, accepted)`:
//! the carried commit is a committed prefix of the leader's log, and the
//! accepted prefix is the part of that log the follower holds, so their
//! minimum is a committed prefix of the follower's log. This file proves
//! the second half; `log_induction_commit.rs` uses it for the commit rule.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::step_kinds::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::*;
use crate::protocol::RaftOR::refinement_proof::log_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_commit::*;
use vstd::prelude::*;

verus! {

    /// The goal for one server of the post-state.
    pub open spec fn accepted_goal(ds_: RaftDistributedState, sid: int) -> bool {
        let x = ds_.server_states[sid];
        &&& 0 <= x.accepted <= x.log.len()
        &&& (x.accepted > 0 && !(x.role is Leader) ==> ds_.term_log.dom().contains(x.current_term)
                && prefix_eq(x.log, ds_.term_log[x.current_term], x.accepted))
    }

    /// The committed log agrees with the leader log of `t` up to any position
    /// some term `ti <= t` has committed (CommitLogOk at `ti`, then
    /// LeaderCompletenessGhost from `ti` to `t`).
    pub proof fn lemma_commit_log_in_term_log(ds: RaftDistributedState, t: int, n: int)
        requires
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            ds.term_log.dom().contains(t),
            0 <= n <= ds.commit_log.len(),
            exists |ti: int| #![trigger ds.term_log.dom().contains(ti)]
                ds.term_log.dom().contains(ti) && ti <= t && n <= ds.term_commit[ti],
        ensures
            prefix_eq(ds.commit_log, ds.term_log[t], n),
    {
        let ti = choose |ti: int| #![trigger ds.term_log.dom().contains(ti)]
            ds.term_log.dom().contains(ti) && ti <= t && n <= ds.term_commit[ti];
        let cl = ds.commit_log;
        let tl = ds.term_log[t];
        assert(prefix_eq(cl, ds.term_log[ti], ds.term_commit[ti]));
        lemma_prefix_eq_shrink(cl, ds.term_log[ti], ds.term_commit[ti], n);
        if ti < t {
            assert(prefix_eq(tl, ds.term_log[ti], ds.term_commit[ti]));
            lemma_prefix_eq_shrink(tl, ds.term_log[ti], ds.term_commit[ti], n);
            lemma_prefix_eq_sym(tl, ds.term_log[ti], n);
            lemma_prefix_eq_trans(cl, ds.term_log[ti], tl, n);
        } else {
            assert(ti == t);
        }
    }

    /// AcceptedAgrees is inductive.
    pub proof fn lemma_accepted_agrees_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            AcceptedAgrees(ds),
            LeadersOwnTermLogs(ds), // [S8]
            TermLogsWellFormed(ds),
            ServerLogsFromLeaders(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            AppendEntriesFromTermLog(ds),
            SnapshotPrefixOk(ds),
        ensures AcceptedAgrees(ds_),
    {
        let sid = st.server_id;
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies {
            let x = ds_.server_states[i];
            &&& 0 <= x.accepted <= x.log.len()
            &&& (x.accepted > 0 && !(x.role is Leader) ==> ds_.term_log.dom().contains(x.current_term)
                    && prefix_eq(x.log, ds_.term_log[x.current_term], x.accepted))
        } by {
            if i != sid {
                let x = ds.server_states[i];
                assert(ds_.server_states[i] == x);
                if x.accepted > 0 && !(x.role is Leader) {
                    let t = x.current_term;
                    assert(ds.term_log.dom().contains(t));
                    lemma_prefix_eq_extend_both(x.log, ds.term_log[t], x.log, ds_.term_log[t], x.accepted);
                }
            } else {
                lemma_accepted_agrees_stepping(ds, ds_, st);
            }
        }
    }

    /// The stepping server.
    proof fn lemma_accepted_agrees_stepping(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            AcceptedAgrees(ds),
            LeadersOwnTermLogs(ds), // [S8]
            TermLogsWellFormed(ds),
            ServerLogsFromLeaders(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            AppendEntriesFromTermLog(ds),
            SnapshotPrefixOk(ds),
        ensures accepted_goal(ds_, st.server_id),
    {
        match st.kind {
            StepKind::FollowerAppend { .. } => { lemma_accepted_append(ds, ds_, st); },
            StepKind::FollowerHeartbeat { .. } => { lemma_accepted_heartbeat(ds, ds_, st); },
            StepKind::InstallSnapshot { .. } if !stale_install(ds, ds_, st) => { lemma_accepted_install(ds, ds_, st); },   // [S11] a stale refusal is another step
            StepKind::RejectAppend { .. } => { lemma_accepted_reject(ds, ds_, st); },
            StepKind::ClientRequest { .. } => { lemma_accepted_leader_append(ds, ds_, st); },
            StepKind::ProposeConfChange { .. } => { lemma_accepted_leader_append(ds, ds_, st); },
            StepKind::BecomeLeader => { lemma_accepted_become_leader(ds, ds_, st); },
            StepKind::Restart { .. } => { lemma_accepted_restart(ds, ds_, st); }, // [S8-2]
            _ => { lemma_accepted_other(ds, ds_, st); },
        }
    }

    /// The old fact carried to the post-state's term log (which only grows).
    proof fn lemma_accepted_carry(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            AcceptedAgrees(ds),
            ({
                let s = st_s(ds, st);
                let s_ = ds_.server_states[st.server_id];
                &&& s_.accepted == s.accepted
                &&& s_.log == s.log
                &&& s_.current_term == s.current_term
                &&& (s_.role is Leader <==> s.role is Leader)
            }),
        ensures accepted_goal(ds_, st.server_id),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        assert(ds.server_states[st.server_id] == s);
        if s.accepted > 0 && !(s.role is Leader) {
            let t = s.current_term;
            assert(ds.term_log.dom().contains(t));
            lemma_prefix_eq_extend_both(s.log, ds.term_log[t], s_.log, ds_.term_log[t], s.accepted);
        }
    }

    /// Every other kind resets the accepted prefix (a new term, a step aside)
    /// or leaves it, the log and the term alone.
    proof fn lemma_accepted_other(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            AcceptedAgrees(ds),
            !(st.kind is FollowerAppend),
            !(st.kind is FollowerHeartbeat),
            st.kind is InstallSnapshot ==> stale_install(ds, ds_, st),   // [S11] only a stale refusal
            !(st.kind is RejectAppend),
            !(st.kind is ClientRequest),
            !(st.kind is ProposeConfChange),
            !(st.kind is BecomeLeader),
            !(st.kind is Restart), // [S8-2]
        ensures accepted_goal(ds_, st.server_id),
    {
        reveal(stale_install);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        assert(s_.accepted == 0 || (s_.accepted == s.accepted && s_.log == s.log && s_.current_term == s.current_term)) by {
            match st.kind {
                StepKind::Timeout => {},
                StepKind::StepAside => {},
                StepKind::StepDown { .. } => {},
                StepKind::GrantVote { .. } => {},
                StepKind::RejectVote { .. } => {},
                StepKind::StaleAppend { .. } => {},
                StepKind::LoadConfig => {},
                StepKind::ApplyConfChange { .. } => {},
                StepKind::SendAppend { .. } => {},
                StepKind::AdvanceCommit { .. } => {},
                StepKind::ReceiveVoteGranted { .. } => {},
                StepKind::LearnCommit { .. } => {},
                StepKind::HandleAppendResponse { .. } => {},
                StepKind::HandleAppendReject { .. } => {},
                StepKind::ShareCommit { .. } => {},
                StepKind::ReadRequest { .. } => {},
                StepKind::ReadRecvAck { .. } => {},
                StepKind::ReadAnswer { .. } => {},
                StepKind::TakeReadAnswer { .. } => {},
                StepKind::SendSnapshot { .. } => {},
                StepKind::Flush { .. } => {}, // [S8]
                StepKind::InstallSnapshot { .. } => { reveal(stale_install); assert(s_ == s); }, // [S11] a stale refusal
                _ => { assert(false); },
            }
        }
        if s_.accepted == 0 {
            assert(0 <= s_.log.len());
        } else if s.role is Leader && !(s_.role is Leader) {
            // [S8] a leader leaving its term publishes its whole log into its term log
            assert(ds_.term_log == ds.term_log.insert(s.current_term, s.log));
            assert(ds_.term_log.dom().contains(s_.current_term) && ds_.term_log[s_.current_term] == s_.log);
            assert(prefix_eq(s_.log, ds_.term_log[s_.current_term], s_.accepted));
        } else {
            assert(s_.role is Leader <==> s.role is Leader) by {
                if s_.role is Leader { lemma_leader_frame(ds, ds_, st); }
            }
            lemma_accepted_carry(ds, ds_, st);
        }
    }

    /// [S8-2] A restart: a resumed leader accepts its whole durable log (it is
    /// exempt from the agreement clause); a follower accepts nothing yet, or
    /// keeps the part of its accepted prefix within the durable log ([B45, M1b]),
    /// still a prefix of its term's leader log.
    proof fn lemma_accepted_restart(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            st.kind is Restart,
            AcceptedAgrees(ds),
        ensures accepted_goal(ds_, st.server_id),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        assert(LRestart(s, s_, c, st.kind->Restart_resume, st.kind->Restart_new_commit, st.kind->Restart_new_applied, st.sent));
        assert(s_.log == s.log.take(s.durable_len) && s_.log.len() == s.durable_len);
        if st.kind->Restart_resume {
            assert(s_.role is Leader && s_.accepted == s.durable_len);
        } else if s_.accepted > 0 {
            let t = s.current_term;
            assert(s.role is Follower && s_.accepted <= s.accepted && s_.accepted <= s.durable_len);
            assert(ds.server_states[st.server_id] == s);
            assert(ds.term_log.dom().contains(t) && prefix_eq(s.log, ds.term_log[t], s.accepted));
            assert(s_.current_term == t && !(s_.role is Leader));
            assert(ds_.term_log == ds.term_log);   // a follower's step leaves the term logs
            assert forall |k: int| #![trigger s_.log[k]] 0 <= k < s_.accepted implies s_.log[k] == ds_.term_log[t][k] by {
                assert(s_.log[k] == s.log[k]);
                assert(s.log[k] == ds.term_log[t][k]);
            }
        }
    }

    /// A leader's append: its log is the term log, and the accepted prefix is
    /// the whole of it.
    proof fn lemma_accepted_leader_append(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            st.kind is ClientRequest || st.kind is ProposeConfChange,
        ensures accepted_goal(ds_, st.server_id),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let t = s.current_term;
        // [S8] a leader is exempt from the agreement clause (its accepted prefix
        // runs beyond the published one); only the bounds remain
        assert(s_.log.len() == s.log.len() + 1);
        assert(s_.accepted == s.log.len() as int + 1);
        assert(s_.role is Leader);
    }

    /// Becoming leader: the new term's log is this log, accepted whole.
    proof fn lemma_accepted_become_leader(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            st.kind is BecomeLeader,
        ensures accepted_goal(ds_, st.server_id),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let t = s_.current_term;
        // [S8] a leader is exempt from the agreement clause; only the bounds remain
        assert(s_.log == s.log);
        assert(s_.accepted == s.log.len() as int);
        assert(s_.role is Leader);
    }

    /// A heartbeat: the log is untouched; a higher term resets the prefix.
    proof fn lemma_accepted_heartbeat(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            AcceptedAgrees(ds),
            AppendEntriesFromTermLog(ds), LeadersOwnTermLogs(ds), // [S8]
            st.kind is FollowerHeartbeat,
        ensures accepted_goal(ds_, st.server_id),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let pkt = kind_pkt(st.kind).unwrap();
        let m = pkt.msg;
        let t = m->AppendEntries_term;
        // [S8] the accept's facts on the pre-state's records; a leader only accepts a
        // higher term's heartbeat (T1)
        lemma_accept_core(ds, ds_, st);
        assert(accept_post_core(ds, s, s_, c, m, st.sent, true));
        assert(LFollowerHeartbeat(s, s_, c, t, m->AppendEntries_leader_commit, m->AppendEntries_read_ctx, st.sent));
        assert(s_.accepted == accepted_after_step_down(s, t));
        assert(s_.log == s.log);
        if t > s.current_term {
            assert(s_.accepted == 0);
        } else {
            assert(s_.current_term == s.current_term);
            assert(!(s.role is Leader));
            lemma_accepted_carry(ds, ds_, st);
        }
    }

    /// An accept: the new prefix is the payload's end (which the new log
    /// agrees with the leader on), or the old one when that is longer; in the
    /// latter case the payload sits inside the old prefix and changes nothing.
    proof fn lemma_accepted_append(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            AcceptedAgrees(ds),
            AppendEntriesFromTermLog(ds),
            LeadersOwnTermLogs(ds), // [S8]
            st.kind is FollowerAppend,
        ensures accepted_goal(ds_, st.server_id),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let pkt = kind_pkt(st.kind).unwrap();
        let m = pkt.msg;
        let t = m->AppendEntries_term;
        let prev = m->AppendEntries_prev_index;
        let last_new = prev + ae_entry_count(m->AppendEntries_has_entry);
        assert(ds.network.contains(pkt));
        // [S8] the accept's facts on the pre-state's records (the sender's term log
        // does not move at this step)
        lemma_accept_core(ds, ds_, st);
        assert(accept_post_core(ds, s, s_, c, m, st.sent, false));
        assert(ds_.term_log[t] == ds.term_log[t]);
        lemma_ae_packet_facts(ds, pkt);
        let tl = ds.term_log[t];
        assert(LFollowerAppendEntries(s, s_, c, t, m->AppendEntries_leader, prev, m->AppendEntries_prev_term,
            m->AppendEntries_entry_term, m->AppendEntries_value, m->AppendEntries_entry_change,
            m->AppendEntries_has_entry, m->AppendEntries_leader_commit, st.sent));
        assert(s_.accepted == ae_accepted_after(s, t, last_new));
        assert(s_.current_term == t);
        assert(ds.term_log.dom().contains(t));
        let a = accepted_after_step_down(s, t);
        if last_new >= a {
            assert(s_.accepted == last_new);
            assert(prefix_eq(s_.log, tl, last_new));
            lemma_prefix_eq_extend_both(s_.log, tl, s_.log, ds_.term_log[t], last_new);
        } else {
            // t == s.current_term and the old prefix reaches beyond the payload
            assert(t == s.current_term);
            assert(!(s.role is Leader));
            assert(s_.accepted == s.accepted);
            assert(s.accepted > last_new);
            assert(ds.server_states[st.server_id] == s);
            assert(prefix_eq(s.log, tl, s.accepted));
            if m->AppendEntries_has_entry {
                assert(prev < s.accepted);
                assert(s.log[prev] == tl[prev]);
                assert(s.log[prev].term == m->AppendEntries_entry_term);
                assert(s_.log == s.log);
            } else {
                assert(s_.log == s.log);
            }
            lemma_accepted_carry(ds, ds_, st);
        }
    }

    /// A refusal that drops a suffix: the cut lies at a position the leader of
    /// the follower's term disagrees on, which is beyond the accepted prefix.
    proof fn lemma_accepted_reject(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            AcceptedAgrees(ds),
            AppendEntriesFromTermLog(ds),
            LeadersOwnTermLogs(ds), // [S8]
            st.kind is RejectAppend,
        ensures accepted_goal(ds_, st.server_id),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let pkt = kind_pkt(st.kind).unwrap();
        let m = pkt.msg;
        lemma_accept_not_own_term(ds, ds_, st); // [S8] the role does not change here
        assert(LRejectAppendEntries(s, s_, c, m->AppendEntries_term, m->AppendEntries_prev_index,
            m->AppendEntries_prev_term, m->AppendEntries_has_entry, m->AppendEntries_read_ctx,
            st.kind->RejectAppend_reply_ctx, st.sent));
        assert(s_ == (LState { log: s_.log, durable_len: s_.durable_len,
            config: s_.config, outgoing: s_.outgoing, conf_index: s_.conf_index, conf_committed: s_.conf_committed, ..s }));   // [S9] a cut may revert the configuration
        if s_.log == s.log {
            lemma_accepted_carry(ds, ds_, st);
        } else {
            lemma_reject_truncation_facts(ds, ds_, st);
            lemma_ae_packet_facts(ds, pkt);
            let k = m->AppendEntries_prev_index - 1;
            let t = s.current_term;
            let tl = ds.term_log[t];
            assert(m->AppendEntries_term == t);
            assert(ds.server_states[st.server_id] == s);
            if s.accepted > k {
                assert(prefix_eq(s.log, tl, s.accepted));
                assert(s.log[k] == tl[k]);
                assert(tl[k].term == m->AppendEntries_prev_term);
                assert(false);
            }
            assert(s.accepted <= k);
            assert(s_.log.len() == k);
            if s.accepted > 0 {
                assert(prefix_eq(s.log, tl, s.accepted));
                assert forall |j: int| #![trigger s_.log[j]] #![trigger tl[j]] 0 <= j < s.accepted implies s_.log[j] == tl[j] by {
                    assert(s_.log[j] == s.log[j]);
                }
                assert(prefix_eq(s_.log, tl, s.accepted));
                lemma_prefix_eq_extend_both(s_.log, tl, s_.log, ds_.term_log[t], s.accepted);
            }
        }
    }

    /// A snapshot: declined, nothing moves; matched, the log agrees with the
    /// committed log up to the snapshot's position, which the leader log of
    /// this term contains; installed, the log becomes that committed prefix,
    /// and the old accepted prefix cannot reach the snapshot's position (it
    /// would agree with the snapshot there, which the installed case denies).
    #[verifier::spinoff_prover]   // [S9] isolated: the install's configuration update grew the step context
    proof fn lemma_accepted_install(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            !stale_install(ds, ds_, st),   // [S11]
            step_facts(ds, ds_, st),
            AcceptedAgrees(ds),
            TermLogsWellFormed(ds),
            ServerLogsFromLeaders(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            SnapshotPrefixOk(ds),
            LeadersOwnTermLogs(ds), // [S8]
            st.kind is InstallSnapshot,
        ensures accepted_goal(ds_, st.server_id),
    {
        reveal(stale_install);   // [S11] the install at the receiver's term
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let pkt = kind_pkt(st.kind).unwrap();
        let term = st.kind->InstallSnapshot_term;
        let index = st.kind->InstallSnapshot_index;
        let snap_term = st.kind->InstallSnapshot_snap_term;
        let prefix = st.kind->InstallSnapshot_prefix;
        assert(ds.network.contains(pkt));
        assert(pkt.msg == LRaftMessage::Snapshot { term, index, snap_term, prefix });
        assert(LInstallSnapshot(s, s_, c, term, index, snap_term, prefix, st.sent));
        let cl = ds.commit_log;
        let t = s.current_term;
        assert(term == t);
        assert(ds.term_log.dom().contains(t));
        // [S8, T1] the snapshot went to this server, which is not the leader of its term
        assert(pkt.dst == st.server_id && pkt.dst != ds.term_leader[term]);
        assert(!(s.role is Leader)) by {
            if s.role is Leader { assert(ds.server_states[st.server_id] == s); assert(ds.term_leader[t] == st.server_id); }
        }
        let tl = ds.term_log[t];
        assert(1 <= index <= cl.len());
        assert(prefix == cl.take(index));
        assert(snap_term == cl[index - 1].term);
        lemma_commit_log_in_term_log(ds, t, index);
        assert(prefix_eq(cl, tl, index));
        assert(ds.server_states[st.server_id] == s);
        if s_ == (LState { durable_len: durable_covering(s, s.commit_index), ..s }) {
            // [S8-2] declined: the reply's position is made durable, nothing else moves
            lemma_accepted_carry(ds, ds_, st);
        } else {
            lemma_accepted_install_moved(ds, ds_, st);
        }
    }

    #[verifier::spinoff_prover]   // [S9] isolated: the install's configuration update grew the step context
    proof fn lemma_accepted_install_moved(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            !stale_install(ds, ds_, st),   // [S11]
            step_facts(ds, ds_, st),
            AcceptedAgrees(ds),
            TermLogsWellFormed(ds),
            ServerLogsFromLeaders(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            SnapshotPrefixOk(ds),
            LeadersOwnTermLogs(ds), // [S8]
            st.kind is InstallSnapshot,
            ds_.server_states[st.server_id] != (LState { durable_len: durable_covering(st_s(ds, st), st_s(ds, st).commit_index), ..st_s(ds, st) }),
        ensures accepted_goal(ds_, st.server_id),
    {
        let s = st_s(ds, st);
        let index = st.kind->InstallSnapshot_index;
        let snap_term = st.kind->InstallSnapshot_snap_term;
        if index <= s.log.len() && s.log[index - 1].term == snap_term {
            lemma_accepted_install_kept(ds, ds_, st);
        } else {
            lemma_accepted_install_replaced(ds, ds_, st);
        }
    }

    #[verifier::spinoff_prover]   // [S9] isolated: the install's configuration update grew the step context
    proof fn lemma_accepted_install_kept(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            !stale_install(ds, ds_, st),   // [S11]
            step_facts(ds, ds_, st),
            AcceptedAgrees(ds),
            TermLogsWellFormed(ds),
            ServerLogsFromLeaders(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            SnapshotPrefixOk(ds),
            LeadersOwnTermLogs(ds), // [S8]
            st.kind is InstallSnapshot,
            ds_.server_states[st.server_id] != (LState { durable_len: durable_covering(st_s(ds, st), st_s(ds, st).commit_index), ..st_s(ds, st) }),
            st.kind->InstallSnapshot_index <= st_s(ds, st).log.len() && st_s(ds, st).log[st.kind->InstallSnapshot_index - 1].term == st.kind->InstallSnapshot_snap_term,
        ensures accepted_goal(ds_, st.server_id),
    {
        reveal(stale_install);   // [S11] the install at the receiver's term
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let pkt = kind_pkt(st.kind).unwrap();
        let term = st.kind->InstallSnapshot_term;
        let index = st.kind->InstallSnapshot_index;
        let snap_term = st.kind->InstallSnapshot_snap_term;
        let prefix = st.kind->InstallSnapshot_prefix;
        assert(ds.network.contains(pkt));
        assert(pkt.msg == LRaftMessage::Snapshot { term, index, snap_term, prefix });
        assert(LInstallSnapshot(s, s_, c, term, index, snap_term, prefix, st.sent));
        let cl = ds.commit_log;
        let t = s.current_term;
        assert(term == t);
        assert(ds.term_log.dom().contains(t));
        // [S8, T1] the snapshot went to this server, which is not the leader of its term
        assert(pkt.dst == st.server_id && pkt.dst != ds.term_leader[term]);
        assert(!(s.role is Leader)) by {
            if s.role is Leader { assert(ds.server_states[st.server_id] == s); assert(ds.term_leader[t] == st.server_id); }
        }
        let tl = ds.term_log[t];
        assert(1 <= index <= cl.len());
        assert(prefix == cl.take(index));
        assert(snap_term == cl[index - 1].term);
        lemma_commit_log_in_term_log(ds, t, index);
        assert(prefix_eq(cl, tl, index));
        assert(ds.server_states[st.server_id] == s);
        assert(s_.log == s.log && s_.current_term == t);
        assert(s_.accepted == install_accepted_after(s, index));
        if index >= s.accepted {
            assert(s_.accepted == index);
            assert(log_from_leaders(ds, s.log));
            assert(log_from_leaders(ds, cl));
            lemma_lfl_pair_agree(ds, s.log, cl, index - 1);
            assert forall |j: int| #![trigger s_.log[j]] #![trigger tl[j]] 0 <= j < index implies s_.log[j] == tl[j] by {
                assert(s.log[j] == cl[j]);
                assert(cl[j] == tl[j]);
            }
            assert(prefix_eq(s_.log, tl, index));
            lemma_prefix_eq_extend_both(s_.log, tl, s_.log, ds_.term_log[t], index);
        } else {
            assert(s_.accepted == s.accepted);
            lemma_accepted_carry(ds, ds_, st);
        }
    }

    #[verifier::spinoff_prover]   // [S9] isolated: the install's configuration update grew the step context
    proof fn lemma_accepted_install_replaced(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            !stale_install(ds, ds_, st),   // [S11]
            step_facts(ds, ds_, st),
            AcceptedAgrees(ds),
            TermLogsWellFormed(ds),
            ServerLogsFromLeaders(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            SnapshotPrefixOk(ds),
            LeadersOwnTermLogs(ds), // [S8]
            st.kind is InstallSnapshot,
            ds_.server_states[st.server_id] != (LState { durable_len: durable_covering(st_s(ds, st), st_s(ds, st).commit_index), ..st_s(ds, st) }),
            !(st.kind->InstallSnapshot_index <= st_s(ds, st).log.len() && st_s(ds, st).log[st.kind->InstallSnapshot_index - 1].term == st.kind->InstallSnapshot_snap_term),
        ensures accepted_goal(ds_, st.server_id),
    {
        reveal(stale_install);   // [S11] the install at the receiver's term
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let pkt = kind_pkt(st.kind).unwrap();
        let term = st.kind->InstallSnapshot_term;
        let index = st.kind->InstallSnapshot_index;
        let snap_term = st.kind->InstallSnapshot_snap_term;
        let prefix = st.kind->InstallSnapshot_prefix;
        assert(ds.network.contains(pkt));
        assert(pkt.msg == LRaftMessage::Snapshot { term, index, snap_term, prefix });
        assert(LInstallSnapshot(s, s_, c, term, index, snap_term, prefix, st.sent));
        let cl = ds.commit_log;
        let t = s.current_term;
        assert(term == t);
        assert(ds.term_log.dom().contains(t));
        // [S8, T1] the snapshot went to this server, which is not the leader of its term
        assert(pkt.dst == st.server_id && pkt.dst != ds.term_leader[term]);
        assert(!(s.role is Leader)) by {
            if s.role is Leader { assert(ds.server_states[st.server_id] == s); assert(ds.term_leader[t] == st.server_id); }
        }
        let tl = ds.term_log[t];
        assert(1 <= index <= cl.len());
        assert(prefix == cl.take(index));
        assert(snap_term == cl[index - 1].term);
        lemma_commit_log_in_term_log(ds, t, index);
        assert(prefix_eq(cl, tl, index));
        assert(ds.server_states[st.server_id] == s);
        assert(s_.log == prefix && s_.current_term == t);
        assert(s_.accepted == install_accepted_after(s, index));
        if s.accepted > index {
            assert(index <= s.log.len());
            assert(prefix_eq(s.log, tl, s.accepted));
            assert(s.log[index - 1] == tl[index - 1]);
            assert(tl[index - 1] == cl[index - 1]);
            assert(false);
        }
        assert(s_.accepted == index);
        assert(s_.log.len() == index);
        assert forall |j: int| #![trigger s_.log[j]] #![trigger tl[j]] 0 <= j < index implies s_.log[j] == tl[j] by {
            assert(s_.log[j] == cl[j]);
        }
        assert(prefix_eq(s_.log, tl, index));
        lemma_prefix_eq_extend_both(s_.log, tl, s_.log, ds_.term_log[t], index);
    }
}
