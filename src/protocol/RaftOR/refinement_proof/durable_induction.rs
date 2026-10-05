//! [S8, RaftOR] Persistence: the durable prefix, the sent prefix, and what a
//! lossy resume may drop. `DurableOk`, `LeaderTailOwnTerm` and `SentPrefixOk`
//! (log_invariants.rs) and their inductions.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::step_kinds::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::*;
use crate::protocol::RaftOR::refinement_proof::log_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_commit::*;
use vstd::prelude::*;

verus! {

    // =====================================================================
    // DurableOk
    // =====================================================================

    pub open spec fn durable_goal(ds_: RaftDistributedState, i: int) -> bool {
        let s = ds_.server_states[i];
        &&& 0 <= s.durable_len <= s.log.len()
        &&& (s.role is Candidate ==> s.durable_len == s.log.len())
        &&& (!(s.role is Leader) ==> s.sent_len == 0)
        &&& 0 <= s.sent_len <= s.log.len()
    }

    pub proof fn lemma_durable_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            DurableOk(ds),
        ensures DurableOk(ds_),
    {
        let sid = st.server_id;
        assert forall |i: int| #![trigger ds_.server_states[i]] 0 <= i < ds_.num_servers implies durable_goal(ds_, i) by {
            if i != sid {
                assert(ds_.server_states[i] == ds.server_states[i]);
            } else {
                lemma_durable_ok_stepping(ds, ds_, st);
            }
        }
    }

    proof fn lemma_durable_ok_stepping(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            DurableOk(ds),
        ensures durable_goal(ds_, st.server_id),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        assert(ds.server_states[st.server_id] == s);
        assert(0 <= s.durable_len <= s.log.len());
        assert(0 <= s.sent_len <= s.log.len());
        match st.kind {
            StepKind::Timeout => {},
            StepKind::ClientRequest { .. } => {},
            StepKind::ProposeConfChange { .. } => {},
            StepKind::SendAppend { .. } => {},
            StepKind::SendSnapshot { .. } => {},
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
            StepKind::TakeReadAnswer { .. } => {},
            StepKind::LoadConfig => {},
            StepKind::ApplyConfChange { .. } => {},
            StepKind::InstallSnapshot { .. } => {},
            StepKind::Flush { .. } => {},
        }
    }

    // =====================================================================
    // LeaderTailOwnTerm
    // =====================================================================

    pub proof fn lemma_leader_tail_own_term_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            LeaderTailOwnTerm(ds),
            TermVotersOk(ds),
            CandidatesFrozen(ds),
        ensures LeaderTailOwnTerm(ds_),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        lemma_vote_records_frame(ds, ds_, st);
        assert forall |t: int, k: int| #![trigger ds_.term_log[t][k]]
            ds_.term_log.dom().contains(t)
            && ds_.vote_log[(ds_.term_leader[t], t)].len() <= k < ds_.term_log[t].len()
            implies ds_.term_log[t][k].term == t by {
            if ds.term_log.dom().contains(t) {
                let li = ds.term_leader[t];
                assert(ds.vote_log.dom().contains((li, t)));
                assert(ds_.vote_log[(li, t)] == ds.vote_log[(li, t)]);
                assert(ds_.term_leader[t] == li);
                if ds_.term_log[t] == ds.term_log[t] {
                    assert(ds.term_log[t][k].term == t);
                } else {
                    // the leader's append: one entry of its term at the end
                    assert(st.kind is ClientRequest || st.kind is ProposeConfChange);
                    assert(t == s_.current_term);
                    let e = if st.kind is ClientRequest {
                        LLogEntry { term: t, value: st.kind->ClientRequest_value, change: LConfChange::NoChange }
                    } else {
                        LLogEntry { term: t, value: 0int, change: st.kind->ProposeConfChange_change }
                    };
                    assert(ds_.term_log[t] == ds.term_log[t].push(e));
                    if k < ds.term_log[t].len() {
                        assert(ds_.term_log[t][k] == ds.term_log[t][k]);
                        assert(ds.term_log[t][k].term == t);
                    } else {
                        assert(ds_.term_log[t][k] == e);
                    }
                }
            } else {
                // a new term: its leader log is the election log, recorded now (or
                // before, as the candidate's frozen log)
                assert(st.kind is BecomeLeader);
                assert(t == s_.current_term && ds_.term_log[t] == s.log && ds_.term_leader[t] == sid);
                if ds.vote_log.dom().contains((sid, t)) {
                    assert(ds.server_states[sid] == s);
                    assert(s.role is Candidate);
                    assert(ds.vote_log[(sid, t)] == s.log);
                    assert(ds_.vote_log[(sid, t)] == s.log);
                } else {
                    assert(ds_.vote_log[(sid, t)] == s.log);
                }
                assert(false);
            }
        }
    }

    // =====================================================================
    // SentPrefixOk
    // =====================================================================

    /// The term's leader still leads it after the step: it led it before (the
    /// only new leadership, BecomeLeader, is of a new term), and the step was
    /// its own or another server's.
    proof fn lemma_still_leading(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds),
            TermLogsWellFormed(ds),
            ds.term_log.dom().contains(t),
            ds_.server_states[ds_.term_leader[t]].current_term == t,
            ds_.server_states[ds_.term_leader[t]].role is Leader,
        ensures
            ds_.term_leader[t] == ds.term_leader[t],
            ds.server_states[ds.term_leader[t]].current_term == t,
            ds.server_states[ds.term_leader[t]].role is Leader,
            0 <= ds.term_leader[t] < ds.num_servers,
            ds.term_leader[t] == st.server_id ==> !(st.kind is BecomeLeader),
    {
        let li = ds.term_leader[t];
        assert(ds_.term_leader[t] == li);
        assert(0 <= li < ds.num_servers);
        if li != st.server_id {
            assert(ds_.server_states[li] == ds.server_states[li]);
        } else {
            let s = st_s(ds, st);
            let s_ = ds_.server_states[li];
            assert(s.current_term >= t);
            assert(s.current_term <= s_.current_term);
            assert(s.current_term == t);
            assert(!(s.role is Candidate));
            if !(s.role is Leader) {
                // a follower at t cannot become leader at t (no election at t)
                assert(s.role is Follower);
                lemma_leader_frame(ds, ds_, st);
                assert(false);
            }
            if st.kind is BecomeLeader {
                assert(s.role is Candidate);
                assert(false);
            }
        }
    }

    pub proof fn lemma_sent_prefix_ok_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            SentPrefixOk(ds),
            DurableOk(ds),
            LeadersOwnTermLogs(ds),
            TermLogsWellFormed(ds),
            TermVotersOk(ds),
            CandidatesFrozen(ds),
            ServerLogsFromLeaders(ds),
            VoteLogsOk(ds),
            AppendEntriesFromTermLog(ds),
            SnapshotPrefixOk(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            ServerCommitPrefix(ds),
        ensures SentPrefixOk(ds_),
    {
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)]
            ds_.term_log.dom().contains(t)
            && ds_.server_states[ds_.term_leader[t]].current_term == t
            && ds_.server_states[ds_.term_leader[t]].role is Leader
            implies sent_prefix_ok_at(ds_, t) by {
            if ds.term_log.dom().contains(t) {
                lemma_still_leading(ds, ds_, st, t);
                assert(sent_prefix_ok_at(ds, t));
                lemma_spo_election(ds, ds_, st, t);
                lemma_spo_packets(ds, ds_, st, t);
                lemma_spo_logs(ds, ds_, st, t);
                lemma_spo_term_logs(ds, ds_, st, t);
                lemma_spo_vote_logs(ds, ds_, st, t);
            } else {
                lemma_spo_new_term(ds, ds_, st, t);
            }
        }
    }

    /// The leader's sent and durable prefixes do not shrink while it leads.
    proof fn lemma_leader_prefixes_grow(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds),
            TermLogsWellFormed(ds),
            ds.term_log.dom().contains(t),
            ds_.server_states[ds_.term_leader[t]].current_term == t,
            ds_.server_states[ds_.term_leader[t]].role is Leader,
        ensures
            ds_.term_leader[t] == ds.term_leader[t],
            ds_.server_states[ds.term_leader[t]].sent_len >= ds.server_states[ds.term_leader[t]].sent_len,
            ds_.server_states[ds.term_leader[t]].durable_len >= ds.server_states[ds.term_leader[t]].durable_len,
            ds.term_leader[t] == st.server_id ==> ({
                let s = st_s(ds, st);
                let s_ = ds_.server_states[st.server_id];
                &&& s_.log.len() >= s.log.len()
                &&& prefix_eq(s_.log, s.log, s.log.len() as int)
            }),
    {
        lemma_still_leading(ds, ds_, st, t);
        let li = ds.term_leader[t];
        if li == st.server_id {
            let s = st_s(ds, st);
            let s_ = ds_.server_states[li];
            lemma_leader_frame(ds, ds_, st);
            match st.kind {
                StepKind::ClientRequest { .. } => {},
                StepKind::ProposeConfChange { .. } => {},
                StepKind::SendAppend { .. } => {},
                StepKind::SendSnapshot { .. } => {},
                StepKind::AdvanceCommit { .. } => {},
                StepKind::HandleAppendResponse { .. } => {},
                StepKind::HandleAppendReject { .. } => {},
                StepKind::RejectAppend { .. } => {},
                StepKind::RejectVote { .. } => {},
                StepKind::ShareCommit { .. } => {},
                StepKind::ReadRequest { .. } => {},
                StepKind::ReadRecvAck { .. } => {},
                StepKind::ReadAnswer { .. } => {},
                StepKind::TakeReadAnswer { .. } => {},
                StepKind::LoadConfig => {},
                StepKind::ApplyConfChange { .. } => {},
                StepKind::Flush { .. } => {},
                _ => { assert(false); },
            }
        } else {
            assert(ds_.server_states[li] == ds.server_states[li]);
        }
    }

    proof fn lemma_spo_election(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds),
            TermLogsWellFormed(ds),
            sent_prefix_ok_at(ds, t),
            ds.term_log.dom().contains(t),
            ds_.server_states[ds_.term_leader[t]].current_term == t,
            ds_.server_states[ds_.term_leader[t]].role is Leader,
        ensures
            ds_.vote_log.dom().contains((ds_.term_leader[t], t)),
            ds_.vote_log[(ds_.term_leader[t], t)].len() <= ds_.server_states[ds_.term_leader[t]].durable_len,
    {
        lemma_leader_prefixes_grow(ds, ds_, st, t);
        lemma_vote_records_frame(ds, ds_, st);
        let li = ds.term_leader[t];
        assert(ds_.vote_log[(li, t)] == ds.vote_log[(li, t)]);
    }

    proof fn lemma_spo_packets(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds),
            TermLogsWellFormed(ds),
            sent_prefix_ok_at(ds, t),
            ds.term_log.dom().contains(t),
            ds_.server_states[ds_.term_leader[t]].current_term == t,
            ds_.server_states[ds_.term_leader[t]].role is Leader,
        ensures
            forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) ==> match p.msg {
                LRaftMessage::AppendEntries { term, prev_index, has_entry, .. } =>
                    term == t ==> prev_index + ae_entry_count(has_entry) <= ds_.server_states[ds_.term_leader[t]].sent_len,
                LRaftMessage::Snapshot { term, index, .. } => term == t ==> index <= ds_.server_states[ds_.term_leader[t]].sent_len,
                _ => true,
            },
    {
        lemma_leader_prefixes_grow(ds, ds_, st, t);
        lemma_append_sends(ds, ds_, st);
        let li = ds.term_leader[t];
        let l_ = ds_.server_states[li];
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) implies match p.msg {
            LRaftMessage::AppendEntries { term, prev_index, has_entry, .. } =>
                term == t ==> prev_index + ae_entry_count(has_entry) <= l_.sent_len,
            LRaftMessage::Snapshot { term, index, .. } => term == t ==> index <= l_.sent_len,
            _ => true,
        } by {
            if ds.network.contains(p) {
            } else {
                let x = choose |x: int| 0 <= x < st.sent.len() && p.msg == st.sent[x];
                assert(p.src == st.server_id);
                match p.msg {
                    LRaftMessage::AppendEntries { term, prev_index, has_entry, .. } => {
                        assert(st.kind is SendAppend);
                        assert(term == s.current_term);
                        if term == t {
                            // the sender leads t: it is t's leader
                            assert(s.role is Leader);
                            assert(ds.term_leader[t] == st.server_id);
                            assert(s_.sent_len == sent_after(s, prev_index + ae_entry_count(has_entry)));
                        }
                    },
                    LRaftMessage::Snapshot { term, index, .. } => {
                        assert(st.kind is SendSnapshot);
                        assert(term == s.current_term);
                        if term == t {
                            assert(s.role is Leader);
                            assert(ds.term_leader[t] == st.server_id);
                            assert(s_.sent_len == sent_after(s, index));
                        }
                    },
                    _ => {},
                }
            }
        }
    }

    /// An entry of term `t` that a server other than t's leader gains lies
    /// within t's sent prefix: it came with an append or a snapshot, whose
    /// entries are the sender's term log's, and term logs refer to t within it.
    proof fn lemma_spo_logs(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds),
            TermLogsWellFormed(ds),
            AppendEntriesFromTermLog(ds),
            SnapshotPrefixOk(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            sent_prefix_ok_at(ds, t),
            ds.term_log.dom().contains(t),
            ds_.server_states[ds_.term_leader[t]].current_term == t,
            ds_.server_states[ds_.term_leader[t]].role is Leader,
        ensures
            forall |i: int, k: int| #![trigger ds_.server_states[i].log[k]]
                0 <= i < ds_.num_servers && i != ds_.term_leader[t] && 0 <= k < ds_.server_states[i].log.len()
                && ds_.server_states[i].log[k].term == t ==> k < ds_.server_states[ds_.term_leader[t]].sent_len,
    {
        lemma_leader_prefixes_grow(ds, ds_, st, t);
        let li = ds.term_leader[t];
        let l = ds.server_states[li];
        let l_ = ds_.server_states[li];
        let sid = st.server_id;
        let s = st_s(ds, st);
        let s_ = ds_.server_states[sid];
        assert forall |i: int, k: int| #![trigger ds_.server_states[i].log[k]]
            0 <= i < ds_.num_servers && i != li && 0 <= k < ds_.server_states[i].log.len()
            && ds_.server_states[i].log[k].term == t implies k < l_.sent_len by {
            if i != sid {
                assert(ds_.server_states[i] == ds.server_states[i]);
                assert(ds.server_states[i].log[k].term == t);
            } else {
                lemma_spo_logs_stepping(ds, ds_, st, t, k);
            }
        }
    }

    /// The stepping server (not t's leader) at position k of its new log.
    proof fn lemma_spo_logs_stepping(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int, k: int)
        requires
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds),
            TermLogsWellFormed(ds),
            AppendEntriesFromTermLog(ds),
            SnapshotPrefixOk(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            sent_prefix_ok_at(ds, t),
            ds.term_log.dom().contains(t),
            ds_.term_leader[t] == ds.term_leader[t],
            ds.term_leader[t] != st.server_id,
            ds_.server_states[ds.term_leader[t]].sent_len >= ds.server_states[ds.term_leader[t]].sent_len,
            0 <= k < ds_.server_states[st.server_id].log.len(),
            ds_.server_states[st.server_id].log[k].term == t,
        ensures k < ds_.server_states[ds.term_leader[t]].sent_len,
    {
        let li = ds.term_leader[t];
        let l = ds.server_states[li];
        let sid = st.server_id;
        let s = st_s(ds, st);
        let s_ = ds_.server_states[sid];
        assert(ds.server_states[sid] == s);
        if s_.log == s.log {
            assert(s.log[k].term == t);
        } else if st.kind is ClientRequest || st.kind is ProposeConfChange {
            // the leader of another term appends an entry of its own term
            assert(s.role is Leader && s_.current_term == s.current_term);
            assert(ds.term_leader[s.current_term] == sid);
            assert(s.current_term != t);
            if k < s.log.len() {
                assert(s_.log[k] == s.log[k]);
            } else {
                assert(s_.log[k].term == s.current_term);
                assert(false);
            }
        } else if st.kind is FollowerHeartbeat || st.kind is FollowerAppend {
            let pkt = kind_pkt(st.kind).unwrap();
            let m = pkt.msg;
            let c = st_c(ds, st);
            assert(accept_post(ds, s, s_, c, m, st.sent, st.kind is FollowerHeartbeat));
            let prev = m->AppendEntries_prev_index;
            let tm = m->AppendEntries_term;
            lemma_ae_packet_facts(ds, pkt);
            if k != prev && k < s.log.len() {
                assert(s_.log[k] == s.log[k]);
                assert(s.log[k].term == t);
            } else {
                // the carried entry, at prev: an entry of the sender's term log
                assert(k == prev && m->AppendEntries_has_entry);
                assert(s_.log[prev] == ds.term_log[tm][prev]);
                if tm == t {
                    assert(prev + 1 <= l.sent_len);
                } else {
                    assert(ds.term_log[tm][prev].term == t);
                }
            }
        } else if st.kind is InstallSnapshot {
            lemma_spo_install(ds, ds_, st, t, k);
        } else if st.kind is RejectAppend {
            lemma_reject_truncation_facts(ds, ds_, st);
            assert(s_.log[k] == s.log[k]);
            assert(s.log[k].term == t);
        } else {
            assert(false);
        }
    }

    /// An installed snapshot's entry of term t lies within t's sent prefix: the
    /// snapshot was sent by t's leader (within its sent prefix) or by a later
    /// term's, whose term log holds the committed prefix it carries.
    proof fn lemma_spo_install(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int, k: int)
        requires
            step_facts(ds, ds_, st),
            TermLogsWellFormed(ds),
            SnapshotPrefixOk(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            sent_prefix_ok_at(ds, t),
            ds.term_log.dom().contains(t),
            st.kind is InstallSnapshot,
            ds_.server_states[st.server_id].log != st_s(ds, st).log,
            0 <= k < ds_.server_states[st.server_id].log.len(),
            ds_.server_states[st.server_id].log[k].term == t,
        ensures k < ds.server_states[ds.term_leader[t]].sent_len,
    {
        let li = ds.term_leader[t];
        let l = ds.server_states[li];
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let pkt = kind_pkt(st.kind).unwrap();
        let term = st.kind->InstallSnapshot_term;
        let index = st.kind->InstallSnapshot_index;
        assert(ds.network.contains(pkt));
        assert(pkt.msg == LRaftMessage::Snapshot { term, index, snap_term: st.kind->InstallSnapshot_snap_term, prefix: st.kind->InstallSnapshot_prefix });
        assert(s_.log == ds.commit_log.take(index) && s_.log.len() == index);
        let cl = ds.commit_log;
        assert(s_.log[k] == cl[k]);
        assert(cl[k].term == t);
        assert(1 <= index <= cl.len());
        assert(ds.term_log.dom().contains(term));
        let ti = choose |ti: int| #![trigger ds.term_log.dom().contains(ti)]
            ds.term_log.dom().contains(ti) && ti <= term && index <= ds.term_commit[ti];
        assert(prefix_eq(cl, ds.term_log[ti], ds.term_commit[ti]));
        assert(cl[k] == ds.term_log[ti][k]);
        if term == t {
            assert(index <= l.sent_len);
        } else {
            // the sender's term log holds the carried prefix (leader completeness
            // from the committing term), and refers to t within its sent prefix
            if ti < term {
                assert(prefix_eq(ds.term_log[term], ds.term_log[ti], ds.term_commit[ti]));
                assert(ds.term_log[term][k] == ds.term_log[ti][k]);
            } else {
                assert(ti == term);
            }
            assert(ds.term_log[term][k].term == t);
        }
    }

    proof fn lemma_spo_term_logs(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds),
            TermLogsWellFormed(ds),
            sent_prefix_ok_at(ds, t),
            ds.term_log.dom().contains(t),
            ds_.server_states[ds_.term_leader[t]].current_term == t,
            ds_.server_states[ds_.term_leader[t]].role is Leader,
        ensures
            forall |u: int, k: int| #![trigger ds_.term_log[u][k]]
                ds_.term_log.dom().contains(u) && u != t && 0 <= k < ds_.term_log[u].len()
                && ds_.term_log[u][k].term == t ==> k < ds_.server_states[ds_.term_leader[t]].sent_len,
    {
        lemma_leader_prefixes_grow(ds, ds_, st, t);
        let li = ds.term_leader[t];
        let l_ = ds_.server_states[li];
        let sid = st.server_id;
        let s = st_s(ds, st);
        let s_ = ds_.server_states[sid];
        assert forall |u: int, k: int| #![trigger ds_.term_log[u][k]]
            ds_.term_log.dom().contains(u) && u != t && 0 <= k < ds_.term_log[u].len()
            && ds_.term_log[u][k].term == t implies k < l_.sent_len by {
            if ds.term_log.dom().contains(u) {
                if ds_.term_log[u] == ds.term_log[u] {
                    assert(ds.term_log[u][k].term == t);
                } else {
                    // the leader of u appends an entry of term u
                    assert(st.kind is ClientRequest || st.kind is ProposeConfChange);
                    assert(u == s_.current_term);
                    let e = if st.kind is ClientRequest {
                        LLogEntry { term: u, value: st.kind->ClientRequest_value, change: LConfChange::NoChange }
                    } else {
                        LLogEntry { term: u, value: 0int, change: st.kind->ProposeConfChange_change }
                    };
                    assert(ds_.term_log[u] == ds.term_log[u].push(e));
                    if k < ds.term_log[u].len() {
                        assert(ds_.term_log[u][k] == ds.term_log[u][k]);
                        assert(ds.term_log[u][k].term == t);
                    } else {
                        assert(ds_.term_log[u][k] == e);
                        assert(false);
                    }
                }
            } else {
                // a new term's log is the candidate's log, a server other than t's leader
                assert(st.kind is BecomeLeader);
                assert(ds_.term_log[u] == s.log);
                assert(sid != li);
                assert(ds.server_states[sid] == s);
                assert(s.log[k].term == t);
            }
        }
    }

    proof fn lemma_spo_vote_logs(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            LeadersOwnTermLogs(ds),
            TermLogsWellFormed(ds),
            sent_prefix_ok_at(ds, t),
            ds.term_log.dom().contains(t),
            ds_.server_states[ds_.term_leader[t]].current_term == t,
            ds_.server_states[ds_.term_leader[t]].role is Leader,
        ensures
            forall |v: int, u: int, k: int| #![trigger ds_.vote_log[(v, u)][k]]
                ds_.vote_log.dom().contains((v, u)) && 0 <= k < ds_.vote_log[(v, u)].len()
                && ds_.vote_log[(v, u)][k].term == t ==> k < ds_.server_states[ds_.term_leader[t]].sent_len,
    {
        lemma_leader_prefixes_grow(ds, ds_, st, t);
        lemma_vote_records_frame(ds, ds_, st);
        let li = ds.term_leader[t];
        let l_ = ds_.server_states[li];
        let sid = st.server_id;
        let s = st_s(ds, st);
        let s_ = ds_.server_states[sid];
        assert forall |v: int, u: int, k: int| #![trigger ds_.vote_log[(v, u)][k]]
            ds_.vote_log.dom().contains((v, u)) && 0 <= k < ds_.vote_log[(v, u)].len()
            && ds_.vote_log[(v, u)][k].term == t implies k < l_.sent_len by {
            if ds.vote_log.dom().contains((v, u)) {
                assert(ds_.vote_log[(v, u)] == ds.vote_log[(v, u)]);
                assert(ds.vote_log[(v, u)][k].term == t);
            } else {
                // a new record: the stepping server's log, at its new term
                assert(v == sid && ds_.vote_log[(v, u)] == s.log);
                assert(st.kind is GrantVote || st.kind is BecomeLeader);
                assert(ds.server_states[sid] == s);
                if sid == li {
                    // t's leader records a vote only at a higher term, or (a self grant at
                    // t) not at all: it would not lead t afterwards
                    assert(s_.role is Leader && s_.current_term == t);
                    assert(u == s_.current_term);
                    assert(false);
                }
                assert(s.log[k].term == t);
            }
        }
    }

    /// A term led for the first time: nothing refers to it yet, and its election
    /// log is the candidate's durable log.
    proof fn lemma_spo_new_term(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int)
        requires
            step_facts(ds, ds_, st),
            DurableOk(ds),
            TermLogsWellFormed(ds),
            CandidatesFrozen(ds),
            ServerLogsFromLeaders(ds),
            VoteLogsOk(ds),
            AppendEntriesFromTermLog(ds),
            SnapshotPrefixOk(ds),
            !ds.term_log.dom().contains(t),
            ds_.term_log.dom().contains(t),
        ensures sent_prefix_ok_at(ds_, t),
    {
        let sid = st.server_id;
        let s = st_s(ds, st);
        let s_ = ds_.server_states[sid];
        assert(st.kind is BecomeLeader);
        assert(t == s_.current_term && ds_.term_log[t] == s.log && ds_.term_leader[t] == sid);
        assert(ds.server_states[sid] == s);
        assert(s.role is Candidate);
        assert(s.durable_len == s.log.len());
        lemma_vote_records_frame(ds, ds_, st);
        // the election log
        if ds.vote_log.dom().contains((sid, t)) {
            assert(ds.vote_log[(sid, t)] == s.log);
        }
        assert(ds_.vote_log.dom().contains((sid, t)) && ds_.vote_log[(sid, t)] == s.log);
        assert(s_.durable_len == s.durable_len);
        // no packet of t: the packets' terms are led terms, and the step sends nothing
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) implies match p.msg {
            LRaftMessage::AppendEntries { term, prev_index, has_entry, .. } =>
                term == t ==> prev_index + ae_entry_count(has_entry) <= s_.sent_len,
            LRaftMessage::Snapshot { term, index, .. } => term == t ==> index <= s_.sent_len,
            _ => true,
        } by {
            if ds.network.contains(p) {
                match p.msg {
                    LRaftMessage::AppendEntries { term, .. } => { assert(ds.term_log.dom().contains(term)); },
                    LRaftMessage::Snapshot { term, .. } => { assert(ds.term_log.dom().contains(term)); },
                    _ => {},
                }
            } else {
                let x = choose |x: int| 0 <= x < st.sent.len() && p.msg == st.sent[x];
                assert(false);
            }
        }
        // no entry of t anywhere: every entry's term is a led term
        assert forall |i: int, k: int| #![trigger ds_.server_states[i].log[k]]
            0 <= i < ds_.num_servers && i != sid && 0 <= k < ds_.server_states[i].log.len()
            && ds_.server_states[i].log[k].term == t implies k < s_.sent_len by {
            assert(ds_.server_states[i] == ds.server_states[i]);
            assert(log_from_leaders(ds, ds.server_states[i].log));
            assert(ds.term_log.dom().contains(ds.server_states[i].log[k].term));
        }
        assert forall |u: int, k: int| #![trigger ds_.term_log[u][k]]
            ds_.term_log.dom().contains(u) && u != t && 0 <= k < ds_.term_log[u].len()
            && ds_.term_log[u][k].term == t implies k < s_.sent_len by {
            assert(ds_.term_log == ds.term_log.insert(t, s.log));
            assert(ds.term_log.dom().contains(u));
            assert(ds_.term_log[u] == ds.term_log[u]);
            assert(log_from_leaders(ds, ds.term_log[u]));
            assert(ds.term_log.dom().contains(ds.term_log[u][k].term));
        }
        assert forall |v: int, u: int, k: int| #![trigger ds_.vote_log[(v, u)][k]]
            ds_.vote_log.dom().contains((v, u)) && 0 <= k < ds_.vote_log[(v, u)].len()
            && ds_.vote_log[(v, u)][k].term == t implies k < s_.sent_len by {
            if ds.vote_log.dom().contains((v, u)) {
                assert(ds_.vote_log[(v, u)] == ds.vote_log[(v, u)]);
                assert(log_from_leaders(ds, ds.vote_log[(v, u)]));
                assert(ds.term_log.dom().contains(ds.vote_log[(v, u)][k].term));
            } else {
                assert(ds_.vote_log[(v, u)] == s.log);
                assert(log_from_leaders(ds, s.log));
                assert(ds.term_log.dom().contains(s.log[k].term));
            }
        }
    }
}
