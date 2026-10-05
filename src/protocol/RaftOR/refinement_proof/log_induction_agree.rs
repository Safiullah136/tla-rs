// Induction of the conditional agreement invariants: ResponsesAgree,
// LeaderSelfAgrees, VotesAgree. These are what replaces LogAppendOnly: a
// log that agreed with term_log[t] up to m either still does, or was
// truncated by a conflicting later leader.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::raft_refinement::LNextAtomic;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::message_invariants::*;
use crate::protocol::RaftOR::refinement_proof::invariants::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::step_kinds::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::*;
use crate::protocol::RaftOR::refinement_proof::log_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_terms::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_votes::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_commit::*;
use crate::protocol::RaftOR::refinement_proof::durable_induction::*; // [S8] the vouched prefix
use vstd::prelude::*;
use vstd::{map::*, seq::*, set::*};

verus! {

    // =========================================================================
    // Transfer lemmas
    // =========================================================================

    /// Agreement transfers to a post state whose term logs only grew, with a
    /// bound that did not shrink.
    pub proof fn lemma_agree_transfer(
        ds: RaftDistributedState, ds_: RaftDistributedState, log: Seq<LLogEntry>,
        t: int, m: int, bound: int, bound2: int, strict: bool,
    )
        requires
            term_logs_extend(ds, ds_),
            ds.term_log.dom().contains(t),
            agrees_or_conflicted(ds, log, t, m, bound, strict),
            bound2 >= bound,
        ensures
            agrees_or_conflicted(ds_, log, t, m, bound2, strict),
    {
        assert forall |m2: int| #![trigger prefix_eq(log, ds_.term_log[t], m2)] 0 <= m2 <= m implies {
            ||| prefix_eq(log, ds_.term_log[t], m2)
            ||| exists |t2: int| #![trigger ds_.term_log.dom().contains(t2)]
                    ds_.term_log.dom().contains(t2)
                    && t < t2
                    && (if strict { t2 < bound2 } else { t2 <= bound2 })
                    && conflict_below(ds_, t, t2, m2)
        } by {
            if prefix_eq(log, ds.term_log[t], m2) {
                lemma_prefix_eq_extend_both(log, ds.term_log[t], log, ds_.term_log[t], m2);
            } else {
                let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                    ds.term_log.dom().contains(t2)
                    && t < t2
                    && (if strict { t2 < bound } else { t2 <= bound })
                    && conflict_below(ds, t, t2, m2);
                let j = choose |j: int| #![trigger ds.term_log[t2][j], ds.term_log[t][j]]
                    0 <= j < m2
                    && j < ds.term_log[t2].len()
                    && j < ds.term_log[t].len()
                    && ds.term_log[t2][j].term != ds.term_log[t][j].term;
                assert(ds_.term_log[t2][j] == ds.term_log[t2][j]);
                assert(ds_.term_log[t][j] == ds.term_log[t][j]);
                assert(conflict_below(ds_, t, t2, m2));
            }
        }
    }

    /// Agreement transfers to a log that extends the old one.
    pub proof fn lemma_agree_extend_log(
        ds: RaftDistributedState, log: Seq<LLogEntry>, log2: Seq<LLogEntry>,
        t: int, m: int, bound: int, strict: bool,
    )
        requires
            prefix_eq(log2, log, log.len() as int),
            agrees_or_conflicted(ds, log, t, m, bound, strict),
        ensures
            agrees_or_conflicted(ds, log2, t, m, bound, strict),
    {
        assert forall |m2: int| #![trigger prefix_eq(log2, ds.term_log[t], m2)] 0 <= m2 <= m implies {
            ||| prefix_eq(log2, ds.term_log[t], m2)
            ||| exists |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                    ds.term_log.dom().contains(t2)
                    && t < t2
                    && (if strict { t2 < bound } else { t2 <= bound })
                    && conflict_below(ds, t, t2, m2)
        } by {
            if prefix_eq(log, ds.term_log[t], m2) {
                assert(m2 <= log.len());
                assert forall |k: int| #![trigger log2[k]] #![trigger ds.term_log[t][k]] 0 <= k < m2 implies log2[k] == ds.term_log[t][k] by {
                    assert(log2[k] == log[k]);
                }
            }
        }
    }

    /// Full agreement up to m.
    pub proof fn lemma_agree_from_prefix(ds: RaftDistributedState, log: Seq<LLogEntry>, t: int, m: int, bound: int, strict: bool)
        requires prefix_eq(log, ds.term_log[t], m)
        ensures agrees_or_conflicted(ds, log, t, m, bound, strict)
    {
        assert forall |m2: int| #![trigger prefix_eq(log, ds.term_log[t], m2)] 0 <= m2 <= m implies
            prefix_eq(log, ds.term_log[t], m2) by {
            lemma_prefix_eq_shrink(log, ds.term_log[t], m, m2);
        }
    }

    /// The stepping follower's agreement facts survive its accept: the new
    /// log keeps every agreeing prefix, except where a conflicting entry of
    /// the accepted term truncated it -- which is then a conflict record.
    pub proof fn lemma_agree_after_accept(
        ds: RaftDistributedState, ds_: RaftDistributedState, st: Step,
        t: int, m: int,
    )
        requires
            step_facts(ds, ds_, st),
            TermLogsWellFormed(ds),
            AppendEntriesFromTermLog(ds),
            LeadersOwnTermLogs(ds), // [S8]
            st.kind is FollowerHeartbeat || st.kind is FollowerAppend,
            ds.term_log.dom().contains(t),
            t <= st_s(ds, st).current_term,
            // [S8] a leader accepting (a later term's append) publishes its own term log,
            // which is not t's
            st_s(ds, st).role is Leader ==> t < st_s(ds, st).current_term,
            agrees_or_conflicted(ds, st_s(ds, st).log, t, m, st_s(ds, st).current_term, false),
        ensures
            agrees_or_conflicted(ds_, ds_.server_states[st.server_id].log, t, m, ds_.server_states[st.server_id].current_term, false),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let pkt = kind_pkt(st.kind).unwrap();
        let mm = pkt.msg;
        let heartbeat = st.kind is FollowerHeartbeat;
        lemma_accept_core(ds, ds_, st);
        assert(accept_post_core(ds, s, s_, c, mm, st.sent, heartbeat));
        lemma_ae_packet_facts(ds, pkt);
        let tp = mm->AppendEntries_term;
        assert(ds_.term_log[tp] == ds.term_log[tp]);
        assert(ds_.term_log.dom().contains(t) && ds_.term_log[t] == ds.term_log[t]) by {
            if s.role is Leader { assert(ds_.term_log == ds.term_log.insert(s.current_term, s.log)); assert(t != s.current_term); }
            else { assert(ds_.term_log == ds.term_log); }
        }
        let tlp = ds.term_log[tp];
        let prev = mm->AppendEntries_prev_index;
        let et = mm->AppendEntries_entry_term;
        let tl = ds.term_log[t];
        assert(s_.current_term == tp);
        assert(tp >= s.current_term >= t);
        let truncated = mm->AppendEntries_has_entry && prev < s.log.len() && s.log[prev].term != et;
        if !truncated {
            // The new log extends the old one.
            assert(prefix_eq(s_.log, s.log, s.log.len() as int)) by {
                if !mm->AppendEntries_has_entry {
                    assert(s_.log == s.log);
                } else if prev < s.log.len() {
                    assert(s_.log == s.log);
                } else {
                    assert(prev == s.log.len());
                    assert(s_.log.len() == s.log.len() + 1);
                    assert forall |k: int| #![trigger s_.log[k]] #![trigger s.log[k]] 0 <= k < s.log.len() implies s_.log[k] == s.log[k] by {}
                }
            }
            lemma_agree_extend_log(ds, s.log, s_.log, t, m, s.current_term, false);
            lemma_agree_transfer(ds, ds_, s_.log, t, m, s.current_term, s_.current_term, false);
        } else {
            let e = LLogEntry { term: et, value: mm->AppendEntries_value, change: mm->AppendEntries_entry_change };
            assert(s_.log == s.log.take(prev).push(e));
            assert(s_.log.len() == prev + 1);
            assert(tlp[prev] == e);
            assert forall |m2: int| #![trigger prefix_eq(s_.log, ds_.term_log[t], m2)] 0 <= m2 <= m implies {
                ||| prefix_eq(s_.log, ds_.term_log[t], m2)
                ||| exists |t2: int| #![trigger ds_.term_log.dom().contains(t2)]
                        ds_.term_log.dom().contains(t2)
                        && t < t2
                        && t2 <= s_.current_term
                        && conflict_below(ds_, t, t2, m2)
            } by {
                if prefix_eq(s.log, tl, m2) {
                    if m2 <= prev {
                        assert forall |k: int| #![trigger s_.log[k]] #![trigger tl[k]] 0 <= k < m2 implies s_.log[k] == tl[k] by {
                            assert(s_.log[k] == s.log.take(prev)[k]);
                            assert(s.log.take(prev)[k] == s.log[k]);
                        }
                        assert(prefix_eq(s_.log, ds_.term_log[t], m2));
                    } else {
                        // The old log agreed with term_log[t] at prev, whose term
                        // differs from the accepted entry's: term_log[tp] conflicts
                        // with term_log[t] below m2.
                        assert(s.log[prev] == tl[prev]);
                        assert(tl[prev].term != et);
                        assert(tlp[prev].term == et);
                        assert(tp != t);
                        assert(t < tp);
                        assert(conflict_below(ds_, t, tp, m2)) by {
                            assert(0 <= prev < m2);
                            assert(prev < ds_.term_log[tp].len());
                            assert(prev < ds_.term_log[t].len());
                            assert(ds_.term_log[tp][prev].term != ds_.term_log[t][prev].term);
                        }
                        assert(ds_.term_log.dom().contains(tp) && t < tp && tp <= s_.current_term);
                    }
                } else {
                    let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                        ds.term_log.dom().contains(t2)
                        && t < t2
                        && t2 <= s.current_term
                        && conflict_below(ds, t, t2, m2);
                    assert(conflict_below(ds_, t, t2, m2));
                }
            }
        }
    }

    /// [S3, RaftOR] Agreement survives a truncating refusal: below the cut the
    /// log is unchanged; at or above it, the old log either already conflicted,
    /// or agreed with term_log[t] at the cut, where the refused request's term
    /// log (the follower's own term) carries another term: a conflict below.
    pub proof fn lemma_agree_after_reject(
        ds: RaftDistributedState, ds_: RaftDistributedState, st: Step,
        t: int, m: int,
    )
        requires
            step_ok(ds, ds_, st),
            WellFormedRaftDistributed(ds),
            TermLogsWellFormed(ds),
            AppendEntriesFromTermLog(ds),
            log_change(ds, ds_, st),
            st.kind is RejectAppend,
            ds_.server_states[st.server_id].log != st_s(ds, st).log,
            ds_.term_log == ds.term_log,
            ds.term_log.dom().contains(t),
            t <= st_s(ds, st).current_term,
            agrees_or_conflicted(ds, st_s(ds, st).log, t, m, st_s(ds, st).current_term, false),
        ensures
            agrees_or_conflicted(ds_, ds_.server_states[st.server_id].log, t, m, ds_.server_states[st.server_id].current_term, false),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        lemma_reject_truncation_facts(ds, ds_, st);
        let pkt = kind_pkt(st.kind).unwrap();
        let mm = pkt.msg;
        lemma_ae_packet_facts(ds, pkt);
        let tp = mm->AppendEntries_term;
        let tlp = ds.term_log[tp];
        let prev = mm->AppendEntries_prev_index;
        let k = prev - 1;
        let tl = ds.term_log[t];
        assert(tp == s.current_term && s_.current_term == s.current_term);
        assert(tlp[k].term == mm->AppendEntries_prev_term);
        assert(s.log[k].term != tlp[k].term);
        assert forall |m2: int| #![trigger prefix_eq(s_.log, ds_.term_log[t], m2)] 0 <= m2 <= m implies {
            ||| prefix_eq(s_.log, ds_.term_log[t], m2)
            ||| exists |t2: int| #![trigger ds_.term_log.dom().contains(t2)]
                    ds_.term_log.dom().contains(t2)
                    && t < t2
                    && t2 <= s_.current_term
                    && conflict_below(ds_, t, t2, m2)
        } by {
            if prefix_eq(s.log, tl, m2) {
                if m2 <= k {
                    assert forall |j: int| #![trigger s_.log[j]] #![trigger tl[j]] 0 <= j < m2 implies s_.log[j] == tl[j] by {
                        assert(s_.log[j] == s.log[j]);
                    }
                    assert(prefix_eq(s_.log, ds_.term_log[t], m2));
                } else {
                    // The old log agreed with term_log[t] at the cut, where the refused
                    // request's term log carries another term.
                    assert(s.log[k] == tl[k]);
                    assert(tl[k].term != tlp[k].term);
                    assert(tp != t);
                    assert(t < tp);
                    assert(conflict_below(ds_, t, tp, m2)) by {
                        assert(0 <= k < m2);
                        assert(k < ds_.term_log[tp].len());
                        assert(k < ds_.term_log[t].len());
                        assert(ds_.term_log[tp][k].term != ds_.term_log[t][k].term);
                    }
                    assert(ds_.term_log.dom().contains(tp) && t < tp && tp <= s_.current_term);
                }
            } else {
                let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                    ds.term_log.dom().contains(t2)
                    && t < t2
                    && t2 <= s.current_term
                    && conflict_below(ds, t, t2, m2);
                assert(conflict_below(ds_, t, t2, m2));
            }
        }
    }

    // =========================================================================
    // ResponsesAgree
    // =========================================================================

    /// `lemma_responses_agree_new_success`, the stale-append half.
    pub proof fn lemma_responses_agree_new_success_stale(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, p: LRaftPacket)
        requires
            step_facts(ds, ds_, st),
            ResponsesAgree(ds),
            AppendEntriesFromTermLog(ds),
            LeadersOwnTermLogs(ds), // [S8]
            ServerCommitPrefix(ds),
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            ds_.network.contains(p),
            !ds.network.contains(p),
            p.msg is AppendResponse,
            p.msg->AppendResponse_success,
            st.kind is StaleAppend,
        ensures
            ({
                let term = p.msg->AppendResponse_term;
                let match_index = p.msg->AppendResponse_match_index;
                let follower = p.msg->AppendResponse_follower;
                &&& 0 <= follower < ds_.num_servers
                &&& ds_.term_log.dom().contains(term)
                &&& follower != ds_.term_leader[term] // [S8, T1]
                &&& 0 <= match_index <= ds_.term_log[term].len()
                &&& ds_.server_states[follower].current_term >= term
                &&& agrees_or_conflicted(ds_, ds_.server_states[follower].log, term, match_index,
                                         ds_.server_states[follower].current_term, false)
            }),
    {
        lemma_append_sends(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        lemma_lnext_term_monotone(s, s_, c);
        let term = p.msg->AppendResponse_term;
        let mi = p.msg->AppendResponse_match_index;
        let f = p.msg->AppendResponse_follower;
        let i = choose |i: int| 0 <= i < st.sent.len() && p.msg == st.sent[i];
        assert(f == sid);
        assert(term == s_.current_term);
        let pkt = kind_pkt(st.kind).unwrap();
        lemma_ae_packet_facts(ds, pkt);
        let tp = pkt.msg->AppendEntries_term;
        assert(tp == term);
        assert(pkt.dst == sid && pkt.dst != ds.term_leader[tp] && ds_.term_leader[tp] == ds.term_leader[tp]);
        assert(!(s_.role is Leader));
        // [S8] the sender's term log does not move: a leader here is leaving its own
        // term (T1), whose log alone the step publishes
        assert(ds_.term_log.dom().contains(tp) && ds_.term_log[tp] == ds.term_log[tp]) by {
            if s.role is Leader {
                assert(ds.server_states[sid] == s);
                assert(ds.term_leader[s.current_term] == sid);
                assert(tp != s.current_term);
                assert(ds_.term_log == ds.term_log.insert(s.current_term, s.log));
            } else {
                assert(ds_.term_log == ds.term_log);
            }
        }
        assert(mi == s.commit_index);
        assert(s_.log == s.log);
        assert(0 <= s.commit_index);
        // The committed prefix is in term_log[tp] (LCG through the committing term).
        let cl = ds.commit_log;
        assert(prefix_eq(s.log, cl, mi));
        if mi > 0 {
            let ti = choose |ti: int| #![trigger ds.term_log.dom().contains(ti)]
                ds.term_log.dom().contains(ti) && ti <= s.current_term && mi <= ds.term_commit[ti];
            assert(ti <= tp);
            assert(prefix_eq(cl, ds.term_log[ti], ds.term_commit[ti]));
            lemma_prefix_eq_shrink(cl, ds.term_log[ti], ds.term_commit[ti], mi);
            if ti < tp {
                assert(prefix_eq(ds.term_log[tp], ds.term_log[ti], ds.term_commit[ti]));
                lemma_prefix_eq_shrink(ds.term_log[tp], ds.term_log[ti], ds.term_commit[ti], mi);
                lemma_prefix_eq_sym(ds.term_log[tp], ds.term_log[ti], mi);
                lemma_prefix_eq_trans(cl, ds.term_log[ti], ds.term_log[tp], mi);
            }
            lemma_prefix_eq_trans(s.log, cl, ds.term_log[tp], mi);
        } else {
            assert(prefix_eq(s.log, ds.term_log[tp], 0));
        }
        lemma_agree_from_prefix(ds_, s_.log, tp, mi, s_.current_term, false);
    }

    /// [A10] After an install the follower's log agrees with the committed log up to
    /// its commit index (nothing moved below the snapshot; a matching snapshot: the
    /// LearnCommit argument; an installed one: the log is that prefix), and some term
    /// at or below the sender's committed that position.
    /// [A10] The install's log: the snapshot's index and term, and the follower's log
    /// agreeing with the committed log up to its new commit index.
    proof fn lemma_install_log_prefix(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerCommitPrefix(ds),
            ServerLogsFromLeaders(ds),
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            SnapshotPrefixOk(ds),
            st.kind is InstallSnapshot,
        ensures
            ({
                let s = st_s(ds, st);
                let s_ = ds_.server_states[st.server_id];
                let index = st.kind->InstallSnapshot_index;
                &&& s_.current_term == s.current_term
                &&& st.kind->InstallSnapshot_term == s.current_term
                &&& !(s_.role is Leader)
                &&& 1 <= index <= ds.commit_log.len()
                &&& (s_ == s || (index >= s.commit_index && s_.commit_index == index))
                &&& prefix_eq(s_.log, ds.commit_log, s_.commit_index)
            }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let pkt = kind_pkt(st.kind).unwrap();
        assert(ds.network.contains(pkt));
        let index = st.kind->InstallSnapshot_index;
        let snap_term = st.kind->InstallSnapshot_snap_term;
        assert(pkt.msg == LRaftMessage::Snapshot { term: st.kind->InstallSnapshot_term, index, snap_term, prefix: st.kind->InstallSnapshot_prefix });
        let cl = ds.commit_log;
        assert(1 <= index <= cl.len());
        assert(cl[index - 1].term == snap_term);
        if s_ == s {
        } else if index <= s.log.len() && s.log[index - 1].term == snap_term {
            assert(s_.log == s.log && s_.commit_index == index);
            assert(log_from_leaders(ds, s.log));
            assert(log_from_leaders(ds, cl));
            lemma_lfl_pair_agree(ds, s.log, cl, index - 1);
        } else {
            assert(s_.log == cl.take(index) && s_.commit_index == index);
        }
    }

    /// [A10] After an install the follower's log agrees with the committed log up to
    /// its commit index, and some term at or below the sender's committed that position.
    proof fn lemma_install_commit_prefix(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ServerCommitPrefix(ds),
            ServerLogsFromLeaders(ds),
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            SnapshotPrefixOk(ds),
            st.kind is InstallSnapshot,
        ensures
            ({
                let s = st_s(ds, st);
                let s_ = ds_.server_states[st.server_id];
                &&& s_.current_term == s.current_term
                &&& !(s_.role is Leader)
                &&& 0 <= s_.commit_index
                &&& prefix_eq(s_.log, ds.commit_log, s_.commit_index)
                &&& ds.term_log.dom().contains(s.current_term)
                &&& exists |ti: int| #![trigger ds.term_log.dom().contains(ti)]
                        ds.term_log.dom().contains(ti) && ti <= s.current_term && s_.commit_index <= ds.term_commit[ti]
            }),
    {
        lemma_install_log_prefix(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let pkt = kind_pkt(st.kind).unwrap();
        assert(ds.network.contains(pkt));
        let index = st.kind->InstallSnapshot_index;
        assert(pkt.msg == LRaftMessage::Snapshot { term: st.kind->InstallSnapshot_term, index, snap_term: st.kind->InstallSnapshot_snap_term, prefix: st.kind->InstallSnapshot_prefix });
        if s_ == s {
            let t0 = choose |ti: int| #![trigger ds.term_log.dom().contains(ti)]
                ds.term_log.dom().contains(ti) && ti <= s.current_term && s.commit_index <= ds.term_commit[ti];
            assert(ds.term_log.dom().contains(t0) && t0 <= s.current_term && s_.commit_index <= ds.term_commit[t0]);
        } else {
            let t0 = choose |ti: int| #![trigger ds.term_log.dom().contains(ti)]
                ds.term_log.dom().contains(ti) && ti <= s.current_term && index <= ds.term_commit[ti];
            assert(ds.term_log.dom().contains(t0) && t0 <= s.current_term && s_.commit_index <= ds.term_commit[t0]);
        }
    }

    /// [A10] `lemma_responses_agree_new_success`, the install half: the answer's match
    /// index is the commit index after the step, which the follower's log agrees with
    /// the committed log up to, and the sender's term log holds that prefix by leader
    /// completeness.
    pub proof fn lemma_responses_agree_new_success_install(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, p: LRaftPacket)
        requires
            step_facts(ds, ds_, st),
            ServerCommitPrefix(ds),
            ServerLogsFromLeaders(ds),
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            SnapshotPrefixOk(ds),
            ds_.network.contains(p),
            !ds.network.contains(p),
            p.msg is AppendResponse,
            p.msg->AppendResponse_success,
            st.kind is InstallSnapshot,
        ensures
            ({
                let term = p.msg->AppendResponse_term;
                let match_index = p.msg->AppendResponse_match_index;
                let follower = p.msg->AppendResponse_follower;
                &&& 0 <= follower < ds_.num_servers
                &&& ds_.term_log.dom().contains(term)
                &&& follower != ds_.term_leader[term] // [S8, T1]
                &&& 0 <= match_index <= ds_.term_log[term].len()
                &&& ds_.server_states[follower].current_term >= term
                &&& agrees_or_conflicted(ds_, ds_.server_states[follower].log, term, match_index,
                                         ds_.server_states[follower].current_term, false)
            }),
    {
        lemma_append_sends(ds, ds_, st);
        lemma_install_commit_prefix(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let sid = st.server_id;
        let term = p.msg->AppendResponse_term;
        let mi = p.msg->AppendResponse_match_index;
        let f = p.msg->AppendResponse_follower;
        let i = choose |i: int| 0 <= i < st.sent.len() && p.msg == st.sent[i];
        assert(f == sid);
        assert(term == s_.current_term && s_.current_term == s.current_term);
        // [S5] the reply claims the commit index or the snapshot's position within it
        assert(0 <= s.commit_index);
        assert(0 <= mi <= s_.commit_index);
        // [S8, T1] the snapshot went to this server, which is not the leader of its term
        let spkt = kind_pkt(st.kind).unwrap();
        assert(ds.network.contains(spkt) && spkt.dst == sid && spkt.msg is Snapshot);
        assert(spkt.msg->Snapshot_term == s.current_term);
        assert(spkt.dst != ds.term_leader[term] && ds_.term_leader[term] == ds.term_leader[term]);
        assert(!(s_.role is Leader));
        lemma_term_log_unchanged_idle(ds, ds_, st);
        assert(ds_.term_log == ds.term_log);
        lemma_responses_agree_install_core(ds, ds_, s_, term, mi);
    }

    /// [S6 split, 2026-10-05] The prefix argument of the install half, from explicit
    /// facts: the claimed position lies in the committed prefix, which the committing
    /// term's log and (leader completeness) the sender's term's log contain. Split out
    /// of `lemma_responses_agree_new_success_install`, which hit its resource limit
    /// once the follower accept carried the commit range.
    proof fn lemma_responses_agree_install_core(ds: RaftDistributedState, ds_: RaftDistributedState, s_: LState, term: int, mi: int)
        requires
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            ds_.term_log == ds.term_log,
            ds.term_log.dom().contains(term),
            0 <= mi <= s_.commit_index,
            prefix_eq(s_.log, ds.commit_log, s_.commit_index),
            exists |ti: int| #![trigger ds.term_log.dom().contains(ti)]
                ds.term_log.dom().contains(ti) && ti <= term && s_.commit_index <= ds.term_commit[ti],
        ensures
            mi <= ds_.term_log[term].len(),
            agrees_or_conflicted(ds_, s_.log, term, mi, s_.current_term, false),
    {
        let cl = ds.commit_log;
        lemma_prefix_eq_shrink(s_.log, cl, s_.commit_index, mi);
        assert(prefix_eq(s_.log, cl, mi));
        let ti = choose |ti: int| #![trigger ds.term_log.dom().contains(ti)]
            ds.term_log.dom().contains(ti) && ti <= term && s_.commit_index <= ds.term_commit[ti];
        assert(mi <= ds.term_commit[ti]);
        assert(prefix_eq(cl, ds.term_log[ti], ds.term_commit[ti]));
        lemma_prefix_eq_shrink(cl, ds.term_log[ti], ds.term_commit[ti], mi);
        if ti < term {
            assert(prefix_eq(ds.term_log[term], ds.term_log[ti], ds.term_commit[ti]));
            lemma_prefix_eq_shrink(ds.term_log[term], ds.term_log[ti], ds.term_commit[ti], mi);
            lemma_prefix_eq_sym(ds.term_log[term], ds.term_log[ti], mi);
            lemma_prefix_eq_trans(cl, ds.term_log[ti], ds.term_log[term], mi);
        }
        lemma_prefix_eq_trans(s_.log, cl, ds.term_log[term], mi);
        lemma_agree_from_prefix(ds_, s_.log, term, mi, s_.current_term, false);
    }

    /// [A10] One position of `lemma_agree_after_install`: with the installed log a
    /// prefix of the committing term's log (and of every later term's), the old
    /// relation at `m2` yields the new one.
    proof fn lemma_agree_after_install_at(
        ds: RaftDistributedState, ds_: RaftDistributedState, s: LState, s_: LState,
        t: int, ti: int, index: int, snap_term: int, m2: int,
    )
        requires
            TermLogsWellFormed(ds),
            ds_.term_log == ds.term_log,
            ds.term_log.dom().contains(t),
            ds.term_log.dom().contains(ti),
            ti <= s.current_term,
            s_.current_term == s.current_term,
            s_.log.len() == index,
            1 <= index,
            prefix_eq(s_.log, ds.term_log[ti], index),
            snap_term == ds.term_log[ti][index - 1].term,
            !(index <= s.log.len() && s.log[index - 1].term == snap_term),
            t >= ti ==> prefix_eq(s_.log, ds.term_log[t], index) && ds.term_log[t][index - 1] == ds.term_log[ti][index - 1],
            0 <= m2,
            prefix_eq(s.log, ds.term_log[t], m2) || exists |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                ds.term_log.dom().contains(t2) && t < t2 && t2 <= s.current_term && conflict_below(ds, t, t2, m2),
        ensures
            prefix_eq(s_.log, ds_.term_log[t], m2) || exists |t2: int| #![trigger ds_.term_log.dom().contains(t2)]
                ds_.term_log.dom().contains(t2) && t < t2 && t2 <= s_.current_term && conflict_below(ds_, t, t2, m2),
    {
        if exists |t2: int| #![trigger ds.term_log.dom().contains(t2)]
            ds.term_log.dom().contains(t2) && t < t2 && t2 <= s.current_term && conflict_below(ds, t, t2, m2) {
            // a conflict between term logs, which did not move
            let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                ds.term_log.dom().contains(t2) && t < t2 && t2 <= s.current_term && conflict_below(ds, t, t2, m2);
            assert(conflict_below(ds_, t, t2, m2));
        } else {
            assert(prefix_eq(s.log, ds.term_log[t], m2));
            if m2 <= index {
                if t >= ti {
                    lemma_prefix_eq_shrink(s_.log, ds.term_log[t], index, m2);
                } else if !prefix_eq(s_.log, ds.term_log[t], m2) {
                    // some entry below m2 differs: the committing term conflicts with t there
                    assert(m2 <= ds.term_log[t].len());
                    assert(0 <= m2 <= s_.log.len());
                    let j = choose |j: int| 0 <= j < m2 && #[trigger] s_.log[j] != #[trigger] ds.term_log[t][j];
                    assert(s_.log[j] == ds.term_log[ti][j]);
                    if ds.term_log[ti][j].term == ds.term_log[t][j].term {
                        lemma_lfl_pair_agree(ds, ds.term_log[ti], ds.term_log[t], j);
                        assert(false);
                    }
                    assert(conflict_below(ds, t, ti, m2));
                    assert(conflict_below(ds_, t, ti, m2));
                }
            } else {
                // beyond the snapshot the new log ends; the old log agreed with the term's
                // log there, which therefore carries the entry the snapshot mismatched: a
                // conflict with the committing term (leader completeness rules out t >= ti)
                assert(index <= s.log.len());
                assert(s.log[index - 1] == ds.term_log[t][index - 1]);
                assert(s.log[index - 1].term != snap_term);
                if t >= ti {
                    assert(false);
                } else {
                    assert(ds.term_log[ti][index - 1].term != ds.term_log[t][index - 1].term);
                    assert(conflict_below(ds, t, ti, m2));
                    assert(conflict_below(ds_, t, ti, m2));
                }
            }
        }
    }

    /// [A10] The facts `lemma_agree_after_install_at` needs, and the committing term
    /// they are about: the installed log is the committing term's prefix (and, by
    /// leader completeness, every later term's), and the old log mismatched it.
    /// [S4 split, 2026-10-05] The install's facts read off `log_change` and the step, split
    /// out of `lemma_agree_after_install_setup`, which hit its resource limit once the
    /// accept guard and `log_change` grew (S3, S4).
    proof fn lemma_install_step_facts(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            SnapshotPrefixOk(ds),
            st.kind is InstallSnapshot,
            ds_.server_states[st.server_id].log != st_s(ds, st).log,
        ensures ({
            let s = st_s(ds, st);
            let s_ = ds_.server_states[st.server_id];
            let pkt = kind_pkt(st.kind).unwrap();
            let index = st.kind->InstallSnapshot_index;
            let snap_term = st.kind->InstallSnapshot_snap_term;
            &&& kind_pkt(st.kind) is Some
            &&& ds.network.contains(pkt)
            &&& pkt.msg == LRaftMessage::Snapshot { term: st.kind->InstallSnapshot_term, index, snap_term, prefix: st.kind->InstallSnapshot_prefix }
            &&& ds_.term_log == ds.term_log
            &&& s_.log == ds.commit_log.take(index) && s_.current_term == s.current_term && s_.log.len() == index
            &&& !(index <= s.log.len() && s.log[index - 1].term == snap_term)
        }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let pkt = kind_pkt(st.kind).unwrap();
        let index = st.kind->InstallSnapshot_index;
        let snap_term = st.kind->InstallSnapshot_snap_term;
        let cl = ds.commit_log;
        assert(ds.network.contains(pkt));
        assert(pkt.msg == LRaftMessage::Snapshot { term: st.kind->InstallSnapshot_term, index, snap_term, prefix: st.kind->InstallSnapshot_prefix });
        assert(ds_.term_log == ds.term_log);
        assert(s_.log == cl.take(index) && s_.current_term == s.current_term && s_.log.len() == index);
        assert(!(index <= s.log.len() && s.log[index - 1].term == snap_term));
    }

    proof fn lemma_agree_after_install_setup(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int) -> (ti: int)
        requires
            step_facts(ds, ds_, st),
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            SnapshotPrefixOk(ds),
            st.kind is InstallSnapshot,
            ds_.server_states[st.server_id].log != st_s(ds, st).log,
            ds.term_log.dom().contains(t),
        ensures
            ({
                let s = st_s(ds, st);
                let s_ = ds_.server_states[st.server_id];
                let index = st.kind->InstallSnapshot_index;
                let snap_term = st.kind->InstallSnapshot_snap_term;
                &&& ds_.term_log == ds.term_log
                &&& ds.term_log.dom().contains(ti)
                &&& ti <= s.current_term
                &&& s_.current_term == s.current_term
                &&& s_.log.len() == index
                &&& 1 <= index
                &&& prefix_eq(s_.log, ds.term_log[ti], index)
                &&& snap_term == ds.term_log[ti][index - 1].term
                &&& !(index <= s.log.len() && s.log[index - 1].term == snap_term)
                &&& (t >= ti ==> prefix_eq(s_.log, ds.term_log[t], index) && ds.term_log[t][index - 1] == ds.term_log[ti][index - 1])
            }),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let pkt = kind_pkt(st.kind).unwrap();
        let index = st.kind->InstallSnapshot_index;
        let snap_term = st.kind->InstallSnapshot_snap_term;
        lemma_install_step_facts(ds, ds_, st);
        assert(ds.network.contains(pkt));
        assert(st.kind->InstallSnapshot_term == s.current_term);
        // [S6 split] the prefix argument from explicit facts
        lemma_agree_after_install_setup_core(ds, s, s_, index, snap_term, t)
    }

    /// A prefix taken from a sequence agrees with it (pure sequence fact; split
    /// out 2026-10-05 for the rolling release's resource limit).
    pub proof fn lemma_take_prefix_eq(a: Seq<LLogEntry>, n: int)
        requires 0 <= n <= a.len(),
        ensures a.take(n).len() == n, prefix_eq(a.take(n), a, n),
    {
        assert forall |k: int| #![trigger a.take(n)[k]] #![trigger a[k]] 0 <= k < n implies a.take(n)[k] == a[k] by {}
    }

    /// [S6 split, 2026-10-05] The prefix argument of `lemma_agree_after_install_setup`,
    /// from explicit facts (the packet's SnapshotPrefixOk instance and the step's
    /// outcome): the step's context pushed the one-piece lemma over its resource
    /// limit once the follower accept carried the commit range.
    proof fn lemma_agree_after_install_setup_core(
        ds: RaftDistributedState, s: LState, s_: LState, index: int, snap_term: int, t: int,
    ) -> (ti: int)
        requires
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            ds.term_log.dom().contains(t),
            1 <= index <= ds.commit_log.len(),
            s_.log == ds.commit_log.take(index),
            snap_term == ds.commit_log[index - 1].term,
            s_.current_term == s.current_term,
            !(index <= s.log.len() && s.log[index - 1].term == snap_term),
            exists |ti: int| #![trigger ds.term_log.dom().contains(ti)]
                ds.term_log.dom().contains(ti) && ti <= s.current_term && index <= ds.term_commit[ti],
        ensures
            ds.term_log.dom().contains(ti),
            ti <= s.current_term,
            s_.log.len() == index,
            prefix_eq(s_.log, ds.term_log[ti], index),
            snap_term == ds.term_log[ti][index - 1].term,
            t >= ti ==> prefix_eq(s_.log, ds.term_log[t], index) && ds.term_log[t][index - 1] == ds.term_log[ti][index - 1],
    {
        let cl = ds.commit_log;
        let ti = choose |ti: int| #![trigger ds.term_log.dom().contains(ti)]
            ds.term_log.dom().contains(ti) && ti <= s.current_term && index <= ds.term_commit[ti];
        assert(prefix_eq(cl, ds.term_log[ti], ds.term_commit[ti]));
        lemma_prefix_eq_shrink(cl, ds.term_log[ti], ds.term_commit[ti], index);
        lemma_take_prefix_eq(cl, index); // [S7 split] the take's indexing, without the invariants in context
        assert(prefix_eq(s_.log, cl, index));
        lemma_prefix_eq_trans(s_.log, cl, ds.term_log[ti], index);
        assert(snap_term == cl[index - 1].term);
        assert(cl[index - 1] == ds.term_log[ti][index - 1]);
        if t > ti {
            assert(prefix_eq(ds.term_log[t], ds.term_log[ti], ds.term_commit[ti]));
            lemma_prefix_eq_shrink(ds.term_log[t], ds.term_log[ti], ds.term_commit[ti], index);
            lemma_prefix_eq_sym(ds.term_log[t], ds.term_log[ti], index);
            lemma_prefix_eq_trans(s_.log, ds.term_log[ti], ds.term_log[t], index);
        }
        ti
    }

    /// [A10] An installed snapshot keeps a log's conditional agreement with a term's
    /// log: the new log is a committed prefix, held by the committing term's log and,
    /// by leader completeness, by every later term's; where the old log agreed with
    /// the term's log beyond the snapshot's position, the mismatch there is a conflict
    /// between that term and the committing one.
    pub proof fn lemma_agree_after_install(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, t: int, m: int)
        requires
            step_facts(ds, ds_, st),
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            SnapshotPrefixOk(ds),
            st.kind is InstallSnapshot,
            ds_.server_states[st.server_id].log != st_s(ds, st).log,
            ds.term_log.dom().contains(t),
            0 <= m,
            agrees_or_conflicted(ds, st_s(ds, st).log, t, m, st_s(ds, st).current_term, false),
        ensures
            agrees_or_conflicted(ds_, ds_.server_states[st.server_id].log, t, m, ds_.server_states[st.server_id].current_term, false),
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let index = st.kind->InstallSnapshot_index;
        let snap_term = st.kind->InstallSnapshot_snap_term;
        let ti = lemma_agree_after_install_setup(ds, ds_, st, t);
        assert forall |m2: int| #![trigger prefix_eq(s_.log, ds_.term_log[t], m2)] 0 <= m2 <= m implies {
            ||| prefix_eq(s_.log, ds_.term_log[t], m2)
            ||| exists |t2: int| #![trigger ds_.term_log.dom().contains(t2)]
                    ds_.term_log.dom().contains(t2) && t < t2 && t2 <= s_.current_term && conflict_below(ds_, t, t2, m2)
        } by {
            lemma_agree_after_install_at(ds, ds_, s, s_, t, ti, index, snap_term, m2);
        }
    }

    /// `lemma_responses_agree_new_success`, the accept half.
    pub proof fn lemma_responses_agree_new_success_accept(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, p: LRaftPacket)
        requires
            step_facts(ds, ds_, st),
            ResponsesAgree(ds),
            AppendEntriesFromTermLog(ds),
            LeadersOwnTermLogs(ds), // [S8]
            ServerCommitPrefix(ds),
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            ds_.network.contains(p),
            !ds.network.contains(p),
            p.msg is AppendResponse,
            p.msg->AppendResponse_success,
            st.kind is FollowerHeartbeat || st.kind is FollowerAppend,
        ensures
            ({
                let term = p.msg->AppendResponse_term;
                let match_index = p.msg->AppendResponse_match_index;
                let follower = p.msg->AppendResponse_follower;
                &&& 0 <= follower < ds_.num_servers
                &&& ds_.term_log.dom().contains(term)
                &&& follower != ds_.term_leader[term] // [S8, T1]
                &&& 0 <= match_index <= ds_.term_log[term].len()
                &&& ds_.server_states[follower].current_term >= term
                &&& agrees_or_conflicted(ds_, ds_.server_states[follower].log, term, match_index,
                                         ds_.server_states[follower].current_term, false)
            }),
    {
        lemma_append_sends(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        lemma_lnext_term_monotone(s, s_, c);
        let term = p.msg->AppendResponse_term;
        let mi = p.msg->AppendResponse_match_index;
        let f = p.msg->AppendResponse_follower;
        let i = choose |i: int| 0 <= i < st.sent.len() && p.msg == st.sent[i];
        assert(f == sid);
        assert(term == s_.current_term);
        let pkt = kind_pkt(st.kind).unwrap();
        lemma_ae_packet_facts(ds, pkt);
        let tp = pkt.msg->AppendEntries_term;
        assert(tp == term);
        assert(pkt.dst == sid && pkt.dst != ds.term_leader[tp] && ds_.term_leader[tp] == ds.term_leader[tp]);
        assert(!(s_.role is Leader));
        let heartbeat = st.kind is FollowerHeartbeat;
        // [S8] the accept's facts on the pre-state's records (the sender's term log
        // is unchanged by the step)
        lemma_accept_core(ds, ds_, st);
        assert(accept_post_core(ds, s, s_, c, pkt.msg, st.sent, heartbeat));
        let last_new = pkt.msg->AppendEntries_prev_index + ae_entry_count(pkt.msg->AppendEntries_has_entry);
        assert(mi == last_new);
        assert(prefix_eq(s_.log, ds.term_log[tp], last_new));
        assert(ds_.term_log[tp] == ds.term_log[tp]);
        lemma_agree_from_prefix(ds_, s_.log, tp, mi, s_.current_term, false);
    }

    /// The new success response the stepping follower sends (split out of
    /// `lemma_responses_agree_inductive` for the rolling rlimit, 2026-09-22:
    /// the refusal's fourth guard added a case).
    pub proof fn lemma_responses_agree_new_success(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step, p: LRaftPacket)
        requires
            step_facts(ds, ds_, st),
            ResponsesAgree(ds),
            AppendEntriesFromTermLog(ds),
            LeadersOwnTermLogs(ds), // [S8]
            ServerCommitPrefix(ds),
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            ServerLogsFromLeaders(ds), SnapshotPrefixOk(ds), // [A10]
            ds_.network.contains(p),
            !ds.network.contains(p),
            p.msg is AppendResponse,
            p.msg->AppendResponse_success,
        ensures
            ({
                let term = p.msg->AppendResponse_term;
                let match_index = p.msg->AppendResponse_match_index;
                let follower = p.msg->AppendResponse_follower;
                &&& 0 <= follower < ds_.num_servers
                &&& ds_.term_log.dom().contains(term)
                &&& follower != ds_.term_leader[term] // [S8, T1]
                &&& 0 <= match_index <= ds_.term_log[term].len()
                &&& ds_.server_states[follower].current_term >= term
                &&& agrees_or_conflicted(ds_, ds_.server_states[follower].log, term, match_index,
                                         ds_.server_states[follower].current_term, false)
            }),
    {
        // a dispatcher: the three producers of a success response (kept light for
        // the rolling release's resource limit, 2026-10-05)
        lemma_append_sends(ds, ds_, st);
        if st.kind is InstallSnapshot {
            lemma_responses_agree_new_success_install(ds, ds_, st, p); // [A10]
        } else if st.kind is StaleAppend {
            lemma_responses_agree_new_success_stale(ds, ds_, st, p);
        } else {
            lemma_responses_agree_new_success_accept(ds, ds_, st, p);
        }
    }

    pub proof fn lemma_responses_agree_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            ResponsesAgree(ds),
            AppendEntriesFromTermLog(ds),
            LeadersOwnTermLogs(ds), // [S8]
            ServerCommitPrefix(ds),
            TermLogsWellFormed(ds),
            CommitLogOk(ds),
            LeaderCompletenessGhost(ds),
            ServerLogsFromLeaders(ds), SnapshotPrefixOk(ds), // [A10]
        ensures ResponsesAgree(ds_)
    {
        lemma_append_sends(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        lemma_lnext_term_monotone(s, s_, c);
        assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) implies
            match p.msg {
                LRaftMessage::AppendResponse { term, success, match_index, follower, .. } => success ==> {
                    &&& 0 <= follower < ds_.num_servers
                    &&& ds_.term_log.dom().contains(term)
                    &&& follower != ds_.term_leader[term] // [S8, T1]
                    &&& 0 <= match_index <= ds_.term_log[term].len()
                    &&& ds_.server_states[follower].current_term >= term
                    &&& agrees_or_conflicted(ds_, ds_.server_states[follower].log, term, match_index,
                                             ds_.server_states[follower].current_term, false)
                },
                _ => true,
            } by {
            if p.msg is AppendResponse && p.msg->AppendResponse_success {
                let term = p.msg->AppendResponse_term;
                let mi = p.msg->AppendResponse_match_index;
                let f = p.msg->AppendResponse_follower;
                if ds.network.contains(p) {
                    assert(ds.term_log.dom().contains(term));
                    assert(prefix_eq(ds_.term_log[term], ds.term_log[term], ds.term_log[term].len() as int));
                    assert(ds_.term_leader[term] == ds.term_leader[term]);
                    if f != sid {
                        assert(ds_.server_states[f] == ds.server_states[f]);
                        lemma_agree_transfer(ds, ds_, ds.server_states[f].log, term, mi,
                            ds.server_states[f].current_term, ds.server_states[f].current_term, false);
                    } else {
                        assert(term <= s.current_term);
                        if st.kind is FollowerHeartbeat || st.kind is FollowerAppend {
                            assert(!(s_.role is Leader));
                            // [S8, T1] no response of the leader at its own term: a leader here
                            // answers a later term's append, and `term` is below its term
                            assert(f != ds.term_leader[term]);
                            if s.role is Leader {
                                assert(ds.server_states[sid] == s);
                                assert(ds.term_leader[s.current_term] == sid);
                                assert(term < s.current_term);
                            }
                            lemma_agree_after_accept(ds, ds_, st, term, mi);
                        } else if st.kind is ClientRequest || st.kind is ProposeConfChange {
                            assert(prefix_eq(s_.log, s.log, s.log.len() as int)) by {
                                assert forall |k: int| #![trigger s_.log[k]] #![trigger s.log[k]] 0 <= k < s.log.len() implies s_.log[k] == s.log[k] by {}
                            }
                            lemma_agree_extend_log(ds, s.log, s_.log, term, mi, s.current_term, false);
                            lemma_agree_transfer(ds, ds_, s_.log, term, mi, s.current_term, s_.current_term, false);
                        } else if st.kind is InstallSnapshot && s_.log != s.log {
                            lemma_agree_after_install(ds, ds_, st, term, mi); // [A10]
                        } else if st.kind is RejectAppend && s_.log != s.log {
                            lemma_agree_after_reject(ds, ds_, st, term, mi); // [S3]
                        } else {
                            assert(s_.log == s.log);
                            lemma_agree_transfer(ds, ds_, s.log, term, mi, s.current_term, s_.current_term, false);
                        }
                    }
                } else {
                    lemma_responses_agree_new_success(ds, ds_, st, p);
                }
            }
        }
    }

    // =========================================================================
    // LeaderSelfAgrees
    // =========================================================================

    pub proof fn lemma_leader_self_agrees_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            LeaderSelfAgrees(ds),
            AppendEntriesFromTermLog(ds),
            TermLogsWellFormed(ds),
            LeadersOwnTermLogs(ds),
            CommitLogOk(ds), LeaderCompletenessGhost(ds), SnapshotPrefixOk(ds), // [A10]
            VouchedDurable(ds), DurableOk(ds), // [S8]
        ensures LeaderSelfAgrees(ds_)
    {
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        lemma_lnext_term_monotone(s, s_, c);
        // [S8] the bound is the vouched position: the leader keeps that prefix of its
        // log at every step, and the term log keeps it too
        assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)] ds_.term_log.dom().contains(t) implies {
            let l = ds_.server_states[ds_.term_leader[t]];
            agrees_or_conflicted(ds_, l.log, t, ds_.term_vouched[t], l.current_term, false)
        } by {
            let lid = ds_.term_leader[t];
            if !ds.term_log.dom().contains(t) {
                // a fresh term: nothing vouched yet
                assert(lid == sid && ds_.term_vouched[t] == 0);
                assert(prefix_eq(s_.log, ds_.term_log[t], 0));
                lemma_agree_from_prefix(ds_, s_.log, t, 0, s_.current_term, false);
            } else {
                assert(lid == ds.term_leader[t]);
                let v = ds.term_vouched[t];
                let v_ = ds_.term_vouched[t];
                let l = ds.server_states[lid];
                assert(agrees_or_conflicted(ds, l.log, t, v, l.current_term, false));
                assert(l.current_term >= t);
                assert(0 <= v <= ds.term_commit[t] <= ds.term_log[t].len());
                assert(prefix_eq(ds_.term_log[t], ds.term_log[t], ds.term_log[t].len() as int));
                if lid != sid {
                    assert(ds_.server_states[lid] == l);
                    assert(v_ == v);
                    lemma_agree_transfer(ds, ds_, l.log, t, v, l.current_term, l.current_term, false);
                } else if v_ != v {
                    // the leader counted itself in a commit: the vouch moves to the commit,
                    // and the term log is published past it
                    assert(st.kind is AdvanceCommit && v_ == st.kind->AdvanceCommit_nci && t == s.current_term);
                    lemma_leader_frame(ds, ds_, st);
                    assert(s_.log == s.log);
                    assert(ds_.term_log[t].len() >= v_ && ds_.term_log[t] == s.log.take(ds_.term_log[t].len() as int));
                    assert forall |k: int| #![trigger s_.log[k]] #![trigger ds_.term_log[t][k]] 0 <= k < v_ implies s_.log[k] == ds_.term_log[t][k] by {
                        assert(ds_.term_log[t][k] == s.log[k]);
                    }
                    assert(prefix_eq(s_.log, ds_.term_log[t], v_));
                    lemma_agree_from_prefix(ds_, s_.log, t, v_, s_.current_term, false);
                } else {
                    // the leader's own step keeps its vouched prefix, which the term log holds
                    lemma_leader_keeps_vouched_prefix(ds, ds_, st, t);
                    assert forall |k: int| #![trigger s_.log[k]] #![trigger ds_.term_log[t][k]] 0 <= k < v implies s_.log[k] == ds_.term_log[t][k] by {
                        lemma_leader_holds_vouched(ds, t, k);
                        assert(s_.log[k] == s.log[k]);
                        assert(s.log[k] == ds.term_log[t][k]);
                        assert(ds_.term_log[t][k] == ds.term_log[t][k]);
                    }
                    assert(prefix_eq(s_.log, ds_.term_log[t], v));
                    lemma_agree_from_prefix(ds_, s_.log, t, v, s_.current_term, false);
                }
            }
        }
    }

    // =========================================================================
    // VotesAgree
    // =========================================================================

    pub proof fn lemma_votes_agree_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            VotesAgree(ds),
            ResponsesAgree(ds),
            LeaderSelfAgrees(ds),
            VoteLogsOk(ds),
            TermLogsWellFormed(ds),
        ensures VotesAgree(ds_)
    {
        lemma_vote_records_frame(ds, ds_, st);
        lemma_append_sends(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        lemma_lnext_term_monotone(s, s_, c);
        assert forall |v: int, u: int| #![trigger ds_.pre_election_votes.contains((v, u))]
            ds_.pre_election_votes.contains((v, u)) implies {
                &&& (forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) ==>
                    match p.msg {
                        LRaftMessage::AppendResponse { term, success, match_index, follower, .. } =>
                            (success && follower == v && term < u) ==>
                                agrees_or_conflicted(ds_, ds_.vote_log[(v, u)], term, match_index, u, true),
                        _ => true,
                    })
                &&& (forall |t: int| #![trigger ds_.term_log.dom().contains(t)]
                    ds_.term_log.dom().contains(t) && ds_.term_leader[t] == v && t < u ==>
                        agrees_or_conflicted(ds_, ds_.vote_log[(v, u)], t, ds_.term_vouched[t], u, true)) // [S8]
            } by {
            let vl = ds_.vote_log[(v, u)];
            if ds.pre_election_votes.contains((v, u)) {
                assert(ds.vote_log.dom().contains((v, u)));
                assert(vl == ds.vote_log[(v, u)]);
                assert(0 <= v < ds.num_servers);
                assert(ds.server_states[v].current_term >= u);
                assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) implies
                    match p.msg {
                        LRaftMessage::AppendResponse { term, success, match_index, follower, .. } =>
                            (success && follower == v && term < u) ==>
                                agrees_or_conflicted(ds_, vl, term, match_index, u, true),
                        _ => true,
                    } by {
                    if p.msg is AppendResponse && p.msg->AppendResponse_success
                        && p.msg->AppendResponse_follower == v && p.msg->AppendResponse_term < u {
                        let term = p.msg->AppendResponse_term;
                        let mi = p.msg->AppendResponse_match_index;
                        if ds.network.contains(p) {
                            assert(ds.term_log.dom().contains(term));
                            lemma_agree_transfer(ds, ds_, vl, term, mi, u, u, true);
                        } else {
                            // A new response by v = sid at its new term, which is at least u.
                            assert(v == sid);
                            assert(term == s_.current_term);
                            assert(s_.current_term >= s.current_term >= u);
                            assert(false);
                        }
                    }
                }
                assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)]
                    ds_.term_log.dom().contains(t) && ds_.term_leader[t] == v && t < u implies
                        agrees_or_conflicted(ds_, vl, t, ds_.term_vouched[t], u, true) by {
                    if ds.term_log.dom().contains(t) {
                        assert(ds.term_leader[t] == v);
                        // [S8] v voted at u > t: it is past t, so it neither leads t now nor
                        // leaves t at this step; t's log and vouched position do not move
                        assert(ds.vote_log.dom().contains((v, u)));
                        assert(ds.server_states[v].current_term >= u);
                        if ds_.term_log[t] != ds.term_log[t] {
                            assert(v == sid && t == s.current_term);
                            assert(false);
                        }
                        assert(ds_.term_vouched[t] == ds.term_vouched[t]) by {
                            if ds_.term_vouched[t] != ds.term_vouched[t] { assert(v == sid && t == s.current_term); assert(false); }
                        }
                        lemma_agree_transfer(ds, ds_, vl, t, ds.term_vouched[t], u, u, true);
                    } else {
                        assert(v == sid && t == s_.current_term);
                        assert(false);
                    }
                }
            } else {
                // A new pre-election vote by sid at u, with sid's current log recorded.
                assert(v == sid && u == s_.current_term);
                assert(vl == s.log);
                assert(!ds.term_log.dom().contains(u)) by {
                    if st.kind is BecomeLeader {
                        assert(!ds.term_log.dom().contains(s_.current_term));
                    }
                }
                assert(s.current_term <= u);
                assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) implies
                    match p.msg {
                        LRaftMessage::AppendResponse { term, success, match_index, follower, .. } =>
                            (success && follower == v && term < u) ==>
                                agrees_or_conflicted(ds_, vl, term, match_index, u, true),
                        _ => true,
                    } by {
                    if p.msg is AppendResponse && p.msg->AppendResponse_success
                        && p.msg->AppendResponse_follower == v && p.msg->AppendResponse_term < u {
                        let term = p.msg->AppendResponse_term;
                        let mi = p.msg->AppendResponse_match_index;
                        assert(ds.network.contains(p)) by {
                            if !ds.network.contains(p) {
                                // GrantVote / BecomeLeader send no AppendResponse.
                                assert(st.kind is FollowerHeartbeat || st.kind is FollowerAppend || st.kind is StaleAppend);
                                assert(false);
                            }
                        }
                        assert(ds.term_log.dom().contains(term));
                        assert(agrees_or_conflicted(ds, s.log, term, mi, s.current_term, false));
                        lemma_strict_at_vote(ds, ds_, s.log, term, mi, s.current_term, u);
                    }
                }
                assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)]
                    ds_.term_log.dom().contains(t) && ds_.term_leader[t] == v && t < u implies
                        agrees_or_conflicted(ds_, vl, t, ds_.term_vouched[t], u, true) by {
                    assert(ds.term_log.dom().contains(t)) by {
                        if !ds.term_log.dom().contains(t) { assert(t == s_.current_term); assert(false); }
                    }
                    assert(ds.term_leader[t] == sid);
                    let m = ds.term_vouched[t];
                    assert(ds_.term_vouched[t] == m) by {
                        if ds_.term_vouched[t] != m { assert(st.kind is AdvanceCommit && t == s.current_term); assert(false); }
                    }
                    assert(0 <= m <= ds.term_commit[t] <= ds.term_log[t].len());
                    if ds_.term_log[t] != ds.term_log[t] {
                        // [S8] sid leaves its own term t at this vote: its whole log is published
                        assert(s.role is Leader && t == s.current_term);
                        assert(!(s_.role is Leader) && ds_.term_log[t] == s.log);
                        assert(prefix_eq(s.log, ds.term_log[t], ds.term_log[t].len() as int));
                        assert(prefix_eq(vl, ds_.term_log[t], m));
                        lemma_agree_from_prefix(ds_, vl, t, m, u, true);
                    } else {
                        assert(agrees_or_conflicted(ds, s.log, t, m, s.current_term, false));
                        lemma_strict_at_vote(ds, ds_, s.log, t, m, s.current_term, u);
                    }
                }
            }
        }
    }

    // =========================================================================
    // AllVotesAgree
    // =========================================================================

    /// [A9] Every recorded vote: the same induction as VotesAgree, with the
    /// non-strict bound (a new record inherits the voter's non-strict
    /// agreement, bounded by its term, which the vote term dominates).
    pub proof fn lemma_all_votes_agree_inductive(ds: RaftDistributedState, ds_: RaftDistributedState, st: Step)
        requires
            step_facts(ds, ds_, st),
            AllVotesAgree(ds),
            ResponsesAgree(ds),
            LeaderSelfAgrees(ds),
            VoteLogsOk(ds),
            TermLogsWellFormed(ds),
        ensures AllVotesAgree(ds_)
    {
        lemma_vote_records_frame(ds, ds_, st);
        lemma_append_sends(ds, ds_, st);
        let s = st_s(ds, st);
        let s_ = ds_.server_states[st.server_id];
        let c = st_c(ds, st);
        let sid = st.server_id;
        lemma_lnext_term_monotone(s, s_, c);
        assert forall |v: int, u: int| #![trigger ds_.vote_log.dom().contains((v, u))]
            ds_.vote_log.dom().contains((v, u)) implies {
                &&& (forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) ==>
                    match p.msg {
                        LRaftMessage::AppendResponse { term, success, match_index, follower, .. } =>
                            (success && follower == v && term < u) ==>
                                agrees_or_conflicted(ds_, ds_.vote_log[(v, u)], term, match_index, u, false),
                        _ => true,
                    })
                &&& (forall |t: int| #![trigger ds_.term_log.dom().contains(t)]
                    ds_.term_log.dom().contains(t) && ds_.term_leader[t] == v && t < u ==>
                        agrees_or_conflicted(ds_, ds_.vote_log[(v, u)], t, ds_.term_vouched[t], u, false)) // [S8]
            } by {
            let vl = ds_.vote_log[(v, u)];
            if ds.vote_log.dom().contains((v, u)) {
                assert(vl == ds.vote_log[(v, u)]);
                assert(0 <= v < ds.num_servers);
                assert(ds.server_states[v].current_term >= u);
                assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) implies
                    match p.msg {
                        LRaftMessage::AppendResponse { term, success, match_index, follower, .. } =>
                            (success && follower == v && term < u) ==>
                                agrees_or_conflicted(ds_, vl, term, match_index, u, false),
                        _ => true,
                    } by {
                    if p.msg is AppendResponse && p.msg->AppendResponse_success
                        && p.msg->AppendResponse_follower == v && p.msg->AppendResponse_term < u {
                        let term = p.msg->AppendResponse_term;
                        let mi = p.msg->AppendResponse_match_index;
                        if ds.network.contains(p) {
                            assert(ds.term_log.dom().contains(term));
                            lemma_agree_transfer(ds, ds_, vl, term, mi, u, u, false);
                        } else {
                            assert(v == sid);
                            assert(term == s_.current_term);
                            assert(s_.current_term >= s.current_term >= u);
                            assert(false);
                        }
                    }
                }
                assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)]
                    ds_.term_log.dom().contains(t) && ds_.term_leader[t] == v && t < u implies
                        agrees_or_conflicted(ds_, vl, t, ds_.term_vouched[t], u, false) by {
                    if ds.term_log.dom().contains(t) {
                        assert(ds.term_leader[t] == v);
                        // [S8] v is past t: t's log and vouched position do not move
                        assert(ds.server_states[v].current_term >= u);
                        if ds_.term_log[t] != ds.term_log[t] {
                            assert(v == sid && t == s.current_term);
                            assert(false);
                        }
                        assert(ds_.term_vouched[t] == ds.term_vouched[t]) by {
                            if ds_.term_vouched[t] != ds.term_vouched[t] { assert(v == sid && t == s.current_term); assert(false); }
                        }
                        lemma_agree_transfer(ds, ds_, vl, t, ds.term_vouched[t], u, u, false);
                    } else {
                        assert(v == sid && t == s_.current_term);
                        assert(false);
                    }
                }
            } else {
                // A new record by sid at u, with sid's current log recorded.
                assert(v == sid && u == s_.current_term);
                assert(vl == s.log);
                assert(s.current_term <= u);
                assert forall |p: LRaftPacket| #![trigger ds_.network.contains(p)] ds_.network.contains(p) implies
                    match p.msg {
                        LRaftMessage::AppendResponse { term, success, match_index, follower, .. } =>
                            (success && follower == v && term < u) ==>
                                agrees_or_conflicted(ds_, vl, term, match_index, u, false),
                        _ => true,
                    } by {
                    if p.msg is AppendResponse && p.msg->AppendResponse_success
                        && p.msg->AppendResponse_follower == v && p.msg->AppendResponse_term < u {
                        let term = p.msg->AppendResponse_term;
                        let mi = p.msg->AppendResponse_match_index;
                        assert(ds.network.contains(p)) by {
                            if !ds.network.contains(p) {
                                assert(st.kind is FollowerHeartbeat || st.kind is FollowerAppend || st.kind is StaleAppend);
                                assert(false);
                            }
                        }
                        assert(ds.term_log.dom().contains(term));
                        assert(agrees_or_conflicted(ds, s.log, term, mi, s.current_term, false));
                        lemma_agree_transfer(ds, ds_, s.log, term, mi, s.current_term, u, false);
                    }
                }
                assert forall |t: int| #![trigger ds_.term_log.dom().contains(t)]
                    ds_.term_log.dom().contains(t) && ds_.term_leader[t] == v && t < u implies
                        agrees_or_conflicted(ds_, vl, t, ds_.term_vouched[t], u, false) by {
                    assert(ds.term_log.dom().contains(t)) by {
                        if !ds.term_log.dom().contains(t) { assert(t == s_.current_term); assert(false); }
                    }
                    assert(ds.term_leader[t] == sid);
                    let m = ds.term_vouched[t];
                    assert(ds_.term_vouched[t] == m) by {
                        if ds_.term_vouched[t] != m { assert(st.kind is AdvanceCommit && t == s.current_term); assert(false); }
                    }
                    assert(0 <= m <= ds.term_commit[t] <= ds.term_log[t].len());
                    if ds_.term_log[t] != ds.term_log[t] {
                        // [S8] sid leaves its own term t at this vote: its whole log is published
                        assert(s.role is Leader && t == s.current_term);
                        assert(!(s_.role is Leader) && ds_.term_log[t] == s.log);
                        assert(prefix_eq(s.log, ds.term_log[t], ds.term_log[t].len() as int));
                        assert(prefix_eq(vl, ds_.term_log[t], m));
                        lemma_agree_from_prefix(ds_, vl, t, m, u, false);
                    } else {
                        assert(agrees_or_conflicted(ds, s.log, t, m, s.current_term, false));
                        lemma_agree_transfer(ds, ds_, s.log, t, m, s.current_term, u, false);
                    }
                }
            }
        }
    }

    /// A non-strict agreement bounded by the voter's old term becomes a strict
    /// one at the vote term u when u had no leader yet.
    proof fn lemma_strict_at_vote(
        ds: RaftDistributedState, ds_: RaftDistributedState, log: Seq<LLogEntry>,
        t: int, m: int, bound: int, u: int,
    )
        requires
            term_logs_extend(ds, ds_),
            ds.term_log.dom().contains(t),
            agrees_or_conflicted(ds, log, t, m, bound, false),
            bound <= u,
            !ds.term_log.dom().contains(u),
        ensures
            agrees_or_conflicted(ds_, log, t, m, u, true),
    {
        assert(agrees_or_conflicted(ds, log, t, m, u, true)) by {
            assert forall |m2: int| #![trigger prefix_eq(log, ds.term_log[t], m2)] 0 <= m2 <= m implies {
                ||| prefix_eq(log, ds.term_log[t], m2)
                ||| exists |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                        ds.term_log.dom().contains(t2)
                        && t < t2
                        && t2 < u
                        && conflict_below(ds, t, t2, m2)
            } by {
                if !prefix_eq(log, ds.term_log[t], m2) {
                    let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                        ds.term_log.dom().contains(t2)
                        && t < t2
                        && t2 <= bound
                        && conflict_below(ds, t, t2, m2);
                    assert(t2 != u);
                    assert(t2 < u);
                }
            }
        }
        lemma_agree_transfer(ds, ds_, log, t, m, u, u, true);
    }
}
