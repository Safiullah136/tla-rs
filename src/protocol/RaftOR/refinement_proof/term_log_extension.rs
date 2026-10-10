//! [S8, RaftOR] Extending one term's leader log by entries of that term keeps
//! the record invariants the transfer argument reads. Used where the proof
//! needs the records with a prefix published that the ghost step publishes in
//! the same step: a leader leaving its term (its whole log), a leader
//! committing (the committed position).

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::log_invariants::*;
use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer::*;
use crate::protocol::RaftOR::refinement_proof::commit_transfer_eager::transfer_inv_e;
use crate::protocol::RaftOR::refinement_proof::eager_records::*;
use crate::protocol::RaftOR::refinement_proof::log_induction::term_logs_extend;
use crate::protocol::RaftOR::refinement_proof::log_induction_terms::lemma_lfl_transfer;
use crate::protocol::RaftOR::refinement_proof::log_induction_commit::lemma_prefix_eq_extend_both;
use crate::protocol::RaftOR::refinement_proof::log_induction_agree::lemma_agree_transfer;
use vstd::prelude::*;

verus! {

    /// The records with the leader log of `t0` replaced by `log`.
    pub open spec fn ext_state(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>) -> RaftDistributedState {
        RaftDistributedState { term_log: ds.term_log.insert(t0, log), ..ds }
    }

    /// `log` extends the recorded leader log of `t0` by entries of term `t0`.
    pub open spec fn ext_pre(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>) -> bool {
        &&& ds.term_log.dom().contains(t0)
        &&& prefix_eq(log, ds.term_log[t0], ds.term_log[t0].len() as int)
        &&& forall |k: int| #![trigger log[k]] ds.term_log[t0].len() <= k < log.len() ==> log[k].term == t0
    }

    /// Every record but the term logs is untouched.
    pub proof fn lemma_ext_fields(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        ensures ({
            let dsE = ext_state(ds, t0, log);
            &&& dsE.server_states == ds.server_states && dsE.server_constants == ds.server_constants
            &&& dsE.network == ds.network && dsE.num_servers == ds.num_servers
            &&& dsE.term_leader == ds.term_leader && dsE.term_voters == ds.term_voters
            &&& dsE.term_commit == ds.term_commit && dsE.term_commit_quorum == ds.term_commit_quorum
            &&& dsE.term_vouched == ds.term_vouched
            &&& dsE.vote_log == ds.vote_log && dsE.pre_election_votes == ds.pre_election_votes
            &&& dsE.commit_log == ds.commit_log
            &&& dsE.term_config == ds.term_config && dsE.term_conf_index == ds.term_conf_index
            &&& dsE.term_commit_config == ds.term_commit_config && dsE.term_commit_conf_index == ds.term_commit_conf_index
            &&& dsE.term_outgoing == ds.term_outgoing && dsE.term_commit_outgoing == ds.term_commit_outgoing
            &&& dsE.conf_certs == ds.conf_certs && dsE.term_conf_certs == ds.term_conf_certs
            &&& dsE.term_log == ds.term_log.insert(t0, log)
        }),
    {
    }

    pub proof fn lemma_ext_extend(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires ext_pre(ds, t0, log),
        ensures
            term_logs_extend(ds, ext_state(ds, t0, log)),
            ext_state(ds, t0, log).term_log.dom() == ds.term_log.dom(),
            forall |t: int| #![trigger ds.term_log[t]] ds.term_log.dom().contains(t) && t != t0 ==> ext_state(ds, t0, log).term_log[t] == ds.term_log[t],
    {
        let dsE = ext_state(ds, t0, log);
        assert forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) implies
            dsE.term_log.dom().contains(t) && prefix_eq(dsE.term_log[t], ds.term_log[t], ds.term_log[t].len() as int) by {
            if t == t0 {
                assert(dsE.term_log[t] == log);
            } else {
                assert(dsE.term_log[t] == ds.term_log[t]);
                assert(prefix_eq(ds.term_log[t], ds.term_log[t], ds.term_log[t].len() as int));
            }
        }
        assert(dsE.term_log.dom() =~= ds.term_log.dom());
    }

    /// Positions within the old prefix read the same.
    pub proof fn lemma_ext_old_positions(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires ext_pre(ds, t0, log),
        ensures
            forall |k: int| #![trigger log[k]] #![trigger ds.term_log[t0][k]] 0 <= k < ds.term_log[t0].len() ==> log[k] == ds.term_log[t0][k],
            log.len() >= ds.term_log[t0].len(),
    {
    }

    pub proof fn lemma_ext_term_logs_well_formed(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires TermLogsWellFormed(ds), ext_pre(ds, t0, log),
        ensures TermLogsWellFormed(ext_state(ds, t0, log)),
    {
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        lemma_ext_old_positions(ds, t0, log);
        let tl = ds.term_log[t0];
        let old = tl.len() as int;
        assert(dsE.term_log[t0] == log);
        // the extended log is a leaders' log: the old part was, the rest is t0's own
        lemma_lfl_transfer(ds, dsE, tl);
        assert forall |k: int| #![trigger log[k]] 0 <= k < log.len() implies {
            let tk = log[k].term;
            &&& dsE.term_log.dom().contains(tk)
            &&& dsE.term_log[tk].len() > k
            &&& prefix_eq(log, dsE.term_log[tk], k + 1)
        } by {
            if k < old {
                let tk = tl[k].term;
                assert(log[k] == tl[k]);
                assert(prefix_eq(tl, dsE.term_log[tk], k + 1));
                assert forall |j: int| #![trigger log[j]] #![trigger dsE.term_log[tk][j]] 0 <= j < k + 1 implies log[j] == dsE.term_log[tk][j] by {
                    assert(log[j] == tl[j]);
                }
            } else {
                assert(log[k].term == t0);
            }
        }
        assert forall |t: int| #![trigger dsE.term_log.dom().contains(t)] dsE.term_log.dom().contains(t) implies {
            let tl2 = dsE.term_log[t];
            &&& log_from_leaders(dsE, tl2)
            &&& (forall |k: int| #![trigger tl2[k]] 0 <= k < tl2.len() ==> 0 <= tl2[k].term <= t)
            &&& terms_monotone(tl2)
            &&& t >= 0
            &&& dsE.term_leader.dom().contains(t)
            &&& 0 <= dsE.term_leader[t] < dsE.num_servers
            &&& dsE.term_voters.dom().contains(t)
            &&& dsE.term_commit.dom().contains(t)
            &&& dsE.term_commit_quorum.dom().contains(t)
            &&& 0 <= dsE.term_commit[t] <= tl2.len()
            &&& (dsE.term_commit[t] > 0 ==> tl2[dsE.term_commit[t] - 1].term == t)
            &&& dsE.term_vouched.dom().contains(t)
            &&& 0 <= dsE.term_vouched[t] <= dsE.term_commit[t]
        } by {
            assert(ds.term_log.dom().contains(t));
            let tl2 = dsE.term_log[t];
            if t == t0 {
                assert(tl2 == log);
                assert forall |k: int| #![trigger tl2[k]] 0 <= k < tl2.len() implies 0 <= tl2[k].term <= t by {
                    if k < old { assert(tl2[k] == tl[k]); } else { assert(t >= 0); }
                }
                assert forall |j: int, k: int| #![trigger tl2[j], tl2[k]] 0 <= j <= k < tl2.len() implies tl2[j].term <= tl2[k].term by {
                    if k < old { assert(tl2[j] == tl[j] && tl2[k] == tl[k]); }
                    else { assert(tl2[k].term == t); if j < old { assert(tl2[j] == tl[j]); assert(tl[j].term <= t); } }
                }
                if ds.term_commit[t] > 0 { assert(tl2[ds.term_commit[t] - 1] == tl[ds.term_commit[t] - 1]); }
            } else {
                assert(tl2 == ds.term_log[t]);
                lemma_lfl_transfer(ds, dsE, tl2);
            }
        }
    }

    pub proof fn lemma_ext_append_entries_from_term_log(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires AppendEntriesFromTermLog(ds), ext_pre(ds, t0, log),
        ensures AppendEntriesFromTermLog(ext_state(ds, t0, log)),
    {
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        assert forall |p: LRaftPacket| #![trigger dsE.network.contains(p)] dsE.network.contains(p) implies
            match p.msg {
                LRaftMessage::AppendEntries { term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit, .. } => {
                    let tl2 = dsE.term_log[term];
                    &&& dsE.term_log.dom().contains(term)
                    &&& dsE.term_leader[term] == leader
                    &&& p.dst != leader
                    &&& prev_index >= 0
                    &&& tl2.len() >= prev_index + ae_entry_count(has_entry)
                    &&& (prev_index > 0 ==> tl2[prev_index - 1].term == prev_term)
                    &&& (has_entry ==> tl2[prev_index] == LLogEntry { term: entry_term, value: value, change: entry_change })
                    &&& 0 <= leader_commit <= dsE.commit_log.len()
                    &&& prefix_eq(tl2, dsE.commit_log, leader_commit)
                    &&& (leader_commit > 0 ==> exists |t2: int| #![trigger dsE.term_log.dom().contains(t2)]
                            dsE.term_log.dom().contains(t2) && t2 <= term && leader_commit <= dsE.term_commit[t2])
                }
                _ => true,
            } by {
            if p.msg is AppendEntries {
                let term = p.msg->AppendEntries_term;
                let lc = p.msg->AppendEntries_leader_commit;
                let prev = p.msg->AppendEntries_prev_index;
                assert(ds.network.contains(p));
                let tlo = ds.term_log[term];
                let tl2 = dsE.term_log[term];
                assert(prefix_eq(tl2, tlo, tlo.len() as int));
                if prev > 0 { assert(tl2[prev - 1] == tlo[prev - 1]); }
                if p.msg->AppendEntries_has_entry { assert(tl2[prev] == tlo[prev]); }
                lemma_prefix_eq_extend_both(tlo, ds.commit_log, tl2, dsE.commit_log, lc);
                if lc > 0 {
                    let t2 = choose |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                        ds.term_log.dom().contains(t2) && t2 <= term && lc <= ds.term_commit[t2];
                    assert(dsE.term_log.dom().contains(t2) && lc <= dsE.term_commit[t2]);
                }
            }
        }
    }

    pub proof fn lemma_ext_commit_log_ok(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires CommitLogOk(ds), ext_pre(ds, t0, log),
        ensures CommitLogOk(ext_state(ds, t0, log)),
    {
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        lemma_lfl_transfer(ds, dsE, ds.commit_log);
        assert(dsE.commit_log.len() > 0 ==> exists |t: int| #![trigger dsE.term_log.dom().contains(t)]
                dsE.term_log.dom().contains(t)
                && dsE.term_commit[t] == dsE.commit_log.len()
                && prefix_eq(dsE.commit_log, dsE.term_log[t], dsE.commit_log.len() as int)) by {
            if dsE.commit_log.len() > 0 {
                let ts = choose |ts: int| #![trigger ds.term_log.dom().contains(ts)]
                    ds.term_log.dom().contains(ts)
                    && ds.term_commit[ts] == ds.commit_log.len()
                    && prefix_eq(ds.commit_log, ds.term_log[ts], ds.commit_log.len() as int);
                lemma_prefix_eq_extend_both(ds.commit_log, ds.term_log[ts], dsE.commit_log, dsE.term_log[ts], ds.commit_log.len() as int);
                assert(dsE.term_log.dom().contains(ts));
            }
        }
        assert forall |t: int| #![trigger dsE.term_log.dom().contains(t)] dsE.term_log.dom().contains(t) implies
            dsE.term_commit[t] <= dsE.commit_log.len() && prefix_eq(dsE.commit_log, dsE.term_log[t], dsE.term_commit[t]) by {
            assert(ds.term_log.dom().contains(t));
            lemma_prefix_eq_extend_both(ds.commit_log, ds.term_log[t], dsE.commit_log, dsE.term_log[t], ds.term_commit[t]);
        }
    }

    pub proof fn lemma_ext_leader_completeness(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires LeaderCompletenessGhost(ds), ext_pre(ds, t0, log),
        ensures LeaderCompletenessGhost(ext_state(ds, t0, log)),
    {
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        assert forall |t: int, u: int| #![trigger dsE.term_log.dom().contains(t), dsE.term_log.dom().contains(u)]
            dsE.term_log.dom().contains(t) && dsE.term_log.dom().contains(u) && t < u
            implies prefix_eq(dsE.term_log[u], dsE.term_log[t], dsE.term_commit[t]) by {
            assert(ds.term_log.dom().contains(t) && ds.term_log.dom().contains(u));
            assert(prefix_eq(ds.term_log[u], ds.term_log[t], ds.term_commit[t]));
            lemma_prefix_eq_extend_both(ds.term_log[u], ds.term_log[t], dsE.term_log[u], dsE.term_log[t], ds.term_commit[t]);
        }
    }

    pub proof fn lemma_ext_term_voters_ok(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires TermVotersOk(ds), ext_pre(ds, t0, log),
        ensures TermVotersOk(ext_state(ds, t0, log)),
    {
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        assert forall |t: int| #![trigger dsE.term_log.dom().contains(t)] dsE.term_log.dom().contains(t) implies {
            let l = dsE.term_leader[t];
            let vs = dsE.term_voters[t];
            &&& dsE.vote_log.dom().contains((l, t))
            &&& dsE.pre_election_votes.contains((l, t))
            &&& prefix_eq(dsE.term_log[t], dsE.vote_log[(l, t)], dsE.vote_log[(l, t)].len() as int)
            &&& last_term(dsE.vote_log[(l, t)]) < t
            &&& (forall |p: LRaftPacket| #![trigger dsE.network.contains(p)]
                    dsE.network.contains(p)
                    && p.msg is VoteResponse
                    && p.msg->VoteResponse_granted
                    && p.msg->VoteResponse_term == t
                    && p.msg->VoteResponse_voter == l
                    ==> p.dst == l)
            &&& (forall |p: LRaftPacket| #![trigger dsE.network.contains(p)]
                    dsE.network.contains(p)
                    && p.msg is RequestVote
                    && p.msg->RequestVote_term == t
                    && p.msg->RequestVote_candidate == l
                    ==> p.msg->RequestVote_last_log_index == dsE.vote_log[(l, t)].len()
                        && p.msg->RequestVote_last_log_term == last_term(dsE.vote_log[(l, t)]))
            &&& (forall |w: int| #![trigger vs.contains(w)] vs.contains(w) ==> {
                &&& 0 <= w < dsE.num_servers
                &&& dsE.pre_election_votes.contains((w, t))
                &&& dsE.vote_log.dom().contains((w, t))
                &&& log_up_to_date_seq(dsE.vote_log[(w, t)],
                        last_term(dsE.vote_log[(l, t)]), dsE.vote_log[(l, t)].len() as int)
                &&& (w != l ==> exists |p: LRaftPacket| #![trigger dsE.network.contains(p)] {
                        &&& dsE.network.contains(p)
                        &&& p.dst == l
                        &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
                        &&& term == t && granted && voter == w
                    })
            })
        } by {
            assert(ds.term_log.dom().contains(t));
            let l = ds.term_leader[t];
            let vs = ds.term_voters[t];
            let e = ds.vote_log[(l, t)];
            assert(prefix_eq(ds.term_log[t], e, e.len() as int));
            lemma_prefix_eq_extend_both(ds.term_log[t], e, dsE.term_log[t], e, e.len() as int);
            assert forall |w: int| #![trigger vs.contains(w)] vs.contains(w) implies {
                &&& 0 <= w < dsE.num_servers
                &&& dsE.pre_election_votes.contains((w, t))
                &&& dsE.vote_log.dom().contains((w, t))
                &&& log_up_to_date_seq(dsE.vote_log[(w, t)], last_term(dsE.vote_log[(l, t)]), dsE.vote_log[(l, t)].len() as int)
                &&& (w != l ==> exists |p: LRaftPacket| #![trigger dsE.network.contains(p)] {
                        &&& dsE.network.contains(p)
                        &&& p.dst == l
                        &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
                        &&& term == t && granted && voter == w
                    })
            } by {
                if w != l {
                    let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                        &&& ds.network.contains(p)
                        &&& p.dst == l
                        &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
                        &&& term == t && granted && voter == w
                    };
                    assert(dsE.network.contains(p));
                }
            }
        }
    }

    pub proof fn lemma_ext_vote_logs_ok(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires VoteLogsOk(ds), ext_pre(ds, t0, log),
        ensures VoteLogsOk(ext_state(ds, t0, log)),
    {
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        assert forall |v: int, t: int| #![trigger dsE.vote_log.dom().contains((v, t))]
            dsE.vote_log.dom().contains((v, t)) implies log_from_leaders(dsE, dsE.vote_log[(v, t)]) by {
            lemma_lfl_transfer(ds, dsE, ds.vote_log[(v, t)]);
        }
    }

    pub proof fn lemma_ext_votes_agree(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires VotesAgree(ds), ResponsesAgree(ds), ext_pre(ds, t0, log),
        ensures VotesAgree(ext_state(ds, t0, log)),
    {
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        assert forall |v: int, u: int| #![trigger dsE.pre_election_votes.contains((v, u))]
            dsE.pre_election_votes.contains((v, u)) implies {
                &&& (forall |p: LRaftPacket| #![trigger dsE.network.contains(p)] dsE.network.contains(p) ==>
                    match p.msg {
                        LRaftMessage::AppendResponse { term, success, match_index, follower, .. } =>
                            (success && follower == v && term < u) ==>
                                agrees_or_conflicted(dsE, dsE.vote_log[(v, u)], term, match_index, u, true),
                        _ => true,
                    })
                &&& (forall |t: int| #![trigger dsE.term_log.dom().contains(t)]
                    dsE.term_log.dom().contains(t) && dsE.term_leader[t] == v && t < u ==>
                        agrees_or_conflicted(dsE, dsE.vote_log[(v, u)], t, dsE.term_vouched[t], u, true))
            } by {
            let vl = ds.vote_log[(v, u)];
            assert forall |p: LRaftPacket| #![trigger dsE.network.contains(p)] dsE.network.contains(p) implies
                match p.msg {
                    LRaftMessage::AppendResponse { term, success, match_index, follower, .. } =>
                        (success && follower == v && term < u) ==>
                            agrees_or_conflicted(dsE, vl, term, match_index, u, true),
                    _ => true,
                } by {
                if p.msg is AppendResponse && p.msg->AppendResponse_success
                    && p.msg->AppendResponse_follower == v && p.msg->AppendResponse_term < u {
                    let term = p.msg->AppendResponse_term;
                    assert(ds.network.contains(p));
                    assert(ds.term_log.dom().contains(term));
                    assert(agrees_or_conflicted(ds, vl, term, p.msg->AppendResponse_match_index, u, true));
                    lemma_agree_transfer(ds, dsE, vl, term, p.msg->AppendResponse_match_index, u, u, true);
                }
            }
            assert forall |t: int| #![trigger dsE.term_log.dom().contains(t)]
                dsE.term_log.dom().contains(t) && dsE.term_leader[t] == v && t < u implies
                    agrees_or_conflicted(dsE, vl, t, dsE.term_vouched[t], u, true) by {
                assert(ds.term_log.dom().contains(t));
                lemma_agree_transfer(ds, dsE, vl, t, ds.term_vouched[t], u, u, true);
            }
        }
    }

    pub proof fn lemma_ext_term_config_ok(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires TermConfigOk(ds), ext_pre(ds, t0, log),
        ensures TermConfigOk(ext_state(ds, t0, log)),
    {
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        lemma_ext_old_positions(ds, t0, log);
        if conf_eager_of(ds) {
            lemma_ext_term_config_ok_e(ds, t0, log);
            return;
        }
        assert forall |t: int| #![trigger dsE.term_log.dom().contains(t)] dsE.term_log.dom().contains(t) implies term_config_rec(dsE, t) by {
            assert(ds.term_log.dom().contains(t));
            assert(term_config_rec(ds, t));
            assert(init_config_of(dsE) == init_config_of(ds));
            let l = ds.term_leader[t];
            let elog = ds.vote_log[(l, t)];
            assert forall |i: int| #![trigger dsE.term_log[t][i]]
                elog.len() <= i < dsE.term_log[t].len() implies dsE.term_log[t][i].term == t by {
                if t == t0 && i >= ds.term_log[t0].len() {
                } else {
                    assert(dsE.term_log[t][i] == ds.term_log[t][i]);
                }
            }
        }
    }

    pub proof fn lemma_ext_term_commit_config_ok(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires TermCommitConfigOk(ds), TermLogsWellFormed(ds), ext_pre(ds, t0, log),
        ensures TermCommitConfigOk(ext_state(ds, t0, log)),
    {
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        lemma_ext_old_positions(ds, t0, log);
        if conf_eager_of(ds) {
            lemma_ext_grow(ds, t0, log);
            assert forall |t: int| #![trigger dsE.term_log.dom().contains(t)] dsE.term_log.dom().contains(t) implies term_commit_config_rec_e(dsE, t) by {
                assert(ds.term_log.dom().contains(t));
                assert(term_commit_config_rec_e(ds, t));
                assert(init_config_of(dsE) == init_config_of(ds));
                if ds.term_commit[t] > 0 {
                    lemma_event_shape_grow(ds, dsE, t, ds.term_commit[t], ds.term_commit_quorum[t], ds.term_commit_log[t]);
                }
            }
            return;
        }
        assert forall |t: int| #![trigger dsE.term_log.dom().contains(t)] dsE.term_log.dom().contains(t) implies term_commit_config_rec(dsE, t) by {
            assert(ds.term_log.dom().contains(t));
            assert(term_commit_config_rec(ds, t));
            assert(init_config_of(dsE) == init_config_of(ds));
            let k = ds.term_commit_conf_index[t];
            let n = ds.term_commit[t];
            let tl = ds.term_log[t];
            let tl2 = dsE.term_log[t];
            assert(n <= tl.len());
            assert(prefix_eq(tl2, tl, tl.len() as int));
            if k > 0 { assert(tl2[k - 1] == tl[k - 1]); }
            assert forall |j1: int, j2: int| #![trigger is_conf_entry(tl2, j1), is_conf_entry(tl2, j2)]
                is_conf_entry(tl2, j1) && is_conf_entry(tl2, j2) && j1 < j2 <= n implies k >= j1 by {
                assert(tl2[j1 - 1] == tl[j1 - 1] && tl2[j2 - 1] == tl[j2 - 1]);
                assert(is_conf_entry(tl, j1) && is_conf_entry(tl, j2));
            }
        }
    }

    pub proof fn lemma_ext_term_conf_certs_ok(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires TermConfCertsOk(ds), TermLogsWellFormed(ds), ext_pre(ds, t0, log),
        ensures TermConfCertsOk(ext_state(ds, t0, log)),
    {
        reveal(cert_ok);
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        lemma_ext_old_positions(ds, t0, log);
        assert forall |t: int, j: int| #![trigger dsE.term_conf_certs.dom().contains((t, j))]
            dsE.term_conf_certs.dom().contains((t, j)) implies cert_ok(dsE, t, j, dsE.term_conf_certs[(t, j)]) by {
            lemma_ext_cert_ok(ds, t0, log, t, j, ds.term_conf_certs[(t, j)]);
        }
        assert forall |t: int, j: int| #![trigger dsE.term_log.dom().contains(t), is_conf_entry(dsE.commit_log, j)]
            dsE.term_log.dom().contains(t) && is_conf_entry(dsE.commit_log, j) && j <= dsE.term_commit[t]
            implies cert_before(dsE, t, j) by {
            assert(ds.term_log.dom().contains(t) && is_conf_entry(ds.commit_log, j) && j <= ds.term_commit[t]);
            assert(cert_before(ds, t, j));
            lemma_cert_before_same_certs(ds, dsE, t, j);
        }
    }

    /// `cert_before` reads the certificate records only.
    proof fn lemma_cert_before_same_certs(ds: RaftDistributedState, dsE: RaftDistributedState, t: int, j: int)
        requires ds.term_conf_certs == dsE.term_conf_certs, cert_before(ds, t, j),
        ensures cert_before(dsE, t, j),
    {
        reveal(cert_before);
        let t2 = choose |t2: int| #![trigger ds.term_conf_certs.dom().contains((t2, j))]
            t2 <= t && ds.term_conf_certs.dom().contains((t2, j));
        assert(dsE.term_conf_certs.dom().contains((t2, j)));
    }

    /// One certificate survives the extension: its positions lie within the
    /// term's commit record, below the extension.
    proof fn lemma_ext_cert_ok(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>, t: int, j: int, cert: LConfCert)
        requires
            TermLogsWellFormed(ds), ext_pre(ds, t0, log),
            cert_ok(ds, t, j, cert),
        ensures cert_ok(ext_state(ds, t0, log), t, j, cert),
    {
        reveal(cert_ok);
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        lemma_ext_old_positions(ds, t0, log);
        let tl = ds.term_log[t];
        let tl2 = dsE.term_log[t];
        assert(prefix_eq(tl2, tl, tl.len() as int));
        if conf_eager_of(ds) {
            lemma_ext_cert_ok_e(ds, t0, log, t, j, cert);
            return;
        }
        assert(cert.commit <= ds.term_commit[t] <= tl.len());
        assert(1 <= j <= tl.len());
        assert(tl2[j - 1] == tl[j - 1]);
        assert(is_conf_entry(tl2, j));
        assert(tl2[cert.commit - 1] == tl[cert.commit - 1]);
        lemma_prefix_eq_extend_both(tl, ds.commit_log, tl2, dsE.commit_log, cert.commit);
        assert(init_config_of(dsE) == init_config_of(ds));
        assert(chain(dsE, cert.conf_index) == chain(ds, cert.conf_index));
        assert(chain_out(dsE, cert.conf_index) == chain_out(ds, cert.conf_index));
        assert forall |j1: int, j2: int| #![trigger is_conf_entry(tl2, j1), is_conf_entry(tl2, j2)]
            is_conf_entry(tl2, j1) && is_conf_entry(tl2, j2) && j1 < j2 <= cert.commit implies cert.conf_index >= j1 by {
            assert(tl2[j1 - 1] == tl[j1 - 1] && tl2[j2 - 1] == tl[j2 - 1]);
            assert(is_conf_entry(tl, j1) && is_conf_entry(tl, j2));
        }
        assert forall |w: int| #![trigger cert.quorum.contains(w)] cert.quorum.contains(w) implies
            0 <= w < dsE.num_servers && replicated_rec(dsE, t, cert.commit, w) by {
            assert(replicated_rec(ds, t, cert.commit, w));
            if exists |m: int| #![trigger success_response(ds, t, m, w)] m >= cert.commit && success_response(ds, t, m, w) {
                let m = choose |m: int| #![trigger success_response(ds, t, m, w)] m >= cert.commit && success_response(ds, t, m, w);
                let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                    &&& ds.network.contains(p)
                    &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
                    &&& success && term == t && follower == w && match_index == m
                };
                assert(dsE.network.contains(p));
                assert(success_response(dsE, t, m, w));
            }
        }
    }

    /// The conjuncts of the (opaque) transfer bundle.
    pub proof fn lemma_transfer_inv_conjuncts(ds: RaftDistributedState)
        requires transfer_inv(ds),
        ensures
            WellFormedRaftDistributed(ds), TermLogsWellFormed(ds), TermVotersOk(ds), VoteLogsOk(ds), VotesAgree(ds),
            TermConfigOk(ds), TermConfCertsOk(ds), CommitQuorumsOk(ds), TermCommitConfigOk(ds), CommitLogOk(ds),
            CommitLogLegal(ds),
    {
        reveal(transfer_inv);
    }

    proof fn lemma_ext_part1(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires
            TermLogsWellFormed(ds), TermVotersOk(ds), VoteLogsOk(ds), VotesAgree(ds), ResponsesAgree(ds),
            ext_pre(ds, t0, log),
        ensures
            TermLogsWellFormed(ext_state(ds, t0, log)), TermVotersOk(ext_state(ds, t0, log)),
            VoteLogsOk(ext_state(ds, t0, log)), VotesAgree(ext_state(ds, t0, log)),
    {
        lemma_ext_term_logs_well_formed(ds, t0, log);
        lemma_ext_term_voters_ok(ds, t0, log);
        lemma_ext_vote_logs_ok(ds, t0, log);
        lemma_ext_votes_agree(ds, t0, log);
    }

    proof fn lemma_ext_part2(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires
            TermLogsWellFormed(ds), TermConfigOk(ds), TermConfCertsOk(ds), CommitQuorumsOk(ds), TermCommitConfigOk(ds), CommitLogOk(ds),
            ext_pre(ds, t0, log),
        ensures
            TermConfigOk(ext_state(ds, t0, log)), TermConfCertsOk(ext_state(ds, t0, log)),
            CommitQuorumsOk(ext_state(ds, t0, log)), TermCommitConfigOk(ext_state(ds, t0, log)), CommitLogOk(ext_state(ds, t0, log)),
    {
        lemma_ext_term_config_ok(ds, t0, log);
        lemma_ext_term_conf_certs_ok(ds, t0, log);
        lemma_ext_term_commit_config_ok(ds, t0, log);
        lemma_ext_commit_log_ok(ds, t0, log);
        lemma_ext_commit_quorums_ok(ds, t0, log);
    }

    pub proof fn lemma_ext_commit_quorums_ok(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires CommitQuorumsOk(ds), ext_pre(ds, t0, log),
        ensures CommitQuorumsOk(ext_state(ds, t0, log)),
    {
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        assert forall |t: int| #![trigger dsE.term_log.dom().contains(t)] dsE.term_log.dom().contains(t) implies {
            let q = dsE.term_commit_quorum[t];
            forall |w: int| #![trigger q.contains(w)] q.contains(w) ==>
                0 <= w < dsE.num_servers && replicated_rec(dsE, t, dsE.term_commit[t], w)
        } by {
            assert(ds.term_log.dom().contains(t));
            let q = ds.term_commit_quorum[t];
            let n_ = ds.term_commit[t];
            assert forall |w: int| #![trigger q.contains(w)] q.contains(w) implies
                0 <= w < dsE.num_servers && replicated_rec(dsE, t, n_, w) by {
                assert(replicated_rec(ds, t, n_, w));
                if exists |m: int| #![trigger success_response(ds, t, m, w)] m >= n_ && success_response(ds, t, m, w) {
                    let m = choose |m: int| #![trigger success_response(ds, t, m, w)] m >= n_ && success_response(ds, t, m, w);
                    let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                        &&& ds.network.contains(p)
                        &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
                        &&& success && term == t && follower == w && match_index == m
                    };
                    assert(dsE.network.contains(p));
                    assert(success_response(dsE, t, m, w));
                }
            }
        }
    }

    /// The bundle the transfer lemmas read, in the extended records.
    pub proof fn lemma_ext_transfer_inv(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires transfer_inv(ds), ResponsesAgree(ds), ext_pre(ds, t0, log),
        ensures transfer_inv(ext_state(ds, t0, log)), term_logs_extend(ds, ext_state(ds, t0, log)),
    {
        lemma_transfer_inv_conjuncts(ds);
        lemma_ext_extend(ds, t0, log);
        lemma_ext_part1(ds, t0, log);
        lemma_ext_part2(ds, t0, log);
        lemma_ext_commit_log_legal(ds, t0, log);
        lemma_transfer_inv_of(ext_state(ds, t0, log));
    }

    /// [S9] commit_log and the constants are untouched.
    pub proof fn lemma_ext_commit_log_legal(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires CommitLogLegal(ds),
        ensures CommitLogLegal(ext_state(ds, t0, log)),
    {
        reveal(CommitLogLegal);
        lemma_ext_fields(ds, t0, log);
        assert(init_config_of(ext_state(ds, t0, log)) == init_config_of(ds));
    }

    /// [S9] The records grow under the extension.
    pub proof fn lemma_ext_grow(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires ext_pre(ds, t0, log),
        ensures records_grow(ds, ext_state(ds, t0, log)),
    {
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        assert(prefix_eq(dsE.commit_log, ds.commit_log, ds.commit_log.len() as int));
    }

    /// [S9] The eager election records under the extension.
    pub proof fn lemma_ext_term_config_ok_e(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires TermConfigOk(ds), ext_pre(ds, t0, log), conf_eager_of(ds),
        ensures TermConfigOk(ext_state(ds, t0, log)),
    {
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        lemma_ext_old_positions(ds, t0, log);
        lemma_ext_grow(ds, t0, log);
        assert forall |t: int| #![trigger dsE.term_log.dom().contains(t)] dsE.term_log.dom().contains(t) implies term_config_rec_e(dsE, t) by {
            assert(ds.term_log.dom().contains(t));
            assert(term_config_rec_e(ds, t));
            assert(init_config_of(dsE) == init_config_of(ds));
            let l = ds.term_leader[t];
            let elog = ds.vote_log[(l, t)];
            lemma_conf_committed_by_grow(ds, dsE, t - 1, elog);
            assert forall |i: int| #![trigger dsE.term_log[t][i]]
                elog.len() <= i < dsE.term_log[t].len() implies dsE.term_log[t][i].term == t by {
                if t == t0 && i >= ds.term_log[t0].len() {
                } else {
                    assert(dsE.term_log[t][i] == ds.term_log[t][i]);
                }
            }
        }
    }

    /// [S9] The eager discipline's invariants under the extension, given that the new entries
    /// are legal.
    pub proof fn lemma_ext_eager_ok(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires EagerOk(ds), ext_pre(ds, t0, log), conf_eager_of(ds) ==> own_entries_ok(ds, log, t0),
            conf_eager_of(ds) ==> conf_committed_by(ds, t0, log),   // [S9]
        ensures EagerOk(ext_state(ds, t0, log)),
    {
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        lemma_ext_grow(ds, t0, log);
        if conf_eager_of(ds) {
            assert(conf_eager_of(dsE));
            // [S9] the committed parents
            assert(EagerCommitted(dsE)) by {
                reveal(EagerCommitted);
                assert forall |t: int| #![trigger dsE.term_log.dom().contains(t)] dsE.term_log.dom().contains(t) implies
                    conf_committed_by(dsE, t, dsE.term_log[t]) by {
                    assert(ds.term_log.dom().contains(t));
                    if t == t0 { lemma_conf_committed_by_grow(ds, dsE, t0, log); }
                    else { lemma_conf_committed_by_grow(ds, dsE, t, ds.term_log[t]); }
                }
                assert forall |i: int| #![trigger dsE.server_states[i]] 0 <= i < dsE.num_servers implies {
                    let s = dsE.server_states[i];
                    s.role is Leader && dsE.term_log.dom().contains(s.current_term) ==> conf_committed_by(dsE, s.current_term, s.log)
                } by {
                    let s = ds.server_states[i];
                    assert(dsE.server_states[i] == s);
                    if s.role is Leader && dsE.term_log.dom().contains(s.current_term) {
                        assert(ds.term_log.dom().contains(s.current_term));
                        lemma_conf_committed_by_grow(ds, dsE, s.current_term, s.log);
                    }
                }
            }
            // [S9 §4f] the known-committed entries: the servers are unchanged, the records grow
            assert(ConfCommittedOk(dsE)) by {
                assert forall |i: int| #![trigger dsE.server_states[i]] 0 <= i < dsE.num_servers implies
                    conf_committed_srv_ok(dsE, dsE.server_states[i]) by {
                    let s = ds.server_states[i];
                    assert(dsE.server_states[i] == s);
                    assert(conf_committed_srv_ok(ds, s));
                    if s.conf_committed > 0 { lemma_committed_in_grow(ds, dsE, s.current_term, s.log, s.conf_committed); }
                }
            }
            assert forall |t: int| #![trigger dsE.term_log.dom().contains(t)] dsE.term_log.dom().contains(t) implies
                own_entries_ok(dsE, dsE.term_log[t], t)
                && (dsE.term_barrier.dom().contains(t) <==> dsE.term_commit[t] > 0)
                && (dsE.term_barrier.dom().contains(t) ==> barrier_rec(dsE, t)) by {
                assert(ds.term_log.dom().contains(t));
                if t == t0 {
                    lemma_own_entries_ok_grow(ds, dsE, log, t0);
                } else {
                    lemma_own_entries_ok_grow(ds, dsE, ds.term_log[t], t);
                }
                if dsE.term_barrier.dom().contains(t) {
                    assert(barrier_rec(ds, t));
                    let b = ds.term_barrier[t];
                    lemma_event_shape_grow(ds, dsE, t, b.commit, b.quorum, ds.term_barrier_log[t]);
                    assert(init_config_of(dsE) == init_config_of(ds));
                    assert forall |w: int| #![trigger b.quorum.contains(w)] b.quorum.contains(w) implies replicated_rec(dsE, t, b.commit, w) by {
                        assert(replicated_rec(ds, t, b.commit, w));
                        if exists |m: int| #![trigger success_response(ds, t, m, w)] m >= b.commit && success_response(ds, t, m, w) {
                            let m = choose |m: int| #![trigger success_response(ds, t, m, w)] m >= b.commit && success_response(ds, t, m, w);
                            let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                                &&& ds.network.contains(p)
                                &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
                                &&& success && term == t && follower == w && match_index == m
                            };
                            assert(dsE.network.contains(p));
                            assert(success_response(dsE, t, m, w));
                        }
                    }
                }
            }
            assert forall |i: int| #![trigger dsE.server_states[i]] 0 <= i < dsE.num_servers implies {
                let s = dsE.server_states[i];
                let t = s.current_term;
                s.role is Leader && dsE.term_log.dom().contains(t) ==> {
                    &&& own_entries_ok(dsE, s.log, t)
                    &&& (dsE.term_commit[t] == 0 ==> (forall |j: int| #![trigger is_conf_entry(s.log, j)]
                            is_conf_entry(s.log, j) && s.log[j - 1].term == t ==>
                            quorum_refines(fold_config(init_config_of(dsE), s.log, j), fold_outgoing(init_config_of(dsE), s.log, j),
                                dsE.term_config[t], dsE.term_outgoing[t])))
                }
            } by {
                let s = ds.server_states[i];
                let t = s.current_term;
                assert(dsE.server_states[i] == s);
                if s.role is Leader && dsE.term_log.dom().contains(t) {
                    assert(ds.term_log.dom().contains(t));
                    lemma_own_entries_ok_grow(ds, dsE, s.log, t);
                    assert(init_config_of(dsE) == init_config_of(ds));
                }
            }
        }
    }

    /// [S9] The configuration entries of the extended records name servers.
    pub proof fn lemma_ext_universe(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires ConfEntriesInUniverse(ds), ext_pre(ds, t0, log), conf_entries_in_universe(log, ds.num_servers),
        ensures ConfEntriesInUniverse(ext_state(ds, t0, log)),
    {
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        assert forall |t: int| #![trigger dsE.term_log.dom().contains(t)] dsE.term_log.dom().contains(t) implies
            conf_entries_in_universe(dsE.term_log[t], dsE.num_servers) by {
            assert(ds.term_log.dom().contains(t));
        }
        assert forall |i: int| #![trigger dsE.server_states[i]] 0 <= i < dsE.num_servers implies
            conf_entries_in_universe(dsE.server_states[i].log, dsE.num_servers) by {
            assert(dsE.server_states[i] == ds.server_states[i]);
        }
    }

    /// [S9] The eager transfer bundle under the extension.
    pub proof fn lemma_ext_transfer_inv_e(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>)
        requires
            transfer_inv_e(ds), ResponsesAgree(ds), ext_pre(ds, t0, log),
            own_entries_ok(ds, log, t0), conf_entries_in_universe(log, ds.num_servers),
            conf_committed_by(ds, t0, log),   // [S9]
        ensures transfer_inv_e(ext_state(ds, t0, log)),
    {
        reveal(crate::protocol::RaftOR::refinement_proof::commit_transfer_eager::transfer_inv_e);
        lemma_ext_transfer_inv(ds, t0, log);
        lemma_ext_eager_ok(ds, t0, log);
        lemma_ext_universe(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        assert(init_config_of(ext_state(ds, t0, log)) == init_config_of(ds));
    }

    /// [S9] An eager certificate survives the extension.
    proof fn lemma_ext_cert_ok_e(ds: RaftDistributedState, t0: int, log: Seq<LLogEntry>, t: int, j: int, cert: LConfCert)
        requires TermLogsWellFormed(ds), ext_pre(ds, t0, log), cert_ok_e(ds, t, j, cert),
        ensures cert_ok_e(ext_state(ds, t0, log), t, j, cert),
    {
        let dsE = ext_state(ds, t0, log);
        lemma_ext_fields(ds, t0, log);
        lemma_ext_extend(ds, t0, log);
        lemma_ext_old_positions(ds, t0, log);
        let tl = ds.term_log[t];
        let tl2 = dsE.term_log[t];
        assert(prefix_eq(tl2, tl, tl.len() as int));
        assert(cert.commit <= ds.term_commit[t] <= tl.len());
        assert(tl2.take(cert.commit) =~= tl.take(cert.commit));
        lemma_ext_grow(ds, t0, log);
        lemma_event_shape_grow(ds, dsE, t, cert.commit, cert.quorum, tl.take(cert.commit));
        assert(tl2[j - 1] == tl[j - 1]);
        assert forall |j2: int| #![trigger is_conf_entry(tl2, j2)] j < j2 <= cert.commit implies !is_conf_entry(tl2, j2) by {
            assert(tl2[j2 - 1] == tl[j2 - 1]);
            assert(!is_conf_entry(tl, j2));
        }
        assert forall |k: int| #![trigger tl2[k]] 0 <= k < cert.commit implies tl2[k] == dsE.commit_log[k] by {
            assert(tl2[k] == tl[k]);
        }
        assert forall |w: int| #![trigger cert.quorum.contains(w)] cert.quorum.contains(w) implies
            0 <= w < dsE.num_servers && replicated_rec(dsE, t, cert.commit, w) by {
            assert(replicated_rec(ds, t, cert.commit, w));
            if exists |m: int| #![trigger success_response(ds, t, m, w)] m >= cert.commit && success_response(ds, t, m, w) {
                let m = choose |m: int| #![trigger success_response(ds, t, m, w)] m >= cert.commit && success_response(ds, t, m, w);
                let p = choose |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                    &&& ds.network.contains(p)
                    &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
                    &&& success && term == t && follower == w && match_index == m
                };
                assert(dsE.network.contains(p));
                assert(success_response(dsE, t, m, w));
            }
        }
    }
}
