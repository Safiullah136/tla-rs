// Log-side safety invariants for the truncating spec (round-3 hardening,
// docs/ghost-log/spec/raft-spec.md §4).
//
// The pre-round-3 proof rested on LogAppendOnly: a server's log only ever
// grew, so every fact observed about a log at some point (a vote, an
// AppendResponse, a leader's entry) stayed readable from the CURRENT log.
// With truncation (H2) and old-term replication (H7) that is false, and the
// state-based notion of "committed" (a majority currently holds the entry)
// is not even stable. The invariants here are stated over the HISTORY
// variables of RaftDistributedState instead:
//
//   term_log[T]   the leader-of-T's log            (append-only while T leads)
//   vote_log      each voter's log when it voted   (frozen snapshots)
//   commit_log    the global committed prefix      (prefix-monotone)
//
// Three backbone invariants carry the safety argument:
//   LFL  every entry with term T is term_log[T]'s entry, with the prefix
//        below it agreeing with term_log[T]         => LogMatching
//   LCG  a later term's log contains everything an earlier term committed
//        as leader                                  => leader completeness
//   SCP  every server's committed prefix is commit_log's prefix
//                                                   => StateMachineSafety
// and two CONDITIONAL agreement invariants (ResponsesAgree / VotesAgree)
// replace LogAppendOnly: a log that once agreed with term_log[T] up to m
// either still does, or was truncated by a leader of an intermediate term
// whose log CONFLICTS with term_log[T] below m. The commit-transfer lemma
// (commit_transfer.rs) turns that conflict into a contradiction by induction
// on the term, which is exactly the Raft paper's argument.

use crate::protocol::RaftOR::types::*;
use crate::protocol::RaftOR::raft::*;
use crate::protocol::RaftOR::read_index::*;
use crate::protocol::RaftOR::raft_refinement::LNextAtomic;
use crate::protocol::RaftOR::refinement_proof::state_machine::*;
use crate::protocol::RaftOR::refinement_proof::message_invariants::*;
use crate::protocol::RaftOR::refinement_proof::invariants::*;
use crate::protocol::RaftOR::refinement_proof::step_kinds::*;
use crate::protocol::RaftOR::refinement_proof::log_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_frame::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_terms::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_votes::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_commit::*;
use crate::protocol::RaftOR::refinement_proof::read_invariants::*;
use crate::protocol::RaftOR::refinement_proof::read_induction::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_agree::*;
use crate::protocol::RaftOR::refinement_proof::log_induction_accepted::*; // [S6, RaftOR]
use crate::protocol::RaftOR::refinement_proof::durable_induction::*; // [S8, RaftOR]
use vstd::prelude::*;
use vstd::{map::*, seq::*, set::*};

use crate::protocol::RaftOR::refinement_proof::membership_invariants::*;
use crate::protocol::RaftOR::refinement_proof::membership_induction::*;

verus! {

    // =========================================================================
    // Log helpers
    // =========================================================================

    /// The term of the last entry (0 for the empty log), as raft.tla's LastTerm.
    pub open spec fn last_term(log: Seq<LLogEntry>) -> int {
        if log.len() == 0 { 0int } else { log[log.len() - 1].term }
    }

    /// `a` and `b` agree on their first `n` entries (both have at least `n`).
    pub open spec fn prefix_eq(a: Seq<LLogEntry>, b: Seq<LLogEntry>, n: int) -> bool {
        &&& 0 <= n <= a.len()
        &&& n <= b.len()
        &&& forall |k: int| #![trigger a[k]] #![trigger b[k]] 0 <= k < n ==> a[k] == b[k]
    }

    /// Entry terms never decrease along the log.
    pub open spec fn terms_monotone(log: Seq<LLogEntry>) -> bool {
        forall |j: int, k: int| #![trigger log[j], log[k]]
            0 <= j <= k < log.len() ==> log[j].term <= log[k].term
    }

    /// raft.tla's up-to-date test, on a log value: the candidate summary
    /// (last term, last index) is at least as recent as `log`'s.
    pub open spec fn log_up_to_date_seq(log: Seq<LLogEntry>, cand_last_term: int, cand_last_index: int) -> bool {
        cand_last_term > last_term(log)
            || (cand_last_term == last_term(log) && cand_last_index >= log.len())
    }

    /// LFL for one log value: every entry came from the leader of its term,
    /// and the log agrees with that leader's log up to and including it.
    pub open spec fn log_from_leaders(ds: RaftDistributedState, log: Seq<LLogEntry>) -> bool {
        forall |k: int| #![trigger log[k]] 0 <= k < log.len() ==> {
            let t = log[k].term;
            &&& ds.term_log.dom().contains(t)
            &&& ds.term_log[t].len() > k
            &&& prefix_eq(log, ds.term_log[t], k + 1)
        }
    }

    /// term_log[t2] disagrees with term_log[t] (by term) at some index below m.
    pub open spec fn conflict_below(ds: RaftDistributedState, t: int, t2: int, m: int) -> bool {
        exists |j: int| #![trigger ds.term_log[t2][j], ds.term_log[t][j]]
            0 <= j < m
            && j < ds.term_log[t2].len()
            && j < ds.term_log[t].len()
            && ds.term_log[t2][j].term != ds.term_log[t][j].term
    }

    /// `log` agrees with term_log[t] on every prefix up to `m`, except where
    /// a leader of a term t2 in (t, bound] (or (t, bound) when `strict`)
    /// conflicts with term_log[t] below that prefix -- the only way a log that
    /// once agreed can have been truncated.
    pub open spec fn agrees_or_conflicted(
        ds: RaftDistributedState, log: Seq<LLogEntry>, t: int, m: int, bound: int, strict: bool,
    ) -> bool {
        forall |m2: int| #![trigger prefix_eq(log, ds.term_log[t], m2)] 0 <= m2 <= m ==> {
            ||| prefix_eq(log, ds.term_log[t], m2)
            ||| exists |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                    ds.term_log.dom().contains(t2)
                    && t < t2
                    && (if strict { t2 < bound } else { t2 <= bound })
                    && conflict_below(ds, t, t2, m2)
        }
    }

    /// A success AppendResponse from `w` at term `t` claiming `m` entries.
    pub open spec fn success_response(ds: RaftDistributedState, t: int, m: int, w: int) -> bool {
        exists |p: LRaftPacket| #![trigger ds.network.contains(p)] {
            &&& ds.network.contains(p)
            &&& p.msg matches LRaftMessage::AppendResponse { term, success, match_index, follower, .. }
            &&& success && term == t && follower == w && match_index == m
        }
    }

    /// `w` is known to have replicated term_log[t] up to `n_`, as the records
    /// state it: it is the leader itself, up to the position it vouched for
    /// ([S8, RaftOR]: within its durable prefix, not its whole log), or it
    /// answered a success AppendResponse at t reaching n_. Stable across steps
    /// (the vouched position only grows, the network only grows).
    pub open spec fn replicated_rec(ds: RaftDistributedState, t: int, n_: int, w: int) -> bool {
        ||| (w == ds.term_leader[t] && n_ <= ds.term_vouched[t])
        ||| n_ == 0
        ||| exists |m: int| #![trigger success_response(ds, t, m, w)] m >= n_ && success_response(ds, t, m, w)
    }

    /// `replicated_rec`, or the leader still at its term counting its durable
    /// prefix (what an AdvanceCommit step reads before it records the vouch).
    pub open spec fn replicated(ds: RaftDistributedState, t: int, n_: int, w: int) -> bool {
        ||| replicated_rec(ds, t, n_, w)
        ||| (w == ds.term_leader[t] && ds.server_states[w].role is Leader && ds.server_states[w].current_term == t
             && n_ <= ds.server_states[w].durable_len)
    }

    // =========================================================================
    // Term records
    // =========================================================================

    /// Every recorded term is fully recorded and its leader log is well formed:
    /// LFL for the log itself (TLC), terms bounded by the term and non-negative,
    /// monotone; the commit record lies within the log and its last committed
    /// entry has the term itself (LAdvanceCommitIndex's guard).
    pub open spec fn TermLogsWellFormed(ds: RaftDistributedState) -> bool {
        forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==> {
            let tl = ds.term_log[t];
            &&& log_from_leaders(ds, tl)
            &&& (forall |k: int| #![trigger tl[k]] 0 <= k < tl.len() ==> 0 <= tl[k].term <= t)
            &&& terms_monotone(tl)
            &&& t >= 0
            &&& ds.term_leader.dom().contains(t)
            &&& 0 <= ds.term_leader[t] < ds.num_servers
            &&& ds.term_voters.dom().contains(t)
            &&& ds.term_commit.dom().contains(t)
            &&& ds.term_commit_quorum.dom().contains(t)
            &&& 0 <= ds.term_commit[t] <= tl.len()
            &&& (ds.term_commit[t] > 0 ==> tl[ds.term_commit[t] - 1].term == t)
            // [S8] the leader's vouched position lies within its commit record
            &&& ds.term_vouched.dom().contains(t)
            &&& 0 <= ds.term_vouched[t] <= ds.term_commit[t]
        }
    }

    /// A leader's log IS its term's log, and the term's records name it. The
    /// leader of a recorded term never falls below that term, and never
    /// campaigns at it again (so no second election at t can happen).
    pub open spec fn LeadersOwnTermLogs(ds: RaftDistributedState) -> bool {
        &&& (forall |i: int| #![trigger ds.server_states[i]]
            0 <= i < ds.num_servers && ds.server_states[i].role is Leader ==> {
                let t = ds.server_states[i].current_term;
                let l = ds.server_states[i];
                &&& ds.term_log.dom().contains(t)
                // [S8, RaftOR] the term log is the published prefix of the leader's
                // log; beyond it the log holds the leader's own term's entries only
                &&& prefix_eq(l.log, ds.term_log[t], ds.term_log[t].len() as int)
                &&& (forall |k: int| #![trigger l.log[k]] ds.term_log[t].len() <= k < l.log.len() ==> l.log[k].term == t)
                &&& ds.term_leader[t] == i
                // Its own commit record never exceeds its commit index, which lies
                // within the published prefix.
                &&& ds.term_commit[t] <= l.commit_index
                &&& l.commit_index <= ds.term_log[t].len()
            })
        &&& (forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==> {
                let l = ds.server_states[ds.term_leader[t]];
                &&& l.current_term >= t
                &&& (l.current_term == t ==> !(l.role is Candidate))
                &&& (l.current_term == t ==> l.has_voted && l.voted_for == ds.term_leader[t])
                &&& (l.current_term == t && l.role is Leader ==> prefix_eq(l.log, ds.term_log[t], ds.term_log[t].len() as int))
            })
    }

    /// The election record of a term: a quorum of pre-election voters, each
    /// with a recorded vote log, each (other than the leader) with its granted
    /// VoteResponse to the leader in the network; the leader's own RequestVote
    /// is in the network, its election log (vote_log[(leader, t)]) is a prefix
    /// of term_log[t], and every voter's vote log is not more up to date than
    /// the election log (the vote was granted under candidate_log_ok).
    pub open spec fn TermVotersOk(ds: RaftDistributedState) -> bool {
        forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==> {
            let l = ds.term_leader[t];
            let vs = ds.term_voters[t];
            // [A9] the voters' size is stated against the election configuration
            // (membership_invariants::TermConfigOk)
            &&& ds.vote_log.dom().contains((l, t))
            &&& ds.pre_election_votes.contains((l, t))
            &&& prefix_eq(ds.term_log[t], ds.vote_log[(l, t)], ds.vote_log[(l, t)].len() as int)
            // The election log predates every term-t entry.
            &&& last_term(ds.vote_log[(l, t)]) < t
            // The leader's own granted vote at t went to itself.
            &&& (forall |p: LRaftPacket| #![trigger ds.network.contains(p)]
                    ds.network.contains(p)
                    && p.msg is VoteResponse
                    && p.msg->VoteResponse_granted
                    && p.msg->VoteResponse_term == t
                    && p.msg->VoteResponse_voter == l
                    ==> p.dst == l)
            // Every RequestVote of the leader at t summarizes its election log.
            &&& (forall |p: LRaftPacket| #![trigger ds.network.contains(p)]
                    ds.network.contains(p)
                    && p.msg is RequestVote
                    && p.msg->RequestVote_term == t
                    && p.msg->RequestVote_candidate == l
                    ==> p.msg->RequestVote_last_log_index == ds.vote_log[(l, t)].len()
                        && p.msg->RequestVote_last_log_term == last_term(ds.vote_log[(l, t)]))
            &&& (forall |w: int| #![trigger vs.contains(w)] vs.contains(w) ==> {
                &&& 0 <= w < ds.num_servers
                &&& ds.pre_election_votes.contains((w, t))
                &&& ds.vote_log.dom().contains((w, t))
                &&& log_up_to_date_seq(ds.vote_log[(w, t)],
                        last_term(ds.vote_log[(l, t)]), ds.vote_log[(l, t)].len() as int)
                &&& (w != l ==> exists |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                        &&& ds.network.contains(p)
                        &&& p.dst == l
                        &&& p.msg matches LRaftMessage::VoteResponse { term, granted, voter, .. }
                        &&& term == t && granted && voter == w
                    })
            })
        }
    }

    /// A candidate's log is frozen since its Timeout: its RequestVote is in
    /// the network and every RequestVote of its term carries its current
    /// last-log summary.
    pub open spec fn CandidatesFrozen(ds: RaftDistributedState) -> bool {
        forall |i: int| #![trigger ds.server_states[i]]
            0 <= i < ds.num_servers && ds.server_states[i].role is Candidate ==> {
                let s = ds.server_states[i];
                &&& s.current_term >= 1
                // [A9] A candidate holds no entry of its own term (it never accepted
                // an append at that term: that would have made it a follower).
                &&& last_term(s.log) < s.current_term
                // A candidate's own vote record (a self-delivered RequestVote) is its frozen log.
                &&& (ds.vote_log.dom().contains((i, s.current_term)) ==> ds.vote_log[(i, s.current_term)] == s.log)
                &&& (forall |p: LRaftPacket| #![trigger ds.network.contains(p)]
                        ds.network.contains(p)
                        && p.msg is RequestVote
                        && p.msg->RequestVote_term == s.current_term
                        && p.msg->RequestVote_candidate == i
                        ==> p.msg->RequestVote_last_log_index == s.log.len()
                            && p.msg->RequestVote_last_log_term == last_term(s.log))
            }
    }

    /// Votes a candidate counts were cast before its term had a leader,
    /// unless the term already has one (in which case the candidate cannot
    /// reach a quorum).
    pub open spec fn CandidateVotesPreElection(ds: RaftDistributedState) -> bool {
        forall |i: int, w: int| #![trigger ds.server_states[i].votes_granted.contains(w)]
            0 <= i < ds.num_servers
            && ds.server_states[i].role is Candidate
            && ds.server_states[i].votes_granted.contains(w)
            && w != i
            ==> ds.pre_election_votes.contains((w, ds.server_states[i].current_term))
                || ds.term_log.dom().contains(ds.server_states[i].current_term)
    }

    // =========================================================================
    // Vote records
    // =========================================================================

    /// Vote logs are snapshots of well-formed logs; the voter has reached the
    /// term; pre-election votes are recorded.
    pub open spec fn VoteLogsOk(ds: RaftDistributedState) -> bool {
        &&& (forall |v: int, t: int| #![trigger ds.vote_log.dom().contains((v, t))]
            ds.vote_log.dom().contains((v, t)) ==> {
                &&& 0 <= v < ds.num_servers
                &&& ds.server_states[v].current_term >= t
                &&& log_from_leaders(ds, ds.vote_log[(v, t)])
                &&& terms_monotone(ds.vote_log[(v, t)])
                // A voter still at the term has voted (its vote is fixed for the term).
                &&& (ds.server_states[v].current_term == t ==> ds.server_states[v].has_voted)
                // A vote at a term that still has no leader was cast before any election.
                &&& (!ds.term_log.dom().contains(t) ==> ds.pre_election_votes.contains((v, t)))
            })
        &&& (forall |v: int, t: int| #![trigger ds.pre_election_votes.contains((v, t))]
            ds.pre_election_votes.contains((v, t)) ==> ds.vote_log.dom().contains((v, t)))
    }

    /// A server that has voted at its current term for another server saw
    /// that server's RequestVote (a self vote needs none).
    pub open spec fn VotedForHasRequest(ds: RaftDistributedState) -> bool {
        forall |v: int| #![trigger ds.server_states[v]]
            0 <= v < ds.num_servers
            && ds.server_states[v].has_voted
            && ds.server_states[v].voted_for != v
            ==> exists |p: LRaftPacket| #![trigger ds.network.contains(p)] {
                &&& ds.network.contains(p)
                &&& p.msg is RequestVote
                &&& p.msg->RequestVote_term == ds.server_states[v].current_term
                &&& p.msg->RequestVote_candidate == ds.server_states[v].voted_for
            }
    }

    /// A vote record is not more up to date than the RequestVote of the
    /// candidate the voter is (still) committed to at that term. This is what
    /// makes a REPEATED grant (raft-rs re-answers a duplicate RequestVote)
    /// consistent with the first record.
    pub open spec fn RecordUpToDate(ds: RaftDistributedState) -> bool {
        forall |v: int, t: int, p: LRaftPacket|
            #![trigger ds.vote_log.dom().contains((v, t)), ds.network.contains(p)]
            ds.vote_log.dom().contains((v, t))
            && ds.network.contains(p)
            && p.msg is RequestVote
            && p.msg->RequestVote_term == t
            && ds.server_states[v].current_term == t
            && ds.server_states[v].has_voted
            && ds.server_states[v].voted_for == p.msg->RequestVote_candidate
            ==> log_up_to_date_seq(ds.vote_log[(v, t)], p.msg->RequestVote_last_log_term, p.msg->RequestVote_last_log_index)
    }

    /// Every granted VoteResponse in the network has its vote recorded.
    pub open spec fn GrantedVotesRecorded(ds: RaftDistributedState) -> bool {
        forall |p: LRaftPacket| #![trigger ds.network.contains(p)] ds.network.contains(p) ==>
            match p.msg {
                LRaftMessage::VoteResponse { term, granted, voter, .. } =>
                    granted ==> ds.vote_log.dom().contains((voter, term)),
                _ => true,
            }
    }

    /// A granted vote was granted under candidate_log_ok against the
    /// candidate's RequestVote summary: the recorded vote log is not more up
    /// to date than that summary.
    pub open spec fn VotesUpToDate(ds: RaftDistributedState) -> bool {
        forall |vote_pkt: LRaftPacket, req: LRaftPacket|
            #![trigger ds.network.contains(vote_pkt), ds.network.contains(req)]
            ds.network.contains(vote_pkt) && ds.network.contains(req)
            && (vote_pkt.msg is VoteResponse)
            && vote_pkt.msg->VoteResponse_granted
            && (req.msg is RequestVote)
            && vote_pkt.msg->VoteResponse_term == req.msg->RequestVote_term
            && vote_pkt.dst == req.msg->RequestVote_candidate
            && ds.vote_log.dom().contains((vote_pkt.msg->VoteResponse_voter, vote_pkt.msg->VoteResponse_term))
        ==> log_up_to_date_seq(
                ds.vote_log[(vote_pkt.msg->VoteResponse_voter, vote_pkt.msg->VoteResponse_term)],
                req.msg->RequestVote_last_log_term,
                req.msg->RequestVote_last_log_index)
    }

    // =========================================================================
    // Commit records
    // =========================================================================

    /// The commit quorum recorded for a term is a quorum of servers each
    /// known to have replicated the term's log up to its commit record.
    pub open spec fn CommitQuorumsOk(ds: RaftDistributedState) -> bool {
        forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==> {
            let q = ds.term_commit_quorum[t];
            // [A9] the quorum's size is stated against its configuration (TermCommitConfigOk)
            &&& (forall |w: int| #![trigger q.contains(w)] q.contains(w) ==>
                    0 <= w < ds.num_servers && replicated_rec(ds, t, ds.term_commit[t], w))
        }
    }

    /// LCG: a later term's leader log contains everything an earlier term
    /// committed as leader.
    pub open spec fn LeaderCompletenessGhost(ds: RaftDistributedState) -> bool {
        forall |t: int, u: int| #![trigger ds.term_log.dom().contains(t), ds.term_log.dom().contains(u)]
            ds.term_log.dom().contains(t) && ds.term_log.dom().contains(u) && t < u
            ==> prefix_eq(ds.term_log[u], ds.term_log[t], ds.term_commit[t])
    }

    /// commit_log is a leader-log prefix (of the term that committed furthest)
    /// and contains every term's commit record.
    pub open spec fn CommitLogOk(ds: RaftDistributedState) -> bool {
        &&& log_from_leaders(ds, ds.commit_log)
        &&& (ds.commit_log.len() > 0 ==> exists |t: int| #![trigger ds.term_log.dom().contains(t)]
                ds.term_log.dom().contains(t)
                && ds.term_commit[t] == ds.commit_log.len()
                && prefix_eq(ds.commit_log, ds.term_log[t], ds.commit_log.len() as int))
        &&& (forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==>
                ds.term_commit[t] <= ds.commit_log.len()
                && prefix_eq(ds.commit_log, ds.term_log[t], ds.term_commit[t]))
    }

    /// SCP: every server's committed prefix is commit_log's prefix, and was
    /// committed by some term the server has reached.
    pub open spec fn ServerCommitPrefix(ds: RaftDistributedState) -> bool {
        forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers ==> {
            let s = ds.server_states[i];
            &&& 0 <= s.commit_index <= ds.commit_log.len()
            &&& prefix_eq(s.log, ds.commit_log, s.commit_index)
            &&& (s.commit_index > 0 ==> exists |t: int| #![trigger ds.term_log.dom().contains(t)]
                    ds.term_log.dom().contains(t)
                    && t <= s.current_term
                    && s.commit_index <= ds.term_commit[t])
        }
    }

    /// Commit information carried by a vote message at `term`: a commit_log
    /// position committed by some term not above `term`.
    pub open spec fn commit_info_ok(ds: RaftDistributedState, term: int, commit: int, commit_term: int) -> bool {
        &&& 0 <= commit <= ds.commit_log.len()
        &&& (commit > 0 ==> {
            &&& ds.commit_log[commit - 1].term == commit_term
            &&& exists |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                    ds.term_log.dom().contains(t2) && t2 <= term && commit <= ds.term_commit[t2]
        })
    }

    // =========================================================================
    // Message records
    // =========================================================================

    /// AEI: an AppendEntries at term T carries term_log[T]'s entry at its
    /// position with the right prev summary, from T's leader, with a carried
    /// commit that is a commit_log position T's log agrees with.
    pub open spec fn AppendEntriesFromTermLog(ds: RaftDistributedState) -> bool {
        forall |p: LRaftPacket| #![trigger ds.network.contains(p)] ds.network.contains(p) ==>
            match p.msg {
                LRaftMessage::AppendEntries { term, leader, prev_index, prev_term, entry_term, value, entry_change, has_entry, leader_commit, .. } => {
                    let tl = ds.term_log[term];
                    &&& ds.term_log.dom().contains(term)
                    &&& ds.term_leader[term] == leader
                    // [S8, RaftOR; T1] a leader never appends to itself
                    &&& p.dst != leader
                    &&& prev_index >= 0
                    &&& tl.len() >= prev_index + ae_entry_count(has_entry)
                    &&& (prev_index > 0 ==> tl[prev_index - 1].term == prev_term)
                    &&& (has_entry ==> tl[prev_index] == LLogEntry { term: entry_term, value: value, change: entry_change })
                    &&& 0 <= leader_commit <= ds.commit_log.len()
                    &&& prefix_eq(tl, ds.commit_log, leader_commit)
                    &&& (leader_commit > 0 ==> exists |t2: int| #![trigger ds.term_log.dom().contains(t2)]
                            ds.term_log.dom().contains(t2) && t2 <= term && leader_commit <= ds.term_commit[t2])
                }
                _ => true,
            }
    }

    /// Every shared commit position in the network is true, and so is the
    /// position a read answer names (raft-rs step_follower: maybe_commit(m.index, m.term)).
    pub open spec fn CommitInfoOk(ds: RaftDistributedState) -> bool {
        forall |p: LRaftPacket| #![trigger ds.network.contains(p)] ds.network.contains(p) ==>
            match p.msg {
                LRaftMessage::CommitInfo { term, commit, commit_term } =>
                    commit_info_ok(ds, term, commit, commit_term),
                LRaftMessage::ReadIndexResp { term, index, .. } =>
                    commit_info_ok(ds, term, index, term),
                _ => true,
            }
    }

    /// A leader's match_index entries come from success responses at its term.
    pub open spec fn MatchIndexFromResponses(ds: RaftDistributedState) -> bool {
        forall |i: int, f: u64| #![trigger ds.server_states[i].match_index[f]]
            0 <= i < ds.num_servers
            && ds.server_states[i].role is Leader
            && ds.server_states[i].match_index.dom().contains(f)
            ==> success_response(ds, ds.server_states[i].current_term,
                                 ds.server_states[i].match_index[f] as int, f as int)
    }

    /// [S8-2, RaftOR] The durable prefix of a server's log: what a crash keeps.
    pub open spec fn durable_log(s: LState) -> Seq<LLogEntry> {
        s.log.take(s.durable_len)
    }

    /// A follower that answered success at term t up to m agreed with
    /// term_log[t] up to m at that moment; now it either still does or was
    /// truncated by a conflicting later leader (a term it has reached).
    pub open spec fn ResponsesAgree(ds: RaftDistributedState) -> bool {
        forall |p: LRaftPacket| #![trigger ds.network.contains(p)] ds.network.contains(p) ==>
            match p.msg {
                LRaftMessage::AppendResponse { term, success, match_index, follower, .. } => success ==> {
                    &&& 0 <= follower < ds.num_servers
                    &&& ds.term_log.dom().contains(term)
                    // [S8, RaftOR; T1] the leader of the term never answers its own append
                    &&& follower != ds.term_leader[term]
                    &&& 0 <= match_index <= ds.term_log[term].len()
                    &&& ds.server_states[follower].current_term >= term
                    // [S8-2] measured on the durable prefix: what a restart keeps (every
                    // success reply's position is durable when it is sent)
                    &&& agrees_or_conflicted(ds, durable_log(ds.server_states[follower]), term, match_index,
                                             ds.server_states[follower].current_term, false)
                },
                _ => true,
            }
    }

    /// The same for a term's leader and its own term log.
    pub open spec fn LeaderSelfAgrees(ds: RaftDistributedState) -> bool {
        forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==> {
            let l = ds.server_states[ds.term_leader[t]];
            // [S8, RaftOR] up to the position the leader vouched for (a lossy restart may
            // drop what lies beyond)
            agrees_or_conflicted(ds, l.log, t, ds.term_vouched[t], l.current_term, false)
        }
    }

    /// The same for a pre-election vote log, with the truncating term
    /// STRICTLY below the vote's term (no leader of the vote's term existed
    /// when the vote was cast).
    pub open spec fn VotesAgree(ds: RaftDistributedState) -> bool {
        forall |v: int, u: int| #![trigger ds.pre_election_votes.contains((v, u))]
            ds.pre_election_votes.contains((v, u)) ==> {
                &&& (forall |p: LRaftPacket| #![trigger ds.network.contains(p)] ds.network.contains(p) ==>
                    match p.msg {
                        LRaftMessage::AppendResponse { term, success, match_index, follower, .. } =>
                            (success && follower == v && term < u) ==>
                                agrees_or_conflicted(ds, ds.vote_log[(v, u)], term, match_index, u, true),
                        _ => true,
                    })
                &&& (forall |t: int| #![trigger ds.term_log.dom().contains(t)]
                    ds.term_log.dom().contains(t) && ds.term_leader[t] == v && t < u ==>
                        agrees_or_conflicted(ds, ds.vote_log[(v, u)], t, ds.term_vouched[t], u, true)) // [S8] up to the vouched position
            }
    }

    /// [A9] The same for EVERY recorded vote, with the truncating term at most
    /// the vote's term: a vote cast after the term's election may have been
    /// truncated by that term's leader.
    pub open spec fn AllVotesAgree(ds: RaftDistributedState) -> bool {
        forall |v: int, u: int| #![trigger ds.vote_log.dom().contains((v, u))]
            ds.vote_log.dom().contains((v, u)) ==> {
                &&& (forall |p: LRaftPacket| #![trigger ds.network.contains(p)] ds.network.contains(p) ==>
                    match p.msg {
                        LRaftMessage::AppendResponse { term, success, match_index, follower, .. } =>
                            (success && follower == v && term < u) ==>
                                agrees_or_conflicted(ds, ds.vote_log[(v, u)], term, match_index, u, false),
                        _ => true,
                    })
                &&& (forall |t: int| #![trigger ds.term_log.dom().contains(t)]
                    ds.term_log.dom().contains(t) && ds.term_leader[t] == v && t < u ==>
                        agrees_or_conflicted(ds, ds.vote_log[(v, u)], t, ds.term_vouched[t], u, false)) // [S8]
            }
    }

    /// LFL for every server log.
    /// [A10] SnapshotPrefixOk: every snapshot on the wire carries a committed
    /// prefix: its `prefix` is the committed log up to its position, its term
    /// that entry's, and its position was committed by a term at or below the
    /// sender's (what the sender's ServerCommitPrefix said when it sent it).
    pub open spec fn SnapshotPrefixOk(ds: RaftDistributedState) -> bool {
        forall |p: LRaftPacket| #![trigger ds.network.contains(p)] ds.network.contains(p) ==> match p.msg {
            LRaftMessage::Snapshot { term, index, snap_term, prefix } => {
                &&& 1 <= index <= ds.commit_log.len()
                &&& prefix == ds.commit_log.take(index)
                &&& snap_term == ds.commit_log[index - 1].term
                &&& ds.term_log.dom().contains(term)
                // [S8, RaftOR; T1] a leader never sends a snapshot to itself
                &&& p.dst != ds.term_leader[term]
                &&& exists |t: int| #![trigger ds.term_log.dom().contains(t)]
                        ds.term_log.dom().contains(t) && t <= term && index <= ds.term_commit[t]
            },
            _ => true,
        }
    }

    /// [S6, RaftOR] The accepted prefix lies within the log and agrees with the
    /// leader log of the node's own term: it is what the node took from that
    /// leader (openraft `log_progress.accepted`; a leader's own log end). The
    /// follower's commit rule rests on it (LFollowerAppendEntries,
    /// LFollowerHeartbeat: at most min(leader commit, accepted)).
    pub open spec fn AcceptedAgrees(ds: RaftDistributedState) -> bool {
        forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers ==> {
            let s = ds.server_states[i];
            &&& 0 <= s.accepted <= s.log.len()
            // [S8] a leader's accepted prefix reaches beyond its published prefix
            &&& (s.accepted > 0 && !(s.role is Leader) ==> ds.term_log.dom().contains(s.current_term)
                    && prefix_eq(s.log, ds.term_log[s.current_term], s.accepted))
        }
    }

    /// [S8, RaftOR] The durable prefix lies within the log; a candidate's log is
    /// durable (LTimeout's guard, kept while its log is frozen); the sent prefix
    /// is a leader's (0 otherwise) and lies within its log.
    pub open spec fn DurableOk(ds: RaftDistributedState) -> bool {
        forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers ==> {
            let s = ds.server_states[i];
            &&& 0 <= s.durable_len <= s.log.len()
            &&& (s.role is Candidate ==> s.durable_len == s.log.len())
            &&& (!(s.role is Leader) ==> s.sent_len == 0)
            &&& 0 <= s.sent_len <= s.log.len()
        }
    }

    /// [S8, RaftOR] The entries of a term's leader log beyond its election log have
    /// that term (a leader appends entries of its own term only).
    pub open spec fn LeaderTailOwnTerm(ds: RaftDistributedState) -> bool {
        forall |t: int, k: int| #![trigger ds.term_log[t][k]]
            ds.term_log.dom().contains(t)
            && ds.vote_log[(ds.term_leader[t], t)].len() <= k < ds.term_log[t].len()
            ==> ds.term_log[t][k].term == t
    }

    /// [S8, RaftOR] While a term's leader leads it, its published prefix (the
    /// term's leader log) lies within the longest of its election log, its sent
    /// prefix and its commit index, and its election log is durable. With
    /// LRestart's resume guard (sent and committed within the durable prefix),
    /// the published prefix survives a crash: a lossy resume drops only
    /// unpublished entries, which no term log, packet or other server refers to.
    pub open spec fn published_bound_at(ds: RaftDistributedState, t: int) -> bool {
        let li = ds.term_leader[t];
        let l = ds.server_states[li];
        let e = ds.vote_log[(li, t)].len() as int;
        &&& ds.vote_log.dom().contains((li, t))
        &&& e <= l.durable_len
        &&& ds.term_log[t].len() <= e || ds.term_log[t].len() <= l.sent_len || ds.term_log[t].len() <= l.commit_index
    }

    /// [S8, RaftOR] The leader of a term keeps, durably, the positions it vouched
    /// for in its commit quorums: they were within its durable prefix when it
    /// vouched, and a cut never reaches a position every later leader also holds.
    pub open spec fn VouchedDurable(ds: RaftDistributedState) -> bool {
        forall |t: int| #![trigger ds.term_log.dom().contains(t)] ds.term_log.dom().contains(t) ==>
            ds.term_vouched[t] <= ds.server_states[ds.term_leader[t]].durable_len
    }

    pub open spec fn PublishedBound(ds: RaftDistributedState) -> bool {
        forall |t: int| #![trigger ds.term_log.dom().contains(t)]
            ds.term_log.dom().contains(t)
            && ds.server_states[ds.term_leader[t]].current_term == t
            && ds.server_states[ds.term_leader[t]].role is Leader
            ==> published_bound_at(ds, t)
    }

    /// [S8, RaftOR] The part of a server's log the leaders' logs account for: a
    /// leader's published prefix (its own unpublished entries are in no term
    /// log yet), anyone else's whole log.
    pub open spec fn visible_log(ds: RaftDistributedState, i: int) -> Seq<LLogEntry> {
        let s = ds.server_states[i];
        if s.role is Leader && ds.term_log.dom().contains(s.current_term) {
            s.log.take(ds.term_log[s.current_term].len() as int)
        } else {
            s.log
        }
    }

    pub open spec fn ServerLogsFromLeaders(ds: RaftDistributedState) -> bool {
        forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers ==>
            log_from_leaders(ds, visible_log(ds, i))
    }

    // =========================================================================
    // The bundle
    // =========================================================================

    pub open spec fn LogInvariants(ds: RaftDistributedState) -> bool {
        &&& TermLogsWellFormed(ds)
        &&& LeadersOwnTermLogs(ds)
        &&& TermVotersOk(ds)
        &&& CandidatesFrozen(ds)
        &&& CandidateVotesPreElection(ds)
        &&& VoteLogsOk(ds)
        &&& RecordUpToDate(ds)
        &&& VotedForHasRequest(ds)
        &&& GrantedVotesRecorded(ds)
        &&& VotesUpToDate(ds)
        &&& CommitQuorumsOk(ds)
        &&& LeaderCompletenessGhost(ds)
        &&& CommitLogOk(ds)
        &&& ServerCommitPrefix(ds)
        &&& AppendEntriesFromTermLog(ds)
        &&& CommitInfoOk(ds)
        &&& MatchIndexFromResponses(ds)
        &&& ResponsesAgree(ds)
        &&& LeaderSelfAgrees(ds)
        &&& VotesAgree(ds)
        &&& AllVotesAgree(ds)
        &&& ServerLogsFromLeaders(ds)
        // [A10] snapshots on the wire are committed prefixes
        &&& SnapshotPrefixOk(ds)
        // [S6, RaftOR] the accepted prefix is a prefix of its term's leader log
        &&& AcceptedAgrees(ds)
        // [S8, RaftOR] the durable and sent prefixes
        &&& DurableOk(ds)
        &&& LeaderTailOwnTerm(ds)
        &&& PublishedBound(ds)
        &&& VouchedDurable(ds)
        // [A8] the read queue, the read messages, and the answered reads
        &&& ReadInvariants(ds)
        // [A9] the configuration chain, the lag facts, the certificates
        &&& MembershipInvariants(ds)
    }

    // =========================================================================
    // Derived: LogMatching, StateMachineSafety, LogTermsMonotonic
    // =========================================================================

    /// Two logs that came from leaders agree below a common (index, term).
    pub proof fn lemma_lfl_pair_agree(
        ds: RaftDistributedState, a: Seq<LLogEntry>, b: Seq<LLogEntry>, k: int,
    )
        requires
            TermLogsWellFormed(ds),
            log_from_leaders(ds, a),
            log_from_leaders(ds, b),
            0 <= k < a.len(),
            0 <= k < b.len(),
            a[k].term == b[k].term,
        ensures
            forall |m: int| #![trigger a[m]] #![trigger b[m]] 0 <= m <= k ==> a[m] == b[m],
    {
        let t = a[k].term;
        assert(prefix_eq(a, ds.term_log[t], k + 1));
        assert(prefix_eq(b, ds.term_log[t], k + 1));
        assert forall |m: int| #![trigger a[m]] #![trigger b[m]] 0 <= m <= k implies a[m] == b[m] by {
            assert(a[m] == ds.term_log[t][m]);
            assert(b[m] == ds.term_log[t][m]);
        }
    }

    /// [S8, RaftOR] A position of a server's log is visible (within its published
    /// prefix, if it leads) or lies in a leader's unpublished tail, where every
    /// entry is of its own term.
    pub proof fn lemma_visible_or_own_tail(ds: RaftDistributedState, i: int, k: int)
        requires
            TermLogsWellFormed(ds), ServerLogsFromLeaders(ds), LeadersOwnTermLogs(ds),
            0 <= i < ds.num_servers,
            0 <= k < ds.server_states[i].log.len(),
        ensures ({
            let s = ds.server_states[i];
            let v = visible_log(ds, i);
            &&& v.len() <= s.log.len()
            &&& forall |m: int| #![trigger v[m]] #![trigger s.log[m]] 0 <= m < v.len() ==> v[m] == s.log[m]
            &&& (k < v.len() ==> ds.term_log.dom().contains(s.log[k].term)
                    && ds.term_log[s.log[k].term].len() > k
                    && prefix_eq(s.log, ds.term_log[s.log[k].term], k + 1))
            &&& (k >= v.len() ==> s.role is Leader && s.log[k].term == s.current_term
                    && ds.term_log.dom().contains(s.current_term)
                    && ds.term_leader[s.current_term] == i
                    && ds.term_log[s.current_term].len() <= k)
        }),
    {
        let s = ds.server_states[i];
        let v = visible_log(ds, i);
        assert(log_from_leaders(ds, v));
        if s.role is Leader {
            assert(ds.term_log.dom().contains(s.current_term));
        }
        if k < v.len() {
            let t = s.log[k].term;
            assert(v[k] == s.log[k]);
            assert(prefix_eq(v, ds.term_log[t], k + 1));
            assert forall |m: int| #![trigger s.log[m]] #![trigger ds.term_log[t][m]] 0 <= m < k + 1 implies s.log[m] == ds.term_log[t][m] by {
                assert(v[m] == s.log[m]);
            }
        }
    }

    pub proof fn lemma_log_matching_from_invariants(ds: RaftDistributedState)
        requires
            TermLogsWellFormed(ds),
            ServerLogsFromLeaders(ds),
            LeadersOwnTermLogs(ds),
        ensures
            LogMatching(ds),
    {
        assert forall |i: int, j: int, k: int| #![trigger ds.server_states[i], ds.server_states[j].log[k]] #![trigger ds.server_states[i].log[k], ds.server_states[j]]
            0 <= i < ds.num_servers && 0 <= j < ds.num_servers
            && 0 <= k < ds.server_states[i].log.len()
            && 0 <= k < ds.server_states[j].log.len()
            && ds.server_states[i].log[k].term == ds.server_states[j].log[k].term
        implies (forall |m: int| 0 <= m <= k
                && m < ds.server_states[i].log.len()
                && m < ds.server_states[j].log.len()
                ==> ds.server_states[i].log[m] == ds.server_states[j].log[m])
        by {
            lemma_log_matching_at(ds, i, j, k);
        }
    }

    /// [S8, RaftOR] Two logs agreeing on a term at a position agree below it: both
    /// positions are visible (the leaders' logs of that term), or one lies in a
    /// leader's unpublished tail, and then the other server is that leader (a
    /// visible entry of the term lies within the term's published prefix).
    proof fn lemma_log_matching_at(ds: RaftDistributedState, i: int, j: int, k: int)
        requires
            TermLogsWellFormed(ds), ServerLogsFromLeaders(ds), LeadersOwnTermLogs(ds),
            0 <= i < ds.num_servers && 0 <= j < ds.num_servers,
            0 <= k < ds.server_states[i].log.len(),
            0 <= k < ds.server_states[j].log.len(),
            ds.server_states[i].log[k].term == ds.server_states[j].log[k].term,
        ensures forall |m: int| 0 <= m <= k ==> ds.server_states[i].log[m] == ds.server_states[j].log[m],
    {
        let a = ds.server_states[i].log;
        let b = ds.server_states[j].log;
        let t = a[k].term;
        lemma_visible_or_own_tail(ds, i, k);
        lemma_visible_or_own_tail(ds, j, k);
        let va = visible_log(ds, i);
        let vb = visible_log(ds, j);
        if k < va.len() && k < vb.len() {
            assert forall |m: int| 0 <= m <= k implies a[m] == b[m] by {
                assert(a[m] == ds.term_log[t][m]);
                assert(b[m] == ds.term_log[t][m]);
            }
        } else {
            // one position is in a leader's tail: the other server is that leader
            if k >= va.len() && k < vb.len() {
                assert(ds.term_log[t].len() > k);
                assert(false);
            }
            if k >= vb.len() && k < va.len() {
                assert(ds.term_log[t].len() > k);
                assert(false);
            }
            assert(ds.term_leader[t] == i && ds.term_leader[t] == j);
            assert(i == j);
        }
    }

    pub proof fn lemma_sms_from_invariants(ds: RaftDistributedState)
        requires
            ServerCommitPrefix(ds),
        ensures
            StateMachineSafety(ds),
    {
        assert forall |i: int, j: int, k: int| #![trigger ds.server_states[i], ds.server_states[j].log[k]] #![trigger ds.server_states[j], ds.server_states[i].log[k]]
            0 <= i < ds.num_servers && 0 <= j < ds.num_servers
            && 0 <= k < ds.server_states[i].commit_index
            && 0 <= k < ds.server_states[j].commit_index
            && k < ds.server_states[i].log.len()
            && k < ds.server_states[j].log.len()
        implies ds.server_states[i].log[k] == ds.server_states[j].log[k]
        by {
            assert(ds.server_states[i].log[k] == ds.commit_log[k]);
            assert(ds.server_states[j].log[k] == ds.commit_log[k]);
        }
    }

    pub proof fn lemma_log_terms_monotonic_from_invariants(ds: RaftDistributedState)
        requires
            TermLogsWellFormed(ds),
            ServerLogsFromLeaders(ds),
            LeadersOwnTermLogs(ds),
            CurrentTermGeLogTerms(ds),
        ensures
            LogTermsMonotonic(ds),
    {
        assert forall |i: int, j: int, k: int| #![trigger ds.server_states[i].log[j], ds.server_states[i].log[k]]
            0 <= i < ds.num_servers
            && 0 <= j <= k
            && k < ds.server_states[i].log.len()
        implies ds.server_states[i].log[j].term <= ds.server_states[i].log[k].term
        by {
            let log = ds.server_states[i].log;
            let t = log[k].term;
            lemma_visible_or_own_tail(ds, i, k);
            if k < visible_log(ds, i).len() {
                assert(prefix_eq(log, ds.term_log[t], k + 1));
                assert(log[j] == ds.term_log[t][j]);
                assert(log[k] == ds.term_log[t][k]);
                assert(terms_monotone(ds.term_log[t]));
            } else {
                // [S8] a leader's tail entry is of its term, which bounds every entry
                assert(t == ds.server_states[i].current_term);
                assert(log[j].term <= ds.server_states[i].current_term);
            }
        }
    }

    // =========================================================================
    // Init
    // =========================================================================

    pub proof fn lemma_log_invariants_init(ds: RaftDistributedState)
        requires RaftDistributedInit(ds)
        ensures LogInvariants(ds)
    {
        assert forall |i: int| #![trigger ds.server_states[i]] 0 <= i < ds.num_servers implies
            log_from_leaders(ds, ds.server_states[i].log)
            && prefix_eq(ds.server_states[i].log, ds.commit_log, ds.server_states[i].commit_index)
            && 0 <= ds.server_states[i].accepted <= ds.server_states[i].log.len() // [S6]
            && ds.server_states[i].durable_len == 0 && ds.server_states[i].sent_len == 0 && ds.server_states[i].log.len() == 0 // [S8]
            && ds.server_states[i].role is Follower
        by {
            assert(LInit(ds.server_states[i], ds.server_constants[i]));
        }
        lemma_read_invariants_init(ds);
        lemma_membership_invariants_init(ds);
    }

    // =========================================================================
    // Induction: assembled from the per-invariant lemmas
    // =========================================================================

    /// The full step of the log bundle. Requires the election-side invariants
    /// of the post-state that the log-side proofs consume.
    pub proof fn lemma_log_invariants_inductive(ds: RaftDistributedState, ds_: RaftDistributedState)
        requires
            RaftSafetyInvariant(ds),
            RaftDistributedNext(ds, ds_),
            VotesGrantedAreServers(ds_),
            CandidateOrLeaderVotedForSelf(ds_),
            CandidateOrLeaderVotedForSelfId(ds_),
            VotersVotedForCandidate(ds_),
            SenderIntegrity(ds_),
            VoteResponseIntegrity(ds_),
            VoteResponseHasRequestVote(ds_),
            OneVotePerTermInNetwork(ds_),
            RequestVoteSenderState(ds_),
            RequestVoteLastLogTermBound(ds_),
            RequestVoteLogParamsConsistent(ds_),
            CandidateVoteDestinationUnique(ds_),
        ensures
            LogInvariants(ds_),
    {
        let st = extract_step(ds, ds_);
        assert(others_unchanged(ds, ds_, st.server_id));
        lemma_election_inv_from_safety(ds); // [A9]
        lemma_step_facts(ds, ds_, st);
        // term records and server logs
        lemma_term_logs_well_formed_inductive(ds, ds_, st);
        lemma_leaders_own_term_logs_inductive(ds, ds_, st);
        lemma_server_logs_from_leaders_inductive(ds, ds_, st);
        // vote records
        lemma_vote_logs_ok_inductive(ds, ds_, st);
        lemma_voted_for_has_request_inductive(ds, ds_, st);
        lemma_granted_votes_recorded_inductive(ds, ds_, st);
        lemma_record_up_to_date_inductive(ds, ds_, st);
        lemma_votes_up_to_date_inductive(ds, ds_, st);
        lemma_candidates_frozen_inductive(ds, ds_, st);
        lemma_candidate_votes_pre_election_inductive(ds, ds_, st);
        lemma_term_voters_ok_inductive(ds, ds_, st);
        // [A8] the read invariants (the read answers' commit positions below
        // come from the answered reads' records)
        lemma_read_invariants_inductive(ds, ds_, st);
        // messages and commits
        lemma_ae_from_term_log_inductive(ds, ds_, st);
        lemma_commit_info_inductive(ds, ds_, st);
        lemma_snapshot_prefix_ok_inductive(ds, ds_, st); // [A10]
        lemma_accepted_agrees_inductive(ds, ds_, st); // [S6, RaftOR]
        lemma_durable_ok_inductive(ds, ds_, st); // [S8, RaftOR]
        lemma_leader_tail_own_term_inductive(ds, ds_, st);
        lemma_published_bound_inductive(ds, ds_, st);
        lemma_vouched_durable_inductive(ds, ds_, st);
        lemma_match_index_from_responses_inductive(ds, ds_, st);
        lemma_commit_quorums_ok_inductive(ds, ds_, st);
        lemma_commit_log_ok_inductive(ds, ds_, st);
        lemma_server_commit_prefix_inductive(ds, ds_, st);
        lemma_membership_invariants_inductive(ds, ds_, st); // [A9]
        // conditional agreement
        lemma_responses_agree_inductive(ds, ds_, st);
        lemma_leader_self_agrees_inductive(ds, ds_, st);
        lemma_votes_agree_inductive(ds, ds_, st);
        lemma_all_votes_agree_inductive(ds, ds_, st);
        // leader completeness (uses the post-state records above)
        lemma_leader_completeness_ghost_inductive(ds, ds_, st);
    }

    pub proof fn lemma_current_term_ge_log_terms_inductive(ds: RaftDistributedState, ds_: RaftDistributedState)
        requires
            RaftSafetyInvariant(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            CurrentTermGeLogTerms(ds_),
    {
        let st = extract_step(ds, ds_);
        assert(others_unchanged(ds, ds_, st.server_id));
        lemma_election_inv_from_safety(ds); // [A9]
        lemma_step_facts(ds, ds_, st);
        lemma_current_term_ge_log_terms_inductive2(ds, ds_, st);
    }

    pub proof fn lemma_terms_non_negative_inductive(ds: RaftDistributedState, ds_: RaftDistributedState)
        requires
            RaftSafetyInvariant(ds),
            RaftDistributedNext(ds, ds_),
        ensures
            TermsNonNegative(ds_),
    {
        let st = extract_step(ds, ds_);
        assert(others_unchanged(ds, ds_, st.server_id));
        lemma_election_inv_from_safety(ds); // [A9]
        lemma_step_facts(ds, ds_, st);
        lemma_terms_non_negative_inductive2(ds, ds_, st);
    }
}
